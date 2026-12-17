#!/usr/bin/env python3
"""
Experiment 7: Final Targeted Checks before Writing Report A3.
  1. Find primitive (strongly connected) depth-1 doubly-nested base-3 balanced sequences.
  2. Verify the 16-state boundary-crossing base-9 sequence up to 450,000 terms.
  3. Compute p(n+1) - p(n) for M_2^(3) up to n = 100 to observe its exact piecewise-linear law.
  4. Test genuine 3-symbol (full {0,1,2}) dynamics for b=2, m=3 under a(2n)+a(2n+1) = 1 (mod 3).
"""

from collections import Counter
from exp1_depth1_base3 import T2, generate_depth1, check_ultimately_periodic
from exp5_deep_checks import verify_dfao_direct, factor_complexity


def is_strongly_connected_or_has_nonperiodic_scc(ckey, k=3):
    outs, trans = ckey
    n = len(outs)
    # Check if every state reaches every other state (primitive / irreducible)
    # or check size of terminal SCCs
    adj = [set(trans[i]) for i in range(n)]
    # Tarjan / simple reachability
    reach = []
    for i in range(n):
        vis = {i}
        q = [i]
        while q:
            u = q.pop(0)
            for v in adj[u]:
                if v not in vis:
                    vis.add(v)
                    q.append(v)
        reach.append(vis)
    sccs = []
    seen = set()
    for i in range(n):
        if i in seen:
            continue
        comp = {j for j in range(n) if j in reach[i] and i in reach[j]}
        seen |= comp
        is_sink = all(v in comp for u in comp for v in adj[u])
        sccs.append((sorted(comp), is_sink))
    return sccs


print("=== 1) Checking depth-1 doubly-nested sequences for non-sparse / primitive DFAOs ===")
nested_set = ["a(n+a(n))", "a(n+1-a(n))", "a(n-a(n))", "a(n-1+a(n))"]
found_prim = []
for e0 in nested_set:
    for e1 in nested_set:
        for dep in range(3):
            for init in T2:
                seq, _ = generate_depth1(e0, e1, dep, init, N=8000)
                if seq is None:
                    continue
                if check_ultimately_periodic(seq[:2000]) is not None:
                    continue
                res = verify_dfao_direct(seq, k=3, max_states=30)
                if res is None:
                    continue
                msz, ckey = res
                sccs = is_strongly_connected_or_has_nonperiodic_scc(ckey, 3)
                # Check if any sink SCC has >2 states or generates non-periodic
                sink_sizes = [len(c) for c, is_s in sccs if is_s]
                found_prim.append((max(sink_sizes), msz, e0, e1, dep, init, sccs, ckey))

found_prim.sort(key=lambda x: (-x[0], x[1]))
seen_ck = set()
for max_sink, msz, e0, e1, dep, init, sccs, ckey in found_prim:
    if ckey in seen_ck:
        continue
    seen_ck.add(ckey)
    slots = [i for i in range(3) if i != dep]
    print(f"  max_sink={max_sink}, min-DFAO={msz} | a(3n+{slots[0]})={e0}, a(3n+{slots[1]})={e1}, dep={dep}, init={init}")
    print(f"    SCCs={sccs} | outs={ckey[0]} | trans={ckey[1]}")
    if len(seen_ck) >= 6:
        break


print("\n=== 2) Verify 16-state boundary-crossing base-9 sequence up to 450,000 terms ===")
from exp3_base9_struct_and_boundary import eval_boundary_expr
blocks16 = [
    ("a(3n)", "a(3n+1)", 2),
    ("a(3n+1-a(n))", "a(3n+2-a(n))", 2),
    ("a(3n+1-a(n))", "a(3n-a(n))", 0),
]
init16 = [0, 1, 1, 1, 1, 0, 1, 0, 1]
N = 50000
a = list(init16) + [0] * (9 * N)
ok = True
for n in range(1, N):
    for k in range(3):
        e0, e1, dep = blocks16[k]
        slots = [i for i in range(3) if i != dep]
        v0 = eval_boundary_expr(e0, a, n)
        v1 = eval_boundary_expr(e1, a, n)
        vd = 2 - v0 - v1
        if vd not in (0, 1):
            ok = False
            print(f"  FAILED at n={n}, k={k}")
            break
        a[9 * n + 3 * k + slots[0]] = v0
        a[9 * n + 3 * k + slots[1]] = v1
        a[9 * n + 3 * k + dep] = vd
    if not ok:
        break
if ok:
    res = verify_dfao_direct(a[: 9 * N], k=3, max_states=100)
    print(f"  16-state BC sequence valid up to {9*N} terms! verify_dfao_direct: min-DFAO={res[0] if res else None}")
    if res:
        print(f"    outs={res[1][0]}")
        print(f"    trans={res[1][1]}")


print("\n=== 3) Factor complexity slopes p(n+1) - p(n) for M_2^(3) up to n = 90 ===")
N = 20000
m23 = [0, 1, 2] + [0] * (9 * N)
for n in range(N):
    val = m23[3 * n + m23[n]]
    for k in range(3):
        for r in range(3):
            if n == 0 and k == 0:
                continue
            m23[9 * n + 3 * k + r] = (val + r) % 3
s_str = "".join(map(str, m23[:120000]))
fc = factor_complexity(s_str, max_n=90)
diffs = [fc[i + 1] - fc[i] for i in range(len(fc) - 1)]
print(f"  Distinct slopes in n=1..89: {sorted(set(diffs))}")
# Compress run-length encoding of diffs!
rle = []
cur = diffs[0]
start = 1
for idx, val in enumerate(diffs, start=1):
    if val != cur:
        rle.append((start, idx - 1, cur))
        cur = val
        start = idx
rle.append((start, len(diffs), cur))
print(f"  Slope intervals (n_start, n_end, p(n+1)-p(n)): {rle}")
print(f"  p(3^k) for k=0..4: {[fc[3**k - 1] for k in range(5)]}")


print("\n=== 4) Genuine 3-symbol {0,1,2} dynamics for b=2, m=3 under a(2n)+a(2n+1) = 1 (mod 3) ===")
# Init a(0)=0, a(1)=1, a(2)=2, a(3)=2 (both pairs sum to 1 mod 3!)
# Rules for n >= 1: a(4n) = F(n), a(4n+1) = 1 - F(n), a(4n+2) = G(n), a(4n+3) = 1 - G(n) (mod 3)
def eval_b2m3_full(name, a, n):
    if name == "a(n)":
        return a[n]
    if name == "a(2n)":
        return a[2 * n]
    if name == "a(2n+1)":
        return a[2 * n + 1]
    if name == "a(2n+(a(n)%2))":
        return a[2 * n + (a[n] % 2)]
    if name == "a(2n+1-(a(n)%2))":
        return a[2 * n + 1 - (a[n] % 2)]
    if name == "a(2n+a(n))":
        return a[2 * n + a[n]]
    raise ValueError(name)

for F_name, G_name in [
    ("a(n)", "a(2n+(a(n)%2))"),
    ("a(2n+(a(n)%2))", "a(2n+1-(a(n)%2))"),
    ("a(n)", "a(2n+a(n))"),
    ("a(2n)", "a(2n+a(n))"),
]:
    N = 30000
    a = [0, 1, 2, 2] + [0] * (4 * N)
    for n in range(1, N):
        fv = eval_b2m3_full(F_name, a, n)
        a[4 * n] = fv
        a[4 * n + 1] = (1 - fv) % 3
        gv = eval_b2m3_full(G_name, a, n)
        a[4 * n + 2] = gv
        a[4 * n + 3] = (1 - gv) % 3
    seq = a[: 4 * N]
    vals = sorted(set(seq[100:]))
    res = verify_dfao_direct(seq, k=2, max_states=150)
    print(f"  F={F_name:16s}, G={G_name:18s} | vals={vals} | min-2-DFAO={res[0] if res else 'not closed <=150'} | {''.join(map(str, seq[:32]))}")
