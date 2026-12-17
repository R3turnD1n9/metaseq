#!/usr/bin/env python3
"""
Experiment 9: Inspect the EXACT right-special factors of the Fibonacci ruler word
D_m(n) = F_{v_m(n+1) + 1} mod m, and check larger m (including m=8 where |Sigma| < m!)
and larger powers of 3 for M_2^(3) (up to n = 3^9 = 19683!).
"""

from collections import defaultdict
from exp8_exact_M2m_complexity import pisano_fib_S, v_m, exact_p_D_fast_range


def find_RS_factors(m, L):
    """Find ALL exact right-special factors of D_m of length L, with their right-extension sets."""
    S_per = pisano_fib_S(m)
    pi = len(S_per)
    # Need length L+1 factors -> choose m^q > L+1
    q = 1
    mq = m
    while mq <= L + 1:
        q += 1
        mq *= m
    sigma = sorted(set(S_per))
    half = [S_per[v_m(t, m) % pi] for t in range(1, mq)]
    ext = defaultdict(set)
    for c in sigma:
        W = half + [c] + half
        for i in range(len(W) - L):
            u = tuple(W[i : i + L])
            nxt = W[i + L]
            ext[u].add(nxt)
    rs = [(u, sorted(es)) for u, es in ext.items() if len(es) >= 2]
    # Also construct u_L^* = (S(v_m(L)), ..., S(v_m(1)))
    u_star = tuple(S_per[v_m(L + 1 - s, m) % pi] for s in range(1, L + 1))
    return rs, u_star


print("=== 1) Exact RS factors of D_3 for L around the first few transitions ===")
for L in [1, 8, 9, 10, 16, 17, 26, 27, 28, 44, 45, 80, 81, 134, 135]:
    rs, u_star = find_RS_factors(3, L)
    extra = [(u, es) for u, es in rs if u != u_star]
    u_star_es = [es for u, es in rs if u == u_star][0]
    diff_pos = []
    if extra:
        v = extra[0][0]
        diff_pos = [idx for idx in range(L) if v[idx] != u_star[idx]]
        # Convert to backward positions t = L - idx (1-based distance from right endpoint!)
        back_t = [L - idx for idx in diff_pos]
        vals = [(L - idx, u_star[idx], v[idx]) for idx in diff_pos]
    else:
        vals = []
    tot_delta = sum(len(es) - 1 for _, es in rs)
    print(f"  L={L:3d} (n=L+1={L+1:3d}): Delta_pD={tot_delta} | |E_R(u*)|={len(u_star_es)} | #extra_RS={len(extra)} "
          f"| extra_E_R={[es for _, es in extra]} | diff (back_t, u*, v)={vals}")


print("\n=== 2) Check M_2^(3) exact slope intervals up to n = 3^9 = 19683 ===")
max_n = 3 ** 9
pD = exact_p_D_fast_range(3, max_n)
p = [0] + [3 * pD[n - 1] for n in range(1, max_n + 1)]
diffs = [p[n + 1] - p[n] for n in range(1, max_n)]
rle = []
cur = diffs[0]
start = 1
for n, val in enumerate(diffs, start=1):
    if val != cur:
        rle.append((start, n - 1, cur))
        cur = val
        start = n
rle.append((start, len(diffs), cur))
print(f"  Distinct slopes for 1 <= n < {max_n}: {sorted(set(diffs))}")
for s, e, sl in rle:
    if sl == 9:
        print(f"  SLOPE 9: n in [{s:5d}, {e:5d}] (len={e-s+1:5d}) | L=n-1 in [{s-1:5d}, {e-1:5d}]")
for k in range(10):
    print(f"  k={k}: p(3^{k}) = {p[3**k]}")


print("\n=== 3) Test m = 8, 9, 10, 11, 12 (including defective residue systems |Sigma| < m!) ===")
for m, max_n in [(8, 512), (9, 729), (10, 1000), (11, 1331), (12, 1728)]:
    S_per = pisano_fib_S(m)
    sig_sz = len(set(S_per))
    pD = exact_p_D_fast_range(m, max_n)
    p = [0] + [m * pD[n - 1] for n in range(1, max_n + 1)]
    diffs = [p[n + 1] - p[n] for n in range(1, max_n)]
    d_slopes = sorted(set(d // m for d in diffs))
    print(f"  m={m:2d}: pi(m)={len(S_per):2d}, |Sigma|={sig_sz:2d} | p_D slopes={d_slopes} | p slopes={sorted(set(diffs))}")
