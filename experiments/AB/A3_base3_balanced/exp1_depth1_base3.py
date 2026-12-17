#!/usr/bin/env python3
"""
Experiment 1: Systematic exploration of base-3 (depth-1) balanced binary
nested recurrences under a(3n) + a(3n+1) + a(3n+2) = 2.

Tests both:
  (A) Natural depth-1 expressions (plain and nested, without 1-a(...) complements
      and with 1-a(...) complements), checking which pairs (F0, F1) and slot
      assignments preserve a(m) in {0, 1} for all m up to N.
  (B) Minimal 3-DFAO size (via 3-kernel / Myhill-Nerode minimization) and
      ultimate periodicity check for every surviving sequence.
"""

from collections import defaultdict, Counter

T2 = [(1, 1, 0), (1, 0, 1), (0, 1, 1)]


def eval_expr(name, a, n):
    """Evaluate a depth-1 expression at n >= 1 (assuming a[0..3n-1] are known)."""
    if name == "0":
        return 0
    if name == "1":
        return 1
    if name == "a(n)":
        return a[n]
    if name == "1-a(n)":
        return 1 - a[n]
    if name == "a(n-1)":
        return a[n - 1]
    if name == "1-a(n-1)":
        return 1 - a[n - 1]
    if name == "a(n+1)":
        return a[n + 1]
    if name == "1-a(n+1)":
        return 1 - a[n + 1]
    if name == "a(n+a(n))":
        return a[n + a[n]]
    if name == "1-a(n+a(n))":
        return 1 - a[n + a[n]]
    if name == "a(n+1-a(n))":
        return a[n + 1 - a[n]]
    if name == "1-a(n+1-a(n))":
        return 1 - a[n + 1 - a[n]]
    if name == "a(n-a(n))":
        return a[n - a[n]]
    if name == "1-a(n-a(n))":
        return 1 - a[n - a[n]]
    if name == "a(n-1+a(n))":
        return a[n - 1 + a[n]]
    if name == "1-a(n-1+a(n))":
        return 1 - a[n - 1 + a[n]]
    if name == "a(n-a(n-1))":
        return a[n - a[n - 1]]
    if name == "a(n+a(n-1))":
        return a[n + a[n - 1]]
    if name == "a(n+1-a(n-1))":
        return a[n + 1 - a[n - 1]]
    if name == "a(n-1+a(n-1))":
        return a[n - 1 + a[n - 1]]
    raise ValueError(name)


def generate_depth1(e0, e1, dep_slot, init_triple, N=3000):
    """
    Generate sequence up to length 3*N.
    For n >= 1, the two non-dependent slots get eval_expr(e0, a, n) and
    eval_expr(e1, a, n) in order, and dep_slot gets 2 - v0 - v1.
    Returns (a, None) if valid up to 3*N, or (None, n_fail) if it leaves {0,1}.
    """
    a = list(init_triple) + [0] * (3 * N)
    slots = [i for i in range(3) if i != dep_slot]
    s0, s1 = slots[0], slots[1]
    for n in range(1, N):
        v0 = eval_expr(e0, a, n)
        v1 = eval_expr(e1, a, n)
        vdep = 2 - v0 - v1
        if vdep not in (0, 1):
            return None, n
        a[3 * n + s0] = v0
        a[3 * n + s1] = v1
        a[3 * n + dep_slot] = vdep
    return a[: 3 * N], None


def check_ultimately_periodic(seq, max_pre=100, max_per=100):
    L = len(seq)
    for pre in range(0, min(max_pre, L // 4)):
        for per in range(1, min(max_per, (L - pre) // 3)):
            ok = True
            for i in range(pre + per, L):
                if seq[i] != seq[pre + (i - pre) % per]:
                    ok = False
                    break
            if ok:
                return (pre, per)
    return None


def compute_k_kernel_and_dfao(seq, k=3, max_depth=8, test_len=80):
    """
    Estimate the k-kernel of seq (using prefixes of length test_len),
    and build the minimal base-k MSB-first DFAO if the kernel closes.
    Note: A sequence is k-automatic iff its k-kernel is finite.
    We build the MSB-first DFAO directly from right-equivalence classes of
    prefixes, or via the k-kernel (which is equivalent to LSB-first DFAO).
    Here we compute BOTH:
      1) k-kernel size (exact on test_len prefix, verified up to len(seq))
      2) Minimal MSB-first base-k DFAO size (via Myhill-Nerode on base-k words)
    """
    L = len(seq)

    # 1) k-kernel: subsequences s_{e,j}(n) = seq[k^e * n + j]
    def subseq(e, j):
        step = k ** e
        if step * (test_len - 1) + j >= L:
            return None
        return tuple(seq[step * n + j] for n in range(test_len))

    kernel = {}
    queue = [(0, 0)]
    s0 = subseq(0, 0)
    if s0 is None:
        return None, None, None
    kernel[s0] = (0, 0)
    closed = True
    while queue:
        e, j = queue.pop(0)
        if e >= max_depth:
            closed = False
            continue
        for d in range(k):
            # replacing n by k*n + d gives k^(e+1)*n + k^e*d + j
            ne, nj = e + 1, (k ** e) * d + j
            sv = subseq(ne, nj)
            if sv is None:
                closed = False
                continue
            if sv not in kernel:
                kernel[sv] = (ne, nj)
                queue.append((ne, nj))
    kernel_size = len(kernel)

    # 2) Minimal MSB-first base-k DFAO:
    # State of prefix n is the function w -> seq[n * k^|w| + val(w)]
    # Check using words w of length up to 4 (i.e. 1 + k + k^2 + k^3 + k^4 = 121 queries)
    def sig(n, depth=4):
        out = []
        for d in range(depth + 1):
            p = k ** d
            base = n * p
            if base + p > L:
                return None
            out.extend(seq[base : base + p])
        return tuple(out)

    # BFS from state n=0 over digits 0..k-1
    states = {}
    trans = {}
    outs = {}
    s_init = sig(0)
    if s_init is None:
        return kernel_size, None, closed
    states[s_init] = 0
    rep = {0: 0}
    outs[0] = seq[0]
    q = [0]
    msb_closed = True
    while q:
        sid = q.pop(0)
        n = rep[sid]
        trans[sid] = {}
        for d in range(k):
            nxt_n = k * n + d
            sg = sig(nxt_n)
            if sg is None:
                msb_closed = False
                continue
            if sg not in states:
                if len(states) > 200:
                    return kernel_size, None, False
                nid = len(states)
                states[sg] = nid
                rep[nid] = nxt_n
                outs[nid] = seq[nxt_n]
                q.append(nid)
            trans[sid][d] = states[sg]

    # Verify the candidate MSB-first DFAO on ALL indices 0 .. L-1!
    if msb_closed:
        verified = True
        for n in range(L):
            # convert n to base-k digits MSB-first
            if n == 0:
                digs = [0]
            else:
                digs = []
                m = n
                while m > 0:
                    digs.append(m % k)
                    m //= k
                digs.reverse()
            st = 0
            for dg in digs:
                st = trans[st][dg]
            if outs[st] != seq[n]:
                verified = False
                break
        if verified:
            # Minimize the DFAO via Moore partition refinement
            min_size = minimize_dfao(len(states), trans, outs, k)
            return kernel_size, min_size, True
    return kernel_size, None, False


def minimize_dfao(num_states, trans, outs, k):
    # Partition refinement
    part = {s: outs[s] for s in range(num_states)}
    while True:
        new_sig = {}
        for s in range(num_states):
            new_sig[s] = (part[s], tuple(part[trans[s][d]] for d in range(k)))
        uniq = {v: i for i, v in enumerate(sorted(set(new_sig.values())))}
        new_part = {s: uniq[new_sig[s]] for s in range(num_states)}
        if len(set(new_part.values())) == len(set(part.values())):
            return len(set(part.values()))
        part = new_part


def run_scan(expr_list, label):
    print(f"\n{'='*72}")
    print(f"SCAN: {label} ({len(expr_list)} expressions)")
    print(f"{'='*72}")
    total = 0
    valid = 0
    periodic = 0
    nonperiodic_auto = []
    unverified = []
    seen_seqs = {}

    for e0 in expr_list:
        for e1 in expr_list:
            for dep_slot in range(3):
                for init in T2:
                    total += 1
                    seq, fail_n = generate_depth1(e0, e1, dep_slot, init, N=4000)
                    if seq is None:
                        continue
                    valid += 1
                    per = check_ultimately_periodic(seq[:2000])
                    if per is not None:
                        periodic += 1
                        continue
                    key = tuple(seq[:300])
                    ksize, dfao_size, ver = compute_k_kernel_and_dfao(seq, k=3)
                    rec = (e0, e1, dep_slot, init, ksize, dfao_size, ver)
                    if ver:
                        nonperiodic_auto.append(rec)
                        if key not in seen_seqs:
                            seen_seqs[key] = rec
                    else:
                        unverified.append(rec)

    print(f"Total configs tested: {total}")
    print(f"Valid (stayed in {{0,1}} up to 12000): {valid}")
    print(f"  Ultimately periodic: {periodic}")
    print(f"  Non-periodic 3-automatic (verified up to 12000): {len(nonperiodic_auto)} (distinct sequences: {len(seen_seqs)})")
    print(f"  Unverified / large DFAO: {len(unverified)}")

    if seen_seqs:
        dist = Counter(r[5] for r in seen_seqs.values())
        print(f"  Distinct non-periodic minimal MSB-first 3-DFAO size distribution: {dict(sorted(dist.items()))}")
        print("\n  Sample distinct non-periodic sequences (sorted by DFAO size):")
        items = sorted(seen_seqs.values(), key=lambda r: (r[5], r[4], r[0], r[1]))
        for r in items[:25]:
            e0, e1, dep, init, ks, ds, ver = r
            slots = [i for i in range(3) if i != dep]
            print(f"    a(3n+{slots[0]})={e0:15s} a(3n+{slots[1]})={e1:15s} dep={dep} init={init} | 3-ker={ks:2d}, min-DFAO={ds:2d}")
    if unverified:
        print("\n  Unverified examples (first 10):")
        for r in unverified[:10]:
            print("   ", r)


if __name__ == "__main__":
    # Scan A: Pure positive nested expressions (strict analogue of Lemma 7, NO 1-a(...) and NO constants)
    expr_pure_nested = [
        "a(n)", "a(n-1)", "a(n+1)",
        "a(n+a(n))", "a(n+1-a(n))", "a(n-a(n))", "a(n-1+a(n))",
    ]
    run_scan(expr_pure_nested, "A: Pure positive depth-1 expressions (no complements, no constants)")

    # Scan B: Including constants 0, 1 and complements 1-a(...)
    expr_full = [
        "0", "1",
        "a(n)", "1-a(n)",
        "a(n-1)", "1-a(n-1)",
        "a(n+1)", "1-a(n+1)",
        "a(n+a(n))", "1-a(n+a(n))",
        "a(n+1-a(n))", "1-a(n+1-a(n))",
        "a(n-a(n))", "1-a(n-a(n))",
        "a(n-1+a(n))", "1-a(n-1+a(n))",
    ]
    run_scan(expr_full, "B: Full depth-1 expressions (with constants and complements)")
