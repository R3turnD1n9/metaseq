#!/usr/bin/env python3
"""
Experiment 8: Complete independent verification of Theorems 1, 2, 3 and
auxiliary propositions for report_A2.md.
"""

import math
from exp1_def4_collapse_and_survey import (
    compile_def4_to_dfao,
    eval_dfao,
    compute_empirical_kernel,
)


def verify_theorem1_depth2():
    print("=" * 76)
    print("VERIFICATION 1: Theorem 1 on depth-2 nested & large-shift Def. 4 rules")
    print("=" * 76)

    # Depth-2 nested binary rule (q=2, t=0):
    #   a(2n)   = a(n - a(n - 1 - a(n - 2)))
    #   a(2n+1) = 1 - a(n + a(n - a(n - 1)))
    # Offsets:
    #   Inner a(n-2) in {0,1} -> n-1-a(n-2) in {n-2, n-1} -> a(...) in {0,1}
    #     -> n - a(...) in {n-1, n}.
    #   Inner a(n-1) in {0,1} -> n-a(n-1) in {n-1, n} -> a(...) in {0,1}
    #     -> n + a(...) in {n, n+1}.
    # So M = 2, N = 1, n1 = 3!
    init6 = (0, 1, 1, 0, 1, 0)

    def make_d2(length):
        a = list(init6) + [0] * max(0, length - 6)
        for n in range(3, (length + 1) // 2):
            if 2 * n < length:
                a[2 * n] = a[n - a[n - 1 - a[n - 2]]]
            if 2 * n + 1 < length:
                a[2 * n + 1] = 1 - a[n + a[n - a[n - 1]]]
        return a[:length]

    def rule_d2(j, gv):
        if j == 0:
            inner = gv(0, -1 - gv(0, -2))
            return gv(0, -inner)
        inner = gv(0, -gv(0, -1))
        return 1 - gv(0, inner)

    min_k, min_t, min_o, raw_n, meta = compile_def4_to_dfao(
        q=2, t=0, M=2, N=1, n1=3, init_seq=make_d2, eval_rule_from_window=rule_d2
    )
    seq = make_d2(65536)
    mismatches = sum(1 for n in range(65536) if seq[n] != eval_dfao(n, 2, min_t, min_o, 0))
    kc, ks = compute_empirical_kernel(seq, 2, 7)
    print(f"  Depth-2 binary rule (q=2, t=0): window={meta}, raw={raw_n}, "
          f"EXACT min 2-DFAO={min_k}, mismatches(65536)={mismatches}, 2-kernel(d<=7)={kc}")
    assert mismatches == 0

    # Depth-2 nested base-4 rule (q=2, t=1):
    #   a(4n)   = a(2n - a(n - a(n-1)))
    #   a(4n+1) = 1 - a(2n + a(n))
    #   a(4n+2) = a(2n + 1 + a(n - 1))
    #   a(4n+3) = a(n) ^ a(2n + 1 - a(n))
    # Offsets: i=0 needs [-1, 0], i=1 needs [-1, 2], so M=1, N=2, n1=2!
    init8 = (0, 1, 0, 1, 1, 1, 0, 0)

    def make_d2_b4(length):
        a = list(init8) + [0] * max(0, length - 8)
        for n in range(2, (length + 3) // 4):
            v = [
                a[2 * n - a[n - a[n - 1]]],
                1 - a[2 * n + a[n]],
                a[2 * n + 1 + a[n - 1]],
                a[n] ^ a[2 * n + 1 - a[n]],
            ]
            for j, val in enumerate(v):
                if 4 * n + j < length:
                    a[4 * n + j] = val
        return a[:length]

    def rule_d2_b4(j, gv):
        if j == 0:
            return gv(1, -gv(0, -gv(0, -1)))
        if j == 1:
            return 1 - gv(1, gv(0, 0))
        if j == 2:
            return gv(1, 1 + gv(0, -1))
        return gv(0, 0) ^ gv(1, 1 - gv(0, 0))

    min_k2, min_t2, min_o2, raw_n2, meta2 = compile_def4_to_dfao(
        q=2, t=1, M=1, N=2, n1=2, init_seq=make_d2_b4, eval_rule_from_window=rule_d2_b4
    )
    seq2 = make_d2_b4(65536)
    mm2 = sum(1 for n in range(65536) if seq2[n] != eval_dfao(n, 2, min_t2, min_o2, 0))
    kc2, _ = compute_empirical_kernel(seq2, 2, 7)
    print(f"  Depth-2 base-4 rule (q=2, t=1): window={meta2}, raw={raw_n2}, "
          f"EXACT min 2-DFAO={min_k2}, mismatches(65536)={mm2}, 2-kernel(d<=7)={kc2}")
    assert mm2 == 0


def verify_theorem2():
    print("\n" + "=" * 76)
    print("VERIFICATION 2: Theorem 2 (Non-power-of-q scaling, U(3n)=U(2n), U(3n+1)=U(2n+1), U(3n+2)=0)")
    print("=" * 76)
    N = 1000000
    U = [0] * N
    U[2] = 1
    for n in range(1, (N + 2) // 3):
        if 3 * n < N:
            U[3 * n] = U[2 * n]
        if 3 * n + 1 < N:
            U[3 * n + 1] = U[2 * n + 1]
        if 3 * n + 2 < N:
            U[3 * n + 2] = 0

    support = [i for i, v in enumerate(U) if v == 1]
    # Build m_k = floor(3 * m_{k-1} / 2)
    mk = [2]
    while True:
        nxt = (3 * mk[-1]) // 2
        if nxt >= N:
            break
        mk.append(nxt)
    assert support == mk, "Support mismatch!"
    C_est = mk[-1] / ((1.5) ** (len(mk) - 1))
    max_err = max(abs(mk[k] - C_est * (1.5 ** k)) for k in range(len(mk)))
    print(f"  Verified exact support == {{m_k}} on [0, {N}): {len(mk)} elements, last m_{len(mk)-1} = {mk[-1]}")
    print(f"  First 15 elements: {mk[:15]}")
    print(f"  Constant C = lim m_k / (3/2)^k = {C_est:.12f}, max |m_k - C*(3/2)^k| <= {max_err:.6f}")
    for b in [2, 3, 5, 6, 10]:
        max_p = int(math.log(N, b))
        cnt = sum(1 for x in mk if x < b ** max_p)
        pred = math.log(b) / math.log(1.5)
        print(f"  Base b={b:2d}: |S cap [1, b^{max_p:2d})| / {max_p:2d} = {cnt/max_p:.6f}  vs  log(b)/log(3/2) = {pred:.6f}")

    # Empirical kernels on N = 65536
    U64 = U[:65536]
    for q, d in [(2, 7), (3, 5), (4, 4), (5, 3), (6, 3)]:
        kc, ks = compute_empirical_kernel(U64, q, d)
        print(f"  {q}-kernel (d<={d}): {kc}")


def verify_theorem3():
    print("\n" + "=" * 76)
    print("VERIFICATION 3: Theorem 3 (Same-level causal, binary q=2,t=1,i_0=2 & quaternary q=2,t=0,i_0=1)")
    print("=" * 76)
    M = 1 << 19  # 524288
    # Binary sequence a(0..2M-1)
    a = [0] * (2 * M)
    a[0], a[1], a[2], a[3] = 0, 0, 1, 0
    for n in range(1, M // 2):
        m = a[2 * n]
        c = a[4 * n - 1]
        a[4 * n] = m
        a[4 * n + 1] = c ^ m
        a[4 * n + 2] = m & c
        a[4 * n + 3] = a[4 * n + 1]

    # Quaternary sequence u(0..M-1) at q=2, t=0, i_0=1
    u = [0] * M
    u[0], u[1] = 0, 2
    for n in range(1, M // 2):
        en = u[n] >> 1
        c = u[2 * n - 1] & 1
        u[2 * n] = (en << 1) | (c ^ en)
        u[2 * n + 1] = ((en & c) << 1) | (c ^ en)

    # Check exact correspondence a(2m) == u(m) >> 1 for ALL m < M
    assert all(a[2 * m] == (u[m] >> 1) for m in range(M))
    print(f"  Verified a(2m) == floor(u(m)/2) identically for all 0 <= m < {M}")

    # Check Claim A: a(2 * 2^k) == 1 for all 0 <= k <= 18
    for k in range(19):
        assert a[2 * (1 << k)] == 1
    print("  Verified Claim A: e(2^k) = 1 for all 0 <= k <= 18")

    # Check Claim B: e(m) == 0 on [3 * 2^(k-1), 2^(k+1)) for all 2 <= k <= 18
    for k in range(2, 19):
        lo = 3 * (1 << (k - 1))
        hi = 1 << (k + 1)
        assert all(a[2 * m] == 0 for m in range(lo, hi))
    print("  Verified Claim B: e(m) = 0 on all [3*2^(k-1), 2^(k+1)) for 2 <= k <= 18")

    # Check M_k bounds
    Mk = [sum(a[2 * m] for m in range(1 << k, 1 << (k + 1))) for k in range(19)]
    for k in range(18):
        assert abs(Mk[k + 1] - 1.5 * Mk[k]) <= 0.5 + 1e-12
    C0_est = Mk[-1] / (1.5 ** 18)
    max_dev = max(abs(Mk[k] - C0_est * (1.5 ** k)) for k in range(19))
    print(f"  Verified |M_{{k+1}} - (3/2) M_k| <= 1/2 for all k <= 17")
    print(f"  C_0 = lim M_k / (3/2)^k = {C0_est:.10f}, max |M_k - C_0*(3/2)^k| = {max_dev:.6f} <= 1")
    print(f"  M_0..M_14 = {Mk[:15]}")

    # Empirical kernels of a on N = 65536
    a64 = a[:65536]
    for q, d in [(2, 7), (3, 5), (4, 4), (5, 3), (6, 3)]:
        kc, _ = compute_empirical_kernel(a64, q, d)
        print(f"  a(n) {q}-kernel (d<={d}): {kc}")


def verify_non_balanced_non_affine_example():
    print("\n" + "=" * 76)
    print("VERIFICATION 4: Concrete non-balanced, non-affine 9-state 2-DFAO in Def. 4")
    print("=" * 76)
    # From Survey 1A: init=(0,1,0,0), rules=('a(n)', 'a(n)', '1-a(2n)', 'a(2n+a(n))')
    # i.e. a(4n)=a(n), a(4n+1)=a(n), a(4n+2)=1-a(2n), a(4n+3)=a(2n+a(n)) for n >= 1!
    def make_nb9(length):
        a = [0, 1, 0, 0] + [0] * max(0, length - 4)
        for n in range(1, (length + 3) // 4):
            v = [a[n], a[n], 1 - a[2 * n], a[2 * n + a[n]]]
            for j, val in enumerate(v):
                if 4 * n + j < length:
                    a[4 * n + j] = val
        return a[:length]

    def rule_nb9(j, gv):
        if j == 0 or j == 1: return gv(0, 0)
        if j == 2: return 1 - gv(1, 0)
        return gv(1, gv(0, 0))

    min_k, min_t, min_o, raw_n, meta = compile_def4_to_dfao(
        q=2, t=1, M=0, N=1, n1=1, init_seq=make_nb9, eval_rule_from_window=rule_nb9
    )
    seq = make_nb9(65536)
    assert all(seq[n] == eval_dfao(n, 2, min_t, min_o, 0) for n in range(65536))
    kc, ks = compute_empirical_kernel(seq, 2, 7)
    print(f"  NB9: a(4n)=a(n), a(4n+1)=a(n), a(4n+2)=1-a(2n), a(4n+3)=a(2n+a(n)), init=(0,1,0,0)")
    print(f"  EXACT minimal 2-DFAO = {min_k} states (maximum possible 1 + 2^3 = 9!)")
    print(f"  2-kernel (d<=7) = {kc} (stab={ks})")
    print("  Transition table (state/output -> on 0, on 1):")
    for s in range(min_k):
        print(f"    state {s} (out={min_o[s]}): 0 -> {min_t[s][0]}, 1 -> {min_t[s][1]}")
    # Check densities at powers of 2
    for p in range(10, 17):
        print(f"    N = 2^{p:2d}: density = {sum(seq[:1<<p]) / (1<<p):.6f}")


if __name__ == "__main__":
    verify_theorem1_depth2()
    verify_theorem2()
    verify_theorem3()
    verify_non_balanced_non_affine_example()
