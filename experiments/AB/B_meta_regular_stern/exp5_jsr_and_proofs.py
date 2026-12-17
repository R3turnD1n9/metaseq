"""
Experiment 5:
1. Check projective rank law rank(a_p) = 2p + 2 for primes p = 2, 3, 5, 7, 11.
2. Check dual family b_{2^r}(n) for r = 1, 2, 3 (m = 2, 4, 8).
3. Exact JSR / Spectrum-Maximizing Product (SMP) search & characteristic polynomials
   for the top 2-regular candidates:
   - Prototype plus a_2(n) (d=6)
   - Dual prototype minus b_2(n) (d=7)
   - Dual b_4(n) (d=13)
   - Thue-Morse-coupled V1 (d=5)
   - Balanced M2 lifts (M2_add_c0_0, M2_add_c2_2, M2_mul3_both)
4. Inspect the non-2-automaticity structure of Prototype plus at m=3 and m=4!
"""

import math
from fractions import Fraction
from kreg_tools import (
    k_kernel_rank_profile,
    k_automatic_kernel,
    exact_linear_representation,
    verify_linear_rep,
    power_iteration_spectral_radius,
    format_matrix,
)


def mat_mul(A, B):
    d = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def search_smp(M0, M1, max_len=10):
    """
    Search binary words of length 1..max_len for maximal (rho(M_w))^{1/|w|}.
    Uses trace/power-iteration on exact integer/float matrices.
    """
    d = len(M0)
    F0 = [[float(x) for x in row] for row in M0]
    F1 = [[float(x) for x in row] for row in M1]

    best = (0.0, "", 0.0, 0)
    # Enumerate Lyndon / primitive words up to max_len to avoid cyclic duplicates
    # Simple BFS over all words up to max_len, filtering cyclic shifts
    seen_cycles = set()
    # Store (word, mat)
    layer = [("0", F0), ("1", F1)]
    for L in range(1, max_len + 1):
        for w, M in layer:
            # canonical rotation
            rots = [w[i:] + w[:i] for i in range(L)]
            canon = min(rots)
            if canon in seen_cycles:
                continue
            seen_cycles.add(canon)
            # Estimate spectral radius via M^32 norm / power iteration
            # Note: power iteration handles real positive dominant eigenvalues;
            # also check Frobenius norm of M^16^(1/16) as robust spectral radius estimator!
            P = M
            for _ in range(4):  # M^16
                P = mat_mul(P, P)
            frob = math.sqrt(sum(P[i][j] * P[i][j] for i in range(d) for j in range(d)))
            rho = frob ** (1.0 / 16.0) if frob > 0 else 0.0
            rate = rho ** (1.0 / L)
            if rate > best[0] + 1e-7:
                best = (rate, canon, rho, L)
        if L < max_len:
            next_layer = []
            for w, M in layer:
                next_layer.append((w + "0", mat_mul(M, F0)))
                next_layer.append((w + "1", mat_mul(M, F1)))
            layer = next_layer
    return best


def exact_word_matrix(M0, M1, word):
    d = len(M0)
    M = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for ch in word:
        M = mat_mul(M, M0 if ch == "0" else M1)
    return M


def gen_am(N, m):
    a = [0] * N
    a[1] = 1
    for n in range(1, N):
        if 2 * n < N:
            a[2 * n] = a[n]
        if 2 * n + 1 < N:
            a[2 * n + 1] = a[n] + a[n + (1 if a[n] % m != 0 else 0)]
    return a


def gen_bm(N, m):
    b = [0] * N
    b[1] = 1
    for n in range(1, N):
        if 2 * n < N:
            b[2 * n] = b[n]
        if 2 * n + 1 < N:
            b[2 * n + 1] = b[n] + b[n + (1 if b[n] % m == 0 else 0)]
    return b


def analyze_candidate(name, seq, max_smp_len=10):
    prof = k_kernel_rank_profile(seq, k=2, max_depth=9, window=128, max_rank=40)
    print(f"\n--- {name} ---")
    print(f"  rank_profile={prof['rank_by_depth']} closed={prof['closed']}")
    if not prof["closed"]:
        return
    rep = exact_linear_representation(seq, 2, prof["basis_indices"], window=256)
    if rep is None:
        print("  exact_linear_representation returned None")
        return
    ok, mis = verify_linear_rep(seq, 2, rep, max_n=min(len(seq), 50000))
    d = rep["d"]
    M0, M1 = rep["M"][0], rep["M"][1]
    S = [[M0[i][j] + M1[i][j] for j in range(d)] for i in range(d)]
    rho_sum = power_iteration_spectral_radius(S)
    rate, word, rho_w, L = search_smp(M0, M1, max_len=max_smp_len)
    # Exact dyadic maxima up to len(seq)
    dyad = []
    e = 10
    while 2 ** (e + 1) <= len(seq):
        mv = max(abs(x) for x in seq[2 ** e : 2 ** (e + 1)])
        dyad.append((e, mv, math.log2(mv) / e if mv > 0 else 0.0))
        e += 1
    print(f"  d={d}, verified_50k={ok}, rho(M0+M1)={rho_sum:.6f} (avg_exp={math.log2(rho_sum/2):.6f})")
    print(f"  SMP up to len {max_smp_len}: word='{word}' (L={L}), rho(M_w)={rho_w:.6f}, rate={rate:.6f}, log2(rate)={math.log2(rate):.6f}")
    Mw = exact_word_matrix(M0, M1, word)
    print(f"  trace(M_w)={mat_trace(Mw)}, trace(M_w^2)={mat_trace(mat_mul(Mw, Mw))}")
    print(f"  Dyadic max exponents (last 5): {[(e, mv, round(a, 5)) for e, mv, a in dyad[-5:]]}")
    # Also print sum S(2^e) for e=1..12
    sums = [sum(seq[: 2 ** k]) for k in range(1, 13)]
    print(f"  Partial sums S(2^k), k=1..12: {sums}")


if __name__ == "__main__":
    N = 131072
    print("=== 1. Check projective rank law rank(a_p) = 2p + 2 ===")
    for p in [2, 3, 5, 7, 11]:
        a = gen_am(N, p)
        prof = k_kernel_rank_profile(a, k=2, max_depth=9, window=128, max_rank=40)
        print(f"  p={p:2d}: rank={prof['rank']:2d} (2p+2={2*p+2:2d}) closed={prof['closed']} profile={prof['rank_by_depth']}")

    print("\n=== 2. Check dual family b_{2^r}(n) for m=2, 4, 8 ===")
    for m in [2, 4, 8]:
        b = gen_bm(N, m)
        prof = k_kernel_rank_profile(b, k=2, max_depth=10, window=64, max_rank=50)
        print(f"  b_{m}: rank={prof['rank']:2d} closed={prof['closed']} profile={prof['rank_by_depth']}")

    print("\n=== 3. Exact JSR / SMP analysis of top candidates ===")
    analyze_candidate("a_2 (User exact prototype)", gen_am(N, 2), max_smp_len=9)
    analyze_candidate("b_2 (Dual mod-2 Stern, minus)", gen_bm(N, 2), max_smp_len=11)
    analyze_candidate("b_4 (Dual mod-4 Stern)", gen_bm(N, 4), max_smp_len=8)

    # V1_shift_odd and M2 lifts
    from exp4_converse_skew import gen_tm_coupled
    from exp3_scan_B2_B3 import gen_B3_lift

    analyze_candidate("V1_TM_Stern (a(2n+1)=a(n)+2a(n+r)+1)", gen_tm_coupled(N, "V1_shift_odd"), max_smp_len=10)
    analyze_candidate("M2_add_c0_0 (Minimal M2 unbounded lift)", gen_B3_lift(N, "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 1, 1, (0, 1, 1, 0), "an"), max_smp_len=9)
    analyze_candidate("M2_add_c2_2 (Fractal M2 lift)", gen_B3_lift(N, "a2n_p_r", "a2n_m_r", 2, 2, 0, 0, 1, 1, (0, 1, 1, 0), "an"), max_smp_len=9)
    analyze_candidate("M2_mul3_both (Multiplicative M2 lift)", gen_B3_lift(N, "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 3, 3, (0, 1, 1, 0), "an"), max_smp_len=9)
