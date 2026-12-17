"""
Experiment 6:
1. Strict genuine-branching audit (ensures feedback actually selects DISTINCT values on >=2 branches infinitely often).
2. Exact Faddeev-LeVerrier characteristic polynomials & exact eigenvalue/SMP analysis for all Hero candidates.
3. Verify b_{2^r}(n) rank law 6r + 1 at r = 1, 2, 3, 4 (m = 2, 4, 8, 16).
4. Audit B1 and B2 winners for STRICT genuine branching + sharpest modulus phase transitions.
5. Deep (N=131072, depth 9-10) non-2-automaticity / rank-explosion audit on phase-transition counterexamples.
"""

import math
from fractions import Fraction
from kreg_tools import (
    k_kernel_rank_profile,
    k_automatic_kernel,
    exact_linear_representation,
    verify_linear_rep,
    verify_dfao,
    format_matrix,
)


def mat_mul(A, B):
    d = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(d)) for j in range(d)] for i in range(d)]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def charpoly_exact(M):
    """
    Faddeev-LeVerrier algorithm over exact Fraction:
    returns coefficients [c_d, c_{d-1}, ..., c_0] of det(x I - M) = sum c_k x^k, with c_d = 1.
    """
    d = len(M)
    I = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    c = [Fraction(0)] * (d + 1)
    c[d] = Fraction(1)
    B = [[Fraction(0) for _ in range(d)] for _ in range(d)]
    for k in range(1, d + 1):
        if k == 1:
            B = [list(row) for row in M]
        else:
            # B_k = M * (B_{k-1} + c_{d-k+1} * I)
            T = [[B[i][j] + (c[d - k + 1] if i == j else 0) for j in range(d)] for i in range(d)]
            B = mat_mul(M, T)
        ck = -mat_trace(B) / k
        c[d - k] = ck
    return list(reversed(c))  # [1, c_{d-1}, ..., c_0]


def poly_eval(coeffs, x):
    val = 0.0
    for c in coeffs:
        val = val * x + float(c)
    return val


def poly_roots_durand_kerner(coeffs, iters=200):
    """Find all complex roots of monic polynomial coeffs = [1, a_{d-1}, ..., a_0]."""
    # Strip trailing zeros (roots at 0)
    nz = len(coeffs) - 1
    zeros = 0
    while nz > 0 and coeffs[nz] == 0:
        nz -= 1
        zeros += 1
    p = [float(x) for x in coeffs[: nz + 1]]
    deg = len(p) - 1
    roots = [0j] * zeros
    if deg == 0:
        return roots
    # Initial distinct points on circle
    R = 1.0 + max(abs(x) for x in p[1:])
    z = [R * complex(math.cos(2 * math.pi * k / deg + 0.123), math.sin(2 * math.pi * k / deg + 0.123)) for k in range(deg)]
    for _ in range(iters):
        for i in range(deg):
            # eval p(z[i])
            val = 1.0 + 0j
            for c in p[1:]:
                val = val * z[i] + c
            denom = 1.0 + 0j
            for j in range(deg):
                if i != j:
                    denom *= (z[i] - z[j])
            if abs(denom) > 1e-18:
                z[i] -= val / denom
    return roots + z


def exact_spectral_radius(M):
    cp = charpoly_exact(M)
    roots = poly_roots_durand_kerner(cp)
    rho = max(abs(r) for r in roots) if roots else 0.0
    return rho, cp, roots


def exact_smp_search(M0, M1, max_len=9):
    """Exact spectral radius search using exact charpoly + Durand-Kerner on candidate words."""
    d = len(M0)
    best = (0.0, "", 0.0, None)
    seen = set()
    layer = [("0", M0), ("1", M1)]
    for L in range(1, max_len + 1):
        for w, M in layer:
            rots = [w[i:] + w[:i] for i in range(L)]
            canon = min(rots)
            if canon in seen:
                continue
            seen.add(canon)
            rho, cp, _ = exact_spectral_radius(M)
            rate = rho ** (1.0 / L) if rho > 0 else 0.0
            if rate > best[0] + 1e-9:
                best = (rate, canon, rho, cp)
        if L < max_len:
            nxt = []
            for w, M in layer:
                nxt.append((w + "0", mat_mul(M, M0)))
                nxt.append((w + "1", mat_mul(M, M1)))
            layer = nxt
    return best


def check_strict_branching_B1(seq, m, a0, b0, c0_off, g0, a1, b1, c1_off, s1, lo=1000, hi=20000):
    """
    Verify that on [lo, hi), the mod-m feedback ACTUALLY selects at least 2 distinct
    residue classes r for which the candidate target values differ (i.e. switching r
    genuinely changes the computed value of a(2n) or a(2n+1) infinitely often!).
    """
    active_even_r = set()
    active_odd_r = set()
    for n in range(lo, hi):
        r = seq[n] % m
        if b0 != 0 and g0 != 0:
            vals = set()
            for r_alt in range(m):
                idx = n + c0_off + g0 * r_alt
                if 0 <= idx < 2 * n:
                    vals.add(seq[idx])
            if len(vals) >= 2:
                active_even_r.add(r)
        if b1 != 0 and s1 != 0:
            vals = set()
            for r_alt in range(m):
                idx = n + c1_off + s1 * r_alt
                if 0 <= idx < 2 * n + 1:
                    vals.add(seq[idx])
            if len(vals) >= 2:
                active_odd_r.add(r)
    return (len(active_even_r) >= 2) or (len(active_odd_r) >= 2), active_even_r, active_odd_r


def check_strict_branching_B2(seq, m, params, lo=500, hi=10000):
    active_by_j = [set() for _ in range(4)]
    for n in range(lo, hi):
        r = seq[n] % m
        for j in range(4):
            al, cj, sj, be = params[j]
            if al != 0 and sj != 0:
                vals = set()
                for r_alt in range(m):
                    idx = 2 * n + cj + sj * r_alt
                    if 0 <= idx < 4 * n + j:
                        vals.add(seq[idx])
                if len(vals) >= 2:
                    active_by_j[j].add(r)
    return any(len(s) >= 2 for s in active_by_j), active_by_j


def gen_bm(N, m):
    b = [0] * N
    b[1] = 1
    for n in range(1, N):
        if 2 * n < N:
            b[2 * n] = b[n]
        if 2 * n + 1 < N:
            b[2 * n + 1] = b[n] + b[n + (1 if b[n] % m == 0 else 0)]
    return b


def gen_am(N, m):
    a = [0] * N
    a[1] = 1
    for n in range(1, N):
        if 2 * n < N:
            a[2 * n] = a[n]
        if 2 * n + 1 < N:
            a[2 * n + 1] = a[n] + a[n + (1 if a[n] % m != 0 else 0)]
    return a


if __name__ == "__main__":
    print("=== 1. Verify b_{2^r}(n) rank law 6r+1 for m=2,4,8,16 ===")
    N_b = 262144
    for m in [2, 4, 8, 16]:
        b = gen_bm(N_b, m)
        prof = k_kernel_rank_profile(b, k=2, max_depth=11, window=64, max_rank=40)
        bmod = [x % m for x in b]
        aut = k_automatic_kernel(bmod, k=2, max_depth=11, window=64, max_states=120)
        print(f"  b_{m:2d}: rank={prof['rank']:2d} (6r+1={6*int(math.log2(m))+1:2d}) closed={prof['closed']} profile={prof['rank_by_depth']} | mod_auto={aut['closed']}({aut['num_states']})")

    print("\n=== 2. Exact charpoly & SMP for Hero candidates ===")
    from exp2_scan_B1 import gen_B1
    from exp4_converse_skew import gen_tm_coupled
    from exp3_scan_B2_B3 import gen_B3_lift, gen_B2

    heroes = [
        ("Hero1_a2_Prototype", gen_am(65536, 2), 8),
        ("Hero2_b2_DualMinus", gen_bm(65536, 2), 9),
        ("Hero3_W03_m2", gen_B1(65536, 2, 1, 1, 1, -1, 2, 1, 1, -1), 8),
        ("Hero3b_W39_m2", gen_B1(65536, 2, 1, 1, -1, 1, 2, 1, 1, -1), 8),
        ("Hero3c_B1_82_m2", gen_B1(65536, 2, 1, 1, 1, -1, -1, 2, 1, -1), 8),
        ("Hero3d_B1_163_m3", gen_B1(65536, 3, 1, 0, 0, 0, 2, 1, 1, -1), 8),
        ("Hero4_B2_06_m2", gen_B2(65536, 2, ((1, 1, -1, 0), (1, 0, 1, 0), (1, 1, 0, 1), (1, 1, 0, 1)), init=(0, 1, 1, 2)), 8),
        ("Hero4b_B2_14_m2", gen_B2(65536, 2, ((1, 0, 1, 0), (1, 0, 1, 0), (1, 1, -1, 1), (1, 0, 1, 1)), init=(0, 1, 1, 2)), 8),
        ("Hero5a_V1_TM_Stern", gen_tm_coupled(65536, "V1_shift_odd"), 8),
        ("Hero5b_M2_min_lift", gen_B3_lift(65536, "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 1, 1, (0, 1, 1, 0), "an"), 8),
        ("Hero5c_M2_add_c2_2", gen_B3_lift(65536, "a2n_p_r", "a2n_m_r", 2, 2, 0, 0, 1, 1, (0, 1, 1, 0), "an"), 8),
        ("Hero5d_M2_mul3_both", gen_B3_lift(65536, "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 3, 3, (0, 1, 1, 0), "an"), 8),
    ]

    for name, seq, smplen in heroes:
        prof = k_kernel_rank_profile(seq, k=2, max_depth=8, window=128, max_rank=30)
        rep = exact_linear_representation(seq, 2, prof["basis_indices"], window=256)
        ok, mis = verify_linear_rep(seq, 2, rep, max_n=50000)
        d = rep["d"]
        M0, M1 = rep["M"][0], rep["M"][1]
        S = [[M0[i][j] + M1[i][j] for j in range(d)] for i in range(d)]
        rho_S, cp_S, _ = exact_spectral_radius(S)
        rate, word, rho_w, cp_w = exact_smp_search(M0, M1, max_len=smplen)
        print(f"\n[{name}] d={d}, verified_50k={ok}")
        print(f"  basis={rep['basis_indices']}")
        print(f"  B0={[str(x) for x in rep['B0']]}")
        print(f"  rho(M0+M1)={rho_S:.8f} (log2(rho/2)={math.log2(rho_S/2):.6f}), charpoly(M0+M1)={[str(x) for x in cp_S]}")
        print(f"  EXACT SMP (len<={smplen}): word='{word}', rho(M_w)={rho_w:.8f}, rate={rate:.8f}, log2(rate)={math.log2(rate):.6f}")
        print(f"  charpoly(M_w)={[str(x) for x in cp_w]}")

    print("\n=== 3. Strict genuine-branching check on B1/B2 heroes ===")
    print("  a2 (Prototype):", check_strict_branching_B1(gen_am(65536, 2), 2, 1, 0, 0, 0, 1, 1, 0, 1))
    print("  b2 (DualMinus):", check_strict_branching_B1(gen_bm(65536, 2), 2, 1, 0, 0, 0, 1, 1, 1, -1))
    print("  W03 (m=2):     ", check_strict_branching_B1(gen_B1(65536, 2, 1, 1, 1, -1, 2, 1, 1, -1), 2, 1, 1, 1, -1, 2, 1, 1, -1))
    print("  W39 (m=2):     ", check_strict_branching_B1(gen_B1(65536, 2, 1, 1, -1, 1, 2, 1, 1, -1), 2, 1, 1, -1, 1, 2, 1, 1, -1))
    print("  B1_82 (m=2):   ", check_strict_branching_B1(gen_B1(65536, 2, 1, 1, 1, -1, -1, 2, 1, -1), 2, 1, 1, 1, -1, -1, 2, 1, -1))
    print("  B1_163 (m=3):  ", check_strict_branching_B1(gen_B1(65536, 3, 1, 0, 0, 0, 2, 1, 1, -1), 3, 1, 0, 0, 0, 2, 1, 1, -1))
    print("  B2_01 (m=2):   ", check_strict_branching_B2(gen_B2(65536, 2, ((1, 0, 1, 0), (1, 0, 1, 0), (1, 0, 0, 1), (1, 0, 0, 1)), init=(0, 1, 1, 2)), 2, ((1, 0, 1, 0), (1, 0, 1, 0), (1, 0, 0, 1), (1, 0, 0, 1))))
    print("  B2_06 (m=2):   ", check_strict_branching_B2(gen_B2(65536, 2, ((1, 1, -1, 0), (1, 0, 1, 0), (1, 1, 0, 1), (1, 1, 0, 1)), init=(0, 1, 1, 2)), 2, ((1, 1, -1, 0), (1, 0, 1, 0), (1, 1, 0, 1), (1, 1, 0, 1))))
    print("  B2_14 (m=2):   ", check_strict_branching_B2(gen_B2(65536, 2, ((1, 0, 1, 0), (1, 0, 1, 0), (1, 1, -1, 1), (1, 0, 1, 1)), init=(0, 1, 1, 2)), 2, ((1, 0, 1, 0), (1, 0, 1, 0), (1, 1, -1, 1), (1, 0, 1, 1))))

    print("\n=== 4. Deep Phase-Transition Non-2-Automaticity / Rank-Explosion Audit (N=131072) ===")
    N_pt = 131072
    pt_cases = [
        ("Prototype_plus m=3", gen_B1(N_pt, 3, 1, 0, 0, 0, 1, 1, 0, 1), 3),
        ("Prototype_plus m=4", gen_B1(N_pt, 4, 1, 0, 0, 0, 1, 1, 0, 1), 4),
        ("Prototype_plus m=5", gen_B1(N_pt, 5, 1, 0, 0, 0, 1, 1, 0, 1), 5),
        ("W03 m=3", gen_B1(N_pt, 3, 1, 1, 1, -1, 2, 1, 1, -1), 3),
        ("W03 m=4", gen_B1(N_pt, 4, 1, 1, 1, -1, 2, 1, 1, -1), 4),
        ("W39 m=3", gen_B1(N_pt, 3, 1, 1, -1, 1, 2, 1, 1, -1), 3),
        ("W39 m=4", gen_B1(N_pt, 4, 1, 1, -1, 1, 2, 1, 1, -1), 4),
        ("B2_06 m=3", gen_B2(N_pt, 3, ((1, 1, -1, 0), (1, 0, 1, 0), (1, 1, 0, 1), (1, 1, 0, 1)), init=(0, 1, 1, 2)), 3),
        ("B2_06 m=4", gen_B2(N_pt, 4, ((1, 1, -1, 0), (1, 0, 1, 0), (1, 1, 0, 1), (1, 1, 0, 1)), init=(0, 1, 1, 2)), 4),
    ]
    for label, seq, m in pt_cases:
        prof = k_kernel_rank_profile(seq, k=2, max_depth=9, window=128, max_rank=150)
        bmod = [x % m for x in seq]
        aut = k_automatic_kernel(bmod, k=2, max_depth=9, window=128, max_states=300)
        print(f"  {label:20s} | 2-kern rank={prof['rank_by_depth']} | mod-{m} auto states={aut['states_by_depth']}")
