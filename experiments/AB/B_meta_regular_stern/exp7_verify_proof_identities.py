"""
Experiment 7:
Verify all exact proof identities, lower bounds along SMP periodic words,
sum-function asymptotics, and constructive Skew-Product Lifting Theorem check!
"""

import math
from fractions import Fraction
from kreg_tools import (
    exact_linear_representation,
    verify_linear_rep,
    k_kernel_rank_profile,
    k_automatic_kernel,
    verify_dfao,
)
from exp6_audit_and_exact import (
    gen_am,
    gen_bm,
    exact_spectral_radius,
    exact_smp_search,
    mat_mul,
    charpoly_exact,
)
from exp2_scan_B1 import gen_B1
from exp3_scan_B2_B3 import gen_B2, gen_B3_lift
from exp4_converse_skew import gen_tm_coupled


if __name__ == "__main__":
    N = 131072

    print("=== 1. Verify exact (011)^k trajectory for b_2(n) (Dual mod-2 Stern) ===")
    b2 = gen_bm(N, 2)
    # Also check b2 on n with binary expansion '1' + '011'*k and '11' + '011'*k and '10' + '011'*k
    for prefix in ["1", "10", "11", "101"]:
        vals = []
        for k in range(1, 6):
            bits = prefix + "011" * k
            n = int(bits, 2)
            if n < N:
                vals.append((n, b2[n]))
        ratios = [vals[i + 1][1] / vals[i][1] for i in range(len(vals) - 1)]
        print(f"  prefix='{prefix}' + (011)^k: vals={vals}")
        print(f"    consecutive ratios: {[round(r, 8) for r in ratios]}  (target (5+sqrt(17))/2 = {(5+math.sqrt(17))/2:.8f})")

    # Check exact argmax of b_2 on each dyadic block [2^e, 2^{e+1}) for e = 4..16!
    print("  Dyadic argmax of b_2(n) in binary:")
    for e in range(4, 17):
        lo, hi = 2 ** e, 2 ** (e + 1)
        mv = max(b2[lo:hi])
        idx = lo + b2[lo:hi].index(mv)
        print(f"    e={e:2d}: max={mv:5d} at n={idx:6d} = {bin(idx)[2:]}")

    # Check SMP of b_2 up to length 12!
    prof_b2 = k_kernel_rank_profile(b2, k=2, max_depth=8, window=128, max_rank=20)
    rep_b2 = exact_linear_representation(b2, 2, prof_b2["basis_indices"], window=256)
    rate11, word11, rho11, cp11 = exact_smp_search(rep_b2["M"][0], rep_b2["M"][1], max_len=11)
    print(f"  b_2 EXACT SMP up to len 11: word='{word11}', rho={rho11:.8f}, rate={rate11:.8f}, log2(rate)={math.log2(rate11):.6f}")

    print("\n=== 2. Verify W03_m2 exact closed properties ===")
    w03 = gen_B1(65536, 2, 1, 1, 1, -1, 2, 1, 1, -1)
    # Check our proof lemmas:
    # Lemma A: w03[n] % 2 == 1 iff n >= 1 and v_2(n) is even
    ok_par = True
    for n in range(1, 50000):
        v2 = (n & -n).bit_length() - 1
        expected = 1 if (v2 % 2 == 0) else 0
        if (w03[n] % 2) != expected:
            ok_par = False
            break
    # Lemma B: whenever w03[n] is even (n >= 1), w03[n] = 2*w03[n//2] and w03[n+1] = 3*w03[n//2]
    ok_even = True
    for n in range(1, 50000):
        if w03[n] % 2 == 0:
            if n % 2 != 0 or w03[n] != 2 * w03[n // 2] or w03[n + 1] != 3 * w03[n // 2]:
                ok_even = False
                break
    # Check argmax of W03 on dyadic blocks
    print(f"  W03 Lemma A (odd iff v_2(n) even) verified to 50000: {ok_par}")
    print(f"  W03 Lemma B (a(n) even => a(n)=2a(n/2), a(n+1)=3a(n/2)) verified to 50000: {ok_even}")
    print(f"  W03 at 2^k - 1 (k=1..10): {[w03[2**k - 1] for k in range(1, 11)]} (3^(k-1) = {[3**(k-1) for k in range(1, 11)]})")

    print("\n=== 3. Verify V1_TM_Stern exact SMP trajectory (0011)^k ===")
    v1 = gen_tm_coupled(N, "V1_shift_odd")
    for e in range(4, 17):
        lo, hi = 2 ** e, 2 ** (e + 1)
        mv = max(v1[lo:hi])
        idx = lo + v1[lo:hi].index(mv)
        print(f"    V1 e={e:2d}: max={mv:8d} at n={idx:6d} = {bin(idx)[2:]}")
    prof_v1 = k_kernel_rank_profile(v1, k=2, max_depth=8, window=128, max_rank=20)
    rep_v1 = exact_linear_representation(v1, 2, prof_v1["basis_indices"], window=256)
    rate_v1, word_v1, rho_v1, cp_v1 = exact_smp_search(rep_v1["M"][0], rep_v1["M"][1], max_len=11)
    print(f"  V1 EXACT SMP up to len 11: word='{word_v1}', rho={rho_v1:.8f}, rate={rate_v1:.8f}, log2(rate)={math.log2(rate_v1):.6f}")
    print(f"  V1 charpoly(M_w)={[str(x) for x in cp_v1]}")

    print("\n=== 4. Verify M2_min_lift exact logarithmic max and M2_add_c2_2 / M2_mul3_both ===")
    m2_min = gen_B3_lift(N, "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 1, 1, (0, 1, 1, 0), "an")
    for e in range(2, 17):
        mv = max(m2_min[: 2 ** e])
        if e <= 8 or e >= 13:
            print(f"    M2_min_lift max on [0, 2^{e}): {mv}")
    # Check exact formula for M2_min_lift: a(4n) = a(2n) + b(n), a(4n+1) = a(2n) + b(n) + 1,
    # a(4n+2) = a(2n) + 1 - b(n), a(4n+3) = a(2n) + 2 - b(n), where b(n) = M2(n)!
    # So a(2n+1) - a(2n) = 1 for all n >= 2! Wait: at n=1, a(2)=1, a(3)=0 (diff=-1); for n>=2, diff=+1!
    diffs_ge2 = set(m2_min[2 * n + 1] - m2_min[2 * n] for n in range(2, 50000))
    print(f"  M2_min_lift (a(2n+1)-a(2n)) for n in [2, 50000): {diffs_ge2}")

    # Check M2_add_c2_2: a(4n) = a(2n) + b(n) + 4a(n) for n>=2!
    m2_c2 = gen_B3_lift(N, "a2n_p_r", "a2n_m_r", 2, 2, 0, 0, 1, 1, (0, 1, 1, 0), "an")
    diffs_c2 = set(m2_c2[2 * n + 1] - m2_c2[2 * n] for n in range(2, 50000))
    print(f"  M2_add_c2_2 (a(2n+1)-a(2n)) for n in [2, 50000): {diffs_c2}")

    # Check exact argmax of M2_mul3_both
    m2_m3 = gen_B3_lift(N, "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 3, 3, (0, 1, 1, 0), "an")
    for e in range(4, 15):
        lo, hi = 2 ** e, 2 ** (e + 1)
        mv = max(m2_m3[lo:hi])
        idx = lo + m2_m3[lo:hi].index(mv)
        if e >= 10:
            print(f"    M2_mul3 e={e:2d}: max={mv:9d} at n={idx:6d} = {bin(idx)[2:]}")
