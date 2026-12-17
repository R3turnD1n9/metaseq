"""
Experiment 6b:
1. Check b_4, b_8, b_16 with larger window=256 and exact_linear_representation verification up to 50000!
2. Check Prototype_plus at m=3,4,5 and W03/W39/B2_14 at m=3,4 with window=512 (no finite-window artifact!).
3. Print full exact A_0, A_1, B(0) matrices and mod-m DFAOs for our top Hero Main Theorem candidates,
   so we can write completely rigorous mathematical proofs by hand and verify every algebraic identity!
"""

from kreg_tools import (
    k_kernel_rank_profile,
    k_automatic_kernel,
    exact_linear_representation,
    verify_linear_rep,
    verify_dfao,
    format_matrix,
)
from exp6_audit_and_exact import gen_am, gen_bm
from exp2_scan_B1 import gen_B1
from exp3_scan_B2_B3 import gen_B2, gen_B3_lift
from exp4_converse_skew import gen_tm_coupled


if __name__ == "__main__":
    print("=== 1. Window-safe verification of b_2, b_4, b_8, b_16 ===")
    N = 262144
    for m in [2, 4, 8, 16]:
        b = gen_bm(N, m)
        prof = k_kernel_rank_profile(b, k=2, max_depth=10, window=256, max_rank=60)
        ok_rep = None
        if prof["closed"]:
            rep = exact_linear_representation(b, 2, prof["basis_indices"], window=256)
            if rep:
                ok_rep, mis = verify_linear_rep(b, 2, rep, max_n=100000)
        print(f"  b_{m:2d}: closed={prof['closed']} rank={prof['rank']} profile={prof['rank_by_depth']} rep_verified_100k={ok_rep}")

    print("\n=== 2. Window-512 rank explosion check for Phase-Transition Counterexamples (N=262144) ===")
    pt_cases = [
        ("Prototype_plus m=3", gen_B1(N, 3, 1, 0, 0, 0, 1, 1, 0, 1), 3),
        ("Prototype_plus m=4", gen_B1(N, 4, 1, 0, 0, 0, 1, 1, 0, 1), 4),
        ("W03 m=3", gen_B1(N, 3, 1, 1, 1, -1, 2, 1, 1, -1), 3),
        ("W03 m=4", gen_B1(N, 4, 1, 1, 1, -1, 2, 1, 1, -1), 4),
        ("W39 m=3", gen_B1(N, 3, 1, 1, -1, 1, 2, 1, 1, -1), 3),
        ("W39 m=4", gen_B1(N, 4, 1, 1, -1, 1, 2, 1, 1, -1), 4),
        ("B2_14 m=3", gen_B2(N, 3, ((1, 0, 1, 0), (1, 0, 1, 0), (1, 1, -1, 1), (1, 0, 1, 1)), init=(0, 1, 1, 2)), 3),
        ("B2_14 m=4", gen_B2(N, 4, ((1, 0, 1, 0), (1, 0, 1, 0), (1, 1, -1, 1), (1, 0, 1, 1)), init=(0, 1, 1, 2)), 4),
    ]
    for label, seq, m in pt_cases:
        prof = k_kernel_rank_profile(seq, k=2, max_depth=9, window=512, max_rank=260)
        bmod = [x % m for x in seq]
        aut = k_automatic_kernel(bmod, k=2, max_depth=9, window=512, max_states=400)
        print(f"  {label:20s} | rank(w=512)={prof['rank_by_depth']} | mod-{m} states={aut['states_by_depth']}")

    print("\n=== 3. Exact Matrices & DFAOs for Main Theorem Heroes ===")
    heroes = [
        ("W03_m2", gen_B1(65536, 2, 1, 1, 1, -1, 2, 1, 1, -1), 2),
        ("W39_m2", gen_B1(65536, 2, 1, 1, -1, 1, 2, 1, 1, -1), 2),
        ("B2_14_m2", gen_B2(65536, 2, ((1, 0, 1, 0), (1, 0, 1, 0), (1, 1, -1, 1), (1, 0, 1, 1)), init=(0, 1, 1, 2)), 2),
        ("V1_TM_Stern", gen_tm_coupled(65536, "V1_shift_odd"), 2),
        ("M2_min_lift", gen_B3_lift(65536, "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 1, 1, (0, 1, 1, 0), "an"), 2),
        ("M2_add_c2_2", gen_B3_lift(65536, "a2n_p_r", "a2n_m_r", 2, 2, 0, 0, 1, 1, (0, 1, 1, 0), "an"), 2),
        ("M2_mul3_both", gen_B3_lift(65536, "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 3, 3, (0, 1, 1, 0), "an"), 2),
    ]
    for name, seq, m in heroes:
        prof = k_kernel_rank_profile(seq, k=2, max_depth=8, window=128, max_rank=30)
        rep = exact_linear_representation(seq, 2, prof["basis_indices"], window=256)
        ok, mis = verify_linear_rep(seq, 2, rep, max_n=50000)
        bmod = [x % m for x in seq]
        aut = k_automatic_kernel(bmod, k=2, max_depth=8, window=128, max_states=100)
        aut_ok, _ = verify_dfao(bmod, 2, aut["transitions"], aut["outputs"], max_n=50000)
        print(f"\n*** {name} (d={rep['d']}, rep_ok={ok}, mod_states={aut['num_states']}, aut_ok={aut_ok}) ***")
        print(f"  first20 = {seq[:20]}")
        print(f"  mod20   = {bmod[:20]}")
        print(f"  basis   = {rep['basis_indices']}")
        print(f"  B(0)    = {[str(x) for x in rep['B0']]}")
        print(f"  A_0     = {format_matrix(rep['A'][0])}")
        print(f"  A_1     = {format_matrix(rep['A'][1])}")
        print(f"  DFAO states={aut['state_indices']}")
        print(f"  DFAO trans ={aut['transitions']}")
        print(f"  DFAO out   ={aut['outputs']}")
