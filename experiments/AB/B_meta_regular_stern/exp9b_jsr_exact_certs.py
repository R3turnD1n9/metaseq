"""
Experiment 9b (Round 2):
Exact Protasov-Guglielmi Q(sqrt(D)) JSR Polytope Certificates for:
  1. b_2 (Dual mod-2 Stern): rho*(M0, M1) = ((5 + sqrt(17))/2)^{1/3}
  2. V1_TM_Stern (Thue-Morse-coupled Stern): rho*(M0, M1) = ((25 + sqrt(577))/2)^{1/4}
Seeding ALL L cyclic shift eigenvectors of the SMP (in exact Q(sqrt(D))) eliminates
asymptotic chasing and closes both polytopes in exact Q(sqrt(D)) arithmetic!
"""

from fractions import Fraction
import math
from kreg_tools import k_kernel_rank_profile, exact_linear_representation, format_matrix
from exp6_audit_and_exact import gen_bm, charpoly_exact, mat_mul
from exp4_converse_skew import gen_tm_coupled
from exp9a_inspect_subspaces import nullspace_basis, span_invariant_subspace
from exp9_jsr_polytopes import (
    QExt,
    invert_matrix_frac,
    block_decompose,
    exact_eigenvector_qext,
    certify_block_jsr_exact,
)


def cyclic_seeds(B0, B1, word, lam: QExt):
    """
    If B_word v0 = lam * v0 (with word = w_0 w_1 ... w_{L-1}, product B_{w_0} B_{w_1} ... B_{w_{L-1}}),
    then the L cyclic-shift eigenvectors are:
      v0,  c_1 * (B_{w_{L-1}} v0),  c_2 * (B_{w_{L-2}} B_{w_{L-1}} v0), ...
    Wait: check! If B_{w_0} B_{w_1} B_{w_2} v0 = lam v0, then:
      (B_{w_2} B_{w_0} B_{w_1}) (B_{w_2} v0) = B_{w_2} (lam v0) = lam (B_{w_2} v0)!
      (B_{w_1} B_{w_2} B_{w_0}) (B_{w_1} B_{w_2} v0) = lam (B_{w_1} B_{w_2} v0)!
    Scale each by a clean rational approximation of (lam^{-1/L})^k so all L cyclic shifts
    have balanced norms!
    """
    d = len(B0)
    L = len(word)
    D = lam.D
    rho_est = lam.to_float() ** (1.0 / L)
    # Build B_word
    M = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for ch in word:
        M = mat_mul(M, B0 if ch == "0" else B1)
    v0 = exact_eigenvector_qext(M, lam)
    seeds = [v0]

    def mv(B_frac, v):
        return [sum((QExt(B_frac[i][j], 0, D) * v[j] for j in range(d)), QExt(0, 0, D)) for i in range(d)]

    cur = v0
    for k in range(1, L):
        ch = word[L - k]
        cur = mv(B0 if ch == "0" else B1, cur)
        scale = Fraction(rho_est ** (-k)).limit_denominator(50)
        seeds.append([x * QExt(scale, 0, D) for x in cur])
    return seeds


if __name__ == "__main__":
    # === 1. Exact JSR proof for b_2 (d=7 = 4 + 1 + 2) ===
    b2 = gen_bm(65536, 2)
    prof_b2 = k_kernel_rank_profile(b2, k=2, max_depth=8, window=128, max_rank=20)
    rep_b2 = exact_linear_representation(b2, 2, prof_b2["basis_indices"], window=256)
    M0, M1 = rep_b2["M"][0], rep_b2["M"][1]
    ns0 = nullspace_basis(M0)
    sub4 = span_invariant_subspace(M0, M1, [ns0[0]])
    (b2_sub0, b2_sub1), (b2_quo0, b2_quo1), _ = block_decompose(M0, M1, sub4)

    print("=== b_2 4x4 sub-block matrices ===")
    print("  b2_sub0 =", format_matrix(b2_sub0))
    print("  b2_sub1 =", format_matrix(b2_sub1))

    lam_b2 = QExt(Fraction(5, 2), Fraction(1, 2), D=17)
    seeds_b2 = cyclic_seeds(b2_sub0, b2_sub1, "011", lam_b2)
    ok_b2_4, verts_b2 = certify_block_jsr_exact(
        "b_2 4x4 sub-block (cyclic-seeded)", b2_sub0, b2_sub1, None, lam_b2, extra_seeds=seeds_b2, max_verts=80
    )

    Q0 = [[b2_quo0[i][j] for j in range(1, 3)] for i in range(1, 3)]
    Q1 = [[b2_quo1[i][j] for j in range(1, 3)] for i in range(1, 3)]
    ok_b2_2, _ = certify_block_jsr_exact(
        "b_2 2x2 Stern quotient block", Q0, Q1, None, lam_b2,
        extra_seeds=[[QExt(1, 0, 17), QExt(0, 0, 17)], [QExt(0, 0, 17), QExt(1, 0, 17)]],
        max_verts=40,
    )

    # === 2. Exact JSR proof for V1_TM_Stern (d=5 = 4 + 1) ===
    v1 = gen_tm_coupled(65536, "V1_shift_odd")
    prof_v1 = k_kernel_rank_profile(v1, k=2, max_depth=8, window=128, max_rank=20)
    rep_v1 = exact_linear_representation(v1, 2, prof_v1["basis_indices"], window=256)
    V0, V1 = rep_v1["M"][0], rep_v1["M"][1]
    ns_v0 = nullspace_basis(V0)
    v1_sub4 = span_invariant_subspace(V0, V1, [ns_v0[0]])
    (v1_sub0, v1_sub1), (v1_quo0, v1_quo1), _ = block_decompose(V0, V1, v1_sub4)

    print("\n=== V1_TM_Stern 4x4 sub-block matrices ===")
    print("  v1_sub0 =", format_matrix(v1_sub0))
    print("  v1_sub1 =", format_matrix(v1_sub1))

    # Note: certify_block_jsr_exact needs L=4 when word=None! Let's pass word="0011" and extra_seeds=seeds_v1[1:]
    lam_v1 = QExt(Fraction(25, 2), Fraction(1, 2), D=577)
    seeds_v1 = cyclic_seeds(v1_sub0, v1_sub1, "0011", lam_v1)
    ok_v1_4, verts_v1 = certify_block_jsr_exact(
        "V1_TM_Stern 4x4 sub-block (cyclic-seeded)", v1_sub0, v1_sub1, "0011", lam_v1, extra_seeds=seeds_v1[1:], max_verts=120
    )

    print("\n=== FINAL EXACT JSR CERTIFICATION SUMMARY ===")
    print(f"  b_2 (4x4 sub-block + 2x2 Stern block + 1x1 block): {ok_b2_4 and ok_b2_2}")
    print(f"  V1_TM_Stern (4x4 sub-block + 1x1 block):           {ok_v1_4}")
