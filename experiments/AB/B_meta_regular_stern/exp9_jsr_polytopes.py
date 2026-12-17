"""
Experiment 9 (Round 2):
Exact block-triangular reduction + Exact Protasov-Guglielmi extremal polytope norm
certificates in exact Q(sqrt(D)) arithmetic for:
  1. b_2 (Dual mod-2 Stern): proving exact JSR rho*(M0, M1) = ((5 + sqrt(17))/2)^{1/3}
  2. V1_TM_Stern (Thue-Morse-coupled Stern): proving exact JSR rho*(M0, M1) = ((25 + sqrt(577))/2)^{1/4}
"""

from fractions import Fraction
import math
from kreg_tools import k_kernel_rank_profile, exact_linear_representation, format_matrix
from exp6_audit_and_exact import gen_bm, charpoly_exact, exact_spectral_radius, mat_mul
from exp4_converse_skew import gen_tm_coupled
from exp9a_inspect_subspaces import nullspace_basis, span_invariant_subspace


class QExt:
    """Exact arithmetic in Q(sqrt(D)), represented as a + b*sqrt(D) with Fraction a, b."""
    __slots__ = ("a", "b", "D")

    def __init__(self, a, b=0, D=17):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.D = D

    def __add__(self, other):
        if not isinstance(other, QExt):
            other = QExt(other, 0, self.D)
        return QExt(self.a + other.a, self.b + other.b, self.D)

    def __sub__(self, other):
        if not isinstance(other, QExt):
            other = QExt(other, 0, self.D)
        return QExt(self.a - other.a, self.b - other.b, self.D)

    def __neg__(self):
        return QExt(-self.a, -self.b, self.D)

    def __mul__(self, other):
        if not isinstance(other, QExt):
            other = QExt(other, 0, self.D)
        return QExt(
            self.a * other.a + self.b * other.b * self.D,
            self.a * other.b + self.b * other.a,
            self.D,
        )

    def __truediv__(self, other):
        if not isinstance(other, QExt):
            other = QExt(other, 0, self.D)
        denom = other.a * other.a - other.b * other.b * self.D
        if denom == 0:
            raise ZeroDivisionError()
        return QExt(
            (self.a * other.a - self.b * other.b * self.D) / denom,
            (self.b * other.a - self.a * other.b) / denom,
            self.D,
        )

    def __eq__(self, other):
        if not isinstance(other, QExt):
            other = QExt(other, 0, self.D)
        return self.a == other.a and self.b == other.b

    def sign(self) -> int:
        """Exact sign (-1, 0, +1) of a + b*sqrt(D) with D > 0."""
        if self.a == 0 and self.b == 0:
            return 0
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        # Opposite signs: compare a^2 vs b^2 * D
        a2 = self.a * self.a
        b2D = self.b * self.b * self.D
        if self.a > 0:  # b < 0
            return 1 if a2 > b2D else (-1 if a2 < b2D else 0)
        else:  # a < 0, b > 0
            return 1 if b2D > a2 else (-1 if b2D < a2 else 0)

    def __lt__(self, other):
        return (self - other).sign() < 0

    def __le__(self, other):
        return (self - other).sign() <= 0

    def __gt__(self, other):
        return (self - other).sign() > 0

    def __ge__(self, other):
        return (self - other).sign() >= 0

    def abs(self):
        return self if self.sign() >= 0 else -self

    def to_float(self):
        return float(self.a) + float(self.b) * math.sqrt(self.D)

    def __repr__(self):
        if self.b == 0:
            return str(self.a)
        if self.a == 0:
            return f"({self.b})*sqrt({self.D})"
        return f"({self.a} + ({self.b})*sqrt({self.D}))"


def invert_matrix_frac(P):
    d = len(P)
    aug = [[Fraction(P[i][j]) for j in range(d)] + [Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for col in range(d):
        piv = next(r for r in range(col, d) if aug[r][col] != 0)
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = Fraction(1) / aug[col][col]
        aug[col] = [x * inv for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * d)]
    return [row[d:] for row in aug]


def block_decompose(M0, M1, sub_basis):
    """
    Given a basis `sub_basis` (list of k column vectors) of an (M0, M1)-invariant subspace,
    complete it to a basis P of Q^d, compute P^{-1} M_r P, and return the k x k sub-block
    and the (d-k) x (d-k) quotient block!
    """
    d = len(M0)
    k = len(sub_basis)
    # Complete sub_basis with standard basis vectors
    cols = [list(v) for v in sub_basis]
    # Incremental echelon to pick d - k standard basis vectors
    echelon = []

    def add_col(v):
        r = [Fraction(x) for x in v]
        for pc, erow in echelon:
            fac = r[pc]
            if fac != 0:
                r = [r[j] - fac * erow[j] for j in range(d)]
        pc = next((j for j in range(d) if r[j] != 0), None)
        if pc is None:
            return False
        inv = Fraction(1) / r[pc]
        r = [x * inv for x in r]
        echelon.append((pc, r))
        return True

    for v in cols:
        assert add_col(v)
    for i in range(d):
        ei = [Fraction(1 if j == i else 0) for j in range(d)]
        if add_col(ei):
            cols.append(ei)
        if len(cols) == d:
            break
    # P has columns `cols`
    P = [[cols[j][i] for j in range(d)] for i in range(d)]
    Pinv = invert_matrix_frac(P)
    B0 = mat_mul(mat_mul(Pinv, M0), P)
    B1 = mat_mul(mat_mul(Pinv, M1), P)
    # Verify bottom-left block is strictly zero!
    for i in range(k, d):
        for j in range(k):
            assert B0[i][j] == 0 and B1[i][j] == 0
    sub0 = [[B0[i][j] for j in range(k)] for i in range(k)]
    sub1 = [[B1[i][j] for j in range(k)] for i in range(k)]
    quo0 = [[B0[i][j] for j in range(k, d)] for i in range(k, d)]
    quo1 = [[B1[i][j] for j in range(k, d)] for i in range(k, d)]
    return (sub0, sub1), (quo0, quo1), P


def float_lp_min_l1(V_cols, y):
    """
    Solve min sum_{j=0}^{K-1} (p_j + m_j)
    subject to sum_{j=0}^{K-1} (p_j - m_j) * V_cols[j] = y,  p_j, m_j >= 0.
    Uses standard two-phase Simplex in float (clean & fast for d<=6, K<=80).
    Returns (opt_val, basis_list_of_signed_indices) where signed index is (j, +1 or -1).
    """
    d = len(y)
    K = len(V_cols)
    # Build columns A of size d x (2K): col 2j is +V_cols[j], col 2j+1 is -V_cols[j]
    # Ensure RHS y >= 0 by flipping row signs
    signs = [1.0 if y[i] >= 0 else -1.0 for i in range(d)]
    rhs = [y[i] * signs[i] for i in range(d)]
    n_orig = 2 * K
    n_tot = n_orig + d  # + d artificial variables

    # Tableau: (d + 1) rows x (n_tot + 1) cols
    # Phase I: minimize sum of artificial variables
    tab = [[0.0] * (n_tot + 1) for _ in range(d + 1)]
    for i in range(d):
        for j in range(K):
            val = V_cols[j][i] * signs[i]
            tab[i][2 * j] = val
            tab[i][2 * j + 1] = -val
        tab[i][n_orig + i] = 1.0
        tab[i][n_tot] = rhs[i]
    # Phase I objective: minimize sum art -> row d has +1 on art cols, then subtract all d rows
    for i in range(d):
        for c in range(n_orig):
            tab[d][c] -= tab[i][c]
        tab[d][n_tot] -= tab[i][n_tot]

    basis = [n_orig + i for i in range(d)]

    def run_simplex(tab, basis, allowed_cols):
        m = len(tab) - 1
        ncols = len(tab[0]) - 1
        for _ in range(500):
            # Most negative reduced cost (Bland-like fallback on tiny values)
            enter = -1
            best_rc = -1e-11
            for c in range(allowed_cols):
                if tab[m][c] < best_rc:
                    best_rc = tab[m][c]
                    enter = c
            if enter == -1:
                break
            # Minimum ratio test
            leave = -1
            best_rat = float("inf")
            for i in range(m):
                a_ie = tab[i][enter]
                if a_ie > 1e-11:
                    rat = tab[i][ncols] / a_ie
                    if rat < best_rat - 1e-12 or (abs(rat - best_rat) <= 1e-12 and basis[i] < basis[leave]):
                        best_rat = rat
                        leave = i
            if leave == -1:
                return False  # unbounded
            # Pivot on (leave, enter)
            piv = tab[leave][enter]
            inv_p = 1.0 / piv
            row_l = tab[leave]
            for c in range(ncols + 1):
                row_l[c] *= inv_p
            for i in range(m + 1):
                if i != leave:
                    fac = tab[i][enter]
                    if abs(fac) > 1e-15:
                        row_i = tab[i]
                        for c in range(ncols + 1):
                            row_i[c] -= fac * row_l[c]
            basis[leave] = enter
        return True

    run_simplex(tab, basis, n_tot)
    if abs(tab[d][n_tot]) > 1e-7:
        return float("inf"), None  # infeasible (V_cols doesn't span y)

    # Drive out any degenerate artificial variables still in basis
    for i in range(d):
        if basis[i] >= n_orig:
            for c in range(n_orig):
                if abs(tab[i][c]) > 1e-9:
                    piv = tab[i][c]
                    inv_p = 1.0 / piv
                    for col in range(n_tot + 1):
                        tab[i][col] *= inv_p
                    for r in range(d + 1):
                        if r != i:
                            fac = tab[r][c]
                            for col in range(n_tot + 1):
                                tab[r][col] -= fac * tab[i][col]
                    basis[i] = c
                    break

    # Phase II: minimize sum_{c=0}^{n_orig-1} x_c
    tab[d] = [1.0] * n_orig + [0.0] * (d + 1)
    for i in range(d):
        if basis[i] < n_orig:
            for col in range(n_tot + 1):
                tab[d][col] -= tab[i][col]
    run_simplex(tab, basis, n_orig)
    opt = -tab[d][n_tot]
    sol_basis = [(b // 2, 1 if b % 2 == 0 else -1, tab[i][n_tot]) for i, b in enumerate(basis) if b < n_orig]
    return opt, sol_basis


def solve_qext_system(A, b, D):
    """Exact Gaussian elimination over Q(sqrt(D)) for square d x d system A x = b."""
    d = len(A)
    aug = [[A[i][j] for j in range(d)] + [b[i]] for i in range(d)]
    for col in range(d):
        piv = None
        for r in range(col, d):
            if aug[r][col].sign() != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = QExt(1, 0, D) / aug[col][col]
        aug[col] = [x * inv for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col].sign() != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(d + 1)]
    return [aug[i][d] for i in range(d)]


def exact_eigenvector_qext(M_frac, lam: QExt):
    """Find a nonzero eigenvector v in Q(sqrt(D))^d of M_frac for eigenvalue lam."""
    d = len(M_frac)
    D = lam.D
    A = [[QExt(M_frac[i][j], 0, D) - (lam if i == j else QExt(0, 0, D)) for j in range(d)] for i in range(d)]
    # RREF over QExt
    piv_cols = []
    r = 0
    for c in range(d):
        piv = None
        for i in range(r, d):
            if A[i][c].sign() != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = QExt(1, 0, D) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(d):
            if i != r and A[i][c].sign() != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(d)]
        piv_cols.append(c)
        r += 1
    free = [c for c in range(d) if c not in piv_cols]
    assert len(free) >= 1
    fc = free[0]
    vec = [QExt(0, 0, D)] * d
    vec[fc] = QExt(1, 0, D)
    for row_idx, pc in enumerate(piv_cols):
        vec[pc] = -A[row_idx][fc]
    return vec


def certify_block_jsr_exact(name, B0, B1, word, lam: QExt, extra_seeds=None, max_verts=80):
    """
    Protasov-Guglielmi exact polytope norm certification on the length-L product semigroup
    {B_u / lam : u in {0,1}^L} over exact Q(sqrt(D))!
    Proves rho*(B0, B1)^L <= lam  <=>  rho*(B0, B1) <= lam^{1/L} with 100% exact arithmetic!
    """
    d = len(B0)
    L = len(word) if word is not None else 3
    D = lam.D
    print(f"\n=== Exact Q(sqrt({D})) Polytope JSR Certification for {name} (d={d}, L={L}, lam={lam}) ===")

    # Generate all 2^L length-L integer/rational matrices B_u
    words_L = [""]
    mats_L = [[[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]]
    for _ in range(L):
        nw, nm = [], []
        for w, M in zip(words_L, mats_L):
            nw.append(w + "0")
            nm.append(mat_mul(M, B0))
            nw.append(w + "1")
            nm.append(mat_mul(M, B1))
        words_L, mats_L = nw, nm

    # Convert to scaled QExt matrices S_u = B_u / lam
    inv_lam = QExt(1, 0, D) / lam
    S_mats = [
        [[QExt(M[i][j], 0, D) * inv_lam for j in range(d)] for i in range(d)]
        for M in mats_L
    ]
    S_mats_f = [[[x.to_float() for x in row] for row in S] for S in S_mats]

    # Leading eigenvector of B_word for eigenvalue lam (if word is given)
    if word is not None:
        w_idx = words_L.index(word)
        v0 = exact_eigenvector_qext(mats_L[w_idx], lam)
        verts = [v0]
    else:
        verts = []
    if extra_seeds:
        verts.extend(extra_seeds)

    def mat_vec_qext(S, v):
        return [sum((S[i][j] * v[j] for j in range(d)), QExt(0, 0, D)) for i in range(d)]

    def vec_f(v):
        return [x.to_float() for x in v]

    def exact_verify_and_collect_violations(verts_cur):
        V_f = [vec_f(u) for u in verts_cur]
        max_l1 = QExt(0, 0, D)
        tight_count = 0
        violations = []
        total_checks = 0
        for u_i, S in enumerate(S_mats):
            for v_i, v in enumerate(verts_cur):
                total_checks += 1
                y = mat_vec_qext(S, v)
                if all(c.sign() == 0 for c in y):
                    continue
                opt, sol_basis = float_lp_min_l1(V_f, vec_f(y))
                if sol_basis is None:
                    violations.append((words_L[u_i], v_i, y, None))
                    continue
                nz_idx = [j for (j, _, val) in sol_basis if abs(val) > 1e-11]
                # Build independent d-set containing nz_idx
                b_idx = []
                sub_ech = []
                for cand in nz_idx + list(range(len(verts_cur))):
                    if cand in b_idx:
                        continue
                    rr = list(verts_cur[cand])
                    for pc, erow in sub_ech:
                        fac = rr[pc]
                        if fac.sign() != 0:
                            rr = [rr[c] - fac * erow[c] for c in range(d)]
                    pc = next((c for c in range(d) if rr[c].sign() != 0), None)
                    if pc is not None:
                        inv = QExt(1, 0, D) / rr[pc]
                        sub_ech.append((pc, [x * inv for x in rr]))
                        b_idx.append(cand)
                        if len(b_idx) == d:
                            break
                if len(b_idx) < d:
                    violations.append((words_L[u_i], v_i, y, None))
                    continue
                A_mat = [[verts_cur[b_idx[col]][row] for col in range(d)] for row in range(d)]
                alpha = solve_qext_system(A_mat, y, D)
                if alpha is None:
                    violations.append((words_L[u_i], v_i, y, None))
                    continue
                for row in range(d):
                    rec = sum((A_mat[row][col] * alpha[col] for col in range(d)), QExt(0, 0, D))
                    assert rec == y[row], "Exact reconstruction mismatch!"
                l1 = sum((x.abs() for x in alpha), QExt(0, 0, D))
                if l1 > QExt(1, 0, D):
                    violations.append((words_L[u_i], v_i, y, l1))
                else:
                    if l1 == QExt(1, 0, D):
                        tight_count += 1
                    if l1 > max_l1:
                        max_l1 = l1
        return violations, max_l1, tight_count, total_checks

    # Iterative exact-guided expansion!
    idx = 0
    while len(verts) < max_verts:
        while idx < len(verts) and len(verts) < max_verts:
            v = verts[idx]
            idx += 1
            V_f = [vec_f(u) for u in verts]
            for S in S_mats:
                y = mat_vec_qext(S, v)
                yf = vec_f(y)
                if max(abs(x) for x in yf) < 1e-12:
                    continue
                opt, _ = float_lp_min_l1(V_f, yf)
                if opt > 1.0 + 1e-11:
                    verts.append(y)
                    V_f.append(yf)
                    if len(verts) >= max_verts:
                        break
        if idx < len(verts):
            print(f"  Hit max_verts={max_verts} during float expansion.")
            return False, verts
        # Prune strictly interior vertices (only if opt <= 1 - 1e-6!)
        kept = list(range(len(verts)))
        for i in range(len(verts) - 1, -1, -1):
            others = [j for j in kept if j != i]
            if len(others) < d:
                continue
            V_f = [vec_f(verts[j]) for j in others]
            opt, _ = float_lp_min_l1(V_f, vec_f(verts[i]))
            if opt <= 1.0 - 1e-6:
                kept.remove(i)
        verts = [verts[j] for j in kept]
        idx = len(verts)
        # Exact Q(sqrt(D)) verification!
        viols, max_l1, tight_count, total_checks = exact_verify_and_collect_violations(verts)
        if not viols:
            # Verify full rank d in exact Q(sqrt(D))
            echelon = []
            for v in verts:
                r = list(v)
                for pc, erow in echelon:
                    fac = r[pc]
                    if fac.sign() != 0:
                        r = [r[j] - fac * erow[j] for j in range(d)]
                pc = next((j for j in range(d) if r[j].sign() != 0), None)
                if pc is not None:
                    inv = QExt(1, 0, D) / r[pc]
                    echelon.append((pc, [x * inv for x in r]))
            assert len(echelon) == d, f"Rank {len(echelon)} < {d}!"
            print(f"  *** 100% EXACT Q(sqrt({D})) CERTIFICATE PASSED! ***")
            print(f"  Extreme vertices K = {len(verts)} (full rank {d}).")
            print(f"  Verified {total_checks} inclusions ({len(S_mats)} matrices x {len(verts)} vertices).")
            print(f"  Max exact L1 norm = {max_l1} (float {max_l1.to_float():.10f} <= 1.0), tight hits = {tight_count}.")
            return True, verts
        else:
            print(f"  Exact check found {len(viols)} tiny boundary violations (e.g. l1={viols[0][3].to_float() if viols[0][3] else None:.12f}); adding to polytope...")
            for (_, _, y_new, _) in viols:
                verts.append(y_new)
                if len(verts) >= max_verts:
                    break
    print(f"  Exceeded max_verts={max_verts}.")
    return False, verts


if __name__ == "__main__":
    # === 1. Exact block decomposition & JSR proof for b_2 (d=7) ===
    b2 = gen_bm(65536, 2)
    prof_b2 = k_kernel_rank_profile(b2, k=2, max_depth=8, window=128, max_rank=20)
    rep_b2 = exact_linear_representation(b2, 2, prof_b2["basis_indices"], window=256)
    M0, M1 = rep_b2["M"][0], rep_b2["M"][1]
    # Find the 4-dim invariant subspace of (M0, M1)
    ns0 = nullspace_basis(M0)
    sub4 = span_invariant_subspace(M0, M1, [ns0[0]])
    assert len(sub4) == 4
    (b2_sub0, b2_sub1), (b2_quo0, b2_quo1), _ = block_decompose(M0, M1, sub4)
    print("=== b_2 Block Decomposition: 7 = 4 + 3 ===")
    print("  4x4 sub-block charpoly(M_011):", [str(x) for x in charpoly_exact(mat_mul(mat_mul(b2_sub0, b2_sub1), b2_sub1))])
    print("  3x3 quo-block charpoly(M_011):", [str(x) for x in charpoly_exact(mat_mul(mat_mul(b2_quo0, b2_quo1), b2_quo1))])
    # Also decompose the 3x3 quotient block (which has a 1x1 block for n=0 + 2x2 Stern block!)
    print("  3x3 quo0 =", format_matrix(b2_quo0))
    print("  3x3 quo1 =", format_matrix(b2_quo1))
    # Note: Check spectral radius / JSR of the 3x3 quotient block vs 4x4 sub-block!
    lam_b2 = QExt(Fraction(5, 2), Fraction(1, 2), D=17)
    certify_block_jsr_exact("b_2 4x4 sub-block", b2_sub0, b2_sub1, "011", lam_b2, max_verts=120)
    # Check 2x2 Stern sub-block inside 3x3 quo-block directly!
    Q0 = [[b2_quo0[i][j] for j in range(1, 3)] for i in range(1, 3)]
    Q1 = [[b2_quo1[i][j] for j in range(1, 3)] for i in range(1, 3)]
    # Check conjugacy C^{-1} Q_r C == Stern S_r (or S_r^T)
    # Wait: directly certify Q0, Q1 with L=3 and lam_b2 (since phi^3 = 2 + sqrt(5) < (5+sqrt(17))/2)!
    certify_block_jsr_exact("b_2 2x2 Stern block", Q0, Q1, None, lam_b2, extra_seeds=[[QExt(1,0,17), QExt(0,0,17)], [QExt(0,0,17), QExt(1,0,17)]], max_verts=40)
    # Also verify exact conjugacy of (Q0, Q1) to Stern!
    C = [[Fraction(-1), Fraction(1)], [Fraction(1), Fraction(0)]]
    Cinv = invert_matrix_frac(C)
    print("  Conjugated Stern check: C^-1 Q0 C =", format_matrix(mat_mul(mat_mul(Cinv, Q0), C)),
          "C^-1 Q1 C =", format_matrix(mat_mul(mat_mul(Cinv, Q1), C)))

    # === 2. Exact block decomposition & JSR proof for V1_TM_Stern (d=5) ===
    v1 = gen_tm_coupled(65536, "V1_shift_odd")
    prof_v1 = k_kernel_rank_profile(v1, k=2, max_depth=8, window=128, max_rank=20)
    rep_v1 = exact_linear_representation(v1, 2, prof_v1["basis_indices"], window=256)
    V0, V1 = rep_v1["M"][0], rep_v1["M"][1]
    ns_v0 = nullspace_basis(V0)
    v1_sub4 = span_invariant_subspace(V0, V1, [ns_v0[0]])
    assert len(v1_sub4) == 4
    (v1_sub0, v1_sub1), (v1_quo0, v1_quo1), _ = block_decompose(V0, V1, v1_sub4)
    print("\n=== V1_TM_Stern Block Decomposition: 5 = 4 + 1 ===")
    print("  4x4 sub-block charpoly(M_0011):", [str(x) for x in charpoly_exact(mat_mul(mat_mul(v1_sub0, v1_sub0), mat_mul(v1_sub1, v1_sub1)))])
    print("  1x1 quo0 =", format_matrix(v1_quo0), "quo1 =", format_matrix(v1_quo1))
    lam_v1 = QExt(Fraction(25, 2), Fraction(1, 2), D=577)
    certify_block_jsr_exact("V1_TM_Stern 4x4 sub-block", v1_sub0, v1_sub1, "0011", lam_v1, max_verts=120)
