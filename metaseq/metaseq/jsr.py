"""
Automated rational block-triangularization, Faddeev-LeVerrier characteristic
polynomials, SMP search, and exact Q(sqrt(D)) Protasov-Guglielmi extremal
polytope JSR certification + standalone witness verification.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from fractions import Fraction
import math
from typing import Sequence


class QExt:
    """Exact arithmetic in Q(sqrt(D)), represented as a + b*sqrt(D) with Fraction a, b."""

    __slots__ = ("a", "b", "D")

    def __init__(self, a: Fraction | int, b: Fraction | int = 0, D: int = 1):
        self.a = Fraction(a)
        self.b = Fraction(b)
        self.D = int(D)

    def __add__(self, other):
        if not isinstance(other, QExt):
            other = QExt(other, 0, self.D)
        if self.D != other.D and self.b != 0 and other.b != 0:
            raise ValueError(f"Mismatched fields Q(sqrt({self.D})) vs Q(sqrt({other.D}))")
        D = self.D if self.b != 0 else other.D
        return QExt(self.a + other.a, self.b + other.b, D)

    def __radd__(self, other):
        return self.__add__(other)

    def __sub__(self, other):
        if not isinstance(other, QExt):
            other = QExt(other, 0, self.D)
        if self.D != other.D and self.b != 0 and other.b != 0:
            raise ValueError(f"Mismatched fields Q(sqrt({self.D})) vs Q(sqrt({other.D}))")
        D = self.D if self.b != 0 else other.D
        return QExt(self.a - other.a, self.b - other.b, D)

    def __rsub__(self, other):
        return QExt(other, 0, self.D).__sub__(self)

    def __neg__(self):
        return QExt(-self.a, -self.b, self.D)

    def __mul__(self, other):
        if not isinstance(other, QExt):
            other = QExt(other, 0, self.D)
        if self.D != other.D and self.b != 0 and other.b != 0:
            raise ValueError(f"Mismatched fields Q(sqrt({self.D})) vs Q(sqrt({other.D}))")
        D = self.D if self.b != 0 else other.D
        return QExt(
            self.a * other.a + self.b * other.b * D,
            self.a * other.b + self.b * other.a,
            D,
        )

    def __rmul__(self, other):
        return self.__mul__(other)

    def __truediv__(self, other):
        if not isinstance(other, QExt):
            other = QExt(other, 0, self.D)
        if self.D != other.D and self.b != 0 and other.b != 0:
            raise ValueError(f"Mismatched fields Q(sqrt({self.D})) vs Q(sqrt({other.D}))")
        D = self.D if self.b != 0 else other.D
        denom = other.a * other.a - other.b * other.b * D
        if denom == 0:
            raise ZeroDivisionError("Division by zero in Q(sqrt(D))")
        return QExt(
            (self.a * other.a - self.b * other.b * D) / denom,
            (self.b * other.a - self.a * other.b) / denom,
            D,
        )

    def __eq__(self, other):
        if not isinstance(other, QExt):
            other = QExt(other, 0, self.D)
        if self.b == 0 and other.b == 0:
            return self.a == other.a
        if self.D != other.D:
            return False
        return self.a == other.a and self.b == other.b

    def sign(self) -> int:
        if self.a == 0 and self.b == 0:
            return 0
        if self.D <= 0 or self.b == 0:
            return 1 if self.a > 0 else -1
        if self.a >= 0 and self.b >= 0:
            return 1
        if self.a <= 0 and self.b <= 0:
            return -1
        a2 = self.a * self.a
        b2D = self.b * self.b * self.D
        if self.a > 0:
            return 1 if a2 > b2D else (-1 if a2 < b2D else 0)
        return 1 if b2D > a2 else (-1 if b2D < a2 else 0)

    def __lt__(self, other):
        return (self - other).sign() < 0

    def __le__(self, other):
        return (self - other).sign() <= 0

    def __gt__(self, other):
        return (self - other).sign() > 0

    def __ge__(self, other):
        return (self - other).sign() >= 0

    def abs(self) -> "QExt":
        return self if self.sign() >= 0 else -self

    def to_float(self) -> float:
        return float(self.a) + float(self.b) * math.sqrt(max(0, self.D))

    def to_json(self) -> dict:
        return {"a": str(self.a), "b": str(self.b), "D": self.D}

    def __repr__(self) -> str:
        if self.b == 0:
            return str(self.a)
        if self.a == 0:
            return f"({self.b})*sqrt({self.D})"
        return f"({self.a} + ({self.b})*sqrt({self.D}))"


def _squarefree_part(n: int) -> tuple[int, int]:
    """Return (c, d) such that n = c^2 * d with d squarefree (n > 0)."""
    if n <= 0:
        raise ValueError("Expected positive discriminant")
    c = 1
    d = n
    f = 2
    while f * f <= d:
        while d % (f * f) == 0:
            d //= f * f
            c *= f
        f += 1
    return c, d


def _mat_mul_frac(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    m = len(B[0])
    p = len(B)
    return [
        [sum(A[i][k] * B[k][j] for k in range(p)) for j in range(m)]
        for i in range(n)
    ]


def invert_matrix_frac(P: list[list[Fraction]]) -> list[list[Fraction]]:
    d = len(P)
    aug = [
        [Fraction(P[i][j]) for j in range(d)] + [Fraction(1 if i == j else 0) for j in range(d)]
        for i in range(d)
    ]
    for col in range(d):
        piv = next((r for r in range(col, d) if aug[r][col] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = Fraction(1) / aug[col][col]
        aug[col] = [x * inv for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * d)]
    return [row[d:] for row in aug]


def charpoly_exact(A: list[list[Fraction]]) -> list[Fraction]:
    """
    Faddeev-LeVerrier characteristic polynomial det(xI - A) = sum_{i=0}^d c[i] x^i,
    returning [c_0, c_1, ..., c_d] with c_d = 1.
    """
    d = len(A)
    if d == 0:
        return [Fraction(1)]
    coeffs = [Fraction(0)] * (d + 1)
    coeffs[d] = Fraction(1)
    M = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for k in range(1, d + 1):
        AM = _mat_mul_frac(A, M) if k > 1 else [list(row) for row in A]
        tr = sum(AM[i][i] for i in range(d))
        ck = -tr / Fraction(k)
        coeffs[d - k] = ck
        if k < d:
            M = [
                [AM[i][j] + (ck if i == j else Fraction(0)) for j in range(d)]
                for i in range(d)
            ]
    return coeffs


def _poly_eval_rat(poly: list[Fraction], x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(poly):
        acc = acc * x + c
    return acc


def _poly_div_linear(poly: list[Fraction], root: Fraction) -> list[Fraction]:
    """Divide monic/arbitrary poly by (x - root)."""
    d = len(poly) - 1
    q = [Fraction(0)] * d
    rem = Fraction(0)
    for i in range(d, 0, -1):
        val = poly[i] + rem
        q[i - 1] = val
        rem = val * root
    return q


def _rational_roots(poly: list[Fraction]) -> list[Fraction]:
    """Find all rational roots of poly in Q[x]."""
    # Clear denominators
    lcm_den = 1
    for c in poly:
        lcm_den = math.lcm(lcm_den, c.denominator)
    ipoly = [int((c * lcm_den).numerator) for c in poly]
    roots: list[Fraction] = []
    cur = list(ipoly)
    while len(cur) > 1 and cur[0] == 0:
        roots.append(Fraction(0))
        cur = cur[1:]
    if len(cur) <= 1:
        return roots
    # Rational root theorem on cur
    a0 = abs(cur[0])
    ad = abs(cur[-1])
    divs0 = [i for i in range(1, a0 + 1) if a0 % i == 0] if a0 <= 10000 else []
    divsd = [i for i in range(1, ad + 1) if ad % i == 0] if ad <= 10000 else []
    if not divs0 or not divsd:
        # Fallback: factor small integer roots
        divs0 = [i for i in range(1, min(a0, 500) + 1) if a0 % i == 0]
        divsd = [i for i in range(1, min(ad, 100) + 1) if ad % i == 0]
    p_cur = [Fraction(c) for c in cur]
    cand_set = {Fraction(s * p, q) for p in divs0 for q in divsd for s in (1, -1)}
    for r in sorted(cand_set):
        while len(p_cur) > 1 and _poly_eval_rat(p_cur, r) == 0:
            if r not in roots:
                roots.append(r)
            p_cur = _poly_div_linear(p_cur, r)
    return roots


def _poly_factors_squarefree_and_quad(poly: list[Fraction]) -> list[tuple[str, object]]:
    """
    Factor out all rational roots, and inspect remaining factors of degree <= 2.
    For degree-2 factor x^2 + b x + c, compute exact roots in Q(sqrt(D)).
    """
    cur = list(poly)
    out = []
    for r in _rational_roots(cur):
        while len(cur) > 1 and _poly_eval_rat(cur, r) == 0:
            out.append(("rat", r))
            cur = _poly_div_linear(cur, r)
    if len(cur) == 3:
        # c0 + c1 x + c2 x^2 -> normalize c2 = 1
        c2 = cur[2]
        b = cur[1] / c2
        c = cur[0] / c2
        disc = b * b - 4 * c
        if disc >= 0:
            num = disc.numerator
            den = disc.denominator
            # disc = (num * den) / den^2
            if num == 0:
                out.append(("rat", -b / 2))
                out.append(("rat", -b / 2))
            else:
                sq_c, sq_d = _squarefree_part(num * den)
                if sq_d == 1:
                    r1 = (-b + Fraction(sq_c, den)) / 2
                    r2 = (-b - Fraction(sq_c, den)) / 2
                    out.append(("rat", r1))
                    out.append(("rat", r2))
                else:
                    # (-b +/- (sq_c/den)*sqrt(sq_d)) / 2
                    r1 = QExt(-b / 2, Fraction(sq_c, 2 * den), sq_d)
                    r2 = QExt(-b / 2, Fraction(-sq_c, 2 * den), sq_d)
                    out.append(("quad", r1))
                    out.append(("quad", r2))
    return out


def nullspace_basis(A: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact Q-nullspace basis of A (column vectors)."""
    m = len(A)
    n = len(A[0]) if m > 0 else 0
    M = [[Fraction(A[i][j]) for j in range(n)] for i in range(m)]
    pivots: list[tuple[int, int]] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = next((i for i in range(r, m) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Fraction(1) / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(n)]
        pivots.append((r, c))
        r += 1
    piv_cols = {c for _, c in pivots}
    basis = []
    for fc in range(n):
        if fc not in piv_cols:
            vec = [Fraction(0)] * n
            vec[fc] = Fraction(1)
            for pr, pc in pivots:
                vec[pc] = -M[pr][fc]
            basis.append(vec)
    return basis


def span_invariant_subspace(
    matrices: Sequence[list[list[Fraction]]], seeds: list[list[Fraction]]
) -> list[list[Fraction]]:
    """Smallest subspace of Q^d containing `seeds` and invariant under all matrices in `matrices`."""
    d = len(matrices[0])
    basis: list[list[Fraction]] = []
    echelon: list[tuple[int, list[Fraction]]] = []

    def try_add(vec: list[Fraction]) -> bool:
        r = [Fraction(x) for x in vec]
        for pc, erow in echelon:
            fac = r[pc]
            if fac != 0:
                r = [r[j] - fac * erow[j] for j in range(d)]
        pc = next((j for j in range(d) if r[j] != 0), None)
        if pc is None:
            return False
        inv = Fraction(1) / r[pc]
        echelon.append((pc, [x * inv for x in r]))
        basis.append([Fraction(x) for x in vec])
        return True

    queue = []
    for s in seeds:
        if try_add(s):
            queue.append(basis[-1])
    idx = 0
    while idx < len(queue):
        v = queue[idx]
        idx += 1
        for M in matrices:
            nv = [sum(M[i][j] * v[j] for j in range(d)) for i in range(d)]
            if try_add(nv):
                queue.append(basis[-1])
    return basis


def _block_split_once(
    matrices: list[list[list[Fraction]]], sub_basis: list[list[Fraction]]
) -> tuple[list[list[Fraction]], list[list[list[Fraction]]], list[list[list[Fraction]]]]:
    """Decompose matrices via sub_basis (dim k < d) into P, sub-blocks (k x k), quotient-blocks ((d-k)x(d-k))."""
    d = len(matrices[0])
    k = len(sub_basis)
    cols = [list(v) for v in sub_basis]
    echelon: list[tuple[int, list[Fraction]]] = []

    def add_col(v: list[Fraction]) -> bool:
        r = [Fraction(x) for x in v]
        for pc, erow in echelon:
            fac = r[pc]
            if fac != 0:
                r = [r[j] - fac * erow[j] for j in range(d)]
        pc = next((j for j in range(d) if r[j] != 0), None)
        if pc is None:
            return False
        inv = Fraction(1) / r[pc]
        echelon.append((pc, [x * inv for x in r]))
        return True

    for v in cols:
        add_col(v)
    for i in range(d):
        ei = [Fraction(1 if j == i else 0) for j in range(d)]
        if add_col(ei):
            cols.append(ei)
        if len(cols) == d:
            break
    P = [[cols[j][i] for j in range(d)] for i in range(d)]
    Pinv = invert_matrix_frac(P)
    conj = [_mat_mul_frac(_mat_mul_frac(Pinv, M), P) for M in matrices]
    sub = [[row[:k] for row in B[:k]] for B in conj]
    quo = [[row[k:] for row in B[k:]] for B in conj]
    return P, sub, quo


def block_triangularize(
    matrices: list[list[list[Fraction]]],
) -> tuple[list[list[Fraction]], list[list[list[list[Fraction]]]]]:
    """
    Recursively split rational invariant subspaces of `matrices` (seeded by kernels of
    M_r and M_r - lam*I for rational eigenvalues of M_r and short products M_w),
    returning (P, blocks) where P in GL_d(Q) puts all matrices into block upper-triangular
    form with diagonal blocks blocks[0], blocks[1], ..., blocks[s-1].
    """
    d = len(matrices[0])
    if d <= 1:
        P_id = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
        return P_id, [matrices]

    # Search candidate invariant subspaces of dimension 1 <= k < d
    k_alpha = len(matrices)
    words_to_try = [(r,) for r in range(k_alpha)]
    if d >= 3:
        for r1 in range(k_alpha):
            for r2 in range(k_alpha):
                words_to_try.append((r1, r2))

    # Candidate eigenvectors / nullvectors
    best_split = None
    for w in words_to_try:
        Mw = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
        for ch in w:
            Mw = _mat_mul_frac(Mw, matrices[ch])
        # First check nullspace of Mw
        candidates = []
        ns = nullspace_basis(Mw)
        for v in ns:
            candidates.append([v])
        if len(ns) > 1:
            candidates.append(ns)
        # Rational eigenvalues of Mw
        cp = charpoly_exact(Mw)
        for lam in _rational_roots(cp):
            if lam == 0:
                continue
            shifted = [
                [Mw[i][j] - (lam if i == j else Fraction(0)) for j in range(d)]
                for i in range(d)
            ]
            for v in nullspace_basis(shifted):
                candidates.append([v])
        for seeds in candidates:
            sub_b = span_invariant_subspace(matrices, seeds)
            if 1 <= len(sub_b) < d:
                best_split = sub_b
                break
        if best_split is not None:
            break

    # Also check transpose invariant subspaces (quotient eigenvectors!) if primal didn't split
    if best_split is None:
        trans_mats = [[[M[j][i] for j in range(d)] for i in range(d)] for M in matrices]
        for w in [(r,) for r in range(k_alpha)]:
            Mw = trans_mats[w[0]]
            cp = charpoly_exact(Mw)
            for lam in _rational_roots(cp):
                shifted = [
                    [Mw[i][j] - (lam if i == j else Fraction(0)) for j in range(d)]
                    for i in range(d)
                ]
                for v in nullspace_basis(shifted):
                    orth_seed = span_invariant_subspace(trans_mats, [v])
                    if 1 <= len(orth_seed) < d:
                        # Orthogonal complement of orth_seed is (M_0..M_{k-1})-invariant!
                        # Compute nullspace of matrix whose rows are orth_seed
                        best_split = nullspace_basis(orth_seed)
                        if 1 <= len(best_split) < d:
                            break
                        best_split = None
                if best_split is not None:
                    break
            if best_split is not None:
                break

    if best_split is None:
        P_id = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
        return P_id, [matrices]

    P_top, sub_mats, quo_mats = _block_split_once(matrices, best_split)
    P_sub, blocks_sub = block_triangularize(sub_mats)
    P_quo, blocks_quo = block_triangularize(quo_mats)

    # Combine P_top * diag(P_sub, P_quo)
    k1 = len(best_split)
    k2 = d - k1
    P_diag = [[Fraction(0)] * d for _ in range(d)]
    for i in range(k1):
        for j in range(k1):
            P_diag[i][j] = P_sub[i][j]
    for i in range(k2):
        for j in range(k2):
            P_diag[k1 + i][k1 + j] = P_quo[i][j]
    P_full = _mat_mul_frac(P_top, P_diag)
    return P_full, blocks_sub + blocks_quo


def find_candidate_smp(
    matrices: list[list[list[Fraction]]], max_len: int = 5
) -> tuple[str, float, QExt]:
    """
    Search words w of length 1 <= |w| <= max_len for the maximum normalized spectral
    radius rho(M_w)^{1/|w|}. Returns (word_str, float_rate, exact_dominant_eigenvalue_QExt).
    """
    k = len(matrices)
    d = len(matrices[0])
    best_rate = -1.0
    best_word = "0"
    best_lam = QExt(0, 0, 1)

    def dfs(word: str, mat: list[list[Fraction]], L: int):
        nonlocal best_rate, best_word, best_lam
        if L >= 1:
            cp = charpoly_exact(mat)
            factors = _poly_factors_squarefree_and_quad(cp)
            # Also numerical fallback for higher-degree factors just to rank candidates
            for kind, val in factors:
                if kind == "rat":
                    lam_q = QExt(abs(val), 0, 1)
                    rate = lam_q.to_float() ** (1.0 / L)
                else:
                    lam_q = val.abs()  # type: ignore[union-attr]
                    rate = lam_q.to_float() ** (1.0 / L)
                if rate > best_rate + 1e-12 or (abs(rate - best_rate) <= 1e-12 and L < len(best_word)):
                    best_rate = rate
                    best_word = word
                    best_lam = lam_q
        if L < max_len:
            for r in range(k):
                dfs(word + str(r), _mat_mul_frac(mat, matrices[r]), L + 1)

    ident = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    dfs("", ident, 0)
    return best_word, best_rate, best_lam


def _exact_eigenvector_qext(A: list[list[Fraction]], lam: QExt) -> list[QExt]:
    """Find a nonzero eigenvector v in Q(sqrt(D))^d for A v = lam v."""
    d = len(A)
    D = lam.D
    M = [
        [QExt(A[i][j], 0, D) - (lam if i == j else QExt(0, 0, D)) for j in range(d)]
        for i in range(d)
    ]
    pivots = []
    r = 0
    for c in range(d):
        if r >= d:
            break
        piv = next((i for i in range(r, d) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = QExt(1, 0, D) / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(d):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(d)]
        pivots.append((r, c))
        r += 1
    piv_cols = {c for _, c in pivots}
    free_c = next(c for c in range(d) if c not in piv_cols)
    v = [QExt(0, 0, D)] * d
    v[free_c] = QExt(1, 0, D)
    for pr, pc in pivots:
        v[pc] = -M[pr][free_c]
    # Normalize first nonzero coordinate to 1
    nz = next(x for x in v if x != 0)
    return [x / nz for x in v]


def _in_sym_polytope_exact(
    target: list[QExt], verts: list[list[QExt]], D: int
) -> tuple[bool, list[QExt] | None]:
    """
    Exact feasibility & l1-minimization check: does `target` belong to conv(+/- v_1, ..., +/- v_K)
    over Q(sqrt(D))? Uses float LP simplex to select a candidate basis of <= d vertices (or
    solves directly when K <= d+4) and verifies exact Q(sqrt(D)) coefficients sum(|a_i|) <= 1!
    """
    d = len(target)
    K = len(verts)

    # Helper to solve exact system sum_{idx in cols} c_idx * verts[idx] = target via Gaussian elimination
    def try_basis(cols: list[int]) -> list[QExt] | None:
        m_cols = len(cols)
        # Solve V_cols * c = target (d rows, m_cols vars)
        aug = [
            [verts[c][r] for c in cols] + [target[r]]
            for r in range(d)
        ]
        piv_list = []
        row_i = 0
        for col_i in range(m_cols):
            if row_i >= d:
                break
            piv = next((r for r in range(row_i, d) if aug[r][col_i] != 0), None)
            if piv is None:
                continue
            aug[row_i], aug[piv] = aug[piv], aug[row_i]
            inv = QExt(1, 0, D) / aug[row_i][col_i]
            aug[row_i] = [x * inv for x in aug[row_i]]
            for r in range(d):
                if r != row_i and aug[r][col_i] != 0:
                    fac = aug[r][col_i]
                    aug[r] = [aug[r][c] - fac * aug[row_i][c] for c in range(m_cols + 1)]
            piv_list.append((row_i, col_i))
            row_i += 1
        # Check consistency
        for r in range(d):
            if all(aug[r][c] == 0 for c in range(m_cols)) and aug[r][m_cols] != 0:
                return None
        # Basic solution setting non-pivot vars = 0
        sol_sub = [QExt(0, 0, D)] * m_cols
        for pr, pc in piv_list:
            sol_sub[pc] = aug[pr][m_cols]
        l1 = sum((x.abs() for x in sol_sub), QExt(0, 0, D))
        if l1 <= QExt(1, 0, D):
            full = [QExt(0, 0, D)] * K
            for ci, val in zip(cols, sol_sub):
                full[ci] = val
            return full
        return None

    # Use floating-point Phase-I/II simplex to minimize sum (alpha_j^+ + alpha_j^-)
    # subject to sum (alpha_j^+ - alpha_j^-) v_j = target, alpha_j^+, alpha_j^- >= 0
    Vf = [[x.to_float() for x in v] for v in verts]
    tf = [x.to_float() for x in target]

    # Simplex over 2*K variables + d artificials (Big-M / two-phase)
    n_vars = 2 * K
    # Tableau: rows 0..d-1 are constraints (target signs flipped so rhs >= 0), row d is Phase I objective
    signs = [1.0 if tf[i] >= 0 else -1.0 for i in range(d)]
    tab = []
    for i in range(d):
        row = []
        for j in range(K):
            val = signs[i] * Vf[j][i]
            row.append(val)
            row.append(-val)
        # Artificial var i
        art = [1.0 if r == i else 0.0 for r in range(d)]
        row.extend(art)
        row.append(signs[i] * tf[i])
        tab.append(row)
    total_cols = n_vars + d + 1
    # Phase I objective: minimize sum of artificials -> row d holds reduced costs (-sum of constraint rows)
    obj1 = [0.0] * total_cols
    for c in range(n_vars):
        obj1[c] = -sum(tab[i][c] for i in range(d))
    obj1[-1] = -sum(tab[i][-1] for i in range(d))
    tab.append(obj1)
    basis = [n_vars + i for i in range(d)]

    def run_simplex(tableau: list[list[float]], b_vars: list[int], n_c: int):
        for _ in range(400):
            # Bland's rule: first negative reduced cost
            enter = next((c for c in range(n_c) if tableau[d][c] < -1e-11), None)
            if enter is None:
                break
            best_ratio = float("inf")
            leave = -1
            for i in range(d):
                a_ie = tableau[i][enter]
                if a_ie > 1e-11:
                    rat = tableau[i][-1] / a_ie
                    if rat < best_ratio - 1e-12 or (abs(rat - best_ratio) <= 1e-12 and b_vars[i] < b_vars[leave]):
                        best_ratio = rat
                        leave = i
            if leave == -1:
                break
            piv = tableau[leave][enter]
            tableau[leave] = [x / piv for x in tableau[leave]]
            for i in range(d + 1):
                if i != leave and abs(tableau[i][enter]) > 1e-14:
                    fac = tableau[i][enter]
                    tableau[i] = [tableau[i][c] - fac * tableau[leave][c] for c in range(len(tableau[0]))]
            b_vars[leave] = enter

    run_simplex(tab, basis, n_vars + d)
    # Phase I objective value is -tab[d][-1]
    if -tab[d][-1] > 1e-7:
        return False, None

    # Drive artificials out of basis if any remain at 0
    for i in range(d):
        if basis[i] >= n_vars:
            col = next((c for c in range(n_vars) if abs(tab[i][c]) > 1e-10), None)
            if col is not None:
                piv = tab[i][col]
                tab[i] = [x / piv for x in tab[i]]
                for r in range(d + 1):
                    if r != i and abs(tab[r][col]) > 1e-14:
                        fac = tab[r][col]
                        tab[r] = [tab[r][c] - fac * tab[i][c] for c in range(len(tab[0]))]
                basis[i] = col

    # Phase II: drop artificial columns, minimize sum of x_0..x_{n_vars-1}
    tab2 = [row[:n_vars] + [row[-1]] for row in tab[:d]]
    obj2 = [1.0] * n_vars + [0.0]
    for i in range(d):
        bi = basis[i]
        if bi < n_vars:
            c_b = obj2[bi]
            if c_b != 0.0:
                for c in range(n_vars + 1):
                    obj2[c] -= c_b * tab2[i][c]
    tab2.append(obj2)
    run_simplex(tab2, basis, n_vars)

    if -tab2[d][-1] > 1.0 + 1e-8:
        return False, None

    # Extract exact basis indices (vertex index j = b // 2)
    cand_cols = []
    for i in range(d):
        bi = basis[i]
        if bi < n_vars:
            j = bi // 2
            if j not in cand_cols:
                cand_cols.append(j)
    sol = try_basis(cand_cols)
    if sol is not None:
        return True, sol

    # Fallback: try active nonzero-weight vertices + perturbations if degenerate
    active = []
    for i in range(d):
        if basis[i] < n_vars and tab2[i][-1] > 1e-11:
            j = basis[i] // 2
            if j not in active:
                active.append(j)
    if active and len(active) < len(cand_cols):
        sol = try_basis(active)
        if sol is not None:
            return True, sol
    return False, None


@dataclass
class BlockJSRCertificate:
    """Exact algebraic polytope certificate for a single diagonal block."""

    block_index: int
    dim: int
    L: int
    D: int
    lam_L: QExt  # exact eigenvalue of SMP of length L
    smp_word: str
    vertices: list[list[QExt]]
    witnesses: dict[tuple[str, int], list[QExt]]  # (word_u, vertex_j) -> exact coeffs
    max_l1: QExt
    block_matrices: list[list[list[Fraction]]]

    @property
    def rate_float(self) -> float:
        return self.lam_L.to_float() ** (1.0 / self.L)


@dataclass
class FullJSRCertificate:
    """Complete exact JSR certificate for a matrix family {M_0, ..., M_{k-1}}."""

    k: int
    d: int
    P: list[list[Fraction]]  # rational block-triangularizing similarity matrix
    matrices: list[list[list[Fraction]]]
    dominant_rate_float: float
    dominant_L: int
    dominant_D: int
    dominant_lam_L: QExt
    dominant_smp_word: str
    block_certs: list[BlockJSRCertificate]
    verified: bool
    metadata: dict = field(default_factory=dict)


def _certify_single_block(
    block_idx: int,
    mats: list[list[list[Fraction]]],
    target_lam_L: QExt,
    L: int,
    smp_word: str,
    max_verts: int = 80,
) -> BlockJSRCertificate | None:
    d = len(mats[0])
    k = len(mats)
    D = target_lam_L.D
    rho_est = target_lam_L.to_float() ** (1.0 / L)
    if d == 1:
        # 1x1 block: JSR is max |m_r|
        max_m = max(abs(M[0][0]) for M in mats)
        lam1 = QExt(max_m ** L, 0, D)
        if lam1 > target_lam_L:
            return None
        verts = [[QExt(1, 0, D)]]
        wits = {}
        # Generate all words of length L
        def words_L(prefix: str, rem: int):
            if rem == 0:
                val = QExt(1, 0, D)
                for ch in prefix:
                    val = val * QExt(mats[int(ch)][0][0], 0, D)
                wits[(prefix, 0)] = [val / target_lam_L]
                return
            for r in range(k):
                words_L(prefix + str(r), rem - 1)
        words_L("", L)
        max_l1 = max((w[0].abs() for w in wits.values()), default=QExt(0, 0, D))
        return BlockJSRCertificate(
            block_index=block_idx, dim=1, L=L, D=D, lam_L=target_lam_L,
            smp_word=smp_word, vertices=verts, witnesses=wits,
            max_l1=max_l1, block_matrices=mats,
        )

    # Seed with cyclic-shift eigenvectors of SMP (if length L matches) or standard basis
    seeds: list[list[QExt]] = []
    if len(smp_word) == L:
        M_smp = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
        for ch in smp_word:
            M_smp = _mat_mul_frac(M_smp, mats[int(ch)])
        cp = charpoly_exact(M_smp)
        factors = _poly_factors_squarefree_and_quad(cp)
        has_lam = any(
            (kind == "rat" and QExt(val, 0, D) == target_lam_L)
            or (kind == "quad" and val == target_lam_L)
            or (kind == "rat" and QExt(-val, 0, D) == target_lam_L)
            or (kind == "quad" and -val == target_lam_L)
            for kind, val in factors
        )
        if has_lam:
            # Check exact sign of eigenvalue
            eig_val = target_lam_L
            if not any(
                (kind == "rat" and QExt(val, 0, D) == eig_val)
                or (kind == "quad" and val == eig_val)
                for kind, val in factors
            ):
                eig_val = -target_lam_L
            v0 = _exact_eigenvector_qext(M_smp, eig_val)
            seeds.append(v0)
            cur = v0
            for step in range(1, L):
                ch = int(smp_word[L - step])
                B = mats[ch]
                cur = [
                    sum((QExt(B[i][j], 0, D) * cur[j] for j in range(d)), QExt(0, 0, D))
                    for i in range(d)
                ]
                scale = Fraction(rho_est ** (-step)).limit_denominator(50)
                seeds.append([x * QExt(scale, 0, D) for x in cur])

    if not seeds:
        # Subdominant block: seed with standard basis vectors.
        for i in range(d):
            e = [QExt(0, 0, D)] * d
            e[i] = QExt(1, 0, D)
            seeds.append(e)
    else:
        # Ensure seeds span Q(sqrt(D))^d (e.g. if M0 == M1 yields only 1 eigenvector)
        def _qext_rank(vecs: list[list[QExt]]) -> int:
            mat = [[vecs[j][i] for j in range(len(vecs))] for i in range(d)]
            rk = 0
            for c in range(len(vecs)):
                if rk >= d:
                    break
                piv = next((r for r in range(rk, d) if mat[r][c] != 0), None)
                if piv is None:
                    continue
                mat[rk], mat[piv] = mat[piv], mat[rk]
                inv = QExt(1, 0, D) / mat[rk][c]
                mat[rk] = [x * inv for x in mat[rk]]
                for r in range(d):
                    if r != rk and mat[r][c] != 0:
                        fac = mat[r][c]
                        mat[r] = [mat[r][cc] - fac * mat[rk][cc] for cc in range(len(vecs))]
                rk += 1
            return rk

        cur_rk = _qext_rank(seeds)
        if cur_rk < d:
            for i in range(d):
                e = [QExt(0, 0, D)] * d
                e[i] = QExt(1, 0, D)
                nrk = _qext_rank(seeds + [e])
                if nrk > cur_rk:
                    seeds.append(e)
                    cur_rk = nrk
                if cur_rk == d:
                    break

    # Precompute all words of length L and their matrices B_u
    words_L_mats: list[tuple[str, list[list[Fraction]]]] = []

    def enum_words(prefix: str, cur_M: list[list[Fraction]], rem: int):
        if rem == 0:
            words_L_mats.append((prefix, cur_M))
            return
        for r in range(k):
            enum_words(prefix + str(r), _mat_mul_frac(cur_M, mats[r]), rem - 1)

    ident = [[Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    enum_words("", ident, L)

    verts: list[list[QExt]] = list(seeds)

    def apply_scaled(M_frac: list[list[Fraction]], v: list[QExt]) -> list[QExt]:
        return [
            sum((QExt(M_frac[i][j], 0, D) * v[j] for j in range(d)), QExt(0, 0, D)) / target_lam_L
            for i in range(d)
        ]

    # Polytope closure loop
    checked_pairs: set[tuple[str, int]] = set()
    for _round in range(25):
        added = False
        n_v = len(verts)
        for j in range(n_v):
            for u_str, M_u in words_L_mats:
                if (u_str, j) in checked_pairs:
                    continue
                img = apply_scaled(M_u, verts[j])
                ok, _ = _in_sym_polytope_exact(img, verts, D)
                if ok:
                    checked_pairs.add((u_str, j))
                else:
                    if len(verts) >= max_verts:
                        return None
                    verts.append(img)
                    added = True
        if not added:
            break
    else:
        return None

    # Prune redundant vertices (keeping extreme vertices only)
    # Only drop vertex i if remaining vertices still span and contain verts[i]
    kept = list(range(len(verts)))
    for idx in range(len(verts) - 1, -1, -1):
        others = [verts[j] for j in kept if j != idx]
        if len(others) < d:
            continue
        ok, _ = _in_sym_polytope_exact(verts[idx], others, D)
        if ok:
            kept.remove(idx)
    extreme_verts = [verts[j] for j in kept]

    # Collect final exact witnesses for all (u, j)
    witnesses: dict[tuple[str, int], list[QExt]] = {}
    max_l1 = QExt(0, 0, D)
    for j, vj in enumerate(extreme_verts):
        for u_str, M_u in words_L_mats:
            img = apply_scaled(M_u, vj)
            ok, sol = _in_sym_polytope_exact(img, extreme_verts, D)
            if not ok or sol is None:
                return None
            witnesses[(u_str, j)] = sol
            l1 = sum((x.abs() for x in sol), QExt(0, 0, D))
            if l1 > max_l1:
                max_l1 = l1

    return BlockJSRCertificate(
        block_index=block_idx,
        dim=d,
        L=L,
        D=D,
        lam_L=target_lam_L,
        smp_word=smp_word,
        vertices=extreme_verts,
        witnesses=witnesses,
        max_l1=max_l1,
        block_matrices=mats,
    )


def certify_jsr_polytope(
    matrices: list[list[list[Fraction]]],
    max_smp_len: int = 5,
    max_verts: int = 80,
) -> FullJSRCertificate:
    """
    End-to-end automated JSR certification:
      1. Rational block-triangularization via P in GL_d(Q).
      2. Find candidate SMP across diagonal blocks.
      3. Certify every block at target rate lambda_L^{1/L} in exact Q(sqrt(D)) arithmetic.
    """
    k = len(matrices)
    d = len(matrices[0])
    P, blocks = block_triangularize(matrices)

    # Find dominant SMP across blocks
    best_block_idx = 0
    best_word = "0"
    best_rate = -1.0
    best_lam = QExt(0, 0, 1)
    for bi, bmats in enumerate(blocks):
        w, rate, lam = find_candidate_smp(bmats, max_len=max_smp_len)
        if rate > best_rate + 1e-12:
            best_rate = rate
            best_word = w
            best_lam = lam
            best_block_idx = bi

    L = len(best_word)
    D = best_lam.D
    block_certs: list[BlockJSRCertificate] = []
    all_ok = True
    for bi, bmats in enumerate(blocks):
        cert_b = _certify_single_block(
            bi, bmats, best_lam, L, best_word if bi == best_block_idx else "", max_verts=max_verts
        )
        if cert_b is None:
            all_ok = False
            break
        block_certs.append(cert_b)

    full_cert = FullJSRCertificate(
        k=k,
        d=d,
        P=P,
        matrices=matrices,
        dominant_rate_float=best_rate,
        dominant_L=L,
        dominant_D=D,
        dominant_lam_L=best_lam,
        dominant_smp_word=best_word,
        block_certs=block_certs,
        verified=False,
    )
    if all_ok:
        full_cert.verified = verify_polytope_certificate(full_cert)
    return full_cert


def verify_polytope_certificate(cert: FullJSRCertificate) -> bool:
    """
    Standalone zero-floating-point verifier of a FullJSRCertificate:
      1. Verifies P is invertible and P^{-1} M_r P is block upper-triangular with
         exact diagonal blocks matching cert.block_certs.
      2. For every block: verifies vertices span Q(sqrt(D))^{d_b} (full rank),
         and for every u in Sigma_k^L and vertex v_j:
           (B_u / lam_L) * v_j == sum_i alpha_i v_i  AND  sum_i |alpha_i| <= 1
         in exact Q(sqrt(D)) arithmetic!
    """
    d = cert.d
    k = cert.k
    Pinv = invert_matrix_frac(cert.P)
    conj = [_mat_mul_frac(_mat_mul_frac(Pinv, M), cert.P) for M in cert.matrices]

    offset = 0
    if sum(bc.dim for bc in cert.block_certs) != d:
        return False
    for bc in cert.block_certs:
        db = bc.dim
        # Check strict zeros below block diagonal
        for r in range(k):
            for i in range(offset + db, d):
                for j in range(offset, offset + db):
                    if conj[r][i][j] != 0:
                        return False
            # Check diagonal block matches bc.block_matrices[r]
            for i in range(db):
                for j in range(db):
                    if conj[r][offset + i][offset + j] != bc.block_matrices[r][i][j]:
                        return False

        # Verify full rank of bc.vertices over Q(sqrt(D))
        D = bc.D
        V = bc.vertices
        K = len(V)
        if K < db:
            return False
        # Rank of K x db matrix over Q(sqrt(D))
        mat = [[V[j][i] for j in range(K)] for i in range(db)]
        rk = 0
        for c in range(K):
            if rk >= db:
                break
            piv = next((r for r in range(rk, db) if mat[r][c] != 0), None)
            if piv is None:
                continue
            mat[rk], mat[piv] = mat[piv], mat[rk]
            inv = QExt(1, 0, D) / mat[rk][c]
            mat[rk] = [x * inv for x in mat[rk]]
            for r in range(db):
                if r != rk and mat[r][c] != 0:
                    fac = mat[r][c]
                    mat[r] = [mat[r][cc] - fac * mat[rk][cc] for cc in range(K)]
            rk += 1
        if rk < db:
            return False

        # Enumerate all u in Sigma_k^L and verify linear witness equations & l1 <= 1
        words_L: list[tuple[str, list[list[Fraction]]]] = []

        def enum_u(prefix: str, curM: list[list[Fraction]], rem: int):
            if rem == 0:
                words_L.append((prefix, curM))
                return
            for r in range(k):
                enum_u(prefix + str(r), _mat_mul_frac(curM, bc.block_matrices[r]), rem - 1)

        ident = [[Fraction(1 if i == j else 0) for j in range(db)] for i in range(db)]
        enum_u("", ident, bc.L)

        for u_str, M_u in words_L:
            for j in range(K):
                alpha = bc.witnesses.get((u_str, j))
                if alpha is None or len(alpha) != K:
                    return False
                l1 = sum((a.abs() for a in alpha), QExt(0, 0, D))
                if l1 > QExt(1, 0, D):
                    return False
                # Check exact equality: (M_u * v_j) == lam_L * sum_i alpha[i] * v_i
                lhs = [
                    sum((QExt(M_u[r][c], 0, D) * V[j][c] for c in range(db)), QExt(0, 0, D))
                    for r in range(db)
                ]
                rhs = [
                    bc.lam_L * sum((alpha[i] * V[i][r] for i in range(K)), QExt(0, 0, D))
                    for r in range(db)
                ]
                if any(lhs[r] != rhs[r] for r in range(db)):
                    return False

        offset += db
    return True
