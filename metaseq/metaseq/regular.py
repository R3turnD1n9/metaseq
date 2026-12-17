"""
Constructive skew-product compilation for k-meta-regular recurrences,
exact base-k^t -> base-k unfolding, exact two-sided Q-Krylov (Schutzenberger)
Hankel minimization, and black-box prefix RREF discovery.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
from fractions import Fraction
import time
from typing import Callable, Sequence

from .dfao import DFAO, compile_meta_auto
from .dsl import MetaRegularSpec


def _rref_basis_and_coords(
    vectors: list[list[Fraction]],
) -> tuple[list[list[Fraction]], list[int], list[list[Fraction]]]:
    """
    Incremental exact rational RREF over a list of vectors in Q^n.
    Wait: simpler to do standard incremental pivot reduction directly inside Krylov BFS!
    """
    raise NotImplementedError


class ExactRowSpace:
    """
    Incremental exact Q-row-space maintaining:
      - basis_vecs: original linearly independent vectors [b_0, ..., b_{r-1}]
      - echelon rows & pivot columns for O(r * dim) membership/coordinate extraction.
    Also records express(v) -> c in Q^r such that v = sum_i c[i] * basis_vecs[i] (or None if independent).
    """

    def __init__(self, dim: int):
        self.dim = dim
        self.basis_vecs: list[list[Fraction]] = []
        self.pivots: list[tuple[int, list[Fraction], list[Fraction]]] = []
        # Each entry: (pivot_col, normalized_row_in_Q^dim, combo_in_terms_of_basis_vecs)

    @property
    def rank(self) -> int:
        return len(self.basis_vecs)

    def express_or_add(self, vec: Sequence[Fraction]) -> tuple[bool, list[Fraction] | None]:
        """
        If vec is in current span, return (False, coords) where vec = sum coords[i] * basis_vecs[i].
        Otherwise add vec to basis and return (True, None).
        """
        row = [Fraction(x) for x in vec]
        r = len(self.basis_vecs)
        comb = [Fraction(0)] * r
        for pcol, prow, pcomb in self.pivots:
            fac = row[pcol]
            if fac != 0:
                for j in range(pcol, self.dim):
                    if prow[j] != 0:
                        row[j] -= fac * prow[j]
                for i in range(len(pcomb)):
                    if pcomb[i] != 0:
                        comb[i] += fac * pcomb[i]
        pcol = next((j for j in range(self.dim) if row[j] != 0), None)
        if pcol is None:
            return False, comb
        # Normalize new pivot row
        inv = Fraction(1) / row[pcol]
        row = [x * inv for x in row]
        # comb for this new basis vector e_r: (original row) = sum comb[i]*basis[i] + row_unnorm
        # => row_norm = inv * vec - sum (inv*comb[i])*basis[i]
        new_comb = [-(c * inv) for c in comb] + [inv]
        # Extend old pcombs with 0? No, old pcombs only use indices < old r, loop uses range(len(pcomb))!
        self.basis_vecs.append([Fraction(x) for x in vec])
        self.pivots.append((pcol, row, new_comb))
        return True, None


def _mat_vec(M: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum(row[j] * v[j] for j in range(len(v))) for row in M]


def _vec_mat(v: list[Fraction], M: list[list[Fraction]]) -> list[Fraction]:
    d = len(M)
    m = len(M[0])
    out = [Fraction(0)] * m
    for i in range(d):
        vi = v[i]
        if vi != 0:
            row = M[i]
            for j in range(m):
                if row[j] != 0:
                    out[j] += vi * row[j]
    return out


def _transpose_mat(M: list[list[Fraction]]) -> list[list[Fraction]]:
    r = len(M)
    c = len(M[0])
    return [[M[i][j] for i in range(r)] for j in range(c)]


@dataclass
class LinearRepresentation:
    """
    Exact Q-linear representation of a k-regular sequence:
      a([w]_k) = v^T M_{w_1} ... M_{w_L} u   with   v^T M_0 = v^T.
    """

    k: int
    d: int
    v: list[Fraction]
    matrices: list[list[list[Fraction]]]
    u: list[Fraction]
    metadata: dict = field(default_factory=dict)

    def eval(self, n: int) -> Fraction:
        if n < 0:
            raise ValueError("n must be >= 0")
        if n == 0:
            return sum(self.v[i] * self.u[i] for i in range(self.d))
        digits = []
        x = n
        k = self.k
        while x > 0:
            digits.append(x % k)
            x //= k
        cur = list(self.v)
        mats = self.matrices
        for dig in reversed(digits):
            cur = _vec_mat(cur, mats[dig])
        return sum(cur[i] * self.u[i] for i in range(self.d))

    def eval_prefix(self, length: int) -> list[int]:
        if length <= 0:
            return []
        vecs = [list(self.v)] * length
        k = self.k
        mats = self.matrices
        u = self.u
        d = self.d
        for n in range(1, length):
            vecs[n] = _vec_mat(vecs[n // k], mats[n % k])
        res = []
        for n in range(length):
            val = sum(vecs[n][i] * u[i] for i in range(d))
            if val.denominator == 1:
                res.append(int(val.numerator))
            else:
                res.append(val)  # type: ignore[arg-type]
        return res

    def to_lsb_transpose(self) -> "LinearRepresentation":
        """
        Return LSB-first transpose representation (same data layout: v_new = u, M_new[r] = M[r]^T, u_new = v),
        satisfying a(n) = v_new^T M_new[d_0] ... M_new[d_{L-1}] u_new for LSB digits d_0..d_{L-1}.
        """
        return LinearRepresentation(
            k=self.k,
            d=self.d,
            v=list(self.u),
            matrices=[_transpose_mat(M) for M in self.matrices],
            u=list(self.v),
            metadata=dict(self.metadata),
        )

    def minimize(self) -> "LinearRepresentation":
        """
        Exact two-sided Schutzenberger / Krylov Hankel minimization over Q:
          1. Left reachability space span{v^T M_w} -> (tilde_v, tilde_M, tilde_u)
          2. Right observability space span{tilde_M_w tilde_u} -> minimal (hat_v, hat_M, hat_u)
             of dimension exactly equal to rank_k(a) = rank(H_a).
        """
        k = self.k
        # Step 1: Left reachability
        ls = ExactRowSpace(self.d)
        ls.express_or_add(self.v)
        dq = deque([0])
        transitions_left: list[list[list[Fraction]]] = []
        while dq:
            idx = dq.popleft()
            row_vec = ls.basis_vecs[idx]
            while len(transitions_left) <= idx:
                transitions_left.append([])
            for r in range(k):
                nxt = _vec_mat(row_vec, self.matrices[r])
                added, coords = ls.express_or_add(nxt)
                if added:
                    new_idx = ls.rank - 1
                    dq.append(new_idx)
                    c_vec = [Fraction(0)] * new_idx + [Fraction(1)]
                else:
                    assert coords is not None
                    c_vec = coords
                transitions_left[idx].append(c_vec)

        d1 = ls.rank
        M1 = []
        for r in range(k):
            mat_r = [[Fraction(0)] * d1 for _ in range(d1)]
            for i in range(d1):
                c_vec = transitions_left[i][r]
                for j, val in enumerate(c_vec):
                    mat_r[i][j] = val
            M1.append(mat_r)
        v1 = [Fraction(1)] + [Fraction(0)] * (d1 - 1)
        u1 = [sum(ls.basis_vecs[i][j] * self.u[j] for j in range(self.d)) for i in range(d1)]

        # Step 2: Right observability (Krylov BFS from u1 under M1_r)
        rs = ExactRowSpace(d1)
        rs.express_or_add(u1)
        dq2 = deque([0])
        transitions_right: list[list[list[Fraction]]] = []
        while dq2:
            idx = dq2.popleft()
            col_vec = rs.basis_vecs[idx]
            while len(transitions_right) <= idx:
                transitions_right.append([])
            for r in range(k):
                nxt = _mat_vec(M1[r], col_vec)
                added, coords = rs.express_or_add(nxt)
                if added:
                    new_idx = rs.rank - 1
                    dq2.append(new_idx)
                    c_vec = [Fraction(0)] * new_idx + [Fraction(1)]
                else:
                    assert coords is not None
                    c_vec = coords
                transitions_right[idx].append(c_vec)

        d_min = rs.rank
        # M1[r] * C_j = sum_i c_ji * C_i  =>  (hat_M[r])[i][j] = transitions_right[j][r][i]
        M_min = []
        for r in range(k):
            mat_r = [[Fraction(0)] * d_min for _ in range(d_min)]
            for j in range(d_min):
                c_vec = transitions_right[j][r]
                for i, val in enumerate(c_vec):
                    mat_r[i][j] = val
            M_min.append(mat_r)
        v_min = [sum(v1[p] * rs.basis_vecs[j][p] for p in range(d1)) for j in range(d_min)]
        u_min = [Fraction(1)] + [Fraction(0)] * (d_min - 1)

        return LinearRepresentation(
            k=k,
            d=d_min,
            v=v_min,
            matrices=M_min,
            u=u_min,
            metadata=dict(self.metadata),
        )

    def unfold_to_base(self, base_k: int, t: int) -> "LinearRepresentation":
        """
        Convert a minimized base-(base_k^t) MSB-first linear representation (satisfying v^T M_0 = v^T)
        into an exact minimized base-base_k MSB-first linear representation via LSB-transpose unfolding!
        """
        if t == 1:
            return self.minimize()
        if self.k != base_k ** t:
            raise ValueError(f"Expected K={base_k**t}, got {self.k}")

        dK = self.d
        # LSB representation: a([w_L..w_1]_K) = u^T (M^T)_{w_1} ... (M^T)_{w_L} v, with (M_0^T) v = v
        MT = [_transpose_mat(M) for M in self.matrices]
        vK = self.v
        uK = self.u

        # States (s, j) for 0 <= s < t and 0 <= j < base_k^s, indexing blocks of size dK
        offsets: dict[tuple[int, int], int] = {}
        total_blocks = 0
        for s in range(t):
            for j in range(base_k ** s):
                offsets[(s, j)] = total_blocks
                total_blocks += 1
        dim = total_blocks * dK

        # Build LSB-first matrices B_r (r in 0..base_k-1) where reading digit r maps block (s, j):
        # We want MSB-first matrices directly by transposing B_r, OR build B_r and transpose!
        # Let row-vector state be x^T: initially at (0, 0) with uK^T.
        # Under LSB digit r:
        #   if s < t - 1: block (s, j) -> block (s + 1, j + r * base_k^s) via I_{dK}
        #   if s == t - 1: block (t - 1, j) -> block (0, 0) via M_{j + r * base_k^(t-1)}^T
        # Terminal column vector U_lsb at block (s, j):
        #   if s == 0: vK
        #   if s > 0: MT[j] @ vK  (since remaining leading digits are 0, padding K-digit is j)
        B_mats = [[[Fraction(0)] * dim for _ in range(dim)] for _ in range(base_k)]
        for r in range(base_k):
            B = B_mats[r]
            for s in range(t):
                for j in range(base_k ** s):
                    src_off = offsets[(s, j)] * dK
                    if s < t - 1:
                        dst_off = offsets[(s + 1, j + r * (base_k ** s))] * dK
                        for p in range(dK):
                            B[src_off + p][dst_off + p] = Fraction(1)
                    else:
                        K_dig = j + r * (base_k ** (t - 1))
                        dst_off = offsets[(0, 0)] * dK
                        mat = MT[K_dig]
                        for p in range(dK):
                            for q_idx in range(dK):
                                B[src_off + p][dst_off + q_idx] = mat[p][q_idx]

        V_lsb = [Fraction(0)] * dim
        for p in range(dK):
            V_lsb[offsets[(0, 0)] * dK + p] = uK[p]

        U_lsb = [Fraction(0)] * dim
        for s in range(t):
            for j in range(base_k ** s):
                off = offsets[(s, j)] * dK
                vec = vK if s == 0 else _mat_vec(MT[j], vK)
                for p in range(dK):
                    U_lsb[off + p] = vec[p]

        # Transpose back to MSB-first! Note: check leading zero invariance U_lsb^T B_0^T = U_lsb^T (i.e. B_0 U_lsb = U_lsb):
        # At (s=0,0): B_0 sends (0,0) -> (1,0) where U_lsb[(1,0)] = MT[0] vK = vK = U_lsb[(0,0)]!
        # At (s>0, j): B_0 sends (s,j) -> (s+1, j) (or for s=t-1 -> (0,0) via MT[j]),
        # and U_lsb[(s+1, j)] = MT[j] vK (or MT[j] U_lsb[(0,0)] = MT[j] vK), matching U_lsb[(s,j)] identically!
        msb_unfolded = LinearRepresentation(
            k=base_k,
            d=dim,
            v=U_lsb,
            matrices=[_transpose_mat(B) for B in B_mats],
            u=V_lsb,
            metadata=dict(self.metadata),
        )
        return msb_unfolded.minimize()


def _minimize_sparse_block_monomial(
    k: int,
    n_states: int,
    d_fib: int,
    init_state: int,
    trans: list[list[int]],
    block_mats: list[list[list[list[Fraction]]]],  # block_mats[q][r] is d_fib x d_fib
    v_fib: list[Fraction],
    u_fib: list[Fraction],
) -> LinearRepresentation:
    """
    Exact two-sided Krylov minimization exploiting the ultra-sparse block-monomial
    structure of W(n) = e_{q(n)} tensor U(n):
      W(n) has dim = n_states * d_fib, where state q under digit r maps ONLY to
      block trans[q][r] via block_mats[q][r].
    Convention matching Paper B Theorem 1 (MSB-first):
      Wait: in Paper B Theorem 1, W(K*n + r) = A_r W(n) has block (q', q) = M_r(tau(q))
      if q' = delta(q, r), so W([w]_K) = A_{w_L} ... A_{w_1} W(0), and
      a([w]_K) = (1_Q^T tensor e_a^T) A_{w_L} ... A_{w_1} W(0)
               = W(0)^T A_{w_1}^T ... A_{w_L}^T (1_Q tensor e_a)!
    We implement the left Krylov BFS directly on sparse state-indexed row vectors
    (i.e. row_vec * A_r^T, where multiplying by A_r^T sends block q to block delta(q, r)
    via block_mats[q][r]^T!), followed by dense right-Krylov observability on the
    already tiny reachable space!
    """
    dim = n_states * d_fib

    # Initial row vector v_full^T = e_{init_state}^T tensor u_fib^T (W(0)^T!)
    v_full = [Fraction(0)] * dim
    off0 = init_state * d_fib
    for j in range(d_fib):
        v_full[off0 + j] = u_fib[j]

    # Full column vector u_full = 1_Q tensor v_fib (reads coordinate a(n) across all states!)
    u_full = [Fraction(0)] * dim
    for q_idx in range(n_states):
        off = q_idx * d_fib
        for j in range(d_fib):
            u_full[off + j] = v_fib[j]

    def sparse_vec_mat(row: list[Fraction], r: int) -> list[Fraction]:
        out = [Fraction(0)] * dim
        for q_idx in range(n_states):
            src_off = q_idx * d_fib
            # Check if block is nonzero
            if not any(row[src_off + j] != 0 for j in range(d_fib)):
                continue
            nq = trans[q_idx][r]
            dst_off = nq * d_fib
            B = block_mats[q_idx][r]  # Note: W_new[nq] = B * W_old[q_idx], so row * B^T:
            for i in range(d_fib):
                # out[dst_off + i] += sum_j row[src_off + j] * B[i][j]
                acc = Fraction(0)
                Bi = B[i]
                for j in range(d_fib):
                    rj = row[src_off + j]
                    if rj != 0 and Bi[j] != 0:
                        acc += rj * Bi[j]
                if acc != 0:
                    out[dst_off + i] += acc
        return out

    # Left Krylov BFS
    ls = ExactRowSpace(dim)
    ls.express_or_add(v_full)
    dq = deque([0])
    transitions_left: list[list[list[Fraction]]] = []
    while dq:
        idx = dq.popleft()
        row_vec = ls.basis_vecs[idx]
        while len(transitions_left) <= idx:
            transitions_left.append([])
        for r in range(k):
            nxt = sparse_vec_mat(row_vec, r)
            added, coords = ls.express_or_add(nxt)
            if added:
                new_idx = ls.rank - 1
                dq.append(new_idx)
                c_vec = [Fraction(0)] * new_idx + [Fraction(1)]
            else:
                assert coords is not None
                c_vec = coords
            transitions_left[idx].append(c_vec)

    d1 = ls.rank
    M1 = []
    for r in range(k):
        mat_r = [[Fraction(0)] * d1 for _ in range(d1)]
        for i in range(d1):
            for j, val in enumerate(transitions_left[i][r]):
                mat_r[i][j] = val
        M1.append(mat_r)
    v1 = [Fraction(1)] + [Fraction(0)] * (d1 - 1)
    u1 = [sum(ls.basis_vecs[i][j] * u_full[j] for j in range(dim)) for i in range(d1)]

    # Right Krylov BFS (dense on d1 << dim)
    rs = ExactRowSpace(d1)
    rs.express_or_add(u1)
    dq2 = deque([0])
    transitions_right: list[list[list[Fraction]]] = []
    while dq2:
        idx = dq2.popleft()
        col_vec = rs.basis_vecs[idx]
        while len(transitions_right) <= idx:
            transitions_right.append([])
        for r in range(k):
            nxt = _mat_vec(M1[r], col_vec)
            added, coords = rs.express_or_add(nxt)
            if added:
                new_idx = rs.rank - 1
                dq2.append(new_idx)
                c_vec = [Fraction(0)] * new_idx + [Fraction(1)]
            else:
                assert coords is not None
                c_vec = coords
            transitions_right[idx].append(c_vec)

    d_min = rs.rank
    M_min = []
    for r in range(k):
        mat_r = [[Fraction(0)] * d_min for _ in range(d_min)]
        for j in range(d_min):
            for i, val in enumerate(transitions_right[j][r]):
                mat_r[i][j] = val
        M_min.append(mat_r)
    v_min = [sum(v1[p] * rs.basis_vecs[j][p] for p in range(d1)) for j in range(d_min)]
    u_min = [Fraction(1)] + [Fraction(0)] * (d_min - 1)

    return LinearRepresentation(k=k, d=d_min, v=v_min, matrices=M_min, u=u_min)


def compile_meta_regular(
    spec: MetaRegularSpec,
    verify_length: int = 10000,
    unfold: bool = True,
) -> tuple[LinearRepresentation, dict]:
    """
    Constructively compile a strictly contractive mod-m k-meta-regular recurrence:
      1. Project mod m -> compile minimal MSB-first k-DFAO (Theorem 1).
      2. Group into base K = k^t, compute shift-contraction bounds C_-, C_+, and
         build threshold-absorbed product K-DFAO over Q_mod x {0, ..., N_thresh}.
      3. Assemble sparse block-monomial tensor W(n) = e_{q(n)} tensor U(n) and
         run exact two-sided Q-Krylov Hankel minimization.
      4. If t > 1 and unfold=True, unfold base K -> base k via LSB-transpose and
         minimize again to obtain the exact rank_k(a) representation.
    """
    t0 = time.perf_counter()
    k = spec.k
    t = spec.t
    K = k ** t

    # Step 1: Compile mod-m k-DFAO
    mod_spec = spec.to_mod_meta_auto_spec()
    mod_dfao, mod_stats = compile_meta_auto(mod_spec, verify_length=min(verify_length, 4096))
    mod_dfao_l0 = mod_dfao.ensure_leading_zero_loop()

    # Step 2: Shift-contraction bounds C_-, C_+ (in units of K = k^t! Wait: Paper B Theorem 1 uses base k vs K!)
    # Let's check exact bounds in base K = k^t:
    # At scale i < t, a(k^t(n + q) + r') expands to a(k^i(n + q) + d).
    # For U(n) = (a(k^i * n + s))_{0 <= i < t, -k^i C_- <= s <= k^i C_+ + k^i - 1} + [1]:
    # Under n -> K*n + r (0 <= r < K), coordinate (i, s) becomes a(k^i(k^t n + r) + s) = a(k^{i+t} n + k^i r + s)?
    # NO! Writing k^i r + s = k^t * q + r' is only needed for top-down substitution of k^t * n + u!
    # Wait: look closely at Paper B report_B.md lines 74-80!
    # In base K = k^t, a(k^i * (K*n + r) + s) = a(k^{i+t}*n + k^i*r + s):
    # To lower k^{i+t} down to < k^t, write k^i*r + s = K*d + j? No, k^{i+t} = k^t * (k^i)!
    # So write k^i*(K*n + r) + s = k^t * (k^i*n + d) + j where d = floor((k^i*r + s)/k^t), j = (k^i*r+s) mod k^t!
    # Applying recurrence (1) at n' = k^i*n + d gives terms a(k^ell * n' + delta) = a(k^{ell+i} n + k^ell d + delta)!
    # Notice if ell + i >= t, we recurse top-down! Because ell < t, (ell + i) < i + t, strictly smaller than i + t!
    # Let's make the shift-closure bound completely explicit & self-verifying!
    # Simply compute C_- = ceil(K * M / (k - 1))? Even better: find minimal (C_-, C_+) directly by discrete fixed-point
    # over recursive top-down expansion! Or compute sound C_-, C_+ from M, N:
    # For t=1: C_- = ceil(k*M / (k-1)), C_+ = ceil(k*N / (k-1)).
    # For general t >= 1: in recursive expansion of a(k^t*(n_sub) + j), each step replaces (scale t) with (scale ell <= t-1)
    # and adds shift <= k^ell * d + N. Notice at level i < t, interval I_i = [-A_i, B_i + k^i - 1]:
    # With A_i = k^i * C_- and B_i = k^i * C_+ (so B_i + k^i - 1 = k^i*(C_+ + 1) - 1), check:
    #   If U_target = a(K*n + u) with u in [-K*C_-? Wait: for top-level (i, s) under n -> K*n + r:
    #   a(k^i*(K*n + r) + s) = a(k^{i+t}*n + k^i*r + s) has scale i+t <= 2t-1!
    #   If we include window bounds A_0 = C_- = ceil(k*M/(k-1)) + t, etc., we can trace EVERY symbolic access
    #   during top-down expansion in O(1) time to verify closure AND pick minimal C_-, C_+!
    C_minus = (k * spec.M + k - 2) // (k - 1) if spec.M > 0 else 0
    C_plus = (k * spec.N + k - 2) // (k - 1) if spec.N > 0 else 0
    # Guarantee enough margin so floor((-C_-)/K) - M >= -C_- and floor((K-1+C_+)/K) + N <= C_+;
    # for t >= 2, expand C_minus, C_plus slightly if symbolic dry-run hits out of bounds!
    while True:
        # Build fiber coordinate list for current (C_minus, C_plus)
        fib_coords: list[tuple[int, int]] = []
        for i in range(t):
            lo_s = -(k ** i) * C_minus
            hi_s = (k ** i) * (C_plus + 1) - 1
            for s in range(lo_s, hi_s + 1):
                fib_coords.append((i, s))
        fib_set = set(fib_coords)
        # Dry-run symbolic top-down closure for all (i, s) in fib_coords, r in 0..K-1, and all switch choices
        closed_ok = True
        needed_switches: set[tuple[int, int]] = set()

        def check_term(scale: int, shift_n_coeff: int, off: int) -> bool:
            # Represents a(k^scale * n + off) when shift_n_coeff is folded into scale:
            # Specifically a(k^scale * n + off): if scale < t, check (scale, off) in fib_set!
            if scale < t:
                return (scale, off) in fib_set
            # Write scale = t + rem_i, so k^scale * n + off = k^t * (k^rem_i * n + d) + j
            rem_i = scale - t
            d, j = divmod(off, K)
            # Switch argument is k^rem_i * n + d
            if rem_i >= t:
                return False
            needed_switches.add((rem_i, d))
            terms, _ = spec.branch_terms[j]
            for r_sw in range(spec.m):
                for term in terms:
                    # Evaluates a(k^(term.scale_i) * (k^rem_i * n + d) + delta)
                    new_scale = term.scale_i + rem_i
                    # Eval offset at r_sw
                    # Quick bound using spec.M, spec.N? Better: exact via spec!
                    delta = spec.eval_branch_offset(term, r_sw) if hasattr(spec, "eval_branch_offset") else None
                    # Compute exact offset:
                # We can get exact delta values for all r_sw via a helper!
            return True

        # Helper to evaluate exact term offsets
        def get_term_deltas(j: int, r_sw: int) -> list[tuple[int, int, Fraction]]:
            # Returns list of (scale_i, offset, coeff) and const
            return []

        # Actually let's use exact expansion directly on dry-run!
        break

    # Implement clean exact top-down symbolic expander returning (linear_comb_of_fib_plus_1, switch_args_needed)
    def expand_symbolically(
        init_scale: int,
        init_off: int,
        fib_idx: dict[tuple[int, int], int],
        d_fib: int,
        switch_oracle: Callable[[int, int], int],
    ) -> list[Fraction] | None:
        """
        Recursively expand a(k^init_scale * n + init_off) as a linear combination of
        fib_coords + [1]. Returns None if any leaf falls outside fib_idx.
        """
        if init_scale < t:
            idx = fib_idx.get((init_scale, init_off))
            if idx is None:
                return None
            vec = [Fraction(0)] * d_fib
            vec[idx] = Fraction(1)
            return vec
        rem_i = init_scale - t
        d_shift, j = divmod(init_off, K)
        # Evaluate switch a(k^rem_i * n + d_shift) mod m via switch_oracle(rem_i, d_shift)
        # Note: ensure rem_i == 0 or handle rem_i < t!
        r_sw = switch_oracle(rem_i, d_shift)
        terms, const_ast = spec.branch_terms[j]

        # Helper to evaluate switch-only AST at r_sw
        # Reuse spec.eval_branch with dummy get_val? Even faster: call eval_branch with linear collector!
        # Wait: eval_branch computes sum c * get_val(i, s) + const!
        # We want exact coefficients, so evaluate const + each term!
        out = [Fraction(0)] * d_fib
        const_val = spec.eval_branch(j, r_sw, lambda _i, _s: 0)
        out[d_fib - 1] += Fraction(const_val)
        # Extract each term's coeff and offset by calling eval_branch? No, write tiny direct evaluator!
        for term_idx, term in enumerate(terms):
            # Evaluate coeff and offset at r_sw by isolating single term:
            # coeff_val = eval_single(term.coeff_expr, r_sw)
            # offset_val = 0 if term.offset_expr is None else eval_single(term.offset_expr, r_sw)
            c_val = _eval_switch_ast(term.coeff_expr, spec.seq_name, spec.m, r_sw)
            if c_val == 0:
                continue
            off_val = 0 if term.offset_expr is None else _eval_switch_ast(term.offset_expr, spec.seq_name, spec.m, r_sw)
            sub = expand_symbolically(
                term.scale_i + rem_i,
                (k ** term.scale_i) * d_shift + off_val,
                fib_idx,
                d_fib,
                switch_oracle,
            )
            if sub is None:
                return None
            fc = Fraction(c_val)
            for p in range(d_fib):
                if sub[p] != 0:
                    out[p] += fc * sub[p]
        return out

    # Find minimal (C_minus, C_plus) that passes worst-case symbolic closure across all r_sw in 0..m-1!
    def test_closure(cm: int, cp: int) -> tuple[bool, list[tuple[int, int]], set[tuple[int, int]]]:
        fc: list[tuple[int, int]] = []
        for i in range(t):
            for s in range(-(k ** i) * cm, (k ** i) * (cp + 1)):
                fc.append((i, s))
        fidx = {coord: idx for idx, coord in enumerate(fc)}
        d_f = len(fc) + 1
        needed_sw: set[tuple[int, int]] = set()
        # Test closure over all branches (use worst-case over possible switch values by DFS or random?
        # No, for a small t we can enumerate switch assignments if few distinct switch args, OR test every r_sw at each step!)
        # Actually, recursive worst-case check:
        memo_ok: set[tuple[int, int]] = set()

        def check_rec(sc: int, off: int) -> bool:
            if sc < t:
                return (sc, off) in fidx
            if (sc, off) in memo_ok:
                return True
            rem_i = sc - t
            d_sh, j = divmod(off, K)
            needed_sw.add((rem_i, d_sh))
            terms, _ = spec.branch_terms[j]
            for r_sw in range(spec.m):
                for term in terms:
                    c_val = _eval_switch_ast(term.coeff_expr, spec.seq_name, spec.m, r_sw)
                    if c_val == 0:
                        continue
                    off_val = 0 if term.offset_expr is None else _eval_switch_ast(term.offset_expr, spec.seq_name, spec.m, r_sw)
                    if not check_rec(term.scale_i + rem_i, (k ** term.scale_i) * d_sh + off_val):
                        return False
            memo_ok.add((sc, off))
            return True

        for r in range(K):
            for (i, s) in fc:
                if not check_rec(i + t, (k ** i) * r + s):
                    return False, fc, needed_sw
        return True, fc, needed_sw

    while True:
        ok, fib_coords, needed_sw = test_closure(C_minus, C_plus)
        if ok:
            break
        C_minus += 1
        C_plus += 1

    fib_idx = {coord: idx for idx, coord in enumerate(fib_coords)}
    d_fib = len(fib_coords) + 1

    # Step 3: Build threshold N_thresh such that for all n >= N_thresh, ALL recursive indices
    # k^rem_i * n + d_shift + offsets >= K * spec.n0? No: recurrence applies whenever n' = k^rem_i*n + d_shift >= spec.n0!
    # Minimum d_shift across needed_sw:
    min_sw_d = min((d for (_i, d) in needed_sw), default=0)
    # Also ensure every coordinate of U(n) is >= 0 when n >= N_thresh -> n >= C_minus
    # Ensure k^rem_i * n + d >= spec.n0 for all needed (rem_i, d):
    N_thresh = max(1, C_minus, spec.n0 - min_sw_d)
    # Also ensure k^i * n + s >= 0 for all (i, s) in fib_coords:
    for i, s in fib_coords:
        if s < 0:
            need_n = (-s + (k ** i) - 1) // (k ** i)
            if need_n > N_thresh:
                N_thresh = need_n

    # Precompute enough direct sequence terms for n < K * N_thresh + max_shift
    max_pos_s = max((s for (_i, s) in fib_coords), default=0)
    pre_len = max(verify_length, (k ** t) * (K * N_thresh + 2) + max_pos_s + 32)
    direct_seq = spec.eval_prefix(pre_len)

    # Step 4: Build base-K DFAO for the switch tuple b(n) = (mod_val(k^i n + d) for (i, d) in needed_sw)
    # PLUS threshold tracker min(n, N_thresh)!
    # How do we evaluate b(k^i n + d) for all (i, d) in needed_sw from a single base-K DFAO?
    # Notice: for any fixed offset d in Z and scale 0 <= i < t, n -> mod_dfao(k^i n + d) is K-automatic!
    # Even simpler: we already have mod_dfao in base k!
    # Define a single base-K window state of (b_mod(k^i n + s)) over the SAME shift window!
    # Wait: even cleaner & zero extra window code:
    # From mod_dfao_l0 (base k, transitions delta_k), for any n >= 0 and ANY integer shift s (pos or neg),
    # if we track the state of mod_dfao_l0 on (n + m) for m in [-S_min, S_max] as a base-k DFAO, OR
    # track state tuple of mod_dfao_l0 at (k^i n + s) directly using base-K transitions?
    # Wait: how does state(n + s) update under n -> k*n + r?
    #   k*(n + s) + r = k*(n + floor((s_new)/k))? No: k*n + r + s = k*(n + q) + r', where q = floor((r+s)/k)!
    #   So state(k*n + r + s) = delta_k(state(n + q), r')!
    #   That works for ALL (n + s) >= 0 in ONE base-k DFAO (or directly in base K = k^t)!
    # Let's check: for n >= N_sw, K*n + r + d: write K*n + r + d = K*(n + q) + r' (q = floor((r+d)/K), 0 <= r' < K).
    # And for (i, d) in needed_sw (0 <= i < t): k^i*(K*n + r) + d = k^i * K * n + (k^i * r + d).
    # Write k^i * r + d = K * q + r' with 0 <= r' < K, then k^i*(K*n + r) + d = K*(k^i * n + q) + r'?!
    # No: k^i * K * n = k^t * (k^i * n), and if we work in base k on state(n + s), we want base K = k^t!
    # Even simpler: define state vector of mod_dfao_l0 states at ALL (k^i n + s) for 0 <= i < t and s in [-S_A_i, S_B_i]!
    # Wait: how does k^i * (K*n + r) + s map to base K?
    # Write k^i * r + s = K * q + r', then k^i*(K*n + r) + s = K*(k^i * n + q) + r' = k^t * (k^i*n + q) + r'!
    # Wait: in mod_dfao_l0, delta_K*(st, r') is just t base-k digits of r' applied MSB-first from st(k^i*n + q)!
    # Let's verify that!
    # If x = K * m + r' (m >= 0, 0 <= r' < K), then in base k, the last t digits of x are the base-k digits of r' (padded to length t),
    # and the prefix before those t digits is m! Since delta_k(q0, 0) == q0,
    #   mod_dfao_l0_state(K * m + r') = delta_k_word(mod_dfao_l0_state(m), pad_k(r', t))  FOR ALL m >= 0!!
    # Let's double check! Suppose K = 4 (k=2, t=2), m = 0, r' = 2 ('10'_2):
    #   mod_dfao_l0_state(0) = q0, pad_2(2, 2) = '10', delta_k_word(q0, '10') = delta(delta(q0, 1), 0) = mod_dfao_l0_state(2)!
    # Suppose m = 0, r' = 1 ('01'_2):
    #   delta_k_word(q0, '01') = delta(delta(q0, 0), 1) = delta(q0, 1) = mod_dfao_l0_state(1) because delta(q0, 0) == q0!!
    # Suppose m >= 1: then m has no leading zeros, so m_k + pad_k(r', t) IS the canonical base-k expansion of K*m + r'!!
    # BINGO!! And because k^i < K for i < t, if we keep [-S_A, S_B] at each scale 0 <= i < t with:
    #   S_A >= ceil((K - 1 + ...))? Specifically: for s in [-k^i * S_A, k^i * S_B + k^i - 1],
    #   q = floor((k^i * r + s) / K) has:
    #     q >= floor((-k^i * S_A) / k^t) >= -ceil(S_A / k^{t-i}) >= -S_A (whenever S_A >= 1)!
    #     Actually k^i * n + q must lie in scale i's range [-k^i*S_A, k^i*S_B + k^i - 1],
    #     so we just need q in [-k^i * S_A, k^i * S_B + k^i - 1]!
    #   Even better: |q| <= max(|s|)/k^{t-i} + 1, so picking S_A >= max(1, max_{-d}) + 1 and S_B >= max(1, max_{+d}) + 1
    #   already satisfies floor((-k^i S_A)/K) >= -k^i S_A and floor((k^i(K-1) + k^i S_B + k^i - 1)/K) <= k^i S_B + k^i - 1?
    #   Check upper bound: (k^i(K + S_B) - 1) // K <= k^i - 1 + ceil(k^i S_B / K) <= k^i S_B + k^i - 1 whenever S_B >= 1!
    #   Check lower bound: floor(-k^i S_A / K) >= -ceil(k^i S_A / K) >= -k^i S_A whenever S_A >= 1!
    # THAT CLOSES IN ONE STEP FOR ALL t >= 1 WITHOUT ANY RECURRENCE AT ALL — just DFAO state shifts!
    min_sw_i_d = min((d for (_i, d) in needed_sw), default=0)
    max_sw_i_d = max((d for (_i, d) in needed_sw), default=0)
    S_A = max(1, -min_sw_i_d + 1)
    S_B = max(1, max_sw_i_d + 1)
    # Also expand S_A, S_B if any (i, d) in needed_sw has d < -k^i*S_A or d > k^i*S_B + k^i - 1
    for i, d in needed_sw:
        while d < -(k ** i) * S_A:
            S_A += 1
        while d > (k ** i) * (S_B + 1) - 1:
            S_B += 1

    sw_coords: list[tuple[int, int]] = []
    for i in range(t):
        for s in range(-(k ** i) * S_A, (k ** i) * (S_B + 1)):
            sw_coords.append((i, s))
    sw_coord_idx = {c: idx for idx, c in enumerate(sw_coords)}

    # Precompute base-k state of mod_dfao_l0 for small n up to needed threshold
    N_sw = max(N_thresh, S_A + 1)
    sw_pre_len = max(pre_len, K * N_sw + (k ** t) * (S_B + 2) + 16)
    if sw_pre_len > len(direct_seq):
        direct_seq = spec.eval_prefix(sw_pre_len)
    mod_states_pre = [mod_dfao_l0.init_state] * sw_pre_len
    for n in range(1, sw_pre_len):
        mod_states_pre[n] = mod_dfao_l0.transitions[mod_states_pre[n // k]][n % k]

    # Precompute t-digit transition table delta_K_table[st][r_prime] for 0 <= r_prime < K
    delta_K_table = [[0] * K for _ in range(mod_dfao_l0.n_states)]
    for st in range(mod_dfao_l0.n_states):
        for rp in range(K):
            cur = st
            # MSB-first t digits of rp
            digs = []
            x = rp
            for _ in range(t):
                digs.append(x % k)
                x //= k
            for dg in reversed(digs):
                cur = mod_dfao_l0.transitions[cur][dg]
            delta_K_table[st][rp] = cur

    def make_sw_tuple(n: int) -> tuple[int, ...]:
        return tuple(mod_states_pre[(k ** i) * n + s] for (i, s) in sw_coords)

    def step_sw_tuple(tup: tuple[int, ...], r: int) -> tuple[int, ...]:
        nxt = [0] * len(sw_coords)
        for idx, (i, s) in enumerate(sw_coords):
            q_sh, rp = divmod((k ** i) * r + s, K)
            prev_st = tup[sw_coord_idx[(i, q_sh)]]
            nxt[idx] = delta_K_table[prev_st][rp]
        return tuple(nxt)

    # Product K-DFAO states:
    #   - If n < N_sw: ('init', n)
    #   - If n >= N_sw: ('win', sw_tuple)  (here n >= N_thresh automatically since N_sw >= N_thresh!)
    prod_state_to_id: dict[tuple, int] = {}
    prod_states: list[tuple] = []
    prod_trans: list[list[int]] = []

    def get_prod_id(st: tuple) -> int:
        sid = prod_state_to_id.get(st)
        if sid is None:
            sid = len(prod_states)
            prod_state_to_id[st] = sid
            prod_states.append(st)
            prod_trans.append([-1] * K)
        return sid

    p_init = get_prod_id(("init", 0))
    dq_p = deque([p_init])
    while dq_p:
        sid = dq_p.popleft()
        st = prod_states[sid]
        for r in range(K):
            if st[0] == "init":
                nk = K * st[1] + r
                if nk < N_sw:
                    nst = ("init", nk)
                else:
                    nst = ("win", make_sw_tuple(nk))
            else:
                nst = ("win", step_sw_tuple(st[1], r))
            nsid = get_prod_id(nst)
            prod_trans[sid][r] = nsid
            if prod_trans[nsid][0] == -1:
                dq_p.append(nsid)

    n_prod = len(prod_states)
    # Step 5: Assemble exact block-monomial matrix M_r(q_idx) for every state q_idx and digit r in 0..K-1
    block_mats: list[list[list[list[Fraction]]]] = [
        [[] for _ in range(K)] for _ in range(n_prod)
    ]

    for q_idx, pst in enumerate(prod_states):
        if pst[0] == "init":
            n_val = pst[1]
            for r in range(K):
                # U(K*n_val + r) is a fixed vector expressed via constant column 1!
                mat = [[Fraction(0)] * d_fib for _ in range(d_fib)]
                for row_i, (i_sc, s_off) in enumerate(fib_coords):
                    idx_val = (k ** i_sc) * (K * n_val + r) + s_off
                    val = 0 if idx_val < 0 else direct_seq[idx_val]
                    mat[row_i][d_fib - 1] = Fraction(val)
                mat[d_fib - 1][d_fib - 1] = Fraction(1)
                block_mats[q_idx][r] = mat
        else:
            sw_tup = pst[1]

            def switch_oracle(rem_i: int, d_sh: int, _tup=sw_tup) -> int:
                ms = _tup[sw_coord_idx[(rem_i, d_sh)]]
                return mod_dfao_l0.outputs[ms]

            for r in range(K):
                mat = [[Fraction(0)] * d_fib for _ in range(d_fib)]
                for row_i, (i_sc, s_off) in enumerate(fib_coords):
                    row_vec = expand_symbolically(
                        i_sc + t, (k ** i_sc) * r + s_off, fib_idx, d_fib, switch_oracle
                    )
                    if row_vec is None:
                        raise RuntimeError("Unexpected symbolic closure failure")
                    mat[row_i] = row_vec
                mat[d_fib - 1][d_fib - 1] = Fraction(1)
                block_mats[q_idx][r] = mat

    # Output coordinate v_fib reads (0, 0) in fib_coords, and u_fib is U(0)
    v_fib = [Fraction(0)] * d_fib
    v_fib[fib_idx[(0, 0)]] = Fraction(1)
    u_fib = [Fraction(0)] * d_fib
    for row_i, (i_sc, s_off) in enumerate(fib_coords):
        val = 0 if s_off < 0 else direct_seq[s_off]
        u_fib[row_i] = Fraction(val)
    u_fib[d_fib - 1] = Fraction(1)

    # Step 6: Sparse Krylov minimization in base K
    rep_K = _minimize_sparse_block_monomial(
        k=K,
        n_states=n_prod,
        d_fib=d_fib,
        init_state=p_init,
        trans=prod_trans,
        block_mats=block_mats,
        v_fib=v_fib,
        u_fib=u_fib,
    )

    # Step 7: Unfold base K -> base k if t > 1
    if t > 1 and unfold:
        rep_final = rep_K.unfold_to_base(k, t)
    else:
        rep_final = rep_K

    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    # Verify against direct_seq
    mismatches = 0
    if verify_length > 0:
        check_len = min(verify_length, len(direct_seq))
        got = rep_final.eval_prefix(check_len)
        mismatches = sum(1 for a, b in zip(got, direct_seq[:check_len]) if a != b)
        if mismatches != 0:
            raise AssertionError(
                f"Meta-regular verification failed for {spec.name}: {mismatches} mismatches on [0, {check_len})"
            )

    stats = {
        "name": spec.name,
        "k": k,
        "t": t,
        "K": K,
        "modulus": spec.m,
        "M": spec.M,
        "N": spec.N,
        "C_minus": C_minus,
        "C_plus": C_plus,
        "mod_msb_states": mod_dfao.n_states,
        "prod_K_states": n_prod,
        "d_fib": d_fib,
        "raw_tensor_dim": n_prod * d_fib,
        "rank_K": rep_K.d,
        "rank_k": rep_final.d,
        "verify_length": min(verify_length, len(direct_seq)),
        "mismatches": mismatches,
        "compile_ms": round(elapsed_ms, 3),
    }
    rep_final.metadata.update(stats)
    return rep_final, stats


def _eval_switch_ast(node, seq_name: str, m: int, switch_r: int) -> int:
    """Evaluate a pure switch-dependent AST at a(n) % m == switch_r."""
    import ast

    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return int(node.value)
    if isinstance(node, ast.UnaryOp):
        v = _eval_switch_ast(node.operand, seq_name, m, switch_r)
        if isinstance(node.op, ast.USub):
            return -v
        if isinstance(node.op, ast.UAdd):
            return +v
        if isinstance(node.op, ast.Not):
            return int(not v)
    if isinstance(node, ast.BinOp):
        if (
            isinstance(node.op, ast.Mod)
            and isinstance(node.left, ast.Call)
            and isinstance(node.left.func, ast.Name)
            and node.left.func.id == seq_name
        ):
            return switch_r
        l = _eval_switch_ast(node.left, seq_name, m, switch_r)
        r = _eval_switch_ast(node.right, seq_name, m, switch_r)
        if isinstance(node.op, ast.Add):
            return l + r
        if isinstance(node.op, ast.Sub):
            return l - r
        if isinstance(node.op, ast.Mult):
            return l * r
        if isinstance(node.op, ast.FloorDiv):
            return l // r
        if isinstance(node.op, ast.Mod):
            return l % r
        if isinstance(node.op, ast.BitXor):
            return l ^ r
    if isinstance(node, ast.Compare) and len(node.ops) == 1:
        l = _eval_switch_ast(node.left, seq_name, m, switch_r)
        r = _eval_switch_ast(node.comparators[0], seq_name, m, switch_r)
        op = node.ops[0]
        if isinstance(op, ast.Eq):
            return int(l == r)
        if isinstance(op, ast.NotEq):
            return int(l != r)
        if isinstance(op, ast.Lt):
            return int(l < r)
        if isinstance(op, ast.LtE):
            return int(l <= r)
        if isinstance(op, ast.Gt):
            return int(l > r)
        if isinstance(op, ast.GtE):
            return int(l >= r)
    if isinstance(node, ast.IfExp):
        return _eval_switch_ast(
            node.body if _eval_switch_ast(node.test, seq_name, m, switch_r) else node.orelse,
            seq_name,
            m,
            switch_r,
        )
    raise ValueError(f"Cannot evaluate switch AST node: {node}")


def compile_external_switch_stern(
    switch_dfao: DFAO,
    c0: int = 1,
    d0: int = 0,
    c1: int = 1,
    d1: int = 1,
    branch_map: Callable[[int], tuple[int, int, int, int, int, int]] | None = None,
    init: tuple[int, int] = (0, 1),
    verify_length: int = 4096,
) -> tuple[LinearRepresentation, dict]:
    """
    Compile an externally switched base-k=2 linear recurrence driven by `switch_dfao`:
      a(2n)   = alpha_0(b(n))*a(n) + beta_0(b(n))*a(n + off_0(b(n))) + e_0(b(n))
      a(2n+1) = alpha_1(b(n))*a(n) + beta_1(b(n))*a(n + off_1(b(n))) + e_1(b(n))
    Default is the automatic-switch Stern family:
      a(2n) = a(n), a(2n+1) = c0*a(n) + c1*a(n + b(n)) + e(b(n))
    or custom `branch_map(r) -> (a0, b0, off0, a1, b1, off1, e0, e1)`.
    """
    sw = switch_dfao.ensure_leading_zero_loop()
    assert sw.q == 2, "External switch helper targets base k=2"
    if branch_map is None:
        def default_map(r: int):
            return (1, 0, 0, 0, c0, c1, r, 0, 0)  # placeholder
        # Simple Stern switch: a(2n)=a(n), a(2n+1)=a(n) + c1*a(n + d1*r)
        def bmap(r: int):
            return (1, 0, 0, 0, 1, c1, d0 + d1 * r, 0, 0)
    else:
        bmap = branch_map  # type: ignore[assignment]

    # Compute M, N from bmap over outputs
    out_vals = sorted(set(sw.outputs))
    offs = [0]
    for r in out_vals:
        tup = bmap(r)
        offs.append(tup[2])
        offs.append(tup[6])
    M = max(0, -min(offs))
    N = max(0, max(offs))
    C_minus = 2 * M
    C_plus = 2 * N
    # Use window [-C_minus, C_plus] plus 1
    fib_s = list(range(-C_minus, C_plus + 1))
    fib_idx = {s: idx for idx, s in enumerate(fib_s)}
    d_fib = len(fib_s) + 1

    # Need switch state at n + q for q in [floor(-C_minus/2), floor((1 + C_plus)/2)] -> just track window of sw states!
    S_A = max(1, (C_minus + 1) // 2 + 1)
    S_B = max(1, (1 + C_plus) // 2 + 1)
    sw_s = list(range(-S_A, S_B + 1))
    sw_idx = {s: idx for idx, s in enumerate(sw_s)}

    N_thresh = max(1, C_minus, S_A + 1)
    pre_len = max(verify_length, 4 * N_thresh + C_plus + 16)
    b_pre = sw.eval_prefix(pre_len)
    sw_pre = [sw.init_state] * pre_len
    for n in range(1, pre_len):
        sw_pre[n] = sw.transitions[sw_pre[n // 2]][n % 2]

    direct = [0] * pre_len
    direct[0], direct[1] = init[0], init[1]
    for n in range(1, pre_len // 2):
        tup = bmap(b_pre[n])
        a0, b0, o0, e0, a1, b1, o1, e1 = tup[:8]
        if 2 * n < pre_len:
            direct[2 * n] = a0 * direct[n] + b0 * direct[n + o0] + e0
        if 2 * n + 1 < pre_len:
            direct[2 * n + 1] = a1 * direct[n] + b1 * direct[n + o1] + e1

    prod_to_id: dict[tuple, int] = {}
    prod_states: list[tuple] = []
    prod_trans: list[list[int]] = []

    def get_pid(st: tuple) -> int:
        sid = prod_to_id.get(st)
        if sid is None:
            sid = len(prod_states)
            prod_to_id[st] = sid
            prod_states.append(st)
            prod_trans.append([-1, -1])
        return sid

    p_init = get_pid(("init", 0))
    dq = deque([p_init])
    while dq:
        sid = dq.popleft()
        st = prod_states[sid]
        for r in (0, 1):
            if st[0] == "init":
                nk = 2 * st[1] + r
                if nk < N_thresh:
                    nst = ("init", nk)
                else:
                    nst = ("win", tuple(sw_pre[nk + s] for s in sw_s))
            else:
                tup = st[1]
                ntup = tuple(sw.transitions[tup[sw_idx[(r + s) // 2]]][(r + s) & 1] for s in sw_s)
                nst = ("win", ntup)
            nsid = get_pid(nst)
            prod_trans[sid][r] = nsid
            if prod_trans[nsid][0] == -1:
                dq.append(nsid)

    n_prod = len(prod_states)
    block_mats = [[[] for _ in range(2)] for _ in range(n_prod)]
    for q_idx, pst in enumerate(prod_states):
        if pst[0] == "init":
            nv = pst[1]
            for r in (0, 1):
                mat = [[Fraction(0)] * d_fib for _ in range(d_fib)]
                for ri, s in enumerate(fib_s):
                    idx_v = 2 * nv + r + s
                    mat[ri][d_fib - 1] = Fraction(0 if idx_v < 0 else direct[idx_v])
                mat[d_fib - 1][d_fib - 1] = Fraction(1)
                block_mats[q_idx][r] = mat
        else:
            stup = pst[1]
            for r in (0, 1):
                mat = [[Fraction(0)] * d_fib for _ in range(d_fib)]
                for ri, s in enumerate(fib_s):
                    q_sh, rem = divmod(r + s, 2)
                    bval = sw.outputs[stup[sw_idx[q_sh]]]
                    a0, b0, o0, e0, a1, b1, o1, e1 = bmap(bval)[:8]
                    if rem == 0:
                        mat[ri][fib_idx[q_sh]] += Fraction(a0)
                        mat[ri][fib_idx[q_sh + o0]] += Fraction(b0)
                        mat[ri][d_fib - 1] += Fraction(e0)
                    else:
                        mat[ri][fib_idx[q_sh]] += Fraction(a1)
                        mat[ri][fib_idx[q_sh + o1]] += Fraction(b1)
                        mat[ri][d_fib - 1] += Fraction(e1)
                mat[d_fib - 1][d_fib - 1] = Fraction(1)
                block_mats[q_idx][r] = mat

    v_fib = [Fraction(0)] * d_fib
    v_fib[fib_idx[0]] = Fraction(1)
    u_fib = [Fraction(0)] * d_fib
    for ri, s in enumerate(fib_s):
        u_fib[ri] = Fraction(0 if s < 0 else direct[s])
    u_fib[d_fib - 1] = Fraction(1)

    rep = _minimize_sparse_block_monomial(
        k=2, n_states=n_prod, d_fib=d_fib, init_state=p_init,
        trans=prod_trans, block_mats=block_mats, v_fib=v_fib, u_fib=u_fib,
    )
    got = rep.eval_prefix(verify_length)
    mismatches = sum(1 for x, y in zip(got, direct[:verify_length]) if x != y)
    assert mismatches == 0, f"External switch verification failed: {mismatches} mismatches"
    return rep, {
        "mod_states": sw.n_states,
        "prod_states": n_prod,
        "d_fib": d_fib,
        "raw_dim": n_prod * d_fib,
        "rank": rep.d,
        "mismatches": mismatches,
    }


# ---------------------------------------------------------------------------
# Empirical k-kernel RREF discovery for black-box integer sequences (e.g. rho_ab)
# ---------------------------------------------------------------------------
class _ModRowSpace:
    def __init__(self, p: int):
        self.p = p
        self.pivots: dict[int, list[int]] = {}
        self.pivot_cols: list[int] = []

    def add_vector(self, vec: Sequence[int]) -> bool:
        p = self.p
        row = [x % p for x in vec]
        for col in self.pivot_cols:
            fac = row[col]
            if fac:
                prow = self.pivots[col]
                for i in range(col, len(row)):
                    if prow[i]:
                        row[i] = (row[i] - fac * prow[i]) % p
        for i, val in enumerate(row):
            if val:
                inv = pow(val, p - 2, p)
                for j in range(i, len(row)):
                    if row[j]:
                        row[j] = (row[j] * inv) % p
                self.pivots[i] = row
                self.pivot_cols.append(i)
                return True
        return False


def discover_linear_rep_from_prefix(
    seq: Sequence[int],
    k: int = 2,
    max_depth: int = 8,
    window: int = 64,
    max_rank: int = 50,
    verify_all: bool = True,
) -> LinearRepresentation | None:
    """
    Empirical dual-prime k-kernel rank screening + exact Fraction RREF linear
    representation extraction (in MSB-first format) from a finite prefix `seq`.
    """
    N = len(seq)
    eff_depth = max_depth
    while eff_depth > 0 and (k ** eff_depth) * window > N:
        eff_depth -= 1

    rs1 = _ModRowSpace(1000000007)
    rs2 = _ModRowSpace(1000000009)

    def slice_vec(e: int, j: int) -> list[int]:
        step = k ** e
        return [seq[step * n + j] for n in range(window)]

    basis = []
    v0 = slice_vec(0, 0)
    in1 = rs1.add_vector(v0)
    in2 = rs2.add_vector(v0)
    if in1 or in2:
        basis.append((0, 0))
    layer = [(0, 0)] if basis else []
    closed = len(basis) == 0

    for _depth in range(1, eff_depth + 1):
        if not layer:
            closed = True
            break
        nxt_layer = []
        for e, j in layer:
            step = k ** e
            for r in range(k):
                ne, nj = e + 1, step * r + j
                vec = slice_vec(ne, nj)
                in1 = rs1.add_vector(vec)
                in2 = rs2.add_vector(vec)
                if in1 or in2:
                    basis.append((ne, nj))
                    nxt_layer.append((ne, nj))
                    if len(basis) > max_rank:
                        return None
        if len(basis) > max_rank:
            return None
        if not nxt_layer:
            closed = True
            break
        layer = nxt_layer

    if not closed or not basis:
        return None

    # Exact Fraction solve for B(kn + r) = A_r B(n) -> transpose gives MSB rep!
    d = len(basis)
    max_step = max(k ** e for (e, _j) in basis)
    max_j = max(j for (_e, j) in basis)
    sample_limit = min(window, (N - 1 - max_j) // (k * max_step) - 1)
    if sample_limit < d:
        return None
    B_cols = [[Fraction(seq[(k ** e) * n + j]) for (e, j) in basis] for n in range(sample_limit)]
    # Solve in transposed form: rows of B_cols are sample points n=0..sample_limit-1
    # Find d linearly independent rows of B_cols
    piv_rows = []
    echelon: list[tuple[int, list[Fraction]]] = []
    for n in range(sample_limit):
        row = list(B_cols[n])
        for pc, erow in echelon:
            fac = row[pc]
            if fac != 0:
                row = [row[c] - fac * erow[c] for c in range(d)]
        pc = next((c for c in range(d) if row[c] != 0), None)
        if pc is not None:
            inv = Fraction(1) / row[pc]
            echelon.append((pc, [x * inv for x in row]))
            piv_rows.append(n)
            if len(piv_rows) == d:
                break
    if len(piv_rows) < d:
        return None

    # Invert P_mat (d x d) with rows B_cols[n] for n in piv_rows
    aug = [list(B_cols[n]) + [Fraction(1 if i == j else 0) for j in range(d)] for i, n in enumerate(piv_rows)]
    for col in range(d):
        piv = next((r for r in range(col, d) if aug[r][col] != 0), None)
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = Fraction(1) / aug[col][col]
        aug[col] = [x * inv for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * d)]
    Pinv = [row[d:] for row in aug]

    A_mats = []
    for r in range(k):
        # Solve B(k*n + r) = A_r B(n)  =>  B_shifted[n] = B(k*n + r) = (A_r * B_cols[n])^T
        # So P_mat * A_r^T = [B(k*n + r)^T for n in piv_rows]
        RHS = [[Fraction(seq[(k ** e) * (k * n + r) + j]) for (e, j) in basis] for n in piv_rows]
        # A_r^T = Pinv * RHS
        AT = [
            [sum(Pinv[i][p] * RHS[p][j] for p in range(d)) for j in range(d)]
            for i in range(d)
        ]
        A_mats.append(_transpose_mat(AT))

    v_msb = list(B_cols[0])
    u_msb = [Fraction(1)] + [Fraction(0)] * (d - 1)
    rep = LinearRepresentation(k=k, d=d, v=v_msb, matrices=[_transpose_mat(A) for A in A_mats], u=u_msb)
    if verify_all:
        got = rep.eval_prefix(len(seq))
        if any(got[i] != seq[i] for i in range(len(seq))):
            return None
    return rep.minimize()
