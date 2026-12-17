"""
Core utilities for k-regularity and k-automaticity screening,
exact Fraction RREF linear representation extraction, and growth analysis.
Uses Python 3 stdlib only.
"""

from collections import deque
from fractions import Fraction
import math

P1 = 1000000007
P2 = 1000000009


class ModRowSpace:
    """Incremental Gaussian elimination mod p."""
    def __init__(self, p: int):
        self.p = p
        self.pivots = {}  # col -> normalized row (dict or list)
        self.pivot_cols = []  # ordered list of pivot columns

    def add_vector(self, vec) -> bool:
        """Returns True if vec is linearly independent of current basis (and inserts it)."""
        p = self.p
        row = [x % p for x in vec]
        for col in self.pivot_cols:
            factor = row[col]
            if factor:
                prow = self.pivots[col]
                for i in range(col, len(row)):
                    if prow[i]:
                        row[i] = (row[i] - factor * prow[i]) % p
        # find first nonzero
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

    @property
    def rank(self) -> int:
        return len(self.pivot_cols)


def k_kernel_rank_profile(seq, k: int = 2, max_depth: int = 6, window: int = 64, max_rank: int = 40):
    """
    BFS exploration of the k-kernel of `seq` up to depth `max_depth`.
    Uses two distinct large primes P1, P2 to avoid hash/mod collisions.
    Returns dict with:
      - closed: bool (True if BFS queue emptied before hitting max_depth or max_rank)
      - rank: int (final rank)
      - rank_by_depth: list[int] (rank after each depth 0, 1, ...)
      - basis_indices: list[(e, j)] representing seq(k^e * n + j)
      - hit_max_rank: bool
    """
    N = len(seq)
    # Effective max depth supported by N and window
    eff_max_depth = max_depth
    while eff_max_depth > 0 and (k ** eff_max_depth) * window > N:
        eff_max_depth -= 1

    rs1 = ModRowSpace(P1)
    rs2 = ModRowSpace(P2)

    def slice_vec(e, j):
        step = k ** e
        return [seq[step * n + j] for n in range(window)]

    basis = []
    rank_by_depth = []

    v0 = slice_vec(0, 0)
    in1 = rs1.add_vector(v0)
    in2 = rs2.add_vector(v0)
    if in1 or in2:
        basis.append((0, 0))
    rank_by_depth.append(len(basis))

    current_layer = [(0, 0)] if basis else []
    closed = (len(basis) == 0)
    hit_max_rank = False

    for depth in range(1, eff_max_depth + 1):
        if not current_layer:
            closed = True
            break
        next_layer = []
        for (e, j) in current_layer:
            step = k ** e
            for r in range(k):
                # T_r of (e, j) is n -> seq(k^e*(k*n + r) + j) = seq(k^{e+1}*n + k^e*r + j)
                ne = e + 1
                nj = step * r + j
                vec = slice_vec(ne, nj)
                in1 = rs1.add_vector(vec)
                in2 = rs2.add_vector(vec)
                if in1 or in2:
                    basis.append((ne, nj))
                    next_layer.append((ne, nj))
                    if len(basis) > max_rank:
                        hit_max_rank = True
                        break
            if hit_max_rank:
                break
        rank_by_depth.append(len(basis))
        if hit_max_rank:
            break
        if not next_layer:
            closed = True
            break
        current_layer = next_layer

    return {
        "closed": closed,
        "rank": len(basis),
        "rank_by_depth": rank_by_depth,
        "basis_indices": basis,
        "hit_max_rank": hit_max_rank,
        "eff_max_depth": eff_max_depth,
    }


def k_automatic_kernel(seq, k: int = 2, max_depth: int = 8, window: int = 128, max_states: int = 100):
    """
    Checks if finite-valued `seq` has a finite k-kernel (i.e. is k-automatic).
    Returns dict with:
      - closed: bool
      - num_states: int
      - states_by_depth: list[int]
      - state_indices: list[(e, j)]
      - transitions: dict[state_id -> list[next_state_id for r in 0..k-1]]
      - outputs: list[seq value at n=0 for each state]
    """
    N = len(seq)
    eff_max_depth = max_depth
    while eff_max_depth > 0 and (k ** eff_max_depth) * window > N:
        eff_max_depth -= 1

    def slice_tuple(e, j):
        step = k ** e
        return tuple(seq[step * n + j] for n in range(window))

    seen = {}
    state_indices = []
    outputs = []
    transitions = {}

    t0 = slice_tuple(0, 0)
    seen[t0] = 0
    state_indices.append((0, 0))
    outputs.append(t0[0])

    current_layer = [0]
    states_by_depth = [1]
    closed = False
    hit_max = False

    for depth in range(1, eff_max_depth + 1):
        if not current_layer:
            closed = True
            break
        next_layer = []
        for sid in current_layer:
            e, j = state_indices[sid]
            step = k ** e
            trans = []
            for r in range(k):
                ne = e + 1
                nj = step * r + j
                tup = slice_tuple(ne, nj)
                if tup not in seen:
                    nsid = len(state_indices)
                    seen[tup] = nsid
                    state_indices.append((ne, nj))
                    outputs.append(tup[0])
                    next_layer.append(nsid)
                    trans.append(nsid)
                    if len(state_indices) > max_states:
                        hit_max = True
                        break
                else:
                    trans.append(seen[tup])
            if hit_max:
                break
            transitions[sid] = trans
        states_by_depth.append(len(state_indices))
        if hit_max:
            break
        if not next_layer:
            closed = True
            break
        current_layer = next_layer

    return {
        "closed": closed,
        "num_states": len(state_indices),
        "states_by_depth": states_by_depth,
        "state_indices": state_indices,
        "transitions": transitions,
        "outputs": outputs,
        "hit_max": hit_max,
    }


def verify_dfao(seq, k: int, transitions: dict, outputs: list, max_n: int = None) -> tuple:
    """
    Verify LSD-first DFAO (from k-kernel transitions) against seq.
    Note: state_indices[0] = (0,0) is a(n).
    T_r maps f(n) -> f(kn+r).
    So to evaluate a(n), read digits of n from LEAST significant to MOST significant:
    n = k*q + r => state = transitions[state][r], n = q, until n == 0, then output outputs[state]!
    Returns (ok: bool, first_mismatch: int or None).
    """
    if max_n is None:
        max_n = len(seq)
    max_n = min(max_n, len(seq))
    for n in range(max_n):
        st = 0
        m = n
        while m > 0:
            st = transitions[st][m % k]
            m //= k
        if outputs[st] != seq[n]:
            return False, n
    return True, None


def exact_linear_representation(seq, k: int, basis_indices: list, window: int = 256):
    """
    Given a candidate basis of k-kernel subsequences [(e_0, j_0), ..., (e_{d-1}, j_{d-1})],
    uses exact Fraction Gaussian elimination to find matrices A_0, ..., A_{k-1} (d x d)
    such that B(kn + r) = A_r B(n) for all n >= 0, where B(n)_i = seq(k^{e_i} n + j_i).
    Also returns the standard MSD linear representation (v, M_0..M_{k-1}, u) where:
      M_r = A_r^T, v = B(0)^T, u = e_0 (so a(n) = v M_{w_1} ... M_{w_L} u for n = (w_1...w_L)_k).
    """
    d = len(basis_indices)
    max_e = max(e for (e, j) in basis_indices)
    max_win = (len(seq) - 1) // (k ** (max_e + 1))
    window = min(window, max_win)
    if window < d + 4:
        return None
    # Build matrix X of shape (window x d) where X[n][i] = b_i(n)
    X = []
    for n in range(window):
        row = [Fraction(seq[(k ** e) * n + j]) for (e, j) in basis_indices]
        X.append(row)

    # Find d linearly independent rows of X to form an invertible d x d submatrix S
    # We do row reduction on X^T? Easier: incrementally pick rows of X that increase rank
    chosen_rows = []
    echelon = []  # list of (pivot_col, normalized_row)
    for n in range(window):
        r = list(X[n])
        for pcol, erow in echelon:
            fac = r[pcol]
            if fac != 0:
                for c in range(pcol, d):
                    r[c] -= fac * erow[c]
        # find pivot
        pcol = None
        for c in range(d):
            if r[c] != 0:
                pcol = c
                break
        if pcol is not None:
            inv = Fraction(1, 1) / r[pcol]
            r = [x * inv for x in r]
            echelon.append((pcol, r))
            chosen_rows.append(n)
            if len(chosen_rows) == d:
                break

    if len(chosen_rows) < d:
        return None  # basis not full rank on window

    # Invert the d x d matrix S where S[row_idx][i] = b_i(chosen_rows[row_idx])
    S = [[X[n][i] for i in range(d)] for n in chosen_rows]
    # Augment [S | I] and RREF
    aug = [S[i] + [Fraction(1 if i == j else 0) for j in range(d)] for i in range(d)]
    for col in range(d):
        piv = None
        for r in range(col, d):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        inv = Fraction(1, 1) / aug[col][col]
        aug[col] = [x * inv for x in aug[col]]
        for r in range(d):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                aug[r] = [aug[r][c] - fac * aug[col][c] for c in range(2 * d)]
    S_inv = [row[d:] for row in aug]

    # Now for each digit r in 0..k-1 and each basis element i in 0..d-1:
    # We want row i of A_r: c = (c_0, ..., c_{d-1}) such that
    # b_i(k*n + r) = sum_j c_j b_j(n), i.e., S * c^T = y^T => c^T = S_inv * y^T.
    A_mats = []
    for r in range(k):
        A_r = []
        for (e, j) in basis_indices:
            step = k ** (e + 1)
            off = (k ** e) * r + j
            y = [Fraction(seq[step * n + off]) for n in chosen_rows]
            c = [sum(S_inv[row][col] * y[col] for col in range(d)) for row in range(d)]
            # Verify on entire window using fast integer arithmetic
            L = 1
            for x in c:
                L = math.lcm(L, x.denominator)
            c_int = [int(x * L) for x in c]
            for n in range(window):
                lhs = seq[step * n + off] * L
                rhs = 0
                for idx in range(d):
                    if c_int[idx]:
                        e_i, j_i = basis_indices[idx]
                        rhs += c_int[idx] * seq[(k ** e_i) * n + j_i]
                if lhs != rhs:
                    return None
            A_r.append(c)
        A_mats.append(A_r)

    # Convert to MSD form: M_r = A_r^T, v = B(0)^T, u = e_0
    B0 = [Fraction(seq[j]) for (e, j) in basis_indices]
    M_mats = [[[A_mats[r][j][i] for j in range(d)] for i in range(d)] for r in range(k)]
    u = [Fraction(1 if i == 0 else 0) for i in range(d)]
    return {
        "d": d,
        "basis_indices": basis_indices,
        "A": A_mats,  # B(kn+r) = A[r] B(n)
        "B0": B0,
        "M": M_mats,  # a(n) = v M_{w_1} ... M_{w_L} u
        "v": B0,
        "u": u,
    }


def verify_linear_rep(seq, k: int, rep: dict, max_n: int = None):
    """
    Verify B(kn+r) = A[r] B(n) (hence a(n) = v M_{w_1}...M_{w_L} u) for all n < max_n.
    Uses exact integer arithmetic if all entries are integers, else Fraction.
    Returns (ok: bool, first_mismatch: int or None).
    """
    if max_n is None:
        max_n = len(seq)
    max_n = min(max_n, len(seq))
    d = rep["d"]
    A = rep["A"]
    B0 = rep["B0"]

    # Clear row-wise common denominators so verification runs in pure Python int arithmetic!
    # Every B(n)_i = seq(k^{e_i} n + j_i) is an integer, so (L * A_r[i]) . B(q) must be divisible by L.
    if not all(x.denominator == 1 for x in B0):
        return False, 0
    B_vals = [None] * max_n
    B_vals[0] = [int(x) for x in B0]
    if B_vals[0][0] != seq[0]:
        return False, 0

    A_int = []
    A_den = []
    for r in range(k):
        Ar_int = []
        Ar_den = []
        for i in range(d):
            L = 1
            for j in range(d):
                L = math.lcm(L, A[r][i][j].denominator)
            Ar_den.append(L)
            Ar_int.append([int(A[r][i][j] * L) for j in range(d)])
        A_int.append(Ar_int)
        A_den.append(Ar_den)

    # Check B(0) = A[0] B(0)
    prev0 = B_vals[0]
    for i in range(d):
        s = sum(A_int[0][i][j] * prev0[j] for j in range(d))
        L = A_den[0][i]
        if s % L != 0 or s // L != prev0[i]:
            return False, 0

    for n in range(1, max_n):
        q, r = divmod(n, k)
        prev = B_vals[q]
        Ar_i = A_int[r]
        Ar_d = A_den[r]
        cur = [0] * d
        for i in range(d):
            row = Ar_i[i]
            s = 0
            for j in range(d):
                if row[j]:
                    s += row[j] * prev[j]
            L = Ar_d[i]
            if L == 1:
                cur[i] = s
            else:
                if s % L != 0:
                    return False, n
                cur[i] = s // L
        B_vals[n] = cur
        if cur[0] != seq[n]:
            return False, n

    return True, None


def is_eventually_periodic(seq, tail_start: int = 200, max_period: int = 64) -> bool:
    """Quick check if seq is eventually periodic with small period."""
    N = len(seq)
    if N < tail_start + 3 * max_period:
        return False
    for p in range(1, max_period + 1):
        ok = True
        for i in range(tail_start, min(N - p, tail_start + 4 * p + 50)):
            if seq[i] != seq[i + p]:
                ok = False
                break
        if ok:
            return True
    return False


def is_polynomial(seq, max_deg: int = 4, start: int = 10, check_len: int = 60) -> bool:
    """Check if seq[start:start+check_len] is a polynomial of degree <= max_deg."""
    arr = list(seq[start:start + check_len])
    for _ in range(max_deg + 1):
        if all(x == 0 for x in arr):
            return True
        arr = [arr[i + 1] - arr[i] for i in range(len(arr) - 1)]
    return all(x == 0 for x in arr)


def is_bounded(seq, start: int = 0) -> bool:
    """Heuristic boundedness check: max abs value in second half <= max abs value in first half."""
    N = len(seq)
    m1 = max(abs(x) for x in seq[start:N // 4])
    m2 = max(abs(x) for x in seq[N // 2:N])
    return m2 <= m1


def classical_stern(N: int):
    s = [0] * N
    if N > 1:
        s[1] = 1
    for n in range(1, N):
        if 2 * n < N:
            s[2 * n] = s[n]
        if 2 * n + 1 < N:
            s[2 * n + 1] = s[n] + s[n + 1]
    return s


def power_iteration_spectral_radius(M, iters: int = 200):
    """Estimate largest eigenvalue magnitude of a square real matrix M via power iteration."""
    d = len(M)
    v = [1.0 / d] * d
    for _ in range(iters):
        w = [sum(float(M[i][j]) * v[j] for j in range(d)) for i in range(d)]
        norm = math.sqrt(sum(x * x for x in w))
        if norm == 0:
            return 0.0
        v = [x / norm for x in w]
    w = [sum(float(M[i][j]) * v[j] for j in range(d)) for i in range(d)]
    return math.sqrt(sum(x * x for x in w))


def format_matrix(M) -> str:
    rows = []
    for row in M:
        rows.append("[" + ", ".join(str(x) for x in row) + "]")
    return "[" + "; ".join(rows) + "]"
