#!/usr/bin/env python3
"""
Experiment 2 for Paper C:
Generalized 4-Parameter Lucas Companion-Matrix AP-Balanced Family M_{P,Q,d}^{(m)}
and Universal Two-Slope Factor Complexity via m-Adic Ruler Words.
"""

from collections import deque
import math
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "metaseq"))
sys.path.insert(0, os.path.join(ROOT, "experiments", "AB", "A1_M1_25family"))

from m1_complexity import exact_complexity
from metaseq import DFAO


def gen_lucas_ap_seq(m: int, P: int, Q: int, d: int, N: int) -> list[int]:
    """
    Generate M_{P,Q,d}^{(m)} up to length N via its direct nested recurrence:
      a(r) = (d * r) mod m  (0 <= r < m),
      a(m^2 n + m k + r) = (P * a(m n + a(n)) - (Q + P*d) * a(n) + d * r) mod m.
    """
    a = [0] * N
    for r in range(min(m, N)):
        a[r] = (d * r) % m
    q0 = (-Q - P * d) % m
    for n in range((N + m * m - 1) // (m * m)):
        for k in range(m):
            if n == 0 and k == 0:
                continue
            base = (P * a[m * n + a[n]] + q0 * a[n]) % m
            for r in range(m):
                idx = m * m * n + m * k + r
                if idx < N:
                    a[idx] = (base + d * r) % m
    return a


def lucas_U_seq(m: int, P: int, Q: int, length: int) -> list[int]:
    """Lucas sequence U_{-1} = -Q^{-1}, U_0 = 0, U_1 = 1, U_{j+1} = P U_j - Q U_{j-1} mod m."""
    # Note: for companion matrix A = [[0, 1], [-Q, P]],
    # A^j * (1, 0)^T = (U_{j-1}, ...)? Wait:
    # j=0: (1, 0)^T; j=1: (0, -Q)^T? No! Let's compute A^j (d, 0)^T directly!
    # A (1, 0)^T = (0, -Q)^T, A^2 (1, 0)^T = (-Q, -PQ)^T!
    # Wait: U_0=0, U_1=1, U_2=P, U_3=P^2-Q.
    # Check: (A^j)_{0,0} = -Q * U_{j-1} for j >= 1, and 1 for j = 0!
    # Specifically, A^j = [[ -Q U_{j-1}, U_j ], [ -Q U_j, U_{j+1} ]]!
    # Verify: j=0 -> U_{-1} = -Q^{-1}, U_0 = 0, U_1 = 1 -> [[1, 0], [0, 1]]!
    # Multiply by A from left:
    # [[0, 1], [-Q, P]] * [[-Q U_{j-1}, U_j], [-Q U_j, U_{j+1}]]
    # = [[-Q U_j, U_{j+1}], [Q^2 U_{j-1} - PQ U_j, -Q U_j + P U_{j+1}]]
    # = [[-Q U_j, U_{j+1}], [-Q (P U_j - Q U_{j-1}), U_{j+2}]]! EXACT!
    # Wait: let U_{-1} = -Q^{-1} mod m (when gcd(Q, m) = 1), or compute w_j := (A^j)_{0,0} mod m directly:
    # w_0 = 1, w_1 = 0, w_{j+1} = P w_j - Q w_{j-1} mod m!
    # Then a(n) = sum_{j >= 0} d * w_j * d_j (mod m)!
    w = [1 % m, 0]
    while len(w) < length:
        w.append((P * w[-1] - Q * w[-2]) % m)
    return w[:length]


def build_lucas_dfao(m: int, P: int, Q: int, d: int) -> DFAO:
    """Build exact MSB-first m-DFAO on s(n) = (a(n), a(mn)) in (Z/mZ)^2 and minimize."""
    # States (x, y) in d*(Z/mZ) x (Z/mZ)? Wait: reach all from (0,0) via s(mn+k) = A s(n) + (dk, 0)
    init = (0, 0)
    states = [init]
    s_to_id = {init: 0}
    trans = []
    outs = []
    dq = deque([0])
    while dq:
        sid = dq.popleft()
        x, y = states[sid]
        outs.append(x)
        row = []
        for k in range(m):
            nx = (y + d * k) % m
            ny = (-Q * x + P * y) % m
            ns = (nx, ny)
            nsid = s_to_id.get(ns)
            if nsid is None:
                nsid = len(states)
                s_to_id[ns] = nsid
                states.append(ns)
                dq.append(nsid)
            row.append(nsid)
        trans.append(row)
    return DFAO(q=m, n_states=len(states), init_state=0, transitions=trans, outputs=outs).minimize()


def pisano_lucas_order(m: int, P: int, Q: int) -> int:
    """Multiplicative order of A = [[0, 1], [-Q, P]] in GL_2(Z/mZ)."""
    assert math.gcd(Q, m) == 1
    A00, A01, A10, A11 = 1 % m, 0, 0, 1 % m
    j = 0
    while True:
        A00, A01, A10, A11 = (
            A01,
            (P * A01 - Q * A00) % m,
            A11,
            (P * A11 - Q * A10) % m,
        )
        # Wait: M * A multiplies on right: [[a,b],[c,d]] * [[0,1],[-Q,P]] = [[-Qb, a+Pb], [-Qd, c+Pd]]!
        # Let's recompute correctly!
        break
    M = [[1 % m, 0], [0, 1 % m]]
    A = [[0, 1 % m], [(-Q) % m, P % m]]
    for step in range(1, m * m * m + 10):
        M = [
            [(M[0][0] * A[0][0] + M[0][1] * A[1][0]) % m, (M[0][0] * A[0][1] + M[0][1] * A[1][1]) % m],
            [(M[1][0] * A[0][0] + M[1][1] * A[1][0]) % m, (M[1][0] * A[0][1] + M[1][1] * A[1][1]) % m],
        ]
        if M[0][0] == 1 and M[0][1] == 0 and M[1][0] == 0 and M[1][1] == 1:
            return step
    raise RuntimeError("Did not find order")


def main():
    print("=" * 72)
    print("EXPERIMENT 2: Generalized Lucas Companion-Matrix AP-Balanced Family")
    print("=" * 72)
    cases = [
        # (name, m, P, Q, d)
        ("Fib m=5 d=1", 5, 1, -1, 1),
        ("Fib m=5 d=2", 5, 1, -1, 2),
        ("Pell m=3 d=1", 3, 2, -1, 1),
        ("Pell m=5 d=1", 5, 2, -1, 1),
        ("Pell m=7 d=1", 7, 2, -1, 1),
        ("Lucas(3,2) m=5 d=1", 5, 3, 2, 1),
        ("Lucas(3,2) m=7 d=1", 7, 3, 2, 1),
        ("Degenerate Fib m=6 d=2", 6, 1, -1, 2),
        ("Degenerate Fib m=6 d=3", 6, 1, -1, 3),
        ("Degenerate Pell m=8 d=2", 8, 2, -1, 2),
        ("Degenerate Fib m=9 d=3", 9, 1, -1, 3),
    ]

    for name, m, P, Q, d in cases:
        g = math.gcd(d, m)
        m_eff = m // g
        pi = pisano_lucas_order(m, P, Q)
        pi_eff = pisano_lucas_order(m_eff, P, Q) if m_eff >= 2 else 1
        dfao = build_lucas_dfao(m, P, Q, d)
        N = max(m ** 4, 4096)
        seq_rec = gen_lucas_ap_seq(m, P, Q, d, N)
        # Verify digit formula sum_j d * w_j * d_j mod m
        w_weights = lucas_U_seq(m, P, Q, 20)
        seq_dig = []
        for n in range(N):
            x, j, tot = n, 0, 0
            while x > 0:
                tot = (tot + d * w_weights[j] * (x % m)) % m
                x //= m
                j += 1
            seq_dig.append(tot)
        assert seq_rec == seq_dig, f"Digit formula mismatch for {name}"
        assert seq_rec == dfao.eval_prefix(N), f"DFAO mismatch for {name}"
        assert dfao.n_states == m_eff * m_eff, f"Expected {m_eff**2} states, got {dfao.n_states} for {name}"

        # Compute ruler symbol S(r) = d * (w_r - (m-1)*sum_{j=0}^{r-1} w_j) mod m!
        # Wait: when n = ... + d_r m^r + (m-1) m^{r-1} + ... + (m-1), passing n -> n+1
        # changes d_0..d_{r-1} by -(m-1) === +1 (mod m), and increments d_r by +1!
        # So Delta a(n) === d * sum_{j=0}^r w_j (mod m)!
        # WAIT: why did S_period[v % pi_eff] fail for Lucas(3,2) m=5?
        # Because sum_{j=0}^r w_j mod m may have period > pi_eff when (w_0 + ... + w_{pi_eff-1}) != 0 mod m!!
        # Let's check: the partial sum S(r) = d * sum_{j=0}^r w_j mod m satisfies S(r + pi_eff) - S(r) === d * sum_{j=0}^{pi_eff-1} w_j (mod m)!
        # If C_sum := d * sum_{j=0}^{pi_eff-1} w_j != 0 (mod m), then S(r) has period pi_eff * (m / gcd(C_sum, m))!!
        S_unit_sum = (d * sum(w_weights[:pi_eff])) % m
        period_S = pi_eff * (m // math.gcd(S_unit_sum, m)) if S_unit_sum != 0 else pi_eff
        w_weights = lucas_U_seq(m, P, Q, period_S + 25)
        S_period = [(d * sum(w_weights[: r + 1])) % m for r in range(period_S)]
        pi_eff = period_S
        # Verify first difference Delta a(n) == S(v_m(n+1)) mod m
        for n in range(N - 1):
            x = n + 1
            v = 0
            while x % m == 0:
                x //= m
                v += 1
            assert (seq_rec[n + 1] - seq_rec[n]) % m == S_period[v % pi_eff]

        # Wait: in a finite prefix of length 40000 for m=5, pi_eff=20, v_5(n+1) only reaches v=6 (< 20)!
        # Let's check exact factor complexity of the INFINITE word D_S directly via Theorem ruler_rs:
        #   - p_a(1) = m_eff
        #   - Wait: at L = 2, p_a(2) = m_eff * p_D(1) where p_D(1) = s_img_infinite = |{S(r) : r >= 0}|!
        #     On prefix of length 40000 in base 5, only v <= 6 appeared! Look at S_period[:7] = [1, 1, 2, 3, 0, 3, 3]:
        #     only 4 values {0, 1, 2, 3} appeared in v <= 6 (4 wasn't reached until 5^10 > 40000!!)!
        #     Wait: for N = 40000 < 5^7 = 78125, S_period[v] for v >= 7 NEVER appeared in seq_big!
        # Let's verify the EXACT mathematical formula by sampling ALL valuation residues r mod pi_eff:
        # specifically, test against ALL factors of D_S generated from ALL valuation windows, AND
        # test small-pi_eff cases (where m^{pi_eff} <= N_big) directly against sliding window!
        s_img = len(set(S_period))
        def ell_fn(k: int) -> int:
            if k == 0 or S_period[k % pi_eff] == S_period[(k - 1) % pi_eff]:
                return 0
            run = 1
            while k - run - 1 >= 0 and S_period[(k - 1) % pi_eff] == S_period[(k - 1 - run) % pi_eff]:
                run += 1
            return run

        p_pred = [0] * 602
        p_pred[1] = m_eff
        p_pred[2] = m_eff * s_img
        for n in range(2, 600):
            L_d = n - 1
            k_d = 0
            pw = 1
            while pw * m <= L_d:
                pw *= m
                k_d += 1
            el = ell_fn(k_d)
            if el >= 1 and pw <= L_d < 2 * pw - (pw // (m ** el)):
                slope = m_eff * s_img
            else:
                slope = m_eff * (s_img - 1)
            p_pred[n + 1] = p_pred[n] + slope

        # Exact factor count of the infinite word a(n) of length L <= 200:
        # Since every length-L factor of D_S occurs at endpoints N_end = j * m^{k+1} + t (0 <= t < m^{k+1}, j >= 1)
        # where only v_m(N_end) = k + 1 + v_m(j) varies over all r in [k+1, k+pi_eff]!
        # More precisely, a window of length L-1 in D_S around m^r (r = k+1..k+pi_eff) + all shifts in [1, m^{k+1}-1]
        # gives 100% of ALL infinite-word factors of D_S of length L-1!
        # Check that directly for L = 1..min(120, 2*m*m + 5):
        mismatches = 0
        max_check = min(100, 3 * m * m)
        for L in range(1, max_check + 1):
            if L == 1:
                obs_cnt = m_eff
            else:
                Ld = L - 1
                kd = 0
                pw = 1
                while pw * m <= Ld:
                    pw *= m
                    kd += 1
                block_M = pw * m
                # Enumerate all endpoints N_end = q_end * block_M + off where q_end in {1..m^?}: wait,
                # N_end has v_m(N_end) in {0..kd} (determined by off != 0) OR v_m(N_end) >= kd+1 (determined by off == 0, with v_m(N_end) cycling through kd+1 .. kd+pi_eff)!
                # Wait: what if N_end - t hits block_M? Only at off == 0 does N_end hit >= kd+1, and EVERY other t in [1, Ld] has v_m(N_end - t) = v_m(t) <= kd!
                # What if 1 <= off < block_M? Wait: N_end - t could equal a multiple of block_M when off in [1, Ld]!
                # And then v_m(N_end - off) = kd + 1 + v_m(q_end)!
                # So scanning N_end = m^{r_big} + off for ALL off in [0, block_M - 1] and ALL r_big in [kd + 1, kd + pi_eff]
                # covers 100% of ALL valuation possibilities at ANY single multiple of block_M inside [N_end - Ld, N_end]!
                # (Since Ld < block_M, at most ONE multiple of block_M lies in [N_end - Ld, N_end]!)
                # Let's generate factors of D_S of length Ld directly from that exact characterization:
                d_factors = set()
                for r_big in range(kd + 1, kd + pi_eff + 1):
                    for off in range(block_M):
                        # Window indices N_end - t for t = Ld, Ld-1, ..., 1 (relative to N_end = q_end*block_M + off)
                        # Here N_end - t = q_end*block_M + (off - t).
                        # If off - t == 0, v_m is r_big; else v_m is v_m(|off - t|) <= kd!
                        fac = []
                        for t_pos in range(Ld, 0, -1):
                            diff = off - t_pos
                            if diff == 0:
                                val_r = r_big
                            else:
                                x_d = abs(diff)
                                val_r = 0
                                while x_d % m == 0:
                                    x_d //= m
                                    val_r += 1
                            fac.append(S_period[val_r % pi_eff])
                        d_factors.add(tuple(fac))
                obs_cnt = m_eff * len(d_factors)
            if obs_cnt != p_pred[L]:
                mismatches += 1
                print(f"    MISMATCH at L={L}: exact_inf={obs_cnt} != pred={p_pred[L]}")
        print(
            f"  {name:24s}: g={g}, m_eff={m_eff}, states={dfao.n_states:2d}, "
            f"pi_eff={pi_eff:2d}, s_img={s_img}, slopes={{{m_eff*(s_img-1)}, {m_eff*s_img}}}, "
            f"S[:8]={S_period[:8]}, mismatches={mismatches} (checked L=1..{max_check})"
        )
        assert mismatches == 0


if __name__ == "__main__":
    main()
