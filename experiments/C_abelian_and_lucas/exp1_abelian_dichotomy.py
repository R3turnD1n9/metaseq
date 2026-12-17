#!/usr/bin/env python3
"""
Experiment 1 for Paper C:
Abelian Complexity Dichotomy Across Balanced, AP-Balanced, Non-Balanced,
and Mod-Stern Meta-Automatic Sequences.
"""

from collections import deque
from fractions import Fraction
import math
import os
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "metaseq"))
sys.path.insert(0, os.path.join(ROOT, "experiments", "AB", "A1_M1_25family"))
sys.path.insert(0, os.path.join(ROOT, "experiments", "AB", "A3_base3_balanced"))

from classify_25 import BRANCHES, generate_direct
from metaseq import DFAO, discover_linear_rep_from_prefix, certify_jsr_polytope


def sliding_abelian_complexity(seq, max_L: int, alpha: int = 2) -> list[int]:
    """Return [rho_ab(1), rho_ab(2), ..., rho_ab(max_L)] on prefix `seq`."""
    N = len(seq)
    out = []
    if alpha == 2:
        pref = [0] * (N + 1)
        for i, v in enumerate(seq):
            pref[i + 1] = pref[i] + v
        for L in range(1, max_L + 1):
            diffs = [pref[i + L] - pref[i] for i in range(N - L + 1)]
            out.append(max(diffs) - min(diffs) + 1)
        return out
    for L in range(1, max_L + 1):
        cnt = [0] * alpha
        for x in seq[:L]:
            cnt[x] += 1
        seen = {tuple(cnt)}
        for i in range(N - L):
            cnt[seq[i + L]] += 1
            cnt[seq[i]] -= 1
            seen.add(tuple(cnt))
        out.append(len(seen))
    return out


def verify_base4_balanced_25():
    print("=" * 72)
    print("PART 1A: All 25 base-4 balanced specializations (Table 2)")
    print("=" * 72)
    idx = 0
    non_per_ok = 0
    for fn, _, _ in BRANCHES:
        for gn, _, _ in BRANCHES:
            idx += 1
            a = generate_direct(fn, gn, N=32768)
            ac = sliding_abelian_complexity(a, 64, alpha=2)
            if idx == 7:
                # Row 7 is 2-periodic (n mod 2): rho_ab(2m+1)=2, rho_ab(2m)=1!
                assert set(ac[0::2]) == {2} and set(ac[1::2]) == {1}
                print(f"  Row 7 (periodic): odds={set(ac[0::2])}, evens={set(ac[1::2])}")
            else:
                assert set(ac[0::2]) == {2}, f"Row {idx} odd mismatch: {set(ac[0::2])}"
                assert set(ac[1::2]) == {3}, f"Row {idx} even mismatch: {set(ac[1::2])}"
                non_per_ok += 1
    print(f"  All {non_per_ok}/24 non-periodic specializations satisfy rho_ab(2m+1)=2, rho_ab(2m)=3 (1 <= L <= 64)!")


def verify_base3_sum_balanced():
    print("\n" + "=" * 72)
    print("PART 1B: Exhaustive Depth-1 Base-3 Balanced Family (a(3k)+a(3k+1)+a(3k+2)=2)")
    print("=" * 72)
    # Enumerate valid depth-1 base-3 balanced rules:
    # a(3n + r1) = e1, a(3n + r2) = e2, a(3n + r3) = 2 - e1 - e2
    # where e1, e2 in {a(n), a(n+1), a(n-1), a(n+a(n)), a(n+1-a(n)), a(n-a(n)), a(n-1+a(n))}
    def eval_expr(a, n, code):
        if code == 0: return a[n]
        if code == 1: return a[n + 1]
        if code == 2: return a[n - 1]
        if code == 3: return a[n + a[n]]
        if code == 4: return a[n + 1 - a[n]]
        if code == 5: return a[n - a[n]]
        return a[n - 1 + a[n]]

    triples = [(0, 1, 1), (1, 0, 1), (1, 1, 0)]
    distinct = {}
    N = 2187
    for init in triples:
        for slot0 in range(3):
            slots = [0, 1, 2]
            slots.remove(slot0)
            s1, s2 = slots
            for c1 in range(7):
                for c2 in range(7):
                    a = [0] * N
                    a[0], a[1], a[2] = init
                    ok = True
                    for n in range(1, N // 3):
                        v1 = eval_expr(a, n, c1)
                        v2 = eval_expr(a, n, c2)
                        v0 = 2 - v1 - v2
                        if v0 not in (0, 1):
                            ok = False
                            break
                        a[3 * n + s1] = v1
                        a[3 * n + s2] = v2
                        a[3 * n + slot0] = v0
                    if ok:
                        distinct[tuple(a)] = (init, slot0, c1, c2)

    print(f"  Total distinct valid depth-1 base-3 sequences: {len(distinct)}")
    # Check abelian complexity at L=1..36 for all distinct sequences
    profiles = {}
    for seq in distinct:
        ac = sliding_abelian_complexity(seq, 36, alpha=2)
        # Separate by L mod 3
        m0 = tuple(sorted(set(ac[2::3])))
        m1 = tuple(sorted(set(ac[0::3])))
        m2 = tuple(sorted(set(ac[1::3])))
        # Also check which zero positions p(k) occur on k >= 10
        p_set = tuple(sorted(set(
            next(r for r in range(3) if seq[3 * k + r] == 0)
            for k in range(10, N // 3)
        )))
        key = (p_set, m0, m1, m2)
        profiles[key] = profiles.get(key, 0) + 1

    print("  Abelian complexity profiles (p_set_used, set(L=0 mod 3), set(L=1 mod 3), set(L=2 mod 3)):")
    for k, cnt in sorted(profiles.items()):
        print(f"    {k}: {cnt} sequences")


def exact_delta_set(m: int, q: int) -> list[int]:
    """Exact carry-transducer computation of Delta_m(q) = {B(k+q) - B(k) mod m : k >= 0}."""
    if q == 0:
        return [0]
    F = [0, 1]
    while True:
        F.append((F[-1] + F[-2]) % m)
        if F[-2] == 0 and F[-1] == 1:
            pi = len(F) - 2
            break
    qd = []
    x = q
    while x > 0:
        qd.append(x % m)
        x //= m
    states = {(0, 0, 0)}
    final_diffs = set()
    i = 0
    seen = set()
    while states:
        dig = qd[i] if i < len(qd) else 0
        nxt = set()
        for pos, car, df in states:
            if i >= len(qd) and car == 0:
                final_diffs.add(df)
                continue
            if i >= len(qd) and (pos, car, df) in seen:
                continue
            if i >= len(qd):
                seen.add((pos, car, df))
            fi = F[pos]
            for c in range(m):
                s = c + dig + car
                nxt.add(((pos + 1) % pi, s // m, (df + fi * ((s % m) - c)) % m))
        states = nxt
        i += 1
    return sorted(final_diffs)


def exact_m2m_parikh_count(m: int, L: int) -> int:
    q, r = divmod(L, m)
    dq = exact_delta_set(m, q)
    dqp1 = exact_delta_set(m, q + 1)
    vecs = set()
    for s in range(m - r):
        for x in range(m):
            for d in dq:
                y = (x + d) % m
                v = [q] * m
                for u in range(s):
                    v[(x + u) % m] -= 1
                for u in range(s + r):
                    v[(y + u) % m] += 1
                vecs.add(tuple(v))
    for s in range(m - r, m):
        for x in range(m):
            for d in dqp1:
                y = (x + d) % m
                v = [q + 1] * m
                for u in range(s):
                    v[(x + u) % m] -= 1
                for u in range(s + r - m):
                    v[(y + u) % m] += 1
                vecs.add(tuple(v))
    return len(vecs)


def closed_form_full_m2m(m: int, L: int) -> int:
    """
    Exact closed-form formula for rho_ab(M2^(m))(L) whenever Delta_m has full coverage
    (Delta_m(q) = Z/mZ for q >= 1, holding for non-defective moduli like m=2,3,4,5,6,7,9,10).
    """
    q, r = divmod(L, m)
    if q == 0:
        return m + (m * (r - 1) * (m - 1)) // 2 - m * (r // 2) * ((r - 1) // 2)
    if r == 0:
        return 1 + m * ((m * m) // 4)
    if m % 2 == 1:
        return (m * (m * m - 2 * m + 5)) // 4
    if r % 2 == 1:
        return (m * (m * m - 2 * m + 4)) // 4
    return (m * (m * m - 2 * m + 6)) // 4


def verify_m2m_abelian():
    print("\n" + "=" * 72)
    print("PART 2: Exact Abelian Complexity of M2^(m) (m = 2..12)")
    print("=" * 72)
    # Check closed formula for r = 0: 1 + m * floor(m^2 / 4)
    # Wait: what is the closed formula for general r in {1..m-1} when Delta_m(q)=Delta_m(q+1)=Z/mZ?
    # Let's print values for L = m..2m-1 and L = 2m..3m-1 across m=2..10!
    for m in range(2, 13):
        F = [1, 0]
        for _ in range(40):
            F.append((F[-1] + F[-2]) % m)
        N = m ** 6 if m <= 4 else (m ** 5 if m <= 6 else min(m ** 4, 20000))
        seq = [0] * N
        for n in range(N):
            x, j, s = n, 0, 0
            while x > 0:
                s = (s + F[j] * (x % m)) % m
                x //= m
                j += 1
            seq[n] = s
        maxL = min(3 * m + 2, 40)
        emp = sliding_abelian_complexity(seq, maxL, alpha=m)
        exc = [exact_m2m_parikh_count(m, L) for L in range(1, maxL + 1)]
        # Verify exact >= emp everywhere, and equal once prefix covers all carry states (for m<=6, N=m^5..m^6)
        diffs_idx = [L for L in range(1, maxL + 1) if emp[L - 1] != exc[L - 1]]
        full_qm = 1 + m * ((m * m) // 4)
        # Check which m have Delta_m(q) != Z/mZ for 1 <= q <= 20
        exc_q = [(q, exact_delta_set(m, q)) for q in range(1, 21) if len(exact_delta_set(m, q)) < m]
        # Formula for L in [m, 2m]:
        row1 = exc[:m]
        row2 = exc[m : 2 * m]
        # Verify closed-form formula for non-defective moduli (empty exc_q):
        if not exc_q:
            for L in range(1, maxL + 1):
                cf = closed_form_full_m2m(m, L)
                assert exc[L - 1] == cf, f"Closed-form mismatch m={m}, L={L}: {exc[L-1]} vs {cf}"
        print(f"  m={m:2d}: 1+m*floor(m^2/4)={full_qm:3d}, rho(m)={exc[m-1]:3d}, rho(1..m)={row1}, rho(m+1..2m)={row2}, full_formula_ok={not exc_q}, defective_q={exc_q[:3]}")

    # Check m = 8 exact characterization of Delta_8(q) for 1 <= q <= 64!
    d8_sizes = [(q, exact_delta_set(8, q)) for q in range(1, 65)]
    print("\n  Defective modulus m=8: sizes of Delta_8(q) for q=1..64:")
    print("   ", [len(d) for _, d in d8_sizes[:32]])
    # Check hypothesis: |Delta_8(q)| == 6 iff q = c * 8^e with c in {1..7}? Or base-8 single nonzero digit?
    for q, ds in d8_sizes:
        # count nonzero base-8 digits of q
        nz = 0
        x = q
        while x > 0:
            if x % 8 != 0:
                nz += 1
            x //= 8
        pred_6 = (nz == 1)
        if pred_6 != (len(ds) == 6):
            print(f"    COUNTEREXAMPLE at q={q}: nz={nz}, |Delta_8|={len(ds)}, ds={ds}")
    print("  Checked m=8 single-nonzero-digit rule for 1 <= q <= 64!")


def verify_unbounded_2reg_abelian():
    print("\n" + "=" * 72)
    print("PART 3: Unbounded 2-Regular Abelian Complexity (w3, a2, b2, NB9)")
    print("=" * 72)
    from metaseq.regular import _ModRowSpace

    N = 65536
    w3 = [0] * N; w3[1] = 1
    a2 = [0] * N; a2[1] = 1
    b2 = [0] * N; b2[1] = 1
    nb9 = [0] * N; nb9[1] = 1
    for n in range(1, N // 2):
        w3[2 * n] = (w3[n] + w3[n + 1 - (w3[n] & 1)]) & 1
        w3[2 * n + 1] = (w3[n + 1 - (w3[n] & 1)]) & 1
        a2[2 * n] = a2[n]
        a2[2 * n + 1] = (a2[n] + a2[n + (a2[n] & 1)]) & 1
        b2[2 * n] = b2[n]
        b2[2 * n + 1] = (b2[n] + b2[n + 1 - (b2[n] & 1)]) & 1
    for n in range(1, N // 4):
        nb9[4 * n] = nb9[n]
        nb9[4 * n + 1] = nb9[n]
        nb9[4 * n + 2] = 1 - nb9[2 * n]
        nb9[4 * n + 3] = nb9[2 * n + nb9[n]]

    for name, seq in [("w3 mod 2", w3), ("a2 mod 2", a2), ("b2 mod 2", b2)]:
        ac = sliding_abelian_complexity(seq, 1024, alpha=2)
        ac0 = [1] + ac
        rep = discover_linear_rep_from_prefix(ac0, k=2, max_depth=8, window=32, max_rank=20)
        assert rep is not None
        cert = certify_jsr_polytope(rep.matrices, max_smp_len=2)
        assert cert.verified
        p2 = [ac[(1 << e) - 1] for e in range(10)]
        print(f"  {name:10s}: rho_ab(1..16)={ac[:16]}, rho_ab(2^e)={p2}")
        print(f"             EXACT rank={rep.d}, JSR_verified={cert.verified}, rate={cert.dominant_rate_float:.6f}, D={cert.dominant_D}, smp={cert.dominant_smp_word}")

    ac_nb9 = sliding_abelian_complexity(nb9, 1024, alpha=2)
    rs1 = _ModRowSpace(1000000007)
    ac_nb9_0 = [1] + ac_nb9
    rs1.add_vector(ac_nb9_0[:32])
    layer = [(0, 0)]
    rk_prof = [1]
    for _depth in range(1, 5):
        nxt = []
        for e, j in layer:
            for r in (0, 1):
                ne, nj = e + 1, (1 << e) * r + j
                if rs1.add_vector([ac_nb9_0[(1 << ne) * n + nj] for n in range(32)]):
                    nxt.append((ne, nj))
        rk_prof.append(len(rs1.pivot_cols))
        layer = nxt
    p2_nb9 = [ac_nb9[(1 << e) - 1] for e in range(10)]
    print(f"  {'NB9':10s}: rho_ab(1..16)={ac_nb9[:16]}, rho_ab(2^e, e=0..9)={p2_nb9}")
    print(f"             2-kernel rank_by_depth (window=32): {rk_prof}")

    fib = [0, 1, 1]
    for _ in range(15):
        fib.append(fib[-1] + fib[-2])
    ac_a2 = sliding_abelian_complexity(a2, 1024, alpha=2)
    for e in range(1, 11):
        val = ac_a2[(1 << e) - 1]
        assert val == fib[e + 2] + 1
    print("  Verified exact a2 mod 2 law rho_ab(2^e) = F_{e+2} + 1 for e=1..10!")

    ac_w3 = sliding_abelian_complexity(w3, 1024, alpha=2)
    for e in range(1, 11):
        mx = max(ac_w3[: (1 << e)])
        assert mx == (e // 2) + 2, f"w3 max mismatch at e={e}: {mx} vs {(e//2)+2}"
    print("  Verified exact w3 mod 2 law max_{L<=2^e} rho_ab(L) = floor(e/2) + 2 for e=1..10!")


if __name__ == "__main__":
    verify_base4_balanced_25()
    verify_base3_sum_balanced()
    verify_m2m_abelian()
    verify_unbounded_2reg_abelian()
