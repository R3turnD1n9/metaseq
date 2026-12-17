#!/usr/bin/env python3
"""
1. Verify run-length binary digit formulas for #6 and #11.
2. Compute exact minimal DFAO transition monoids (base-2 and base-4) for all 25 sequences.
3. Compute exact complexity recurrences p(2^e) (allowing periodic alpha_r and beta_r)
   and #RS(n) jump structures for all 24 non-periodic sequences up to n = 16384 (k=7).
"""

from collections import defaultdict
from fractions import Fraction
from classify_25 import (
    BRANCHES,
    generate_direct,
    build_universal_dfao,
    minimize_dfao,
    base4_to_base2_dfao,
)
from m1_complexity import exact_complexity


def formula_6(n):
    """Run-length formula for #6 (a(2n), a(n))."""
    if n == 0:
        return 0
    s = bin(n)[2:]
    # Split into runs of '1' separated by '0's; track if ends in '0'
    runs = [len(r) for r in s.split("0") if r]
    if s[-1] == "0":
        return sum(r // 2 for r in runs) & 1
    else:
        return (sum(r // 2 for r in runs[:-1]) + (runs[-1] + 1) // 2) & 1


def formula_11(n):
    """
    Run-length formula for #11 (a(2n+1), a(n)):
    B0(x, y) = (y, y^1), B1(x, y) = (y^1, x), s(1) = (a(1), a(2)) = (1, 0).
    Notice s(1) = (1, 0) is ALREADY on the anti-diagonal (z, z^1) with z = 1!
    From (z, z^1), after r applications of B1:
      r=0: (z, z^1)
      r=1: (z, z)
      r=2: (z^1, z)
      r=3: (z^1, z^1)
      r=4: (z, z^1)
    Then on a run of k >= 1 zeros:
      First '0' maps (x, y) -> (y, y^1), so z' = y = z ^ (1 if r%4 in {0,3} else 0).
      Each of the remaining (k-1) zeros flips z' -> z'^1.
    If the string ends after r ones (from (z, z^1)), x = z ^ ((r//2) & 1).
    """
    if n == 0:
        return 0
    s = bin(n)[2:]
    # Strip the leading '1' (which takes us to s(1) = (1, 0), i.e. z = 1 on anti-diagonal)
    tail = s[1:]
    z = 1
    if not tail:
        return z
    # Split tail into maximal runs of '0' and '1'
    runs = []
    cur_c, cur_l = tail[0], 1
    for c in tail[1:]:
        if c == cur_c:
            cur_l += 1
        else:
            runs.append((cur_c, cur_l))
            cur_c, cur_l = c, 1
    runs.append((cur_c, cur_l))

    idx = 0
    while idx < len(runs):
        c, l = runs[idx]
        if c == "0":
            # r = 0 ones before these l zeros -> each '0' flips z
            z ^= (l & 1)
            idx += 1
        else:
            # c == '1', length r = l
            r = l
            if idx + 1 == len(runs):
                return z ^ ((r // 2) & 1)
            else:
                # Followed by k = runs[idx+1][1] zeros:
                y = z ^ (1 if (r % 4) in (0, 3) else 0)
                k0 = runs[idx + 1][1]
                z = y ^ ((k0 - 1) & 1)
                idx += 2
    return z


def transition_monoid_size(delta, alphabet_size):
    """Size of the transition semigroup <delta_a : a in alphabet> on states of delta."""
    n = len(delta)
    gens = {tuple(delta[s][a] for s in range(n)) for a in range(alphabet_size)}
    semi = set(gens)
    while True:
        ne = set()
        for f in semi:
            for g in gens:
                comp = tuple(f[g[i]] for i in range(n))
                if comp not in semi:
                    ne.add(comp)
        if not ne:
            break
        semi |= ne
    return len(semi)


def check_p2e_pattern(p, max_e=14):
    """
    Check if p(2^e) = alpha_{e mod P} * 2^e + beta_{e mod P} for e >= e0 (for P in 1..6).
    Wait: p(2^(e+P)) - 2^P * p(2^e) = (1 - 2^P) * beta_{e mod P} must be constant on each residue e mod P!
    """
    for P in (1, 2, 3, 4, 6):
        # Check for e0 = 6..8 whether for each r in 0..P-1, p(2^(e+P)) - 2^P*p(2^e) is constant for e >= e0
        for e0 in (4, 5, 6, 7):
            if e0 + 2 * P > max_e:
                continue
            ok = True
            betas = {}
            alphas = {}
            for r in range(P):
                es = [e for e in range(e0, max_e + 1) if e % P == r]
                if len(es) < 3:
                    ok = False
                    break
                diffs = [p[1 << es[i + 1]] - (1 << P) * p[1 << es[i]] for i in range(len(es) - 1)]
                if len(set(diffs)) != 1:
                    ok = False
                    break
                beta = Fraction(diffs[0], 1 - (1 << P))
                alpha = Fraction(p[1 << es[0]] - beta, 1 << es[0])
                # Verify all es match
                if not all(p[1 << e] == alpha * (1 << e) + beta for e in es):
                    ok = False
                    break
                alphas[r] = alpha
                betas[r] = beta
            if ok:
                a_list = [str(alphas[r]) for r in range(P)]
                b_list = [str(betas[r]) for r in range(P)]
                return f"P={P} (e>={e0}): alpha=[{', '.join(a_list)}], beta=[{', '.join(b_list)}]"
    return "NONE(P<=6)"


def main():
    # 1. Verify #6 and #11 run-length formulas up to N=16384
    a6 = generate_direct("a(2n)", "a(n)", N=16384)
    a11 = generate_direct("a(2n+1)", "a(n)", N=16384)
    for n in range(16384):
        assert formula_6(n) == a6[n], f"#6 failed at n={n}"
        assert formula_11(n) == a11[n], f"#11 failed at n={n}"
    print("[VERIFIED 100%] Closed-form binary run-length formulas for #6 and #11 up to n = 16384!")

    # 2. Check #17 vs #22 exact complexity equality up to n = 4096
    print("\n=== CHECKING ALL 25 SEQUENCES: MINIMAL MONOIDS & EXACT p(2^e) UP TO n=16384 ===")
    p_by_idx = {}
    rs_by_idx = {}
    idx = 0
    for fname, fnest, fc in BRANCHES:
        for gname, gnest, gc in BRANCHES:
            idx += 1
            a = generate_direct(fname, gname, N=512)
            i4, d4, o4, _ = build_universal_dfao(fc, gc, a)
            mi4, md4, mo4 = minimize_dfao(i4, d4, o4, 4)
            mi2, md2, mo2 = base4_to_base2_dfao(mi4, md4, mo4)
            m4_sz = transition_monoid_size(md4, 4)
            m2_sz = transition_monoid_size(md2, 2)

            if (fname, gname) == ("a(2n)", "a(2n)"):
                print(f"  #{idx:2d} ({fname:<13},{gname:<13}) D4={len(md4)} D2={len(md2)} |M4|={m4_sz:2d} |M2|={m2_sz:2d} PERIODIC (p=2)")
                continue

            _, _, p7, rs7 = exact_complexity(md4, mo4, mi4, k=7)  # up to n = 16385 (2^14 + 1)
            p_by_idx[idx] = p7
            rs_by_idx[idx] = rs7
            pat = check_p2e_pattern(p7, max_e=14)
            rs_range = sorted(set(rs7[64:16385]))
            print(f"  #{idx:2d} ({fname:<13},{gname:<13}) D4={len(md4)} D2={len(md2)} |M4|={m4_sz:2d} |M2|={m2_sz:2d} RS={str(rs_range):<16} {pat}")

    # Check exact equality of p(n) across all pairs for 1 <= n <= 16385!
    print("\n=== EXACT FACTOR COMPLEXITY EQUALITIES (1 <= n <= 16385) ===")
    idxs = sorted(p_by_idx.keys())
    for i in range(len(idxs)):
        for j in range(i + 1, len(idxs)):
            u, v = idxs[i], idxs[j]
            if p_by_idx[u] == p_by_idx[v]:
                print(f"  IDENTICAL p(n) for all 1 <= n <= 16385: #{u} and #{v}")
            else:
                # Check if they differ by a tiny constant or only for small n
                diffs = [p_by_idx[u][n] - p_by_idx[v][n] for n in range(1, 16386)]
                if max(abs(x) for x in diffs) <= 5:
                    print(f"  NEAR-IDENTICAL p(n) (|diff|<=5): #{u} vs #{v}, diff range = [{min(diffs)}, {max(diffs)}]")


if __name__ == "__main__":
    main()
