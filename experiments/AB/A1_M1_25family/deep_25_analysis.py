#!/usr/bin/env python3
"""
Deep structural analysis of all 25 base-4 balanced meta-automatic sequences:
1. Verify all explicit closed-form digit formulas (bit-masking / log-parity).
2. Analyze base-2 affine transition monoids <B_0, B_1> and reachable state subsets.
3. Explain all equal-complexity pairs (#4 vs #5, #9 vs #10, #17 vs #22) and check
   whether any other sequences admit closed-form digit formulas.
4. Analyze exact #RS(n) and p(2^k) patterns for all 24 non-periodic sequences up to n=4096.
"""

from collections import defaultdict
from classify_25 import (
    BRANCHES,
    generate_direct,
    build_universal_dfao,
    minimize_dfao,
    base4_to_base2_dfao,
    eval_dfao,
)
from m1_complexity import exact_complexity


def thue_morse(n):
    return n.bit_count() & 1


def bit_mask_mod(n, mod, omit_residue):
    """Zero all binary bit positions m with m % mod == omit_residue."""
    res = 0
    m = 0
    x = n
    while x > 0:
        if (x & 1) and (m % mod != omit_residue):
            res |= (1 << m)
        x >>= 1
        m += 1
    return res


def floor_log2(n):
    assert n >= 1
    return n.bit_length() - 1


def verify_closed_formulas(seqs):
    """Verify our 11 closed-form digit formulas up to N=16384."""
    N = 16384
    formulas = {
        ("a(n)", "a(n)"): lambda n: thue_morse(bit_mask_mod(n, 2, 1)),
        ("a(n)", "a(2n)"): lambda n: 0 if n == 0 else (thue_morse(n) ^ (floor_log2(n) & 1)),
        ("a(n)", "a(2n+1)"): lambda n: thue_morse(n),
        ("a(2n)", "a(2n)"): lambda n: n & 1,
        ("a(2n)", "a(2n+1)"): lambda n: thue_morse(n),
        ("a(2n+1)", "a(2n)"): lambda n: 0 if n == 0 else (thue_morse(n) ^ (floor_log2(n) & 1)),
        ("a(2n+1)", "a(2n+1)"): lambda n: 0 if n == 0 else ((n & 1) ^ (floor_log2(n) & 1)),
        ("a(2n+a(n))", "a(2n+a(n))"): lambda n: thue_morse(bit_mask_mod(n, 3, 1)),
        ("a(2n+a(n))", "a(2n+1-a(n))"): lambda n: thue_morse(bit_mask_mod(n, 3, 2)),
        ("a(2n+1-a(n))", "a(2n+a(n))"): lambda n: 0 if n == 0 else (thue_morse(bit_mask_mod(n, 3, 2)) ^ (1 if floor_log2(n) % 3 == 1 else 0)),
        ("a(2n+1-a(n))", "a(2n+1-a(n))"): lambda n: 0 if n == 0 else (thue_morse(bit_mask_mod(n, 3, 1)) ^ (1 if floor_log2(n) % 3 == 1 else 0)),
    }
    print("=== VERIFYING EXPLICIT DIGIT FORMULAS (0 <= n < 16384) ===")
    for pair, fn in formulas.items():
        a = seqs[pair]
        for n in range(N):
            got = fn(n)
            if got != a[n]:
                raise AssertionError(f"Formula FAILED for {pair} at n={n}: got {got}, expected {a[n]}")
        print(f"  [VERIFIED] {pair}")


def analyze_base2_monoids():
    """Analyze base-2 affine transitions B_0, B_1 for all 25 pairs."""
    print("\n=== BASE-2 TRANSITIONS & MONOIDS FOR ALL 25 SEQUENCES ===")
    idx = 0
    for fname, fnest, fc in BRANCHES:
        for gname, gnest, gc in BRANCHES:
            idx += 1
            a1, a2, a0 = fc
            b1, b2, b0 = gc
            L0 = ((0, 1), (a1, a2))
            L1 = ((0, 1), (b1, b2))
            u0 = (0, a0)
            u1 = (1, b0)

            # Base-2 affine maps on {0,1,2,3} where id = x + 2*y
            def B(bit, sid):
                x, y = sid & 1, sid >> 1
                if bit == 0:
                    nx, ny = y, (a1 & x) ^ (a2 & y) ^ a0
                else:
                    nx, ny = y ^ 1, (b1 & x) ^ (b2 & y) ^ b0
                return nx + 2 * ny

            B0 = tuple(B(0, s) for s in range(4))
            B1 = tuple(B(1, s) for s in range(4))

            # Generate base-2 affine monoid <B0, B1>
            gens = {B0, B1}
            semi = set(gens)
            while True:
                ne = set()
                for f in semi:
                    for g in gens:
                        c = tuple(f[g[i]] for i in range(4))
                        if c not in semi:
                            ne.add(c)
                if not ne:
                    break
                semi |= ne

            # Linear monoid <L0, L1>
            def mm(M1, M2):
                return (
                    ((M1[0][0] & M2[0][0]) ^ (M1[0][1] & M2[1][0]), (M1[0][0] & M2[0][1]) ^ (M1[0][1] & M2[1][1])),
                    ((M1[1][0] & M2[0][0]) ^ (M1[1][1] & M2[1][0]), (M1[1][0] & M2[0][1]) ^ (M1[1][1] & M2[1][1])),
                )
            lgens = {L0, L1}
            lsemi = set(lgens)
            while True:
                ne = set()
                for M1 in lsemi:
                    for M2 in lgens:
                        P = mm(M1, M2)
                        if P not in lsemi:
                            ne.add(P)
                if not ne:
                    break
                lsemi |= ne

            # Classify (L0, L1) type
            t0 = {((0,1),(1,0)): "S(ord2)", ((0,1),(0,1)): "R(rk1)", ((0,1),(1,1)): "C(ord3)"}[L0]
            t1 = {((0,1),(1,0)): "S(ord2)", ((0,1),(0,1)): "R(rk1)", ((0,1),(1,1)): "C(ord3)"}[L1]
            print(f"  #{idx:2d} ({fname:<13}, {gname:<13}) L0={t0:<7} L1={t1:<7} |<B0,B1>|={len(semi):2d} |<L0,L1>|={len(lsemi):2d} B0={B0} B1={B1}")


def inspect_special_pairs(seqs):
    """Inspect exact relationship between equal-complexity pairs and simple 3/4-state ones."""
    print("\n=== INSPECTING EQUAL-COMPLEXITY PAIRS ===")
    pairs = [
        ("(#4 vs #5=M1)", ("a(n)", "a(2n+a(n))"), ("a(n)", "a(2n+1-a(n))")),
        ("(#9 vs #10)", ("a(2n)", "a(2n+a(n))"), ("a(2n)", "a(2n+1-a(n))")),
        ("(#17 vs #22)", ("a(2n+a(n))", "a(2n)"), ("a(2n+1-a(n))", "a(2n)")),
    ]
    for label, k1, k2 in pairs:
        a1, a2 = seqs[k1], seqs[k2]
        # Check bitwise XOR a1 ^ a2
        xor = [a1[n] ^ a2[n] for n in range(64)]
        print(f"\n{label}: {k1} vs {k2}")
        print("  a1[:32] =", "".join(map(str, a1[:32])))
        print("  a2[:32] =", "".join(map(str, a2[:32])))
        print("  XOR[:32]=", "".join(map(str, xor[:32])))
        # Check if a1[n] == 1 - a2[n] on dyadic blocks or bit-parity!
        # Check a1[n] ^ a2[n] as function of floor(log2(n)) or n mod 2 or weight!
        by_log = defaultdict(set)
        for n in range(1, 2048):
            by_log[floor_log2(n)].add(a1[n] ^ a2[n])
        const_on_dyadic = all(len(v) == 1 for v in by_log.values())
        print(f"  XOR constant on each [2^k, 2^(k+1))? {const_on_dyadic}")
        if const_on_dyadic:
            vals = [next(iter(by_log[k])) for k in range(11)]
            print(f"    values by k=0..10: {vals}")
        # Check if a2 is obtained by flipping all bits in a1 except at n=0, or swapping 0/1 in morphism!
        # Check minimal base-2 DFAOs!
        fc1 = dict((b[0], b[2]) for b in BRANCHES)[k1[0]]
        gc1 = dict((b[0], b[2]) for b in BRANCHES)[k1[1]]
        fc2 = dict((b[0], b[2]) for b in BRANCHES)[k2[0]]
        gc2 = dict((b[0], b[2]) for b in BRANCHES)[k2[1]]
        i1, d1, o1, _ = build_universal_dfao(fc1, gc1, a1)
        mi1, md1, mo1 = minimize_dfao(i1, d1, o1, 4)
        b1i, b1d, b1o = base4_to_base2_dfao(mi1, md1, mo1)
        i2, d2, o2, _ = build_universal_dfao(fc2, gc2, a2)
        mi2, md2, mo2 = minimize_dfao(i2, d2, o2, 4)
        b2i, b2d, b2o = base4_to_base2_dfao(mi2, md2, mo2)
        print(f"  min DFAO2 of #1: delta={b1d}, out={b1o}")
        print(f"  min DFAO2 of #2: delta={b2d}, out={b2o}")
        # Check if same language (set of factors) or complement-of-factors!
        # Check if for all n in [1, 1024], Fac(a1) == Fac(a2) or Fac(a1) == complement(Fac(a2))!
        s1_8 = {tuple(a1[j:j+16]) for j in range(2000)}
        s2_8 = {tuple(a2[j:j+16]) for j in range(2000)}
        s2_8_comp = {tuple(1-x for x in w) for w in s2_8}
        s2_8_rev = {w[::-1] for w in s2_8}
        print(f"  Same 16-factors? {s1_8 == s2_8} | Complement 16-factors? {s1_8 == s2_8_comp} | Reversed 16-factors? {s1_8 == s2_8_rev}")


def inspect_complexities_all_25():
    """
    Compute exact p(n) and #RS(n) up to n=4096 (k=6) for all 24 non-periodic sequences
    and inspect p(2^k) formulas and #RS(n) jump structures!
    """
    print("\n=== EXACT COMPLEXITY STRUCTURE FOR ALL 24 NON-PERIODIC SEQUENCES (up to n=4096) ===")
    idx = 0
    for fname, fnest, fc in BRANCHES:
        for gname, gnest, gc in BRANCHES:
            idx += 1
            if (fname, gname) == ("a(2n)", "a(2n)"):
                continue
            a = generate_direct(fname, gname, N=512)
            i4, d4, o4, _ = build_universal_dfao(fc, gc, a)
            mi4, md4, mo4 = minimize_dfao(i4, d4, o4, 4)
            _, _, p6, rs6 = exact_complexity(md4, mo4, mi4, k=6)
            # Check p(2^e) for e = 5..12, check ratios p(2^e)/2^e and second diffs p(2^(e+1)) - 2*p(2^e)
            p_pows = [p6[1 << e] for e in range(5, 13)]
            # Check linear recurrence p(2^(e+P)) - 2^P * p(2^e) = const for P=1,2,3
            rec_str = "none(P<=3)"
            for P in (1, 2, 3):
                diffs = [p6[1 << (e + P)] - (1 << P) * p6[1 << e] for e in range(5, 13 - P)]
                if len(set(diffs)) == 1:
                    c = diffs[0]
                    # Compute p(2^e) = alpha_r * 2^e + beta where beta = c / (1 - 2^P)
                    from fractions import Fraction
                    beta = Fraction(c, 1 - (1 << P))
                    alphas = [Fraction(p6[1 << e] - beta, 1 << e) for e in range(5, 5 + P)]
                    rec_str = f"P={P}: p(2^e)={alphas} * 2^e + ({beta})"
                    break
            rs_range = sorted(set(rs6[64:4097]))
            print(f"  #{idx:2d} ({fname:<13},{gname:<13}) D4={len(md4)} RS[64..4096]={str(rs_range):<16} {rec_str}")


def main():
    seqs = {}
    for fname, _, _ in BRANCHES:
        for gname, _, _ in BRANCHES:
            seqs[(fname, gname)] = generate_direct(fname, gname, N=16384)

    verify_closed_formulas(seqs)
    analyze_base2_monoids()
    inspect_special_pairs(seqs)
    inspect_complexities_all_25()


if __name__ == "__main__":
    main()
