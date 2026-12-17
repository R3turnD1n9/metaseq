#!/usr/bin/env python3
"""
Complete, self-contained verification of every finite step in the rigorous proof
of the exact factor complexity p_{M1}(n) for all n >= 1.
"""

from collections import defaultdict
from m1_complexity import (
    SIGMA_M1,
    TAU_M1,
    exact_factors_of_length_2,
    apply_morphism_power,
    exact_complexity,
)

# Last-letter bijection pi(a) = sigma(a)[-1]
PI = {a: SIGMA_M1[a][-1] for a in range(4)}
assert PI == {0: 2, 1: 0, 2: 1, 3: 3}


def verify_synchronization():
    """Verify exact synchronization lengths: 15 for x, 29 for M1."""
    L1, L2 = exact_factors_of_length_2(SIGMA_M1, 0)
    # For x: n = 15 <= 4^2 + 1 = 17
    blocks2 = {a: tuple(apply_morphism_power(SIGMA_M1, [a], 2)) for a in L1}
    words2 = [blocks2[u] + blocks2[v] for u, v in L2]
    mods15 = defaultdict(set)
    for W in words2:
        for i in range(len(W) - 15 + 1):
            mods15[W[i : i + 15]].add(i % 4)
    assert all(len(ms) == 1 for ms in mods15.values()), "x not synchronized at 15!"
    print("[VERIFIED] Every length-15 factor of x has a unique starting position mod 4.")

    # For M1: n = 29 <= 4^3 + 1 = 65
    blocks3 = {a: tuple(TAU_M1[c] for c in apply_morphism_power(SIGMA_M1, [a], 3)) for a in L1}
    words3 = [blocks3[u] + blocks3[v] for u, v in L2]
    mods29 = defaultdict(set)
    for W in words3:
        for i in range(len(W) - 29 + 1):
            mods29[W[i : i + 29]].add(i % 4)
    assert all(len(ms) == 1 for ms in mods29.values()), "M1 not synchronized at 29!"
    print("[VERIFIED] Every length-29 factor of M1 has a unique starting position mod 4.")


def derive_M1_bispecials_from_E(E):
    """
    Given bilateral extension set E subset {0,1,2,3}^2 of a bispecial factor v of x
    (with |v| >= 8 so 4|v| >= 32 >= 29), compute all bispecial factors z = p phi(v) s
    of M1 arising from v, returning list of (offset L+R, L_case, R_case, m_M1, bit_pairs).

    Left cases:
      - L=0 (p=""): left bit is 0 if a in {0,1}, 1 if a in {2,3}.
      - L=2, p="10" (a in {0,1}): left bit is 1 if a=0, 0 if a=1.
      - L=2, p="01" (a in {2,3}): left bit is 1 if a=2, 0 if a=3.
    Right cases:
      - R=0 (s=""): right bit is 0 if b in {0,2}, 1 if b in {1,3}.
      - R=2, s="01" (b in {0,2}): right bit is 1 if b=0, 0 if b=2.
      - R=2, s="10" (b in {1,3}): right bit is 1 if b=1, 0 if b=3.
    """
    left_specs = [
        (0, "L0", {0: 0, 1: 0, 2: 1, 3: 1}),
        (2, "L2(10)", {0: 1, 1: 0}),
        (2, "L2(01)", {2: 1, 3: 0}),
    ]
    right_specs = [
        (0, "R0", {0: 0, 2: 0, 1: 1, 3: 1}),
        (2, "R2(01)", {0: 1, 2: 0}),
        (2, "R2(10)", {1: 1, 3: 0}),
    ]
    results = []
    for L_len, L_lbl, L_map in left_specs:
        for R_len, R_lbl, R_map in right_specs:
            bit_pairs = set()
            for a, b in E:
                if a in L_map and b in R_map:
                    bit_pairs.add((L_map[a], R_map[b]))
            l_bits = {x for x, _ in bit_pairs}
            r_bits = {y for _, y in bit_pairs}
            if len(l_bits) == 2 and len(r_bits) == 2:
                m = len(bit_pairs) - 2 - 2 + 1  # |bit_pairs| - 3
                results.append((L_len + R_len, L_lbl, R_lbl, m, sorted(bit_pairs)))
    return results


def compute_seed_extensions():
    """Extract exact bilateral extension sets E_x(v) for all BS factors v of x with |v| in [8, 31]."""
    k = 3  # 4^3 + 1 = 65 >= 33
    L1, L2 = exact_factors_of_length_2(SIGMA_M1, 0)
    blocks = {a: tuple(apply_morphism_power(SIGMA_M1, [a], k)) for a in L1}
    words = [blocks[u] + blocks[v] for u, v in L2]

    seeds = []
    for n in range(8, 32):
        ext = defaultdict(set)
        le = defaultdict(set)
        re = defaultdict(set)
        for W in words:
            for i in range(1, len(W) - n):
                w = W[i : i + n]
                a, b = W[i - 1], W[i + n]
                ext[w].add((a, b))
                le[w].add(a)
                re[w].add(b)
        for w in sorted(ext.keys()):
            if len(le[w]) > 1 and len(re[w]) > 1:
                E = sorted(ext[w])
                m_x = len(E) - len(le[w]) - len(re[w]) + 1
                seeds.append((n, m_x, w, E))
    return seeds


def apply_pi(E, j):
    res = E
    for _ in range(j):
        res = sorted((PI[a], b) for a, b in res)
    return res


def p_M1_closed(n):
    """
    Exact closed-form formula for p_{M1}(n) for all n >= 1.
    """
    # Exact small values for 1 <= n <= 32:
    SMALL = {
        1: 2, 2: 4, 3: 6, 4: 9, 5: 12, 6: 17, 7: 22, 8: 28,
        9: 34, 10: 40, 11: 46, 12: 52, 13: 58, 14: 64, 15: 70, 16: 77,
        17: 84, 18: 92, 19: 100, 20: 109, 21: 118, 22: 126, 23: 134, 24: 143,
        25: 152, 26: 161, 27: 170, 28: 178, 29: 186, 30: 193, 31: 200, 32: 206,
    }
    if n <= 32:
        return SMALL[n]

    # For n >= 32, let k = floor(log2(n)) >= 5, so 2^k <= n < 2^(k+1).
    # We have p(2^k) = 7 * 2^k - 18.
    k = n.bit_length() - 1
    P0 = 7 * (1 << k) - 18
    B4 = 1 << k
    B5 = 5 * (1 << (k - 2))
    B7 = 7 * (1 << (k - 2))
    r = k % 6

    # On [2^k, 2^(k+1)], piecewise linear with breakpoints depending only on k mod 6:
    # Let's define segments [(end_x, slope_on_(prev_x, end_x])]:
    if r == 5:
        # #RS(n): 7 on [B4+1, B4+4], 8 on [B4+5, B5+2], 7 on [B5+3, B7+2], 6 on [B7+3, 2^(k+1)]
        # Wait: p(m+1)-p(m) = #RS(m)! So p increases by #RS(m) from m to m+1!
        # Let's check carefully:
        # Jump at m means #RS(m+1) - #RS(m) = delta.
        # At m = B4: #RS(B4) = 6, #RS(B4+1) = 7 -> p(B4+1) - p(B4) = #RS(B4) = 6!
        # WAIT A SECOND! Be super careful about the +1 shift between #RS(m) and p(n)!
        segs = [
            (B4 + 1, 6),
            (B4 + 5, 7),
            (B5 + 3, 8),
            (B7 + 3, 7),
            (2 * B4, 6),
        ]
    elif r == 0:
        segs = [
            (B4 + 1, 6),
            (B5 + 1, 8),
            (B7 + 1, 7),
            (2 * B4, 6),
        ]
    elif r == 1:
        segs = [
            (B4 + 3, 6),
            (B5 + 1, 8),
            (B7 + 5, 7),
            (2 * B4, 6),
        ]
    elif r == 2:
        segs = [
            (B4 + 1, 6),
            (B4 + 3, 7),
            (B5 + 3, 8),
            (B7 + 1, 7),
            (2 * B4, 6),
        ]
    elif r == 3 or r == 4:
        segs = [
            (B4 + 1, 6),
            (B4 + 3, 7),
            (B5 + 1, 8),
            (B7 + 3, 7),
            (2 * B4, 6),
        ]

    cur_x = B4
    cur_p = P0
    for end_x, slope in segs:
        if n <= end_x:
            return cur_p + slope * (n - cur_x)
        cur_p += slope * (end_x - cur_x)
        cur_x = end_x
    raise ValueError("Unreachable")


def main():
    verify_synchronization()
    seeds = compute_seed_extensions()
    print(f"\nFound {len(seeds)} bispecial seeds of x in [8, 31]:")
    for n, m_x, w, E in seeds:
        print(f"  |v|={n:2d} (m_x={m_x:+d}) E={E}")

    # Group seeds into odd-k ([8, 15], mapping to k = 5 + 2j) and even-k ([16, 31], mapping to k = 6 + 2j)
    odd_seeds = [s for s in seeds if 8 <= s[0] < 16]
    even_seeds = [s for s in seeds if 16 <= s[0] < 32]

    print("\n=== DERIVED M1 BISPECIAL TABLE FROM SEEDS (RIGOROUS FOR ALL j >= 0) ===")
    for group_name, grp, k_base in [("k = 5 + 2j (odd k >= 5)", odd_seeds, 5), ("k = 6 + 2j (even k >= 6)", even_seeds, 6)]:
        print(f"\nGroup: {group_name}")
        for j in range(3):
            k_mod6 = (k_base + 2 * j) % 6
            print(f"  j = {j} mod 3  ==>  k = {k_mod6} mod 6:")
            jumps_by_pos = defaultdict(int)
            for v_len, m_x, _, E0 in grp:
                Ej = apply_pi(E0, j)
                bs_list = derive_M1_bispecials_from_E(Ej)
                for off, Llbl, Rlbl, m_m1, bp in bs_list:
                    # Length of z is 4 * (v_len * 4^j) + off = (v_len / 2^(k_base-2)) * 2^(k_base+2j) + off
                    # Let's express 4 * v_len as mult * 2^(k_base - 2)
                    mult = (4 * v_len) // (2 ** (k_base - 2))
                    if m_m1 != 0:
                        jumps_by_pos[(mult, off)] += m_m1
                    print(f"    v_len={v_len:2d}*4^j -> z_len={mult}*2^(k-2)+{off} ({Llbl},{Rlbl}) m_M1={m_m1:+d} pairs={bp}")
            net = sorted((k_, v_) for k_, v_ in jumps_by_pos.items() if v_ != 0)
            print(f"    --> NET JUMPS in #RS_M1: {[(f'{m}*2^(k-2)+{o}', d) for (m, o), d in net]}")
            # Verify sum of net jumps == 0 and compute net area change over [2^k, 2^(k+1))!
            assert sum(d for _, d in net) == 0, "Jumps do not sum to 0!"
            # Total increment p(2^(k+1)) - p(2^k) = sum_{n=2^k}^{2^(k+1)-1} #RS(n)
            # Since #RS(2^k) = 6, each jump (pos, d) at n=pos affects #RS(pos+1..2^(k+1)-1),
            # contributing d * (2^(k+1) - 1 - pos).
            # Check coeff of 2^(k-2) and constant term!
            coeff_q = 6 * 4  # base 6 over length 2^k = 4 * 2^(k-2)
            const_term = 0
            for (m, o), d in net:
                # 2^(k+1) - 1 - (m * 2^(k-2) + o) = (8 - m) * 2^(k-2) - (o + 1)
                coeff_q += d * (8 - m)
                const_term += d * (-(o + 1))
            print(f"    --> p(2^(k+1)) - p(2^k) = ({coeff_q}/4) * 2^k + ({const_term})")
            assert coeff_q == 28 and const_term == 0, f"Unexpected increment! coeff_q={coeff_q}, const={const_term}"

    # Finally cross-check closed-form p_M1_closed(n) against exact SAM for ALL 1 <= n <= 65536!
    _, _, p8, _ = exact_complexity(SIGMA_M1, TAU_M1, 0, k=8)
    for n in range(1, 65537):
        got = p_M1_closed(n)
        exp = p8[n]
        if got != exp:
            raise AssertionError(f"Closed-form mismatch at n={n}: got {got}, expected {exp}")
    print("\n[VERIFIED 100%] Closed-form piecewise-linear formula p_M1_closed(n) matches exact SAM for ALL 1 <= n <= 65536!")


if __name__ == "__main__":
    main()
