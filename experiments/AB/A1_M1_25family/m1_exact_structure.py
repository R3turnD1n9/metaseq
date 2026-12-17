#!/usr/bin/env python3
"""
Check recognizability / synchronization of sigma (M1) and exact relation between
Fac_n(x), BS(x), and tau-collisions D(n) = p_x(n) - p_{M1}(n).
"""

from collections import defaultdict
from m1_complexity import SIGMA_M1, TAU_M1, exact_factors_of_length_2, apply_morphism_power


def check_mod4_alignments(max_n=100):
    """
    For each factor w of x = sigma^omega(0) of length n, find all positions (mod 4)
    where w occurs in x!
    Using exact L2(x) and sigma^k(uv) with k=4 (4^4 = 256).
    Note: every aligned block sigma^k(u) starts at 0 mod 4.
    """
    k = 4
    L1, L2 = exact_factors_of_length_2(SIGMA_M1, 0)
    blocks = {a: tuple(apply_morphism_power(SIGMA_M1, [a], k)) for a in L1}
    words = [blocks[u] + blocks[v] for u, v in L2]

    max_ambig_len = 0
    for n in range(1, max_n + 1):
        mods = defaultdict(set)
        for W in words:
            for i in range(len(W) - n + 1):
                mods[W[i : i + n]].add(i % 4)
        ambig = [(w, sorted(ms)) for w, ms in mods.items() if len(ms) > 1]
        if ambig:
            max_ambig_len = n
            print(f"  n={n:2d}: {len(ambig)} words with multiple mod-4 alignments; examples: {[(''.join(map(str,w)), ms) for w, ms in ambig[:5]]}")
    print(f"Maximum length of a factor of x with >1 mod-4 alignment (up to n={max_n}): {max_ambig_len}")


def check_mod4_alignments_tau(max_n=100):
    """Same for tau(x) = M1!"""
    k = 4
    L1, L2 = exact_factors_of_length_2(SIGMA_M1, 0)
    blocks = {a: tuple(TAU_M1[c] for c in apply_morphism_power(SIGMA_M1, [a], k)) for a in L1}
    words = [blocks[u] + blocks[v] for u, v in L2]

    max_ambig_len = 0
    for n in range(1, max_n + 1):
        mods = defaultdict(set)
        for W in words:
            for i in range(len(W) - n + 1):
                mods[W[i : i + n]].add(i % 4)
        ambig = [(w, sorted(ms)) for w, ms in mods.items() if len(ms) > 1]
        if ambig:
            max_ambig_len = n
            if n <= 35 or n % 5 == 0:
                print(f"  tau n={n:2d}: {len(ambig)} binary words with multiple mod-4 alignments")
    print(f"Maximum length of a factor of M1 with >1 mod-4 alignment (up to n={max_n}): {max_ambig_len}")


def trace_bispecials_of_x():
    """
    Check how every bispecial factor of x of length n >= 8 desubstitutes under sigma!
    Wait: for each BS factor w of length n in [8, 128], find its unique mod-4 start r,
    its preimage under sigma, and verify sigma maps BS(n) -> BS(4n) (with possible shifts)!
    """
    k = 4
    L1, L2 = exact_factors_of_length_2(SIGMA_M1, 0)
    blocks = {a: tuple(apply_morphism_power(SIGMA_M1, [a], k)) for a in L1}
    words = [blocks[u] + blocks[v] for u, v in L2]

    # Map each 4-block sigma(a) back to a
    inv_sigma = {SIGMA_M1[a]: a for a in L1}

    print("\nBispecial factors of x for 4 <= n <= 130 with their mod-4 alignment & desubstitution:")
    for n in range(4, 131):
        ext = defaultdict(set)
        le = defaultdict(set)
        re = defaultdict(set)
        mods = defaultdict(set)
        for W in words:
            for i in range(1, len(W) - n):
                w = W[i : i + n]
                a, b = W[i - 1], W[i + n]
                ext[w].add((a, b))
                le[w].add(a)
                re[w].add(b)
                mods[w].add(i % 4)
        for w, ab in ext.items():
            if len(le[w]) > 1 and len(re[w]) > 1:
                m = len(ab) - len(le[w]) - len(re[w]) + 1
                ms = sorted(mods[w])
                # If unique mod-4 alignment r:
                pre = ""
                if len(ms) == 1:
                    r = ms[0]
                    # Start of first full 4-block inside w:
                    s0 = (4 - r) % 4
                    end_full = s0 + 4 * ((n - s0) // 4)
                    pref = w[:s0]
                    suff = w[end_full:]
                    core = [inv_sigma[w[j : j + 4]] for j in range(s0, end_full, 4)]
                    pre = f"r={r} pref={''.join(map(str,pref))} core={''.join(map(str,core))} suff={''.join(map(str,suff))}"
                else:
                    pre = f"AMBIG mods={ms}"
                print(f"  n={n:3d} m={m:+d} L={sorted(le[w])} R={sorted(re[w])} |E|={len(ab)} | {pre}")


def inspect_tau_collisions_structure():
    """
    For n >= 32, check how EVERY pair (u, v) in Fac_n(x) with tau(u) == tau(v) differs!
    """
    k = 5
    L1, L2 = exact_factors_of_length_2(SIGMA_M1, 0)
    blocks = {a: tuple(apply_morphism_power(SIGMA_M1, [a], k)) for a in L1}
    words = [blocks[u] + blocks[v] for u, v in L2]

    print("\nChecking where tau-colliding pairs (u, v) in Fac_n(x) differ for n in [32, 34, 37, 42, 64, 130, 131, 256, 258, 260]:")
    for n in [32, 34, 37, 42, 64, 130, 131, 256, 258, 260]:
        by_tau = defaultdict(set)
        mods_of_u = defaultdict(set)
        for W in words:
            for i in range(len(W) - n + 1):
                u = W[i : i + n]
                tu = tuple(TAU_M1[c] for c in u)
                by_tau[tu].add(u)
                mods_of_u[u].add(i % 4)
        diff_positions = set()
        mod_pairs = set()
        triple_count = 0
        quad_count = 0
        for tu, us in by_tau.items():
            if len(us) > 1:
                us = sorted(us)
                if len(us) == 3:
                    triple_count += 1
                elif len(us) >= 4:
                    quad_count += 1
                for idx1 in range(len(us)):
                    for idx2 in range(idx1 + 1, len(us)):
                        u1, u2 = us[idx1], us[idx2]
                        # Check positions where u1 != u2 relative to ends
                        dpos = tuple(j if j < n // 2 else j - n for j in range(n) if u1[j] != u2[j])
                        diff_positions.add(dpos)
                        mod_pairs.add((tuple(sorted(mods_of_u[u1])), tuple(sorted(mods_of_u[u2]))))
        D = sum(len(us) - 1 for us in by_tau.values() if len(us) > 1)
        print(f"  n={n:3d}: D={D:2d}, triples={triple_count}, quads={quad_count}, diff_pos={sorted(diff_positions)}, mod_pairs={sorted(mod_pairs)}")


if __name__ == "__main__":
    check_mod4_alignments(60)
    check_mod4_alignments_tau(60)
    trace_bispecials_of_x()
    inspect_tau_collisions_structure()
