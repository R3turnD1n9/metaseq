#!/usr/bin/env python3
"""
Investigate:
1. The exact difference D(n) = p_x(n) - p_{M1}(n) for x = sigma^omega(0).
2. All bispecial factors of x = sigma^omega(0) and their exact evolution under sigma.
3. Exact verification of the period-6 formula for #RS_{M1}(n) up to n = 65536.
4. All colliding pairs (u, v) in Fac_n(x) with tau(u) == tau(v) for small/moderate n.
"""

from collections import defaultdict
from m1_complexity import (
    SIGMA_M1,
    TAU_M1,
    exact_factors_of_length_2,
    apply_morphism_power,
    exact_complexity,
)
from m1_bispecial import compute_rs_of_uncoded


def check_period6_formula(rs, max_n):
    """
    Test our conjectured period-6 formula for #RS_{M1}(n) for all n in [32, max_n].
    For n >= 33, let k = floor(log2(n-1)), so n in (2^k, 2^(k+1)].
    Actually let's check jumps in [2^k, 2^(k+1)) directly!
    Wait: jump at m means rs[m+1] - rs[m].
    For k >= 5, #RS(2^k) = 6 ALWAYS? Let's verify!
    """
    # Check #RS(2^k) for k >= 5:
    for k in range(5, 17):
        if 2 ** k <= max_n:
            assert rs[2 ** k] == 6, f"rs[2^{k}] = {rs[2**k]} != 6"

    # Expected jump list in [2^k, 2^(k+1)) for k >= 5, by k mod 6:
    # (base_mult_of_2^(k-2), offset, delta)
    PATTERNS = {
        5: [(4, 0, +1), (4, 4, +1), (5, 2, -1), (7, 2, -1)],
        0: [(4, 0, +2), (5, 0, -1), (7, 0, -1)],
        1: [(4, 2, +2), (5, 0, -1), (7, 4, -1)],
        2: [(4, 0, +1), (4, 2, +1), (5, 2, -1), (7, 0, -1)],
        3: [(4, 0, +1), (4, 2, +1), (5, 0, -1), (7, 2, -1)],
        4: [(4, 0, +1), (4, 2, +1), (5, 0, -1), (7, 2, -1)],
    }
    mismatches = 0
    for k in range(5, 16):
        lo = 2 ** k
        hi = 2 ** (k + 1)
        if hi > max_n:
            break
        expected = defaultdict(int)
        for mult, off, d in PATTERNS[k % 6]:
            expected[mult * (2 ** (k - 2)) + off] += d
        actual = {}
        for n in range(lo, hi):
            d = rs[n + 1] - rs[n]
            if d != 0:
                actual[n] = d
        if dict(expected) != actual:
            print(f"MISMATCH at k={k}: expected {dict(expected)}, actual {actual}")
            mismatches += 1
    if mismatches == 0:
        print("Period-6 jump formula verified 100% for ALL k in [5, 15] (i.e. 32 <= n <= 65536)!")


def inspect_x_bispecials(max_n=140):
    """Find all bispecial factors of uncoded x = sigma^omega(0) for n <= max_n."""
    k = 4  # 4^4 = 256 >= max_n + 2
    L1, L2 = exact_factors_of_length_2(SIGMA_M1, 0)
    blocks = {a: tuple(apply_morphism_power(SIGMA_M1, [a], k)) for a in L1}
    words = [blocks[u] + blocks[v] for u, v in L2]

    print(f"\nExact bispecial factors of uncoded x = sigma^omega(0) for 1 <= n <= {max_n}:")
    for n in range(1, max_n + 1):
        ext = defaultdict(set)
        le = defaultdict(set)
        re = defaultdict(set)
        for W in words:
            L = len(W)
            for i in range(1, L - n):
                w = W[i : i + n]
                a, b = W[i - 1], W[i + n]
                ext[w].add((a, b))
                le[w].add(a)
                re[w].add(b)
        bs = []
        for w, ab in ext.items():
            if len(le[w]) > 1 and len(re[w]) > 1:
                m = len(ab) - len(le[w]) - len(re[w]) + 1
                bs.append((m, w, sorted(le[w]), sorted(re[w]), sorted(ab)))
        if bs:
            tot_m = sum(x[0] for x in bs)
            if tot_m != 0 or n <= 35:
                print(f"  n={n:3d}: #BS={len(bs)}, sum(m)={tot_m:+d}")
                for m, w, lset, rset, ab in bs:
                    ws = "".join(map(str, w))
                    if len(ws) > 28:
                        ws = ws[:12] + "..." + ws[-12:]
                    print(f"    m={m:+d} L={lset} R={rset} |ext|={len(ab)} w={ws}")


def inspect_collisions(ns):
    """For given lengths n, find all tau-collisions in Fac_n(x)."""
    k = 5  # 4^5 = 1024
    L1, L2 = exact_factors_of_length_2(SIGMA_M1, 0)
    blocks = {a: tuple(apply_morphism_power(SIGMA_M1, [a], k)) for a in L1}
    words = [blocks[u] + blocks[v] for u, v in L2]

    for n in ns:
        by_tau = defaultdict(set)
        for W in words:
            for i in range(len(W) - n + 1):
                u = W[i : i + n]
                tu = tuple(TAU_M1[c] for c in u)
                by_tau[tu].add(u)
        cols = [(tu, sorted(us)) for tu, us in by_tau.items() if len(us) > 1]
        deficit = sum(len(us) - 1 for _, us in cols)
        print(f"\nn={n:4d}: total colliding tau-words = {len(cols)}, D(n)=p_x(n)-p_M1(n) = {deficit}")
        for tu, us in cols[:15]:
            tus = "".join(map(str, tu))
            if len(tus) > 20:
                tus = tus[:10] + "..." + tus[-10:]
            uss = ["".join(map(str, u)) for u in us]
            if len(uss[0]) > 20:
                uss = [s[:10] + "..." + s[-10:] for s in uss]
            print(f"  tau={tus} <- {uss}")


def main():
    _, _, p8, rs8 = exact_complexity(SIGMA_M1, TAU_M1, 0, k=8)
    check_period6_formula(rs8, 65536)

    # Compare p_x(n) and p_M1(n) up to 4096
    px6, dx6 = compute_rs_of_uncoded(SIGMA_M1, 0, k=6)
    _, _, pm6, rsm6 = exact_complexity(SIGMA_M1, TAU_M1, 0, k=6)
    D = [px6[n] - pm6[n] for n in range(4097)]
    print("\nRange of D(n) = p_x(n) - p_M1(n) for 32 <= n <= 4096:", sorted(set(D[32:])))
    print("RLE of D(n) for 1 <= n <= 4096:")
    start = 1
    for n in range(2, 4098):
        if n == 4097 or D[n] != D[start]:
            print(f"  n in [{start:4d}, {n-1:4d}]: D(n) = {D[start]}")
            start = n

    inspect_x_bispecials(max_n=85)
    inspect_collisions([32, 64, 65, 66, 128, 129, 130, 131, 256, 258, 321, 322])


if __name__ == "__main__":
    main()
