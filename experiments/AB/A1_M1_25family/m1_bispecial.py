#!/usr/bin/env python3
"""
Analyze exact #RS_{M1}(n) up to n = 16384 (and 65536), and extract the exact
bispecial factors of both M_1 = tau(x) and the uncoded fixed point x = sigma^omega(0).
"""

import time
from m1_complexity import (
    SIGMA_M1,
    TAU_M1,
    exact_factors_of_length_2,
    apply_morphism_power,
    exact_complexity,
)


def analyze_jumps(rs, max_n):
    print(f"\nJumps in #RS(n) (i.e. #RS(n+1) - #RS(n) != 0) for 1 <= n < {max_n}:")
    for k in range(3, 20):
        lo = 2 ** k
        hi = 2 ** (k + 1)
        if lo >= max_n:
            break
        jumps = []
        for n in range(lo, min(hi, max_n)):
            d = rs[n + 1] - rs[n]
            if d != 0:
                # Express n relative to 2^k, 5*2^(k-2), 7*2^(k-2)
                cands = [
                    (f"2^{k}", 2 ** k),
                    (f"5*2^{k-2}", 5 * (2 ** (k - 2))),
                    (f"6*2^{k-2}", 6 * (2 ** (k - 2))),
                    (f"7*2^{k-2}", 7 * (2 ** (k - 2))),
                ]
                best_lbl, best_base = min(cands, key=lambda t: abs(n - t[1]))
                off = n - best_base
                sign = "+" if off >= 0 else ""
                jumps.append(f"{n} ({best_lbl}{sign}{off}): {d:+d}")
        print(f"  k={k:2d} [{lo:5d}, {hi:5d}): " + " | ".join(jumps))


def compute_rs_of_uncoded(sigma, init_letter, k):
    """Exact complexity of uncoded fixed point x = sigma^omega(init_letter) up to 4^k+1."""
    from m1_complexity import GeneralizedSAM
    q = len(sigma[init_letter])
    L1, L2 = exact_factors_of_length_2(sigma, init_letter)
    blocks = {a: bytes(apply_morphism_power(sigma, [a], k)) for a in L1}
    sam = GeneralizedSAM()
    for u, v in L2:
        sam.add_word(blocks[u] + blocks[v])
    max_n = q ** k + 1
    p = sam.factor_counts(max_n)
    diff1 = [p[n + 1] - p[n] for n in range(max_n)]
    return p, diff1


def find_bispecials_M1(max_n, k):
    """
    Find all bispecial factors of M1 of length <= max_n (must have max_n + 2 <= 4^k + 1)
    together with their left/right extension sets and multiplicity m(w).
    """
    L1, L2 = exact_factors_of_length_2(SIGMA_M1, 0)
    blocks = {a: bytes(TAU_M1[x] for x in apply_morphism_power(SIGMA_M1, [a], k)) for a in L1}
    words = [blocks[u] + blocks[v] for u, v in L2]

    # Wait: to inspect bispecials at jump lengths, we only need specific lengths!
    return words


def inspect_bispecials_at_lengths(words, lengths):
    for n in lengths:
        ext = {}  # w -> set of (a, b) such that a w b occurs
        left_ext = {}
        right_ext = {}
        for W in words:
            L = len(W)
            for i in range(1, L - n):
                w = W[i : i + n]
                a = W[i - 1]
                b = W[i + n]
                if w not in ext:
                    ext[w] = set()
                    left_ext[w] = set()
                    right_ext[w] = set()
                ext[w].add((a, b))
                left_ext[w].add(a)
                right_ext[w].add(b)
        bs = []
        for w, ab in ext.items():
            if len(left_ext[w]) == 2 and len(right_ext[w]) == 2:
                m = len(ab) - len(left_ext[w]) - len(right_ext[w]) + 1
                bs.append((m, w, sorted(ab)))
        if bs:
            summary = [(m, len(ab), w[:8].decode() if isinstance(w, str) else "".join(map(str, w[:10])), "".join(map(str, w[-10:]))) for m, w, ab in bs]
            print(f"  n={n:4d}: {len(bs)} BS factors, sum(m)={sum(x[0] for x in bs):+d}:")
            for m, w, ab in bs:
                ws = "".join(map(str, w))
                if len(ws) > 24:
                    ws = ws[:12] + "..." + ws[-12:]
                print(f"    m={m:+d} |ab|={len(ab)} ab={ab} w={ws}")


def main():
    t0 = time.time()
    _, _, p7, rs7 = exact_complexity(SIGMA_M1, TAU_M1, 0, k=7)
    t1 = time.time()
    print(f"k=7 (n <= 16385) computed in {t1-t0:.2f}s")
    analyze_jumps(rs7, 16384)

    print("\nValues of p_M1(2^e) - (7*2^e - 18) for e=1..14:")
    for e in range(1, 15):
        n = 2 ** e
        val = p7[n]
        print(f"  e={e:2d}, n={n:5d}: p(n)={val:7d}, p(n)-(7*2^e-18) = {val - (7*n - 18)}")

    # Also check uncoded fixed point x = sigma^omega(0)
    px, dx = compute_rs_of_uncoded(SIGMA_M1, 0, k=6)
    print("\nUncoded fixed point x = sigma^omega(0): jumps in p_x(n+1)-p_x(n) for n < 4096:")
    analyze_jumps(dx, 4096)
    print("\nUncoded p_x(2^e) for e=1..12:")
    for e in range(1, 13):
        n = 2 ** e
        print(f"  e={e:2d}, n={n:4d}: p_x(n)={px[n]:6d}")

    # Check k=8!
    t2 = time.time()
    _, _, p8, rs8 = exact_complexity(SIGMA_M1, TAU_M1, 0, k=8)
    t3 = time.time()
    print(f"\nk=8 (n <= 65537) computed in {t3-t2:.2f}s")
    analyze_jumps(rs8, 65536)
    for e in range(13, 17):
        n = 2 ** e
        val = p8[n]
        print(f"  e={e:2d}, n={n:5d}: p(n)={val:7d}, p(n)-(7*2^e-18) = {val - (7*n - 18)}")


if __name__ == "__main__":
    main()
