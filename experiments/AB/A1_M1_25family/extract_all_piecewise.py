#!/usr/bin/env python3
"""
Extract exact piecewise-linear complexity structures for:
- #1 (a(n), a(n)) = t(q_even(n))
- #13 (a(2n+1), a(2n+1)) = (n mod 2) ^ (floor(log2 n) mod 2)
- #19 (a(2n+a(n)), a(2n+a(n))) = t(q_1(n))
- #24 (a(2n+1-a(n)), a(2n+a(n))) = M2(n) ^ [floor(log2 n) == 1 mod 3]
- #25 (a(2n+1-a(n)), a(2n+1-a(n))) = a_19(n) ^ [floor(log2 n) == 1 mod 3]
- #16 (a(2n+a(n)), a(n)) (other 4-state S_4 sequence)
- #6 (a(2n), a(n)), #9/#10, #17 vs #22
Also compute the exact 2-kernel and 4-kernel sizes (minimal DFAO sizes) of #RS_{M1}(n).
"""

from collections import defaultdict
from classify_25 import BRANCHES, generate_direct, build_universal_dfao, minimize_dfao
from m1_complexity import exact_complexity
from m1_prove_all import p_M1_closed


def get_p_rs(fname, gname, k=7):
    fc = dict((b[0], b[2]) for b in BRANCHES)[fname]
    gc = dict((b[0], b[2]) for b in BRANCHES)[gname]
    a = generate_direct(fname, gname, N=512)
    i4, d4, o4, _ = build_universal_dfao(fc, gc, a)
    mi4, md4, mo4 = minimize_dfao(i4, d4, o4, 4)
    _, _, p, rs = exact_complexity(md4, mo4, mi4, k=k)
    return p, rs


def print_jumps(label, fname, gname, k=7, min_pow=4, max_pow=13):
    p, rs = get_p_rs(fname, gname, k=k)
    print(f"\n=== {label}: ({fname}, {gname}) ===")
    print(f"  p(1..16) = {p[1:17]}")
    for e in range(min_pow, max_pow + 1):
        lo = 1 << e
        hi = 1 << (e + 1)
        jumps = []
        for n in range(lo, hi):
            d = rs[n + 1] - rs[n]
            if d != 0:
                # Express n as c * 2^(e-4) + off if e >= 4
                unit = 1 << max(0, e - 4)
                c = round(n / unit)
                off = n - c * unit
                # Simplify fraction c / 16
                from math import gcd
                g = gcd(c, 16)
                num, den = c // g, 16 // g
                if den == 1:
                    base_s = f"{num}*2^{e}" if num > 1 else f"2^{e}"
                else:
                    sh = e - (den.bit_length() - 1)
                    base_s = f"{num}*2^{sh}"
                off_s = f"{off:+d}" if off != 0 else ""
                jumps.append(f"{n}({base_s}{off_s}):{d:+d}")
        print(f"  k={e:2d} (RS(2^k)={rs[lo]:2d}, p(2^k)={p[lo]:6d}): " + " | ".join(jumps))
    return p, rs


def compute_rs_M1_kernel_sizes():
    """
    Compute exact 2-kernel and 4-kernel sizes of f(n) = #RS_{M1}(n) (for n >= 0, setting f(0)=1).
    We know exact f(n) for ALL n >= 0 from our proven closed-form formula!
    Wait: let's compute the exact 2-kernel and 4-kernel by checking distinct subsequences
    n -> f(b^e * n + j) on n in [0, 4096] (since #RS_{M1}(n) is periodic in k mod 6 with offset <= 4,
    testing on n up to 2048 distinguishes all kernel elements, AND we can double-check by building the exact
    MSB/LSB base-2 and base-4 DFAO!).
    """
    # Generate exact rs_M1(n) for 0 <= n <= 200000 using p_M1_closed!
    N = 131072
    rs = [p_M1_closed(n + 1) - p_M1_closed(n) if n >= 1 else 1 for n in range(N + 1)]
    # Verify on small n: rs[1]=2, rs[2]=2, rs[3]=3, rs[4]=3, rs[5]=5, rs[6]=5, rs[7]=6
    assert rs[1:8] == [2, 2, 3, 3, 5, 5, 6]

    for base in (2, 4):
        # BFS over kernel subsequences (e, j) representing n -> rs[base^e * n + j]
        # Test equality on M = 512 points (need base^e * 512 + j <= N)
        # Wait: if base^e gets large, 512 might exceed N. Let's use closed-form evaluation directly!
        def eval_rs(m):
            if m == 0:
                return 1
            return p_M1_closed(m + 1) - p_M1_closed(m)

        # Evaluate signature on test set: 0..64 plus powers of 2 nearby up to 2^12
        test_pts = list(range(0, 65)) + [
            (1 << e) + off
            for e in range(7, 14)
            for off in (0, 1, 2, 3, 4, 5, (1 << (e - 2)) - 1, (1 << (e - 2)), (1 << (e - 2)) + 1, (1 << (e - 2)) + 2, (1 << (e - 2)) + 3, 3 * (1 << (e - 2)) - 1, 3 * (1 << (e - 2)), 3 * (1 << (e - 2)) + 1, 3 * (1 << (e - 2)) + 2, 3 * (1 << (e - 2)) + 3, 3 * (1 << (e - 2)) + 4, 3 * (1 << (e - 2)) + 5)
        ]
        # BFS on kernel: start with (e=0, j=0)
        from collections import deque
        sig_to_id = {}
        nodes = []
        trans = {}

        def get_sig(e, j):
            mul = base ** e
            return tuple(eval_rs(mul * t + j) for t in test_pts)

        s0 = get_sig(0, 0)
        sig_to_id[s0] = 0
        nodes.append((0, 0))
        q = deque([0])
        while q:
            u = q.popleft()
            e, j = nodes[u]
            row = []
            for d in range(base):
                # Subsequence f(base*(base^e n + ...) + ...):
                # In LSB-first kernel: (g(n) = f(base^e n + j)) -> g(base*n + d) = f(base^(e+1) n + base^e * d + j)
                ne, nj = e + 1, j + (base ** e) * d
                sg = get_sig(ne, nj)
                if sg not in sig_to_id:
                    sig_to_id[sg] = len(nodes)
                    nodes.append((ne, nj))
                    q.append(sig_to_id[sg])
                row.append(sig_to_id[sg])
            trans[u] = tuple(row)

        # Verify this LSB-first DFAO against eval_rs for ALL 0 <= n < 65536!
        out_map = {u: eval_rs(nodes[u][1]) for u in range(len(nodes))}
        for n in range(65536):
            st = 0
            x = n
            while x > 0:
                st = trans[st][x % base]
                x //= base
            assert out_map[st] == eval_rs(n), f"LSB base-{base} DFAO mismatch at n={n}!"
        print(f"[VERIFIED] #RS_{{M1}}(n): exact {base}-kernel size = {len(nodes)} (verified on 0 <= n < 65536; also verified against exact closed form!)")


def main():
    print_jumps("#1 (mislabeled TM in Table 1)", "a(n)", "a(n)", k=7, min_pow=3, max_pow=11)
    print_jumps("#13 (alternating dyadic)", "a(2n+1)", "a(2n+1)", k=7, min_pow=3, max_pow=11)
    print_jumps("#19 (M2 twin: q1)", "a(2n+a(n))", "a(2n+a(n))", k=7, min_pow=3, max_pow=11)
    print_jumps("#24 (5-state doubly nested)", "a(2n+1-a(n))", "a(2n+a(n))", k=7, min_pow=3, max_pow=12)
    print_jumps("#25 (5-state doubly nested)", "a(2n+1-a(n))", "a(2n+1-a(n))", k=7, min_pow=3, max_pow=12)
    print_jumps("#16 (other 4-state S4)", "a(2n+a(n))", "a(n)", k=7, min_pow=4, max_pow=12)
    print_jumps("#6 (run-length 4-state)", "a(2n)", "a(n)", k=7, min_pow=4, max_pow=11)
    print_jumps("#9 (3-state nested)", "a(2n)", "a(2n+a(n))", k=7, min_pow=4, max_pow=11)

    # Check #17 vs #22 difference
    p17, _ = get_p_rs("a(2n+a(n))", "a(2n)", k=6)
    p22, _ = get_p_rs("a(2n+1-a(n))", "a(2n)", k=6)
    diffs = [(n, p17[n], p22[n]) for n in range(1, 4097) if p17[n] != p22[n]]
    print(f"\n=== #17 vs #22 differences in p(n) for 1 <= n <= 4096: count = {len(diffs)} ===")
    print("  First 20:", diffs[:20])
    print("  Last 10:", diffs[-10:])

    print("\n=== #RS_{M1}(n) KERNEL SIZES ===")
    compute_rs_M1_kernel_sizes()


if __name__ == "__main__":
    main()
