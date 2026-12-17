#!/usr/bin/env python3
"""
Verify exact piecewise-linear closed-form complexity formulas for:
  #1  (a(n), a(n)) = t(q_even(n))
  #13 (a(2n+1), a(2n+1)) = (n mod 2) ^ (floor(log2 n) mod 2)
  #19 (a(2n+a(n)), a(2n+a(n))) = t(q_1(n))
  #24 (a(2n+1-a(n)), a(2n+a(n))) = M2(n) ^ [floor(log2 n) == 1 mod 3]
  #25 (a(2n+1-a(n)), a(2n+1-a(n))) = a_19(n) ^ [floor(log2 n) == 1 mod 3]
  #6  (a(2n), a(n))
  #9  (a(2n), a(2n+a(n)))  (and #10)
  #16 (a(2n+a(n)), a(n))   (other 4-state S_4 sequence)
against exact Generalized SAM for ALL 1 <= n <= 65536 (k=8).

Also test whether #16 satisfies the same synchronization + bispecial proof as M1!
"""

from collections import defaultdict
from classify_25 import BRANCHES, generate_direct, build_universal_dfao, minimize_dfao
from m1_complexity import exact_complexity, exact_factors_of_length_2, apply_morphism_power


def eval_piecewise_from_jumps(n, small_p, p2k_fn, rs2k_fn, jumps_fn):
    """Evaluate p(n) from exact p(2^k), #RS(2^k), and jump list [(pos, delta)] on [2^k, 2^(k+1))."""
    if n < len(small_p):
        return small_p[n]
    k = n.bit_length() - 1
    lo = 1 << k
    cur_p = p2k_fn(k)
    if n == lo:
        return cur_p
    # #RS(m) starts at rs2k_fn(k) at m = lo; jump (pos, delta) means #RS(pos+1) = #RS(pos) + delta.
    # Remember p(m+1) - p(m) = #RS(m).
    # So on [lo, pos_1 + 1], slope is rs_0; on [pos_1 + 1, pos_2 + 1], slope is rs_0 + d_1, etc.
    jumps = sorted(jumps_fn(k))
    cur_x = lo
    cur_rs = rs2k_fn(k)
    for pos, delta in jumps:
        end_x = pos + 1
        if n <= end_x:
            return cur_p + cur_rs * (n - cur_x)
        cur_p += cur_rs * (end_x - cur_x)
        cur_x = end_x
        cur_rs += delta
    return cur_p + cur_rs * (n - cur_x)


def verify_seq(label, fname, gname, min_k, p2k_fn, rs2k_fn, jumps_fn, k_sam=8):
    fc = dict((b[0], b[2]) for b in BRANCHES)[fname]
    gc = dict((b[0], b[2]) for b in BRANCHES)[gname]
    a = generate_direct(fname, gname, N=512)
    i4, d4, o4, _ = build_universal_dfao(fc, gc, a)
    mi4, md4, mo4 = minimize_dfao(i4, d4, o4, 4)
    _, _, p, rs = exact_complexity(md4, mo4, mi4, k=k_sam)
    max_n = (1 << (2 * k_sam))
    small_p = p[: (1 << min_k)]
    for n in range(1, max_n + 1):
        got = eval_piecewise_from_jumps(n, small_p, p2k_fn, rs2k_fn, jumps_fn)
        if got != p[n]:
            raise AssertionError(f"{label} MISMATCH at n={n}: got {got}, expected {p[n]} (RS={rs[n]})")
    print(f"[VERIFIED 100% on 1..{max_n}] {label} ({fname}, {gname}) for all k >= {min_k}")


def check_sync_16():
    """Check synchronization lengths of x_16 and a_16 for #16 (a(2n+a(n)), a(n))."""
    fc = dict((b[0], b[2]) for b in BRANCHES)["a(2n+a(n))"]
    gc = dict((b[0], b[2]) for b in BRANCHES)["a(n)"]
    a = generate_direct("a(2n+a(n))", "a(n)", N=512)
    i4, d4, o4, _ = build_universal_dfao(fc, gc, a)
    mi4, md4, mo4 = minimize_dfao(i4, d4, o4, 4)
    print(f"\n#16 minimal base-4 morphism: {md4}, tau={mo4}")
    firsts = [md4[s][0] for s in range(4)]
    lasts = [md4[s][3] for s in range(4)]
    print(f"  first letters: {firsts} (bijective? {len(set(firsts))==4})")
    print(f"  last  letters: {lasts} (bijective? {len(set(lasts))==4})")
    L1, L2 = exact_factors_of_length_2(md4, mi4)
    print(f"  L1={L1}, |L2|={len(L2)}")

    # Find exact sync length of x_16 and a_16
    blocks3 = {s: tuple(apply_morphism_power(md4, [s], 3)) for s in L1}
    words3 = [blocks3[u] + blocks3[v] for u, v in L2]
    sync_x = None
    for n in range(1, 60):
        mods = defaultdict(set)
        for W in words3:
            for i in range(len(W) - n + 1):
                mods[W[i : i + n]].add(i % 4)
        if all(len(ms) == 1 for ms in mods.values()):
            sync_x = n
            break
    blocks3t = {s: tuple(mo4[c] for c in blocks3[s]) for s in L1}
    words3t = [blocks3t[u] + blocks3t[v] for u, v in L2]
    sync_a = None
    for n in range(1, 60):
        mods = defaultdict(set)
        for W in words3t:
            for i in range(len(W) - n + 1):
                mods[W[i : i + n]].add(i % 4)
        if all(len(ms) == 1 for ms in mods.values()):
            sync_a = n
            break
    print(f"  Exact mod-4 sync length: x_16 -> {sync_x}, a_16 -> {sync_a}")


def main():
    # #1: (a(n), a(n)) = t(q_even(n)), valid for k >= 4
    verify_seq(
        "#1 t(q_even)", "a(n)", "a(n)", 4,
        p2k_fn=lambda k: (5 * (1 << (k - 1)) - 2) if k % 2 == 0 else (3 * (1 << k) - 2),
        rs2k_fn=lambda k: 2,
        jumps_fn=lambda k: [(1 << k, +2), (7 * (1 << (k - 2)), -2)] if k % 2 == 0 else [],
    )

    # #13: (a(2n+1), a(2n+1)), valid for k >= 3
    verify_seq(
        "#13 alt-dyadic", "a(2n+1)", "a(2n+1)", 3,
        p2k_fn=lambda k: 5 * (1 << (k - 1)),
        rs2k_fn=lambda k: 2,
        jumps_fn=lambda k: [(1 << k, +1), (3 * (1 << (k - 1)), -1)],
    )

    # #19: (a(2n+a(n)), a(2n+a(n))) = t(q_1(n)), valid for k >= 5
    verify_seq(
        "#19 t(q_1)", "a(2n+a(n))", "a(2n+a(n))", 5,
        p2k_fn=lambda k: (5 * (1 << (k - 1)) - 2) if k % 3 == 2 else (3 * (1 << k) - 2),
        rs2k_fn=lambda k: 2,
        jumps_fn=lambda k: (
            [(1 << k, +2), (3 * (1 << (k - 1)), -2)] if k % 3 == 0 else
            [] if k % 3 == 1 else
            [(1 << k, +2), (7 * (1 << (k - 2)), -2)]
        ),
    )

    # #24: (a(2n+1-a(n)), a(2n+a(n))) = M2 ^ [floor(log2 n)==1 mod 3], valid for k >= 4
    verify_seq(
        "#24 5-state DN-1", "a(2n+1-a(n))", "a(2n+a(n))", 4,
        p2k_fn=lambda k: (
            3 * (1 << k) - 2 if k % 3 == 0 else
            13 * (1 << (k - 2)) - 2 if k % 3 == 1 else
            7 * (1 << (k - 1)) - 3
        ),
        rs2k_fn=lambda k: 3 if k % 3 == 2 else 2,
        jumps_fn=lambda k: (
            [(1 << k, +2), (7 * (1 << (k - 2)), -2)] if k % 3 == 0 else
            [(1 << k, +2), (7 * (1 << (k - 2)), -1)] if k % 3 == 1 else
            [(3 * (1 << (k - 1)), -1)]
        ),
    )

    # #25: (a(2n+1-a(n)), a(2n+1-a(n))) = a_19 ^ [floor(log2 n)==1 mod 3], valid for k >= 6
    verify_seq(
        "#25 5-state DN-2", "a(2n+1-a(n))", "a(2n+1-a(n))", 6,
        p2k_fn=lambda k: (
            53 * (1 << (k - 4)) - 4 if k % 3 == 0 else
            13 * (1 << (k - 2)) - 2 if k % 3 == 1 else
            21 * (1 << (k - 3)) - 2
        ),
        rs2k_fn=lambda k: 4 if k % 3 == 0 else 2,
        jumps_fn=lambda k: (
            [(1 << k, +1), (19 * (1 << (k - 4)), -1), (3 * (1 << (k - 1)), -2)] if k % 3 == 0 else
            [] if k % 3 == 1 else
            [(1 << k, +2)]
        ),
    )

    # #6: (a(2n), a(n)), valid for k >= 4
    verify_seq(
        "#6 run-length", "a(2n)", "a(n)", 4,
        p2k_fn=lambda k: 17 * (1 << (k - 1)) - (16 if k % 2 == 0 else 20),
        rs2k_fn=lambda k: 8,
        jumps_fn=lambda k: (
            [((1 << k) + 2, +2), (5 * (1 << (k - 2)), -2)] if k % 2 == 0 else
            [(1 << k, +2), (5 * (1 << (k - 2)) + 2, -2)]
        ),
    )

    # #9: (a(2n), a(2n+a(n))) (and #10), valid for k >= 5
    verify_seq(
        "#9 3-state nested", "a(2n)", "a(2n+a(n))", 5,
        p2k_fn=lambda k: 23 * (1 << (k - 2)) - (11 if k % 3 == 1 else 9),
        rs2k_fn=lambda k: 5,
        jumps_fn=lambda k: (
            [((1 << k) + 2, +1), (7 * (1 << (k - 2)), -1)] if k % 3 == 0 else
            [(1 << k, +1), (7 * (1 << (k - 2)) + 2, -1)] if k % 3 == 1 else
            [(1 << k, +1), (7 * (1 << (k - 2)), -1)]
        ),
    )

    # #16: (a(2n+a(n)), a(n)), valid for k >= 5
    def jumps_16(k):
        r = k % 6
        b4 = 1 << k
        b5 = 5 * (1 << (k - 2))
        b7 = 7 * (1 << (k - 2))
        if r == 5:
            return [(b4, +1), (b4 + 4, +1), (b5 + 2, -1), (b7 + 2, -1)]
        elif r == 0:
            return [(b4, +2), (b5, -1), (b7, -1)]
        elif r == 1:
            return [(b4 + 2, +2), (b5 + 4, -1), (b7, -1)]
        elif r == 2:
            return [(b4, +1), (b4 + 2, +1), (b5, -1), (b7 + 2, -1)]
        else:  # r == 3 or r == 4
            return [(b4, +1), (b4 + 2, +1), (b5 + 2, -1), (b7, -1)]

    verify_seq(
        "#16 other 4-state S4", "a(2n+a(n))", "a(n)", 5,
        p2k_fn=lambda k: 13 * (1 << k) - 44,
        rs2k_fn=lambda k: 12,
        jumps_fn=jumps_16,
    )

    check_sync_16()


if __name__ == "__main__":
    main()
