#!/usr/bin/env python3
"""
Experiment 5: Checking the exact combinatorial proof ingredients for
Class1b-simple:
    a(0) = 0, a(1) = 1,
    a(2n) = 1 - a(2n - 1 - a(n)),
    a(2n+1) = a(2n - a(n))   (n >= 1).
"""

from collections import Counter


def main():
    N = 1 << 20
    a = [0] * N
    a[0], a[1] = 0, 1
    for n in range(1, N // 2):
        a[2 * n] = 1 - a[2 * n - 1 - a[n]]
        a[2 * n + 1] = a[2 * n - a[n]]
    s = "".join(str(x) for x in a)

    # 1. Check 000 and 111 occurrences and max gap between them
    triples = [i for i in range(N - 2) if s[i : i + 3] in ("000", "111")]
    even_triples = [i for i in triples if i % 2 == 0]
    gaps = [triples[i + 1] - triples[i] for i in range(len(triples) - 1)]
    print(f"Total 000/111 in N={N}: {len(triples)}, at even indices: {len(even_triples)}")
    print(f"Max gap between consecutive 000/111: {max(gaps)}")
    print(f"Top 10 gaps: {sorted(gaps, reverse=True)[:10]}")

    # 2. Check even-aligned vs odd-aligned factor overlap for L = 1..20!
    print("\nEven vs Odd aligned factor overlap on N = 262144:")
    M = 262144
    for L in range(1, 21):
        ev = {s[i : i + L] for i in range(0, M - L, 2)}
        od = {s[i : i + L] for i in range(1, M - L, 2)}
        both = ev & od
        print(f"  L={L:2d}: |even|={len(ev):4d}, |odd|={len(od):4d}, |overlap|={len(both):3d}, total={len(ev|od):4d}")

    # 3. Check complement symmetry of factors and of preceding state sets S(w)!
    print("\nComplement closure of factors and S(w) on N = 262144:")
    for L in [2, 4, 6, 8, 10, 12]:
        fac_states = {}
        for i in range(2, M // 2 - L):
            w = s[i : i + L]
            st = (a[2 * i - 2], a[2 * i - 1])
            fac_states.setdefault(w, set()).add(st)
        # Check if every w has comp(w) in fac_states
        def comp_w(w):
            return "".join("1" if c == "0" else "0" for c in w)
        def comp_st(st):
            return (1 - st[0], 1 - st[1])
        w_comp_closed = all(comp_w(w) in fac_states for w in fac_states)
        st_comp_closed = sum(
            1 for w, sts in fac_states.items()
            if all(comp_st(st) in sts for st in sts)
        )
        print(f"  L={L:2d}: #fac={len(fac_states):4d}, w-comp-closed={w_comp_closed}, "
              f"S(w)-comp-closed={st_comp_closed}/{len(fac_states)}")

    # 4. WAIT A SECOND! Look at the ACTUAL structure of a(n) at powers of 2!
    # Check a[2^k : 2^(k+1)]! Is there a recursive block structure in a?!
    print("\nChecking blocks a[2^k .. 2^(k+1)-1] and complement relations:")
    for k in range(1, 7):
        blk = s[1 << k : 1 << (k + 1)]
        print(f"  k={k} (len {1<<k:2d}): {blk}")

    # 5. Check the FIRST occurrence of each state P for a few factors of length 4!
    print("\nFirst occurrences of w='0111' and its preceding states P_{n-1}:")
    occs = []
    for n in range(2, 500):
        if s[n : n + 4] == "0111":
            st = (a[2 * n - 2], a[2 * n - 1])
            occs.append((n, bin(n)[2:], st))
    for item in occs[:12]:
        print(" ", item)

    # 6. Check a(2n+1) = y_n: remember y_n = y_{n-1} ^ (1 - a(n))!
    # Look at the cumulative sum of zeros Z(n) = #{1 <= k <= n : a(k) = 0} mod 2!
    # Wait: what is Z(2n) mod 2?!
    # Compute Z(2n) = #{k <= 2n : a(k) = 0}!
    # Count zeros in each pair P_k = (x_k, y_k)!
    #   - If a(k) = 0: P_k = (1-y_{k-1}, 1-y_{k-1}) -> TWO identical bits -> #zeros in P_k is EVEN (0 or 2)!
    #   - If a(k) = 1: P_k = (1-x_{k-1}, y_{k-1}) -> #zeros in P_k is 0, 1, or 2!
    # Wait: check Z(n) mod 2 directly on a!
    print("\nChecking #zeros in P_k = (a(2k), a(2k+1)) mod 2:")
    # Notice: (x_k + y_k) mod 2!
    #   If a(k) = 0: x_k = y_k, so x_k ^ y_k = 0!
    #   If a(k) = 1: x_k ^ y_k = (1 ^ x_{k-1}) ^ y_{k-1} = 1 ^ (x_{k-1} ^ y_{k-1})!
    # OH!! MY!! GOD!! STOP EVERYTHING!!
    # LET d_k := x_k ^ y_k = a(2k) ^ a(2k+1)!!
    # THEN:
    #   - If a(k) = 0: d_k = 0 (RESET to 0!)
    #   - If a(k) = 1: d_k = 1 ^ d_{k-1} (FLIP!)
    # SO d_k = (length of current trailing run of 1s in a[1..k]) mod 2!!
    ok_d = True
    d = a[2] ^ a[3]
    for k in range(2, 10000):
        d = 0 if a[k] == 0 else (1 ^ d)
        if (a[2 * k] ^ a[2 * k + 1]) != d:
            ok_d = False
            break
    print(f"  EXACT IDENTITY d_k = a(2k)^a(2k+1) = (run-of-1s length at k) mod 2: {ok_d}")

    # 7. Check whether EVERY 4-bit block at even indices has a simple structure,
    #    and check if a(2n+1) (odd subsequence) or a(2n) has a simpler recurrence!
    print("\nCheck runs of 0s and 1s in a:")
    runs_0 = Counter()
    runs_1 = Counter()
    cur_v, cur_l = a[0], 1
    for i in range(1, M):
        if a[i] == cur_v:
            cur_l += 1
        else:
            (runs_0 if cur_v == 0 else runs_1)[cur_l] += 1
            cur_v, cur_l = a[i], 1
    print("  0-runs:", dict(sorted(runs_0.items())))
    print("  1-runs:", dict(sorted(runs_1.items())))


if __name__ == "__main__":
    main()
