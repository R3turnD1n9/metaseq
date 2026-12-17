#!/usr/bin/env python3
"""
Experiment 6: Finding a 100% elementary, self-contained proof of superlinear
factor complexity (or Cobham gap violation) for a same-level (q=2, t=0, i_0=1)
binary recurrence!
"""

from collections import Counter


def test_class1b_structure():
    print("=" * 76)
    print("PART 1: Checking exact block/subsequence structure of Class1b-simple")
    print("=" * 76)
    N = 1 << 18
    a = [0] * N
    a[0], a[1] = 0, 1
    for n in range(1, N // 2):
        a[2 * n] = 1 - a[2 * n - 1 - a[n]]
        a[2 * n + 1] = a[2 * n - a[n]]
    s = "".join(str(x) for x in a)

    # Remember: P_n = (x_n, y_n) with:
    #   T(P, 0): (u, v) -> (1-v, 1-v)
    #   T(P, 1): (u, v) -> (1-u, v)
    # Notice! What is the orbit of a word w under T?
    # Look at the 2-bit state P_n for n = 2^k - 1 (just BEFORE block [2^k, 2^(k+1)-1]):
    print("States P_{2^k - 1} right before block B_k = a[2^k .. 2^(k+1)-1]:")
    for k in range(1, 17):
        idx = (1 << k) - 1
        print(f"  k={k:2d}: P_{{2^k-1}} = ({a[2*idx]}, {a[2*idx+1]}), "
              f"start of B_{{k+1}} = {s[1<<(k+1) : (1<<(k+1))+16]}")

    # Check if there is a tiny word u (like '0111' or '000') that occurs at
    # infinitely many positions with BOTH states (u, v) and (1-u, 1-v), AND
    # check its images under T^k!
    # Wait: if a word u occurs with BOTH P and comp(P), then T(P, u) and
    # T(comp(P), u) = comp(T(P, u)) BOTH occur in a!
    # WAIT A SECOND!!
    # What about T(P_1, T(P, u)) and T(P_2, comp(T(P, u)))?!
    # Check ALL 4 states before u='000' and u='111' and u='0001' etc.!
    for w in ["000", "111", "01000", "10111", "01110", "10001"]:
        sts = set()
        for n in range(2, 10000):
            if s[n : n + len(w)] == w:
                sts.add((a[2 * n - 2], a[2 * n - 1]))
        print(f"  w={w:6s}: preceding states P_{{n-1}} in n<10000 = {sorted(sts)}")

    # WAIT A SECOND! Look at the ODD subsequence y_n = a(2n+1) ALONE!
    # Remember: y_n = y_{n-1} ^ (1 - a(n))!
    # What is the factor complexity of y_n = a(2n+1) ALONE?!
    # And what is the relation between y_n and a(n)?!
    # Check: a(n) = 1 ^ y_n ^ y_{n-1}!
    # So y and a have essentially the SAME factor complexity!
    # Wait: look at a(4n+3) = y_{2n+1} and a(4n+1) = y_{2n}:
    #   y_{2n}   = y_{2n-1} ^ (1 - a(2n))
    #   y_{2n+1} = y_{2n}   ^ (1 - a(2n+1)) = y_{2n} ^ (1 - y_n)
    # Wait: check the 2-step map on (x_n, y_n) -> (x_{2n}, y_{2n}, x_{2n+1}, y_{2n+1})!
    # Even better: check if ANY subword of a of length L = 2^k has > c * k * 2^k
    # distinct shifts, OR check how T^r acts on the 4-state set!
    # Wait: suppose w is a factor of length L that occurs at n with state P
    # AND at m with state Q. Let's check for small k how many distinct states
    # precede B_k = a[2^k .. 2^(k+1)-1]!
    print("\nChecking occurrences of prefix blocks B_k = a[2^k .. 2^(k+1)-1] in a[0..N/2]:")
    for k in range(1, 9):
        bk = s[1 << k : 1 << (k + 1)]
        occs = []
        pos = s.find(bk, 2)
        while pos != -1 and pos < N // 2 and len(occs) < 50:
            occs.append((pos, (a[2 * pos - 2], a[2 * pos - 1])))
            pos = s.find(bk, pos + 1)
        sts = sorted({st for _, st in occs})
        print(f"  B_{k} (len {1<<k:3d}): found {len(occs)} occs, distinct P-states={sts}")


def search_gap_or_simple_same_level():
    print("\n" + "=" * 76)
    print("PART 2: Searching for a same-level (q=2, t=0, i_0=1) binary recurrence")
    print("        with SPARSE / GROWING-GAP / EXPLICIT CLOSED-FORM non-automaticity")
    print("=" * 76)
    # Look! What if we search ALL binary recurrences of the form:
    #   a(2n)   = f0(a(2n-1), a(2n-2), a(n))
    #   a(2n+1) = f1(a(2n),   a(2n-1), a(n))
    # That's 256 x 256 = 65536 pairs! Wait: in pure Python, checking 65536 pairs
    # on N=512 takes ~15 seconds, OR let's filter for sparse/unbounded-run/high-complexity!
    # Better: check ALL 256 single-rule recurrences a(n) = f(a(n-1), a(n-2), a(n//2)) first!
    N = 4096
    print("Scanning ALL 256 uniform same-level rules: a(n) = f(a(n-1), a(n-2), a(n//2))")
    hits = []
    for f in range(256):
        for init in [(0, 1), (1, 0), (0, 0), (1, 1)]:
            a = [0] * N
            a[0], a[1] = init
            for n in range(2, N):
                idx = (a[n - 1] << 2) | (a[n - 2] << 1) | a[n >> 1]
                a[n] = (f >> idx) & 1
            # Check if sparse (infinite, density -> 0) OR high factor complexity!
            ones = sum(a)
            if 10 <= ones <= 300:
                # Sparse candidate! Check gaps between 1s!
                pos = [i for i, v in enumerate(a) if v == 1]
                if pos[-1] > N // 2:
                    gaps = [pos[i + 1] - pos[i] for i in range(len(pos) - 1)]
                    hits.append(("SPARSE", f, init, ones, pos[:15], gaps[-8:]))
            else:
                # Check factor complexity at n=16
                st = "".join(str(x) for x in a[:2048])
                p16 = len({st[i : i + 16] for i in range(2048 - 16)})
                if p16 > 120:
                    hits.append(("HIGH_FC", f, init, p16, a[:32], None))
    print(f"Found {len(hits)} interesting uniform rules out of 1024!")
    seen = set()
    for item in hits:
        kind, f, init = item[0], item[1], item[2]
        if (kind, f) in seen:
            continue
        seen.add((kind, f))
        if kind == "SPARSE":
            print(f"  [SPARSE] f={f:08b} init={init} #ones={item[3]} pos[:15]={item[4]} last_gaps={item[5]}")
        else:
            print(f"  [HIGH_FC] f={f:08b} init={init} p(16)={item[3]} pref={''.join(str(x) for x in item[4])}")


if __name__ == "__main__":
    test_class1b_structure()
    search_gap_or_simple_same_level()
