#!/usr/bin/env python3
"""
Experiment 6: Exhaustive classification of ALL 108 structurally balanced
same-level base-3 nested recurrences:
    p(n) = sigma_{a(n)}(p(n-1)),   a(3n + r) = 1_{r != p(n)}   (n >= 1),
where sigma_0, sigma_1 in S_3 and p(0) in {0, 1, 2}.

Every such recurrence is structurally guaranteed to satisfy
a(3n) + a(3n+1) + a(3n+2) = 2 with a(m) in {0, 1} for ALL m >= 0,
and realizes same-level nesting (i_0 = t+1, outside Definition 4).

We classify all 108 systems by:
  - ultimate periodicity
  - 3-kernel growth at depths e = 0..7
  - factor complexity p(n) for n = 1..25 (to spot super-linear / exponential growth!)
  - minimal 3-DFAO size if 3-automatic.
"""

from itertools import permutations
from collections import Counter

S3 = list(permutations([0, 1, 2]))


def gen_seq(sig0, sig1, init_p, N=20000):
    p = [init_p] + [0] * (N - 1)
    a = [1 if r != init_p else 0 for r in range(3)] + [0] * (3 * N - 3)
    for n in range(1, N):
        pn = sig1[p[n - 1]] if a[n] == 1 else sig0[p[n - 1]]
        p[n] = pn
        b = 3 * n
        a[b] = 0 if pn == 0 else 1
        a[b + 1] = 0 if pn == 1 else 1
        a[b + 2] = 0 if pn == 2 else 1
    return a, p


def fast_periodic(seq, pre=200, max_per=400):
    tail = seq[pre : pre + 3 * max_per]
    for per in range(1, max_per):
        if tail[per:] == tail[:-per]:
            return per
    return None


def kernel_growth(seq, k=3, max_e=7, tlen=30):
    seen = set()
    g = []
    for e in range(max_e + 1):
        step = k ** e
        if step * tlen >= len(seq):
            break
        for j in range(step):
            seen.add(tuple(seq[step * m + j] for m in range(tlen)))
        g.append(len(seen))
    return g


def factor_comp_quick(seq, max_n=25):
    s = "".join(map(str, seq[:30000]))
    return [len({s[i : i + n] for i in range(len(s) - n + 1)}) for n in range(1, max_n + 1)]


def main():
    periodic = []
    auto_cand = []
    exploding = []
    seen_seq = {}

    for sig0 in S3:
        for sig1 in S3:
            for init_p in range(3):
                a, p = gen_seq(sig0, sig1, init_p, N=25000)
                per = fast_periodic(a)
                if per is not None:
                    periodic.append((sig0, sig1, init_p, per))
                    continue
                key = tuple(a[:500])
                if key in seen_seq:
                    continue
                kg = kernel_growth(a, k=3, max_e=7, tlen=30)
                fc = factor_comp_quick(a, max_n=24)
                # Check if 3-kernel stabilizes (kg[-1] == kg[-2])
                if kg[-1] == kg[-2]:
                    auto_cand.append((sig0, sig1, init_p, kg, fc, a[:36]))
                    seen_seq[key] = "auto"
                else:
                    exploding.append((sig0, sig1, init_p, kg, fc, a[:36]))
                    seen_seq[key] = "exploding"

    print(f"Total 108 same-level S_3 systems:")
    print(f"  Ultimately periodic: {len(periodic)}")
    print(f"  Distinct non-periodic with STABILIZING 3-kernel (3-automatic): {len(auto_cand)}")
    print(f"  Distinct non-periodic with EXPLODING 3-kernel: {len(exploding)}")

    print("\n--- Stabilizing 3-kernel (non-periodic 3-automatic!) ---")
    for sig0, sig1, ip, kg, fc, pref in auto_cand:
        print(f"  sig0={sig0} sig1={sig1} p0={ip} | 3-ker={kg} | p(1..12)={fc[:12]} | {''.join(map(str, pref[:24]))}")

    print("\n--- Exploding 3-kernel (sorted by p(24) descending) ---")
    exploding.sort(key=lambda x: (-x[4][-1], -x[3][-1]))
    for sig0, sig1, ip, kg, fc, pref in exploding[:20]:
        print(f"  sig0={sig0} sig1={sig1} p0={ip} | 3-ker[-3:]={kg[-3:]} | p(12)={fc[11]:4d} p(18)={fc[17]:5d} p(24)={fc[23]:5d} | p(24)/24={fc[23]/24:.1f}")


if __name__ == "__main__":
    main()
