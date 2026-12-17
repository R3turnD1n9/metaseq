#!/usr/bin/env python3
"""
Experiment 2: Hunting for the SIMPLEST provably non-automatic binary recurrences
immediately across the Definition 4 boundary:
  - Boundary 1 (Same-level causal: i_0 = t + 1, q = 2, t = 0, A = {0, 1})
  - Boundary 2 (Non-power-of-q scaling: e.g. 3n inside a base-4 rule, A = {0, 1})
"""

from collections import Counter
import itertools


def empirical_kernel_counts(seq, q, max_depth=6):
    N = len(seq)
    L = N // (q ** max_depth)
    seen = set()
    counts = []
    for e in range(max_depth + 1):
        step = q ** e
        for j in range(step):
            seen.add(tuple(seq[j : j + step * L : step]))
        counts.append(len(seen))
    return counts


def factor_complexity(seq, max_n=25):
    s = "".join(str(x) for x in seq)
    res = []
    for n in range(1, max_n + 1):
        facs = {s[i : i + n] for i in range(len(s) - n + 1)}
        res.append(len(facs))
    return res


def analyze_seq(name, seq):
    N = len(seq)
    k2 = empirical_kernel_counts(seq, 2, 7)
    k3 = empirical_kernel_counts(seq, 3, 5)
    k5 = empirical_kernel_counts(seq, 5, 3)
    fc = factor_complexity(seq[:8192], 24)
    dens = [sum(seq[: 2 ** p]) / (2 ** p) for p in (10, 12, 14, 16) if 2 ** p <= N]
    # Support analysis (for 1s and for 0s and for transitions)
    ones = [i for i, v in enumerate(seq) if v == 1]
    trans = [i for i in range(1, N) if seq[i] != seq[i - 1]]
    max_run = 0
    cur = 1
    for i in range(1, N):
        if seq[i] == seq[i - 1]:
            cur += 1
        else:
            if cur > max_run:
                max_run = cur
            cur = 1
    if cur > max_run:
        max_run = cur
    print(f"\n>>> {name}")
    print(f"    prefix(48): {''.join(str(x) for x in seq[:48])}")
    print(f"    2-kernel(d<=7): {k2}")
    print(f"    3-kernel(d<=5): {k3}  |  5-kernel(d<=3): {k5}")
    print(f"    dens(2^10..2^16): {[round(d, 5) for d in dens]}")
    print(f"    p(1..24): {fc}")
    print(f"    p(n)/n (n=16..24): {[round(fc[n-1]/n, 2) for n in range(16, 25)]}")
    print(f"    #ones={len(ones)}, #transitions={len(trans)}, max_run={max_run}")
    if len(ones) < 80:
        print(f"    ones indices: {ones[:30]}")
    if len(trans) < 80:
        print(f"    transition indices: {trans[:30]}")


# ---------------------------------------------------------------------------
# Class 1a: EXHAUSTIVE scan of ALL 256 Boolean pairs:
#   U(2n)   = f0(U(2n-1), U(n))
#   U(2n+1) = f1(U(2n),   U(n))
# with U(0)=0, U(1)=1 (and U(0)=1, U(1)=0)
# ---------------------------------------------------------------------------
def scan_class_1a():
    print("=" * 76)
    print("BOUNDARY 1a: Exhaustive scan of U(2n)=f0(U(2n-1), U(n)), U(2n+1)=f1(U(2n), U(n))")
    print("=" * 76)
    N = 65536
    interesting = []
    for f0 in range(16):
        for f1 in range(16):
            for init in [(0, 1), (1, 0), (0, 0), (1, 1)]:
                a = [0] * N
                a[0], a[1] = init
                for n in range(1, N // 2):
                    u_n = a[n]
                    a[2 * n] = (f0 >> (2 * a[2 * n - 1] + u_n)) & 1
                    a[2 * n + 1] = (f1 >> (2 * a[2 * n] + u_n)) & 1
                # Quick filter: skip trivial/periodic
                k2 = empirical_kernel_counts(a[:8192], 2, 6)
                if k2[-1] > 40:
                    interesting.append((k2[-1], f0, f1, init, a))
    interesting.sort(reverse=True, key=lambda x: x[0])
    print(f"Total (f0, f1, init) with 2-kernel(d<=6) > 40: {len(interesting)} / {256 * 4}")
    # Deduplicate by prefix
    seen_pref = set()
    shown = 0
    for score, f0, f1, init, a in interesting:
        pref = tuple(a[:128])
        if pref in seen_pref:
            continue
        seen_pref.add(pref)
        analyze_seq(f"Class1a f0={f0:04b}, f1={f1:04b}, init={init}", a)
        shown += 1
        if shown >= 8:
            break


# ---------------------------------------------------------------------------
# Class 1b: Pure same-level nested binary (minimal syntax):
#   U(2n)   = c0 ^ U(2n - 1 - U(n))  or  U(2n - 1 - U(2n-1)) etc.
#   U(2n+1) = c1 ^ U(2n - U(n))      or  ...
# ---------------------------------------------------------------------------
def scan_class_1b():
    print("\n" + "=" * 76)
    print("BOUNDARY 1b: Pure same-level nested binary recurrences (i_0 = t + 1 = 1)")
    print("=" * 76)
    N = 65536
    # Atoms for U(2n) (n >= 2):
    #   0: U(n), 1: U(2n-1), 2: U(2n-2), 3: U(2n-1-U(n)), 4: U(2n-1-U(n-1)),
    #   5: U(2n-1-U(2n-1)), 6: U(2n-2+U(n)) [same as 3 reversed]
    # Atoms for U(2n+1) (n >= 2):
    #   0: U(n), 1: U(2n), 2: U(2n-1), 3: U(2n-U(n)), 4: U(2n-U(n-1)),
    #   5: U(2n-U(2n))
    def gen_1b(e0, flip0, e1, flip1, init):
        a = list(init) + [0] * (N - len(init))
        for n in range(2, N // 2):
            if e0 == 0: v0 = a[n]
            elif e0 == 1: v0 = a[2 * n - 1]
            elif e0 == 2: v0 = a[2 * n - 2]
            elif e0 == 3: v0 = a[2 * n - 1 - a[n]]
            elif e0 == 4: v0 = a[2 * n - 1 - a[n - 1]]
            elif e0 == 5: v0 = a[2 * n - 1 - a[2 * n - 1]]
            elif e0 == 6: v0 = a[2 * n - 1 - a[n]] ^ a[n]
            elif e0 == 7: v0 = a[2 * n - 1 - a[n]] ^ a[2 * n - 1]
            a[2 * n] = v0 ^ flip0

            if e1 == 0: v1 = a[n]
            elif e1 == 1: v1 = a[2 * n]
            elif e1 == 2: v1 = a[2 * n - 1]
            elif e1 == 3: v1 = a[2 * n - a[n]]
            elif e1 == 4: v1 = a[2 * n - a[n - 1]]
            elif e1 == 5: v1 = a[2 * n - a[2 * n]]
            elif e1 == 6: v1 = a[2 * n - a[n]] ^ a[n]
            elif e1 == 7: v1 = a[2 * n - a[n]] ^ a[2 * n]
            a[2 * n + 1] = v1 ^ flip1
        return a

    e0_names = ["a(n)", "a(2n-1)", "a(2n-2)", "a(2n-1-a(n))", "a(2n-1-a(n-1))",
                "a(2n-1-a(2n-1))", "a(2n-1-a(n))^a(n)", "a(2n-1-a(n))^a(2n-1)"]
    e1_names = ["a(n)", "a(2n)", "a(2n-1)", "a(2n-a(n))", "a(2n-a(n-1))",
                "a(2n-a(2n))", "a(2n-a(n))^a(n)", "a(2n-a(n))^a(2n)"]

    hits = []
    for e0 in range(len(e0_names)):
        for flip0 in (0, 1):
            for e1 in range(len(e1_names)):
                for flip1 in (0, 1):
                    # Require at least one same-level nested term (>=3)
                    if e0 < 3 and e1 < 3:
                        continue
                    for init in [(0, 1, 0, 1), (0, 1, 1, 0), (0, 1, 0, 0), (1, 0, 0, 1)]:
                        a = gen_1b(e0, flip0, e1, flip1, init)
                        k2 = empirical_kernel_counts(a[:8192], 2, 6)
                        if k2[-1] > 50:
                            fc = factor_complexity(a[:4096], 20)
                            hits.append((fc[-1], k2[-1], e0, flip0, e1, flip1, init, a))
    hits.sort(reverse=True, key=lambda x: (x[0], x[1]))
    print(f"Total Class 1b with 2-kernel(d<=6) > 50: {len(hits)}")
    seen = set()
    shown = 0
    for fc20, score, e0, flip0, e1, flip1, init, a in hits:
        pref = tuple(a[:128])
        if pref in seen:
            continue
        seen.add(pref)
        s0 = ("1-" if flip0 else "") + e0_names[e0]
        s1 = ("1-" if flip1 else "") + e1_names[e1]
        analyze_seq(f"Class1b a(2n)={s0}, a(2n+1)={s1}, init={init}", a)
        shown += 1
        if shown >= 8:
            break


# ---------------------------------------------------------------------------
# Class 1c: Specifically test super-simple running / counter / gap mechanisms
# ---------------------------------------------------------------------------
def scan_class_1c_targeted():
    print("\n" + "=" * 76)
    print("BOUNDARY 1c: Targeted ultra-simple same-level causal rules (q=2, t=0)")
    print("=" * 76)
    N = 65536
    # Test:
    # 1. a(2n) = a(2n-1) ^ a(n), a(2n+1) = a(2n) ^ a(n-1) [Wait: XOR prefix-like]
    # 2. a(2n) = a(2n-1) & a(n), a(2n+1) = 1 - (a(2n) ^ a(n))
    # 3. a(2n) = a(2n-2) ^ a(n), a(2n+1) = a(2n-1) ^ a(n)
    # 4. a(2n) = a(2n-1-a(n)), a(2n+1) = 1 - a(2n-a(n)) [let's check even if k2 small!]
    # 5. a(2n) = a(2n-1) ^ a(n), a(2n+1) = (1 - a(2n)) if a(n)==1 else a(2n-1)
    # 6. Parity of running sum with shift:
    #    Wait: what about a(n) = a(n-1) ^ a(floor(n/2))?
    #    Check a(2n) = a(2n-1) ^ a(n), a(2n+1) = a(2n) ^ a(n) -> trivial odd!
    #    What about a(n) = a(n-1) ^ a(floor(n/2)) ^ 1?
    #    a(2n) = a(2n-1) ^ a(n) ^ 1, a(2n+1) = a(2n) ^ a(n) ^ 1 -> a(2n+1) = a(2n-1)!
    #    What about a(n) = a(n-1) ^ a(floor((n-1)/2))?
    #    a(2n) = a(2n-1) ^ a(n-1), a(2n+1) = a(2n) ^ a(n)!
    #    WAIT A SECOND! LOOK AT a(n) = a(n-1) ^ a(floor((n-1)/2))!
    #    That's a(2n+1) = a(2n-1) ^ a(n-1) ^ a(n)! Still linear over F2!
    #    What about NONLINEAR: a(n) = (a(n-1) + a(floor(n/2))) == 1? No, that's XOR!
    #    What about a(n) = a(n - 1 - a(floor(n/2))) ^ 1?!
    #    HOLD ON! CHECK a(n) = 1 - a(n - 1 - a(floor(n/2)))!!
    #    In base 2:
    #      a(2n)   = 1 - a(2n - 1 - a(n))
    #      a(2n+1) = 1 - a(2n - a(n))
    rules = [
        ("R1: a(n) = 1 - a(n - 1 - a(n//2)) [init 0,1]",
         lambda a, n: 1 - a[n - 1 - a[n // 2]], [0, 1]),
        ("R2: a(n) = a(n - 1 - a(n//2)) ^ a(n//2) [init 0,1]",
         lambda a, n: a[n - 1 - a[n // 2]] ^ a[n // 2], [0, 1]),
        ("R3: a(n) = a(n - 1 - a(n//2)) ^ a(n-1) [init 0,1]",
         lambda a, n: a[n - 1 - a[n // 2]] ^ a[n - 1], [0, 1]),
        ("R4: a(n) = 1 - a(n - 2 - a(n//2)) [init 0,1,1]",
         lambda a, n: 1 - a[n - 2 - a[n // 2]], [0, 1, 1]),
        ("R5: a(n) = a(n - 1 - a(n//2)) ^ a(n-2) [init 0,1,0]",
         lambda a, n: a[n - 1 - a[n // 2]] ^ a[n - 2], [0, 1, 0]),
        ("R6: a(n) = 1 if (a(n-1)==0 and a(n//2)==0) else (a(n-1)^a(n//2))",
         lambda a, n: 1 if (a[n - 1] == 0 and a[n // 2] == 0) else (a[n - 1] ^ a[n // 2]), [0, 1]),
        ("R7 (ternary mod 3): a(n) = (a(n-1) + a(n//2) + 1) % 3 [init 0,1]",
         lambda a, n: (a[n - 1] + a[n // 2] + 1) % 3, [0, 1]),
        ("R8 (ternary nested): a(n) = (a(n - 1 - a(n//2)) + 1) % 3 [init 0,1,2]",
         lambda a, n: (a[n - 1 - a[n // 2]] + 1) % 3, [0, 1, 2]),
    ]
    for name, fn, init in rules:
        a = list(init) + [0] * (N - len(init))
        for n in range(len(init), N):
            a[n] = fn(a, n)
        analyze_seq(name, a)


# ---------------------------------------------------------------------------
# Boundary 2: Non-power-of-q scaling (e.g. a(3n) inside base-4, or a(floor(3n/2)))
# ---------------------------------------------------------------------------
def scan_boundary_2():
    print("\n" + "=" * 76)
    print("BOUNDARY 2: Non-power-of-q linear scaling inside finite-alphabet rules")
    print("=" * 76)
    N = 65536
    # 1. a(4n) = a(3n), a(4n+1) = 1 - a(3n), a(4n+2) = a(n), a(4n+3) = 1 - a(n)
    # 2. a(4n) = a(3n), a(4n+1) = a(3n+1), a(4n+2) = 1-a(3n), a(4n+3) = a(n)
    # 3. a(4n) = a(3n + a(n)), a(4n+1) = 1-a(4n), a(4n+2) = a(n), a(4n+3) = 1-a(n)
    # 4. Ultra-simple: a(n) = 1 - a(floor(2n/3))  (or a(3n+r) = f_r(a(2n)))!
    #    Wait: a(3n) = a(2n), a(3n+1) = 1 - a(2n), a(3n+2) = a(n)!
    #    WAIT A SECOND! Look at:
    #      a(3n) = a(2n), a(3n+1) = a(2n+1), a(3n+2) = 1 - a(n)
    #    or even simpler:
    #      a(3n) = a(2n), a(3n+1) = 1 - a(2n), a(3n+2) = 0  (Wait: support!)
    #    OR a(4n+j) with a(3n) -> Mahler / Josephus-like!
    b2_cases = [
        ("M1: a(3n)=a(2n), a(3n+1)=1-a(2n), a(3n+2)=a(n) [init 0,1,0]",
         lambda a, n: [a[2 * n], 1 - a[2 * n], a[n]], 3, [0, 1, 0]),
        ("M2: a(3n)=a(2n), a(3n+1)=a(2n+1), a(3n+2)=1-a(n) [init 0,1,0]",
         lambda a, n: [a[2 * n], a[2 * n + 1], 1 - a[n]], 3, [0, 1, 0]),
        ("M3: a(3n)=a(2n+a(n)), a(3n+1)=1-a(2n+a(n)), a(3n+2)=a(n) [init 0,1,0]",
         lambda a, n: [a[2 * n + a[n]], 1 - a[2 * n + a[n]], a[n]], 3, [0, 1, 0]),
        ("M4: a(4n)=a(3n), a(4n+1)=1-a(3n), a(4n+2)=a(n), a(4n+3)=1-a(n) [init 0,1,0,1]",
         lambda a, n: [a[3 * n], 1 - a[3 * n], a[n], 1 - a[n]], 4, [0, 1, 0, 1]),
        ("M5: a(4n)=a(3n+a(n)), a(4n+1)=1-a(3n+a(n)), a(4n+2)=a(2n+1-a(n)), a(4n+3)=1-a(2n+1-a(n)) [init 0,1,0,1]",
         lambda a, n: [a[3 * n + a[n]], 1 - a[3 * n + a[n]], a[2 * n + 1 - a[n]], 1 - a[2 * n + 1 - a[n]]], 4, [0, 1, 0, 1]),
        ("M6 (sparse!): a(3n)=a(2n), a(3n+1)=0, a(3n+2)=0 [init 0,1,0]",
         lambda a, n: [a[2 * n], 0, 0], 3, [0, 1, 0]),
    ]
    for name, fn, base, init in b2_cases:
        a = list(init) + [0] * (N - len(init))
        for n in range(1, (N + base - 1) // base):
            vals = fn(a, n)
            for j, v in enumerate(vals):
                if base * n + j < N:
                    a[base * n + j] = v
        analyze_seq(name, a)


if __name__ == "__main__":
    scan_class_1a()
    scan_class_1b()
    scan_class_1c_targeted()
    scan_boundary_2()
