#!/usr/bin/env python3
"""
Experiment 4: Inspecting Class1b-simple:
    a(2n)   = 1 - a(2n - 1 - a(n)),
    a(2n+1) = a(2n - a(n)),
with init a(0)=0, a(1)=1, a(2)=1, a(3)=0 (and checking init a(0)=0, a(1)=1!).
Wait: check if init a(0)=0, a(1)=1 ALONE is well-defined for n >= 1!
  n=1: a(2) = 1 - a(1 - a(1)) = 1 - a(0) = 1
       a(3) = a(2 - a(1)) = a(1) = 1  (well-defined!)
Check BOTH inits (0, 1) and (0, 1, 1, 0)!
Also analyze:
  - Exact state transitions of P_n = (a(2n), a(2n+1)),
  - Factor complexity p(n) on N = 500,000 for n up to 120,
  - Whether every factor w appears preceded by BOTH states (giving p(2n) ~ 4 p(n)),
  - And check if there is an EVEN SIMPLER binary same-level rule with provable
    superlinear complexity OR provable Cobham gap violation!
"""

from collections import Counter


def run_class1b_simple(init, N=524288):
    a = list(init) + [0] * (N - len(init))
    start_n = len(init) // 2
    for n in range(start_n, N // 2):
        a[2 * n] = 1 - a[2 * n - 1 - a[n]]
        a[2 * n + 1] = a[2 * n - a[n]]
    return a


def check_transducer_states(a, label):
    print("=" * 76)
    print(f"Analyzing {label}")
    print("=" * 76)
    N = len(a)
    print("  Prefix(64):", "".join(str(x) for x in a[:64]))
    # Check pair recurrence: P_n = (a(2n), a(2n+1))
    # Given P_{n-1} = (u, v) and bit b = a(n):
    #   b=0: P_n = (1-v, 1-v)
    #   b=1: P_n = (1-u, v)
    # Verify on all n >= 2!
    for n in range(2, N // 2):
        u, v = a[2 * n - 2], a[2 * n - 1]
        b = a[n]
        exp = (1 - v, 1 - v) if b == 0 else (1 - u, v)
        assert (a[2 * n], a[2 * n + 1]) == exp

    # Wait: notice that P_n ONLY depends on (u, v) and b, AND LOOK AT (u, v) -> (u', v'):
    #   Let y_n = a(2n+1) (the ODD terms!), and x_n = a(2n) (the EVEN terms!)!
    #   Look at y_n = a(2n+1) ALONE:
    #     - If a(n) = 0: y_n = 1 - y_{n-1}  (FLIPS y!)
    #     - If a(n) = 1: y_n = y_{n-1}      (KEEPS y!)
    #   OH!! MY!! GOD!! STOP EVERYTHING!!
    #   LOOK AT y_n = a(2n+1)!!
    #   y_n = y_{n-1} XOR (1 - a(n))!!
    #   IT IS LITERALLY THE RUNNING PARITY OF ZEROS IN a(1..n)!!
    #   CHECK THAT!!
    ok_y = True
    y_cur = a[3]
    for n in range(2, N // 2):
        y_cur = y_cur ^ (1 - a[n])
        if a[2 * n + 1] != y_cur:
            ok_y = False
            break
    print(f"  EXACT IDENTITY a(2n+1) = a(2n-1) XOR (1 - a(n)) verified: {ok_y}")

    # NOW LOOK AT x_n = a(2n)!!
    #   - If a(n) = 0: x_n = 1 - y_{n-1} = y_n!
    #   - If a(n) = 1: x_n = 1 - x_{n-1}!
    #   CHECK THAT!!
    ok_x = True
    for n in range(2, N // 2):
        if a[n] == 0:
            if a[2 * n] != a[2 * n + 1]:
                ok_x = False; break
        else:
            if a[2 * n] != 1 - a[2 * n - 2]:
                ok_x = False; break
    print(f"  EXACT IDENTITY a(2n) = a(2n+1) if a(n)=0 else 1-a(2n-2) verified: {ok_x}")

    # Compute factor complexity p(n) on N = 524288 for n = 1..25 and powers of 2
    s = "".join(str(x) for x in a)
    print("  Factor complexity on N = 524288:")
    prev = 0
    for n in [1, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128]:
        cnt = len({s[i : i + n] for i in range(N - n + 1)})
        print(f"    n={n:3d}: p(n)={cnt:6d}, p(n)/n={cnt/n:7.3f}, p(n)/n^2={cnt/(n*n):.4f}")

    # Check how many distinct states P_{n-1} precede each factor w of length L!
    for L in [4, 6, 8, 10, 12]:
        fac_states = {}
        for i in range(2, N // 2 - L):
            w = s[i : i + L]
            st = (a[2 * i - 2], a[2 * i - 1])
            if w not in fac_states:
                fac_states[w] = set()
            fac_states[w].add(st)
        dist = Counter(len(v) for v in fac_states.values())
        print(f"    L={L:2d}: #factors={len(fac_states):4d}, #preceding P-states dist={dict(sorted(dist.items()))}")

    # Check densities
    for p in range(10, 20):
        M = 1 << p
        print(f"    N=2^{p:2d}: dens={sum(a[:M])/M:.7f}")


if __name__ == "__main__":
    a1 = run_class1b_simple([0, 1], N=524288)
    check_transducer_states(a1, "Class1b-simple init=(0, 1)")
    a2 = run_class1b_simple([0, 1, 1, 0], N=524288)
    check_transducer_states(a2, "Class1b-simple init=(0, 1, 1, 0)")
