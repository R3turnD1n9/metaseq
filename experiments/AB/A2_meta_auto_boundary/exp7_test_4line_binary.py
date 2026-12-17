#!/usr/bin/env python3
"""
Experiment 7: Testing the 4-line binary same-level (q=2, t=1, i_0=t+1=2)
recurrence with M_k ~ C * (3/2)^k:
    a(0)=0, a(1)=0, a(2)=1, a(3)=0,
    a(4n)   = a(2n),
    a(4n+1) = a(4n-1) ^ a(2n),
    a(4n+2) = a(2n) & a(4n-1),
    a(4n+3) = a(4n+1)        (n >= 1).
Checking:
  1. Exact dyadic marker counts M_k = sum_{n=2^k}^{2^{k+1}-1} a(2n),
  2. Ratio M_k / (3/2)^k convergence,
  3. 2-kernel, 3-kernel, 5-kernel,
  4. Factor complexity p(n) of a and of e(m) = a(2m),
  5. Also check if we can make a 1-step-simpler q=2, t=0, i_0=1 binary version!
"""

def main():
    N = 1 << 20
    a = [0] * N
    a[0], a[1], a[2], a[3] = 0, 0, 1, 0
    for n in range(1, N // 4):
        m = a[2 * n]
        c = a[4 * n - 1]
        a[4 * n] = m
        a[4 * n + 1] = c ^ m
        a[4 * n + 2] = m & c
        a[4 * n + 3] = a[4 * n + 1]

    print("Prefix(64):", "".join(str(x) for x in a[:64]))
    print("Even bits e(m)=a(2m) prefix(64):", "".join(str(a[2 * m]) for m in range(64)))

    print("\nDyadic marker counts M_k = sum_{m=2^k}^{2^{k+1}-1} a(2m):")
    for k in range(19):
        lo, hi = 1 << k, 1 << (k + 1)
        mk = sum(a[2 * m] for m in range(lo, hi))
        ratio = mk / ((1.5) ** k)
        c_end = a[2 * hi - 1]
        print(f"  k={k:2d}: M_k = {mk:6d}, M_k / (3/2)^k = {ratio:.10f}, end_state c = {c_end}")

    # Check factor complexity of e(m) = a(2m) and of a(n)
    e_str = "".join(str(a[2 * m]) for m in range(1 << 17))
    a_str = "".join(str(x) for x in a[: 1 << 17])
    print("\nFactor complexity on prefix 131072:")
    for L in [4, 8, 12, 16, 24, 32, 48, 64, 96, 128]:
        pe = len({e_str[i : i + L] for i in range(len(e_str) - L + 1)})
        pa = len({a_str[i : i + L] for i in range(len(a_str) - L + 1)})
        print(f"  L={L:3d}: p_e(L)={pe:6d} (p_e/L={pe/L:6.2f}), p_a(L)={pa:6d} (p_a/L={pa/L:6.2f})")

    # Check support of e(m) = a(2m): positions of 1s!
    pos_e = [m for m in range(1 << 16) if a[2 * m] == 1]
    print(f"\nFirst 40 marker indices m (where a(2m)=1): {pos_e[:40]}")
    # Check max run of 0s in e(m) in each dyadic block [2^k, 2^(k+1))!
    print("Max 0-run in e(m) inside [2^k, 2^(k+1)):")
    for k in range(4, 17):
        lo, hi = 1 << k, 1 << (k + 1)
        pts = [m for m in range(lo, hi) if a[2 * m] == 1]
        gaps = [pts[i + 1] - pts[i] for i in range(len(pts) - 1)]
        print(f"  k={k:2d}: #pts={len(pts):4d}, min_gap={min(gaps):4d}, max_gap={max(gaps):5d}, avg_gap={(hi-lo)/len(pts):.2f}")

    # Check transitions of odd bits o(m) = a(2m+1): notice o(m) != o(m-1) iff a(2m)==1!!
    ok_trans = all((a[2 * m + 1] != a[2 * m - 1]) == (a[2 * m] == 1) for m in range(2, 10000))
    print(f"\nVerified a(2m+1) != a(2m-1) iff a(2m)==1: {ok_trans}")

    # WAIT A SECOND! Check if ALL 1s in e(m) satisfy a super clean structure!
    # Look at the binary representations of pos_e!
    print("Binary representations of first 25 marker indices m:")
    for idx, m in enumerate(pos_e[:25]):
        print(f"  m_{idx:2d} = {m:4d} = {bin(m)[2:]:>8s}")


if __name__ == "__main__":
    main()
