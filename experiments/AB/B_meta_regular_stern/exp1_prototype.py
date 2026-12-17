"""
Experiment 1: Inspect the user's exact prototype
  a(0) = c0, a(1) = c1,
  a(2n) = a(n),
  a(2n+1) = a(n) + a(n + (a(n) mod m))
and simple sign/offset variants (1 - (a(n) mod m), etc.).
"""

import math
from kreg_tools import (
    k_kernel_rank_profile,
    k_automatic_kernel,
    exact_linear_representation,
    verify_linear_rep,
    verify_dfao,
    format_matrix,
)


def gen_proto(N: int, m: int = 2, c0: int = 0, c1: int = 1, mode: str = "plus"):
    """
    mode:
      'plus':  a(2n+1) = a(n) + a(n + (a(n) % m))
      'minus': a(2n+1) = a(n) + a(n + 1 - (a(n) % m))
      'shift1': a(2n+1) = a(n) + a(n + ((a(n) + 1) % m))
      'mod_ind': a(2n+1) = a(n) + a(n + (1 if a(n) % m != 0 else 0))
    """
    a = [0] * N
    a[0] = c0
    a[1] = c1
    for n in range(1, N):
        if 2 * n < N:
            a[2 * n] = a[n]
        if 2 * n + 1 < N:
            r = a[n] % m
            if mode == "plus":
                idx = n + r
            elif mode == "minus":
                idx = n + 1 - r
            elif mode == "shift1":
                idx = n + ((a[n] + 1) % m)
            elif mode == "mod_ind":
                idx = n + (1 if r != 0 else 0)
            else:
                raise ValueError(mode)
            if idx < 0 or idx >= 2 * n + 1:
                return None  # ill-defined
            a[2 * n + 1] = a[n] + a[idx]
    return a


def analyze_seq(name, a, m, k=2):
    print("=" * 72)
    print(f"CASE: {name} (m={m})")
    if a is None:
        print("  ILL-DEFINED (index out of bounds)")
        return
    print(f"  First 32 terms: {a[:32]}")
    b = [x % m for x in a]
    print(f"  Mod {m} first 32: {b[:32]}")
    # Check if feedback is genuinely active (takes >= 2 distinct values infinitely often)
    tail_mod = set(b[100:2000])
    print(f"  Mod {m} values on [100, 2000): {sorted(tail_mod)}")
    # Growth
    max_n = len(a) - 1
    max_val = max(abs(x) for x in a)
    # dyadic block maxima
    dyadic = []
    for e in range(4, 15):
        lo, hi = 2 ** e, min(2 ** (e + 1), len(a))
        if lo < hi:
            mv = max(abs(x) for x in a[lo:hi])
            dyadic.append((e, mv, math.log(mv) / math.log(2 ** e) if mv > 0 else 0.0))
    print(f"  Max |a(n)| up to {max_n}: {max_val}")
    print("  Dyadic maxima (e, max, log(max)/(e log 2)):", [(e, mv, round(alpha, 4)) for e, mv, alpha in dyadic[-5:]])

    # 2-kernel rank profile
    prof = k_kernel_rank_profile(a, k=k, max_depth=8, window=128, max_rank=40)
    print(f"  {k}-kernel rank profile: {prof['rank_by_depth']}  closed={prof['closed']}  hit_max={prof['hit_max_rank']}")

    # Mod m automaticity
    aut = k_automatic_kernel(b, k=k, max_depth=8, window=128, max_states=100)
    print(f"  (a mod {m}) {k}-auto kernel states by depth: {aut['states_by_depth']}  closed={aut['closed']}")
    if aut["closed"]:
        ok_d, mis_d = verify_dfao(b, k, aut["transitions"], aut["outputs"], max_n=min(len(b), 50000))
        print(f"  DFAO verified up to {min(len(b), 50000)}: ok={ok_d}, mismatch={mis_d}, states={aut['num_states']}")
        print(f"    state_indices: {aut['state_indices']}")
        print(f"    transitions:   {aut['transitions']}")
        print(f"    outputs:       {aut['outputs']}")

    if prof["closed"]:
        rep = exact_linear_representation(a, k, prof["basis_indices"], window=256)
        if rep is not None:
            ok, mis = verify_linear_rep(a, k, rep, max_n=min(len(a), 50000))
            print(f"  EXACT LINEAR REP (d={rep['d']}): verified up to {min(len(a), 50000)} -> ok={ok}, mismatch={mis}")
            print(f"    basis_indices: {rep['basis_indices']}")
            print(f"    B(0) = {[str(x) for x in rep['B0']]}")
            for r in range(k):
                print(f"    A_{r} = {format_matrix(rep['A'][r])}")
        else:
            print("  Exact linear rep failed on window 256 (false closure at window 128!)")


if __name__ == "__main__":
    N = 65536
    # 1. Exact user prototype: a(0)=0, a(1)=1, m=2
    analyze_seq("Prototype (0,1) plus", gen_proto(N, m=2, c0=0, c1=1, mode="plus"), m=2)
    # Other initial values
    for (c0, c1) in [(1, 1), (0, 2), (1, 2), (2, 1), (1, 3)]:
        analyze_seq(f"Prototype ({c0},{c1}) plus", gen_proto(N, m=2, c0=c0, c1=c1, mode="plus"), m=2)
    # 2. Different moduli m=3, 4, 5
    for m in [3, 4, 5]:
        analyze_seq(f"Prototype (0,1) plus m={m}", gen_proto(N, m=m, c0=0, c1=1, mode="plus"), m=m)
        analyze_seq(f"Prototype (0,1) mod_ind m={m}", gen_proto(N, m=m, c0=0, c1=1, mode="mod_ind"), m=m)
    # 3. Minus variant: a(2n+1) = a(n) + a(n + 1 - (a(n)%2))
    for (c0, c1) in [(0, 1), (1, 1), (1, 2), (0, 2)]:
        analyze_seq(f"Prototype ({c0},{c1}) minus", gen_proto(N, m=2, c0=c0, c1=c1, mode="minus"), m=2)
