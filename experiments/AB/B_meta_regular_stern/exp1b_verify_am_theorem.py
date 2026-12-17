"""
Verify the exact prefix-freezing formula for the mod-m indicator Stern family:
  a_m(0) = 0, a_m(1) = 1,
  a_m(2n) = a_m(n),
  a_m(2n+1) = a_m(n) + a_m(n + [m does not divide a_m(n)])
AND test the dual (inverted indicator) family:
  b_m(2n) = b_m(n),
  b_m(2n+1) = b_m(n) + b_m(n + [m divides b_m(n)])
for m = 2, 3, 4, 5, 6, 7!
"""

import math
from kreg_tools import (
    classical_stern,
    k_kernel_rank_profile,
    k_automatic_kernel,
    exact_linear_representation,
    verify_linear_rep,
    verify_dfao,
    power_iteration_spectral_radius,
)


def gen_am(N, m):
    a = [0] * N
    a[1] = 1
    for n in range(1, N):
        if 2 * n < N:
            a[2 * n] = a[n]
        if 2 * n + 1 < N:
            idx = n + (1 if (a[n] % m != 0) else 0)
            a[2 * n + 1] = a[n] + a[idx]
    return a


def gen_bm(N, m):
    """Dual: Stern step when m | b(n), doubling step when m does not divide b(n)."""
    b = [0] * N
    b[1] = 1
    for n in range(1, N):
        if 2 * n < N:
            b[2 * n] = b[n]
        if 2 * n + 1 < N:
            idx = n + (1 if (b[n] % m == 0) else 0)
            b[2 * n + 1] = b[n] + b[idx]
    return b


def formula_am(N, m):
    s = classical_stern(N)
    out = [0] * N
    for n in range(1, N):
        bits = bin(n)[2:]  # MSB to LSB
        q = 0
        frozen = False
        val = 0
        for ch in bits:
            bit = int(ch)
            if not frozen:
                q = 2 * q + bit
                if s[q] % m == 0:
                    frozen = True
                    val = s[q]
            else:
                if bit == 1:
                    val *= 2
        out[n] = val if frozen else s[n]
    return out


if __name__ == "__main__":
    N = 65536
    print("=== PART 1: Testing universal prefix-freezing theorem for a_m(n) ===")
    for m in [2, 3, 4, 5, 6, 7]:
        a = gen_am(N, m)
        f = formula_am(N, m)
        eq = (a == f)
        prof = k_kernel_rank_profile(a, k=2, max_depth=8, window=128, max_rank=60)
        # Count reachable non-zero states of (s(n), s(n+1)) mod m from (1, 1)
        vis = set()
        stack = [(1 % m, 1 % m)]
        while stack:
            u, v = stack.pop()
            if u == 0 or (u, v) in vis:
                continue
            vis.add((u, v))
            stack.append((u, (u + v) % m))
            stack.append(((u + v) % m, v))
        print(
            f"m={m}: formula_matches_all_{N}={eq} | "
            f"2-kernel rank={prof['rank']} (closed={prof['closed']}, profile={prof['rank_by_depth']}) | "
            f"active_mod_states={len(vis)} (2*S+2={2*len(vis)+2})"
        )

    print("\n=== PART 2: Testing dual family b_m(n): a(2n+1) = a(n) + a(n + [m | a(n)]) ===")
    for m in [2, 3, 4, 5, 6]:
        b = gen_bm(N, m)
        prof = k_kernel_rank_profile(b, k=2, max_depth=8, window=128, max_rank=50)
        bmod = [x % m for x in b]
        aut = k_automatic_kernel(bmod, k=2, max_depth=8, window=128, max_states=100)
        dyad = [max(b[2**e:2**(e+1)]) for e in range(10, 15)]
        exps = [round(math.log(dyad[i]) / math.log(2**(10+i)), 4) for i in range(len(dyad))]
        print(
            f"m={m}: rank_profile={prof['rank_by_depth']} closed={prof['closed']} hit_max={prof['hit_max_rank']} | "
            f"mod_auto_states={aut['states_by_depth']} closed={aut['closed']} | dyadic_exps={exps}"
        )
        if prof["closed"]:
            rep = exact_linear_representation(b, 2, prof["basis_indices"], window=256)
            if rep:
                ok, mis = verify_linear_rep(b, 2, rep, max_n=50000)
                # compute spectral radius of A0 + A1
                d = rep["d"]
                S = [[rep["A"][0][i][j] + rep["A"][1][i][j] for j in range(d)] for i in range(d)]
                rho_sum = power_iteration_spectral_radius(S)
                print(f"    EXACT REP d={d}, verified_50k={ok} (mis={mis}), rho(M0+M1)={rho_sum:.6f}, log2(rho/2)={math.log2(rho_sum/2):.6f}")
