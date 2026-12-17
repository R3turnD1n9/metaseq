"""
Experiment 2: Systematic grid search over Family B1 (Base-2 Stern-type with mod-m feedback).

Form:
  a(2n)   = alpha0 * a(n) + beta0 * a(n + gamma0 * (a(n) mod m))
  a(2n+1) = alpha1 * a(n) + beta1 * a(n + c1 + sigma1 * (a(n) mod m))
and also variant B1b with shift in a(2n) and binary indicator feedback [a(n) mod m != 0] or [a(n) mod m == 0].

Strictly filters out:
  - ill-defined (out-of-bounds index)
  - explosion (> 10^15 by n=2048)
  - bounded or eventually periodic
  - pure polynomial (deg <= 3)
  - inactive feedback (a(n) mod m eventually constant on [200, 2000))
  - exact scalar multiple of classical Stern or 2^{s_2(n)}
"""

import time
import math
from kreg_tools import (
    k_kernel_rank_profile,
    k_automatic_kernel,
    exact_linear_representation,
    verify_linear_rep,
    verify_dfao,
    is_eventually_periodic,
    is_polynomial,
    is_bounded,
    classical_stern,
    power_iteration_spectral_radius,
)

STERN_4096 = classical_stern(4096)


def is_multiple_of(seq, ref, start=10, end=200):
    ratio = None
    for i in range(start, end):
        if ref[i] == 0:
            if seq[i] != 0:
                return False
        else:
            if ratio is None:
                if seq[i] % ref[i] != 0:
                    return False
                ratio = seq[i] // ref[i]
            elif seq[i] != ratio * ref[i]:
                return False
    return ratio is not None


def is_pow_s2(seq, start=16, end=256):
    """Check if seq[2n] = c0*seq[n], seq[2n+1] = c1*seq[n] (degenerate rank-1/2 multiplicative)."""
    # Find ratios on [start, end)
    r0 = set()
    r1 = set()
    for n in range(start, end // 2):
        if seq[n] == 0:
            if seq[2 * n] != 0 or seq[2 * n + 1] != 0:
                return False
        else:
            if seq[2 * n] % seq[n] != 0 or seq[2 * n + 1] % seq[n] != 0:
                return False
            r0.add(seq[2 * n] // seq[n])
            r1.add(seq[2 * n + 1] // seq[n])
            if len(r0) > 1 or len(r1) > 1:
                return False
    return True


def gen_B1(N, m, a0, b0, c0_off, g0, a1, b1, c1_off, s1, init=(0, 1)):
    """
    a(2n)   = a0 * a(n) + b0 * a(n + c0_off + g0 * (a(n) % m))
    a(2n+1) = a1 * a(n) + b1 * a(n + c1_off + s1 * (a(n) % m))
    for n >= 1, with a(0)=init[0], a(1)=init[1].
    """
    a = [0] * N
    a[0], a[1] = init
    LIM = 10 ** 18
    for n in range(1, N):
        an = a[n]
        r = an % m
        if 2 * n < N:
            if b0 == 0:
                v = a0 * an
            else:
                idx = n + c0_off + g0 * r
                if idx < 0 or idx >= 2 * n:
                    return None
                v = a0 * an + b0 * a[idx]
            if v > LIM or v < -LIM:
                return None
            a[2 * n] = v
        if 2 * n + 1 < N:
            if b1 == 0:
                v = a1 * an
            else:
                idx = n + c1_off + s1 * r
                if idx < 0 or idx >= 2 * n + 1:
                    return None
                v = a1 * an + b1 * a[idx]
            if v > LIM or v < -LIM:
                return None
            a[2 * n + 1] = v
    return a


def scan_B1():
    t0 = time.time()
    N_screen = 2048
    N_verify = 65536

    # Focused, rich grid for B1:
    # Even rule: a(2n) = a0*a(n) + b0*a(n + c0_off + g0*(a(n)%m))
    #   either pure scaling (b0=0, a0 in {1, 2})
    #   or feedback even rule (b0 in {-1, 1}, a0 in {0, 1}, c0_off in {0, -1}, g0 in {-1, 0, 1})
    even_specs = [
        (1, 0, 0, 0),
        (2, 0, 0, 0),
        (0, 1, 0, 1),
        (0, 1, 1, -1),
        (1, 1, 0, 1),
        (1, 1, -1, 1),
        (1, 1, 1, -1),
        (1, -1, 0, 1),
        (1, -1, 1, -1),
        (0, 1, -1, 1),
    ]
    # Odd rule: a(2n+1) = a1*a(n) + b1*a(n + c1_off + s1*(a(n)%m))
    # Require s1 != 0 OR g0 != 0 so feedback actually appears!
    odd_specs = []
    for a1 in [-1, 0, 1, 2]:
        for b1 in [-1, 1, 2]:
            for c1_off in [-1, 0, 1]:
                for s1 in [-1, 1]:
                    odd_specs.append((a1, b1, c1_off, s1))
    # Also non-feedback odd rule when even rule has feedback
    odd_nofb = [(1, 1, 1, 0), (1, 1, 0, 0), (2, 1, 1, 0), (1, 2, 1, 0)]

    winners = []  # list of dicts
    seen_seqs = {}  # tuple(seq[:64]) -> first param tuple
    checked = 0
    valid_nondeg = 0

    for m in [2, 3, 4]:
        for es in even_specs:
            a0, b0, c0_off, g0 = es
            os_list = odd_specs + (odd_nofb if (b0 != 0 and g0 != 0) else [])
            for os_ in os_list:
                a1, b1, c1_off, s1 = os_
                checked += 1
                seq = gen_B1(N_screen, m, a0, b0, c0_off, g0, a1, b1, c1_off, s1, init=(0, 1))
                if seq is None:
                    continue
                # Quick non-degeneracy checks
                if is_bounded(seq, start=16):
                    continue
                # Check feedback is actually active (mod m takes >= 2 values on [200, 2000))
                tail_r = set(seq[i] % m for i in range(200, 2000))
                if len(tail_r) < 2:
                    continue
                if is_eventually_periodic(seq, tail_start=200, max_period=32):
                    continue
                if is_polynomial(seq, max_deg=3, start=16, check_len=64):
                    continue
                if is_pow_s2(seq):
                    continue
                if is_multiple_of(seq, STERN_4096):
                    continue

                valid_nondeg += 1
                sig = (m, tuple(seq[:64]))
                if sig in seen_seqs:
                    continue

                prof = k_kernel_rank_profile(seq, k=2, max_depth=6, window=32, max_rank=24)
                if prof["closed"] and prof["rank"] <= 20:
                    # Deep verify at N = 65536!
                    seq_big = gen_B1(N_verify, m, a0, b0, c0_off, g0, a1, b1, c1_off, s1, init=(0, 1))
                    if seq_big is None:
                        continue
                    # Re-check tail mod values on [1000, 50000)
                    tail_r_big = set(seq_big[i] % m for i in range(1000, 50000))
                    if len(tail_r_big) < 2:
                        continue
                    prof_big = k_kernel_rank_profile(seq_big, k=2, max_depth=8, window=128, max_rank=30)
                    if not prof_big["closed"]:
                        continue
                    rep = exact_linear_representation(seq_big, 2, prof_big["basis_indices"], window=256)
                    if rep is None:
                        continue
                    ok, mis = verify_linear_rep(seq_big, 2, rep, max_n=50000)
                    if not ok:
                        continue

                    seen_seqs[sig] = (es, os_)
                    # Check mod-m automaticity
                    bmod = [x % m for x in seq_big]
                    aut = k_automatic_kernel(bmod, k=2, max_depth=8, window=128, max_states=120)
                    aut_ok = False
                    if aut["closed"]:
                        aut_ok, _ = verify_dfao(bmod, 2, aut["transitions"], aut["outputs"], max_n=50000)

                    # Growth exponent estimate on dyadic block [2^14, 2^15)
                    mv14 = max(abs(x) for x in seq_big[16384:32768])
                    mv15 = max(abs(x) for x in seq_big[32768:65536])
                    dyad_ratio = mv15 / mv14 if mv14 > 0 else 0.0
                    exp_est = math.log2(dyad_ratio) if dyad_ratio > 0 else 0.0

                    # Spectral radius of A0 + A1
                    d = rep["d"]
                    S = [[rep["A"][0][i][j] + rep["A"][1][i][j] for j in range(d)] for i in range(d)]
                    rho_sum = power_iteration_spectral_radius(S)

                    winners.append({
                        "m": m,
                        "even": es,
                        "odd": os_,
                        "rank": d,
                        "rank_profile": prof_big["rank_by_depth"],
                        "mod_auto_closed": aut["closed"],
                        "mod_auto_states": aut["num_states"],
                        "mod_auto_ok": aut_ok,
                        "tail_mod_vals": sorted(tail_r_big),
                        "mv15": mv15,
                        "dyad_exp": round(exp_est, 4),
                        "rho_sum": round(rho_sum, 4),
                        "first16": seq_big[:16],
                    })

    elapsed = time.time() - t0
    print(f"B1 scan finished in {elapsed:.1f}s | checked={checked} | valid_nondeg={valid_nondeg} | UNIQUE VERIFIED WINNERS={len(winners)}")
    # Sort by m, then rank
    winners.sort(key=lambda w: (w["m"], w["rank"], -w["dyad_exp"]))
    for i, w in enumerate(winners):
        a0, b0, c0_off, g0 = w["even"]
        a1, b1, c1_off, s1 = w["odd"]
        print(
            f"[{i+1:02d}] m={w['m']} | rank={w['rank']:2d} {w['rank_profile']} | "
            f"mod_states={w['mod_auto_states']} (ok={w['mod_auto_ok']}) | "
            f"dyad_exp={w['dyad_exp']:.4f} rho_sum={w['rho_sum']:.3f} | "
            f"even=({a0},{b0},{c0_off},{g0}) odd=({a1},{b1},{c1_off},{s1}) | "
            f"first12={w['first16'][:12]}"
        )

    # Now test MODULUS PHASE TRANSITIONS on every m=2 winner by testing m=3, 4, 5!
    print("\n=== MODULUS PHASE TRANSITION CHECK ON B1 m=2 WINNERS ===")
    m2_winners = [w for w in winners if w["m"] == 2]
    for i, w in enumerate(m2_winners):
        a0, b0, c0_off, g0 = w["even"]
        a1, b1, c1_off, s1 = w["odd"]
        line = f"W{i+1:02d} even=({a0},{b0},{c0_off},{g0}) odd=({a1},{b1},{c1_off},{s1}) | m=2: rank={w['rank']}"
        for m_test in [3, 4, 5]:
            seq_t = gen_B1(16384, m_test, a0, b0, c0_off, g0, a1, b1, c1_off, s1, init=(0, 1))
            if seq_t is None:
                line += f" | m={m_test}: ILL/BLOWUP"
            else:
                pt = k_kernel_rank_profile(seq_t, k=2, max_depth=7, window=64, max_rank=40)
                bm = [x % m_test for x in seq_t]
                am = k_automatic_kernel(bm, k=2, max_depth=7, window=64, max_states=80)
                tag = f"CLOSED(r={pt['rank']})" if pt["closed"] else f"EXPLODE({pt['rank_by_depth']})"
                mtag = f"auto({am['num_states']})" if am["closed"] else f"mod_exp({am['states_by_depth'][-1]}+)"
                line += f" | m={m_test}: {tag} [{mtag}]"
        print(line)


if __name__ == "__main__":
    scan_B1()
