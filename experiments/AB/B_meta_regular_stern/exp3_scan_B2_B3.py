"""
Experiment 3: Systematic exploration of:
  - Family B2: Base-4 Stern-type recurrences with mod-m feedback
      a(4n+j) = alpha_j * a(2n + c_j + sigma_j*(a(n) mod m)) + beta_j * a(n)
  - Family B3: Unbounded lifts of Campbell-Cloitre balanced mod-2 meta-automatic rules
      (M1, M2, and variants), testing BOTH:
        (a) Which lifts produce genuinely new unbounded 2-regular / 4-regular sequences, AND
        (b) CONVERSE TEST (Problem 4.2): Can a sequence have a PROVEN 2-automatic (a(n) mod 2)
            while the lifted unbounded sequence a(n) is NOT 2-regular (exploding 2-kernel rank)?!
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
    power_iteration_spectral_radius,
)


def gen_B3_lift(N, mode_F, mode_G, c0=0, c2=0, d1=0, d3=0, mul1=1, mul3=1, init=(0, 1, 1, 0), shift_term="an"):
    """
    Balanced mod-2 unbounded lift of Campbell-Cloitre base-4 skeleton:
      F(n) in {'an', 'a2n', 'a2n1', 'a2n_p_r', 'a2n_m_r'}
      G(n) in {'an', 'a2n', 'a2n1', 'a2n_p_r', 'a2n_m_r'}
    where r = a(n) % 2.
    For n >= 1 (and n=0 handled by init):
      a(4n)   = F(n) + 2*c0 * aux(n)
      a(4n+1) = mul1 * a(4n) + 2*d1 * aux(n) + 1     (mul1 odd => a(4n+1) = a(4n) + 1 mod 2!)
      a(4n+2) = G(n) + 2*c2 * aux(n)
      a(4n+3) = mul3 * a(4n+2) + 2*d3 * aux(n) + 1   (mul3 odd => a(4n+3) = a(4n+2) + 1 mod 2!)
    where aux(n) = a(n) if shift_term=='an', or a(2n) if 'a2n', or a(n+1) if 'an1'.
    Note: Since a(4n+1) = a(4n) + 1 (mod 2) and a(4n+3) = a(4n+2) + 1 (mod 2),
    and c0, c2, d1, d3 are multiplied by 2 and mul1, mul3 are odd,
    a(n) mod 2 satisfies the EXACT Campbell-Cloitre balanced recurrence!
    """
    a = [0] * N
    for i in range(min(4, N)):
        a[i] = init[i]
    LIM = 10 ** 20

    def eval_term(mode, n):
        r = a[n] % 2
        if mode == "an":
            return a[n]
        elif mode == "a2n":
            return a[2 * n]
        elif mode == "a2n1":
            return a[2 * n + 1]
        elif mode == "a2n_p_r":
            return a[2 * n + r]
        elif mode == "a2n_m_r":
            return a[2 * n + 1 - r]
        raise ValueError(mode)

    for n in range(1, N):
        if 4 * n >= N:
            break
        aux = a[n] if shift_term == "an" else (a[2 * n] if shift_term == "a2n" else a[n + 1])
        v0 = eval_term(mode_F, n) + 2 * c0 * aux
        if abs(v0) > LIM:
            return None
        a[4 * n] = v0
        if 4 * n + 1 < N:
            v1 = mul1 * v0 + 2 * d1 * aux + 1
            if abs(v1) > LIM:
                return None
            a[4 * n + 1] = v1
        if 4 * n + 2 < N:
            v2 = eval_term(mode_G, n) + 2 * c2 * aux
            if abs(v2) > LIM:
                return None
            a[4 * n + 2] = v2
        if 4 * n + 3 < N:
            v3 = mul3 * v2 + 2 * d3 * aux + 1
            if abs(v3) > LIM:
                return None
            a[4 * n + 3] = v3
    return a


def test_B3_lifts():
    print("=" * 78)
    print("PART A: FAMILY B3 — UNBOUNDED LIFTS OF BALANCED CAMPBELL-CLOITRE RULES (M1, M2)")
    print("=" * 78)
    N = 65536
    configs = [
        # (label, F, G, c0, c2, d1, d3, mul1, mul3, init, shift_term)
        # M1: F=an, G=a2n_m_r, init=(0,1,1,0)
        ("M1_add_c1", "an", "a2n_m_r", 1, 1, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("M1_add_c0_1", "an", "a2n_m_r", 0, 1, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("M1_add_c1_0", "an", "a2n_m_r", 1, 0, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("M1_add_c2_1", "an", "a2n_m_r", 2, 1, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("M1_d1_1", "an", "a2n_m_r", 0, 0, 1, 1, 1, 1, (0, 1, 1, 0), "an"),
        ("M1_d1_1_c1", "an", "a2n_m_r", 1, 1, 1, 1, 1, 1, (0, 1, 1, 0), "an"),
        ("M1_mul3_both", "an", "a2n_m_r", 0, 0, 0, 0, 3, 3, (0, 1, 1, 0), "an"),
        ("M1_mul3_one", "an", "a2n_m_r", 0, 0, 0, 0, 1, 3, (0, 1, 1, 0), "an"),
        ("M1_aux_a2n", "an", "a2n_m_r", 0, 0, 1, 1, 1, 1, (0, 1, 1, 0), "a2n"),
        ("M1_aux_an1", "an", "a2n_m_r", 1, 1, 0, 0, 1, 1, (0, 1, 1, 0), "an1"),
        # M2: F=a2n_p_r, G=a2n_m_r, init=(0,1,1,0)
        ("M2_add_c0_0", "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("M2_add_c1_1", "a2n_p_r", "a2n_m_r", 1, 1, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("M2_add_c1_0", "a2n_p_r", "a2n_m_r", 1, 0, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("M2_add_c2_2", "a2n_p_r", "a2n_m_r", 2, 2, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("M2_d1_1", "a2n_p_r", "a2n_m_r", 0, 0, 1, 1, 1, 1, (0, 1, 1, 0), "an"),
        ("M2_d1_1_c1", "a2n_p_r", "a2n_m_r", 1, 1, 1, 1, 1, 1, (0, 1, 1, 0), "an"),
        ("M2_mul3_both", "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 3, 3, (0, 1, 1, 0), "an"),
        ("M2_mul3_one", "a2n_p_r", "a2n_m_r", 0, 0, 0, 0, 3, 1, (0, 1, 1, 0), "an"),
        ("M2_aux_a2n", "a2n_p_r", "a2n_m_r", 0, 0, 1, 1, 1, 1, (0, 1, 1, 0), "a2n"),
        ("M2_aux_an1", "a2n_p_r", "a2n_m_r", 1, 1, 0, 0, 1, 1, (0, 1, 1, 0), "an1"),
        # Dual 5-state CC families: (a2n_m_r, a2n_p_r) and (a2n_m_r, a2n_m_r)
        ("CC5a_add_c0_0", "a2n_m_r", "a2n_p_r", 0, 0, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("CC5a_add_c1_1", "a2n_m_r", "a2n_p_r", 1, 1, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("CC5a_mul3_both", "a2n_m_r", "a2n_p_r", 0, 0, 0, 0, 3, 3, (0, 1, 1, 0), "an"),
        ("CC5b_add_c0_0", "a2n_m_r", "a2n_m_r", 0, 0, 0, 0, 1, 1, (0, 1, 1, 0), "an"),
        ("CC5b_mul3_both", "a2n_m_r", "a2n_m_r", 0, 0, 0, 0, 3, 3, (0, 1, 1, 0), "an"),
    ]
    for cfg in configs:
        label, F, G, c0, c2, d1, d3, mul1, mul3, init, st = cfg
        a = gen_B3_lift(N, F, G, c0, c2, d1, d3, mul1, mul3, init, st)
        if a is None:
            print(f"  {label:18s}: OVERFLOW/ILL")
            continue
        bmod = [x % 2 for x in a]
        aut = k_automatic_kernel(bmod, k=2, max_depth=8, window=128, max_states=40)
        prof = k_kernel_rank_profile(a, k=2, max_depth=8, window=128, max_rank=40)
        mv13 = max(abs(x) for x in a[8192:16384])
        mv14 = max(abs(x) for x in a[16384:32768])
        exp_est = math.log2(mv14 / mv13) if mv13 > 0 and mv14 > 0 else 0.0
        ver_str = ""
        if prof["closed"]:
            rep = exact_linear_representation(a, 2, prof["basis_indices"], window=256)
            if rep:
                ok, mis = verify_linear_rep(a, 2, rep, max_n=30000)
                ver_str = f"VERIFIED_30k={ok} (d={rep['d']})"
            else:
                ver_str = "FALSE_CLOSE_256"
        print(
            f"  {label:18s} | b_auto={aut['closed']}({aut['num_states']:2d}) | "
            f"2-kern={prof['rank_by_depth']} closed={prof['closed']} | "
            f"max14={mv14} exp~{exp_est:.3f} | {ver_str} | first12={a[:12]}"
        )


def gen_B2(N, m, params, init=(0, 1, 1, 2)):
    """
    Family B2: Base-4 Stern-type with mod-m feedback:
      a(4n + j) = alpha_j * a(2n + c_j + sigma_j * (a(n) % m)) + beta_j * a(n)
    params = [(alpha_j, c_j, sigma_j, beta_j) for j in 0..3]
    """
    a = [0] * N
    for i in range(min(4, N)):
        a[i] = init[i]
    LIM = 10 ** 18
    for n in range(1, N):
        if 4 * n >= N:
            break
        an = a[n]
        r = an % m
        for j in range(4):
            pos = 4 * n + j
            if pos >= N:
                break
            al, cj, sj, be = params[j]
            if al == 0:
                v = be * an
            else:
                idx = 2 * n + cj + sj * r
                if idx < 0 or idx >= pos:
                    return None
                v = al * a[idx] + be * an
            if v > LIM or v < -LIM:
                return None
            a[pos] = v
    return a


def scan_B2():
    print("\n" + "=" * 78)
    print("PART B: FAMILY B2 — SYSTEMATIC SCAN OF BASE-4 STERN-TYPE MOD-m FEEDBACK")
    print("=" * 78)
    t0 = time.time()
    N_screen = 2048
    N_verify = 65536

    # Clean, expressive slice of B2:
    # j=0: a(4n) = a(n)  OR  a(2n + r)  OR  a(2n + 1 - r)
    j0_opts = [(0, 0, 0, 1), (1, 0, 1, 0), (1, 1, -1, 0)]
    # j=1,2,3: Stern-like terms with alpha=1, beta in {0, 1}, (c, sigma) in {(0,0),(1,0),(0,1),(1,-1)}
    term_opts = [
        (1, 0, 0, 0),
        (1, 0, 0, 1),
        (1, 1, 0, 1),
        (1, 0, 1, 0),
        (1, 0, 1, 1),
        (1, 1, -1, 0),
        (1, 1, -1, 1),
    ]

    winners = []
    seen = set()
    checked = 0
    nondeg = 0

    for j0 in j0_opts:
        for j1 in term_opts:
            for j2 in term_opts:
                for j3 in term_opts:
                    # Must have at least one active feedback sigma != 0
                    if j0[2] == 0 and j1[2] == 0 and j2[2] == 0 and j3[2] == 0:
                        continue
                    # Must have at least one beta != 0 (otherwise bounded or pure copying!)
                    if j0[3] == 0 and j1[3] == 0 and j2[3] == 0 and j3[3] == 0:
                        continue
                    checked += 1
                    params = (j0, j1, j2, j3)
                    seq = gen_B2(N_screen, 2, params, init=(0, 1, 1, 2))
                    if seq is None:
                        continue
                    if is_bounded(seq, start=16):
                        continue
                    tail_r = set(seq[i] % 2 for i in range(200, 2000))
                    if len(tail_r) < 2:
                        continue
                    if is_eventually_periodic(seq, tail_start=200, max_period=32):
                        continue
                    if is_polynomial(seq, max_deg=3, start=16, check_len=64):
                        continue
                    nondeg += 1
                    sig = tuple(seq[:64])
                    if sig in seen:
                        continue

                    prof = k_kernel_rank_profile(seq, k=2, max_depth=6, window=32, max_rank=20)
                    if prof["closed"] and prof["rank"] <= 16:
                        seq_big = gen_B2(N_verify, 2, params, init=(0, 1, 1, 2))
                        if seq_big is None:
                            continue
                        tail_big = set(seq_big[i] % 2 for i in range(1000, 50000))
                        if len(tail_big) < 2:
                            continue
                        prof_big = k_kernel_rank_profile(seq_big, k=2, max_depth=8, window=128, max_rank=28)
                        if not prof_big["closed"]:
                            continue
                        rep = exact_linear_representation(seq_big, 2, prof_big["basis_indices"], window=256)
                        if rep is None:
                            continue
                        ok, mis = verify_linear_rep(seq_big, 2, rep, max_n=50000)
                        if not ok:
                            continue
                        seen.add(sig)
                        bmod = [x % 2 for x in seq_big]
                        aut = k_automatic_kernel(bmod, k=2, max_depth=8, window=128, max_states=100)
                        aut_ok = False
                        if aut["closed"]:
                            aut_ok, _ = verify_dfao(bmod, 2, aut["transitions"], aut["outputs"], max_n=50000)
                        mv14 = max(abs(x) for x in seq_big[16384:32768])
                        mv15 = max(abs(x) for x in seq_big[32768:65536])
                        exp_est = math.log2(mv15 / mv14) if mv14 > 0 else 0.0
                        winners.append({
                            "params": params,
                            "rank": rep["d"],
                            "rank_profile": prof_big["rank_by_depth"],
                            "mod_states": aut["num_states"],
                            "mod_ok": aut_ok,
                            "dyad_exp": round(exp_est, 4),
                            "mv15": mv15,
                            "first16": seq_big[:16],
                        })

    elapsed = time.time() - t0
    print(f"B2 scan (m=2) finished in {elapsed:.1f}s | checked={checked} | nondeg={nondeg} | VERIFIED WINNERS={len(winners)}")
    winners.sort(key=lambda w: (w["rank"], -w["dyad_exp"]))
    for i, w in enumerate(winners[:35]):
        print(
            f"[B2-{i+1:02d}] rank={w['rank']:2d} {w['rank_profile']} | mod_st={w['mod_states']:2d}(ok={w['mod_ok']}) | "
            f"exp={w['dyad_exp']:.4f} | params={w['params']} | first12={w['first16'][:12]}"
        )

    # Phase transition test on top 15 B2 winners (changing m=2 -> m=3, 4)
    print("\n=== MODULUS PHASE TRANSITION CHECK ON TOP 15 B2 WINNERS ===")
    for i, w in enumerate(winners[:15]):
        params = w["params"]
        line = f"B2-{i+1:02d} (r2={w['rank']:2d}, exp={w['dyad_exp']:.3f}) params={params}"
        for mt in [3, 4]:
            st = gen_B2(16384, mt, params, init=(0, 1, 1, 2))
            if st is None:
                line += f" | m={mt}: ILL"
            else:
                pt = k_kernel_rank_profile(st, k=2, max_depth=7, window=64, max_rank=40)
                bm = [x % mt for x in st]
                am = k_automatic_kernel(bm, k=2, max_depth=7, window=64, max_states=80)
                tag = f"CLOSED(r={pt['rank']})" if pt["closed"] else f"EXPLODE({pt['rank_by_depth']})"
                mtag = f"auto({am['num_states']})" if am["closed"] else f"mod_exp({am['states_by_depth'][-1]}+)"
                line += f" | m={mt}: {tag}[{mtag}]"
        print(line)


if __name__ == "__main__":
    test_B3_lifts()
    scan_B2()
