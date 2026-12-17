"""
Experiment 4: Testing the Converse of Allouche-Shallit Mod-Reduction (Problem 4.2)!
If a mod-m feedback recurrence has a PROVEN k-automatic mod-m reduction b(n) = a(n) mod m,
must the unbounded sequence a(n) be k-regular, or can its k-kernel rank explode?!

Construction: Force b(n) = a(n) mod 2 to be an EXACT known 2-automatic sequence
(e.g., Thue-Morse t(n), M1(n), M2(n), or period-3) by multiplying feedback/shift terms by 2
(or adding odd multipliers), and test whether a(n) is 2-regular or has exploding 2-kernel!
"""

import math
from kreg_tools import (
    k_kernel_rank_profile,
    k_automatic_kernel,
    exact_linear_representation,
    verify_linear_rep,
    verify_dfao,
)


def run_test(name, a, m=2, k=2):
    if a is None:
        print(f"  {name:36s}: OVERFLOW/ILL")
        return
    b = [x % m for x in a]
    aut = k_automatic_kernel(b, k=k, max_depth=8, window=128, max_states=40)
    aut_ok = False
    if aut["closed"]:
        aut_ok, _ = verify_dfao(b, k, aut["transitions"], aut["outputs"], max_n=min(len(b), 50000))
    prof = k_kernel_rank_profile(a, k=k, max_depth=8, window=128, max_rank=45)
    ver = ""
    if prof["closed"]:
        rep = exact_linear_representation(a, k, prof["basis_indices"], window=256)
        if rep:
            ok, mis = verify_linear_rep(a, k, rep, max_n=min(len(a), 50000))
            ver = f"EXACT(d={rep['d']}, ok={ok})"
        else:
            ver = "FALSE_CLOSE"
    else:
        ver = "EXPLODING!"
    print(
        f"  {name:36s} | b_auto={aut['closed']}({aut['num_states']:2d},ok={aut_ok}) | "
        f"rank={prof['rank_by_depth']} | {ver}"
    )


def gen_tm_coupled(N, variant):
    """
    All variants satisfy:
      a(0)=0, a(2n) = a(n) (mod 2), a(2n+1) = a(n) + 1 (mod 2)
    so a(n) mod 2 == Thue-Morse t(n) IDENTICALLY for all n >= 0!
    """
    a = [0] * N
    a[0] = 0
    a[1] = 1
    LIM = 10 ** 30
    for n in range(1, N):
        an = a[n]
        r = an % 2
        if 2 * n < N:
            if variant == "V1_shift_odd":
                v = an
            elif variant == "V2_mul_no_shift":
                # a(2n) = (1 + 2*r)*a(n)  (NO shift n+1!)
                v = (1 + 2 * r) * an
            elif variant == "V3_mul_both_no_shift":
                v = (1 + 2 * r) * an
            elif variant == "V4_shift_both":
                v = an + 2 * a[n + r]
            elif variant == "V5_stern_shift_even":
                v = an + 2 * a[n + 1 - r]
            elif variant == "V6_shift_n_plus_1_only":
                v = an
            elif variant == "V7_mul_shift":
                v = an
            elif variant == "V8_a2n_shift":
                # a(2n) = a(n) + 2*r*a(n-1)
                v = an + 2 * r * a[n - 1]
            else:
                v = an
            if abs(v) > LIM:
                return None
            a[2 * n] = v
        if 2 * n + 1 < N:
            if variant == "V1_shift_odd":
                # a(2n+1) = a(n) + 2*a(n + r) + 1
                v = an + 2 * a[n + r] + 1
            elif variant == "V2_mul_no_shift":
                # a(2n+1) = a(n) + 1
                v = an + 1
            elif variant == "V3_mul_both_no_shift":
                # a(2n+1) = (3 - 2*r)*a(n) + 1
                v = (3 - 2 * r) * an + 1
            elif variant == "V4_shift_both":
                v = an + 2 * a[n + 1 - r] + 1
            elif variant == "V5_stern_shift_even":
                v = an + 2 * a[n + r] + 1
            elif variant == "V6_shift_n_plus_1_only":
                # a(2n+1) = a(n) + 2*a(n+1) + 1  (NO feedback at all, baseline!)
                v = an + 2 * a[n + 1] + 1
            elif variant == "V7_mul_shift":
                # a(2n+1) = a(n) + 2*a(n + r) + 2*a(n+1) + 1
                v = an + 2 * a[n + r] + 2 * a[n + 1] + 1
            elif variant == "V8_a2n_shift":
                v = an + 2 * a[n + r] + 1
            else:
                v = an + 1
            if abs(v) > LIM:
                return None
            a[2 * n + 1] = v
    return a


def gen_M2_shift_lift(N, variant):
    """
    Balanced mod-2 lifts of Campbell-Cloitre M2 with shift n+1 or multiplicative coupling:
      a(n) mod 2 == M2(n) identically!
    """
    a = [0] * N
    a[0], a[1], a[2], a[3] = 0, 1, 1, 0
    LIM = 10 ** 30
    for n in range(1, N):
        if 4 * n >= N:
            break
        r = a[n] % 2
        if variant == "M2_S1_shift_in_diff":
            # a(4n) = a(2n+r), a(4n+1) = a(4n) + 2*a(n+1) + 1
            # a(4n+2) = a(2n+1-r), a(4n+3) = a(4n+2) + 2*a(n+1) + 1
            a[4 * n] = a[2 * n + r]
            if 4 * n + 1 < N:
                a[4 * n + 1] = a[4 * n] + 2 * a[n + 1] + 1
            if 4 * n + 2 < N:
                a[4 * n + 2] = a[2 * n + 1 - r]
            if 4 * n + 3 < N:
                a[4 * n + 3] = a[4 * n + 2] + 2 * a[n + 1] + 1
        elif variant == "M2_S2_mul_diff":
            # a(4n) = a(2n+r), a(4n+1) = 3*a(4n) + 1, a(4n+2) = a(2n+1-r), a(4n+3) = 3*a(4n+2) + 1
            a[4 * n] = a[2 * n + r]
            if 4 * n + 1 < N:
                a[4 * n + 1] = 3 * a[4 * n] + 1
            if 4 * n + 2 < N:
                a[4 * n + 2] = a[2 * n + 1 - r]
            if 4 * n + 3 < N:
                a[4 * n + 3] = 3 * a[4 * n + 2] + 1
        elif variant == "M2_S3_shift_2n_plus_2":
            # a(4n) = a(2n+r) + 2*a(n+r), a(4n+1) = a(4n) + 1
            a[4 * n] = a[2 * n + r] + 2 * a[n + r]
            if 4 * n + 1 < N:
                a[4 * n + 1] = a[4 * n] + 1
            if 4 * n + 2 < N:
                a[4 * n + 2] = a[2 * n + 1 - r] + 2 * a[n + 1 - r]
            if 4 * n + 3 < N:
                a[4 * n + 3] = a[4 * n + 2] + 1
        if abs(a[4 * n]) > LIM:
            return None
    return a


def gen_tm_driven_stern(N, coeff=1):
    """
    Pure automatic-driven Stern (Problem 6 connection):
      a(0)=0, a(1)=1, a(2n) = a(n), a(2n+1) = a(n) + coeff * a(n + t(n))
    where t(n) = popcount(n) % 2 is Thue-Morse!
    """
    a = [0] * N
    a[0], a[1] = 0, 1
    for n in range(1, N):
        tn = n.bit_count() & 1
        if 2 * n < N:
            a[2 * n] = a[n]
        if 2 * n + 1 < N:
            a[2 * n + 1] = a[n] + coeff * a[n + tn]
    return a


if __name__ == "__main__":
    N = 65536
    print("=== CONVERSE TEST 1: Self-referential recurrences with a(n) mod 2 == Thue-Morse ===")
    for v in [
        "V6_shift_n_plus_1_only",
        "V2_mul_no_shift",
        "V3_mul_both_no_shift",
        "V1_shift_odd",
        "V4_shift_both",
        "V5_stern_shift_even",
        "V7_mul_shift",
        "V8_a2n_shift",
    ]:
        run_test(v, gen_tm_coupled(N, v), m=2, k=2)

    print("\n=== CONVERSE TEST 2: Balanced lifts of M2 with shift/mul coupling ===")
    for v in ["M2_S1_shift_in_diff", "M2_S2_mul_diff", "M2_S3_shift_2n_plus_2"]:
        run_test(v, gen_M2_shift_lift(N, v), m=2, k=2)

    print("\n=== CONVERSE TEST 3: External Thue-Morse-driven Stern ===")
    for c in [1, 2]:
        run_test(f"TM_Stern_coeff_{c}", gen_tm_driven_stern(N, coeff=c), m=2, k=2)
