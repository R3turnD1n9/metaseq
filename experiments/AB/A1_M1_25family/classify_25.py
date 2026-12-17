#!/usr/bin/env python3
"""
Complete structural classification of all 25 base-4 balanced meta-automatic sequences
from Appendix Table 1 of Campbell & Cloitre (arXiv:2602.23395).
"""

from collections import defaultdict, deque
from m1_complexity import exact_complexity

# The 5 affine functions in terms of (x, y) = (a(n), a(2n))
# Format: (name, nested_flag, (alpha1, alpha2, alpha0)) where f(x,y) = a1*x ^ a2*y ^ a0
BRANCHES = [
    ("a(n)", 0, (1, 0, 0)),
    ("a(2n)", 0, (0, 1, 0)),
    ("a(2n+1)", 0, (0, 1, 1)),
    ("a(2n+a(n))", 1, (1, 1, 0)),
    ("a(2n+1-a(n))", 1, (1, 1, 1)),
]

# Table 1 DFAO sizes from arXiv:2602.23395 for verification
PAPER_TABLE1 = {
    ("a(n)", "a(n)"): 2,
    ("a(n)", "a(2n)"): 3,
    ("a(n)", "a(2n+1)"): 2,
    ("a(n)", "a(2n+a(n))"): 4,
    ("a(n)", "a(2n+1-a(n))"): 4,
    ("a(2n)", "a(n)"): 4,
    ("a(2n)", "a(2n)"): None,  # ultimately periodic
    ("a(2n)", "a(2n+1)"): 2,
    ("a(2n)", "a(2n+a(n))"): 3,
    ("a(2n)", "a(2n+1-a(n))"): 3,
    ("a(2n+1)", "a(n)"): 5,
    ("a(2n+1)", "a(2n)"): 3,
    ("a(2n+1)", "a(2n+1)"): 5,
    ("a(2n+1)", "a(2n+a(n))"): 5,
    ("a(2n+1)", "a(2n+1-a(n))"): 5,
    ("a(2n+a(n))", "a(n)"): 4,
    ("a(2n+a(n))", "a(2n)"): 4,
    ("a(2n+a(n))", "a(2n+1)"): 4,
    ("a(2n+a(n))", "a(2n+a(n))"): 4,
    ("a(2n+a(n))", "a(2n+1-a(n))"): 4,
    ("a(2n+1-a(n))", "a(n)"): 5,
    ("a(2n+1-a(n))", "a(2n)"): 4,
    ("a(2n+1-a(n))", "a(2n+1)"): 5,
    ("a(2n+1-a(n))", "a(2n+a(n))"): 5,
    ("a(2n+1-a(n))", "a(2n+1-a(n))"): 5,
}


def eval_branch_direct(name, a, n):
    if name == "a(n)":
        return a[n]
    elif name == "a(2n)":
        return a[2 * n]
    elif name == "a(2n+1)":
        return a[2 * n + 1]
    elif name == "a(2n+a(n))":
        return a[2 * n + a[n]]
    elif name == "a(2n+1-a(n))":
        return a[2 * n + 1 - a[n]]
    raise ValueError(name)


def generate_direct(fname, gname, N=4096):
    a = [0] * N
    a[0] = 0
    a[1] = 1
    for m in range(2, N):
        n, r = divmod(m, 4)
        if r == 0:
            a[m] = eval_branch_direct(fname, a, n)
        elif r == 1:
            a[m] = 1 - eval_branch_direct(fname, a, n)
        elif r == 2:
            a[m] = eval_branch_direct(gname, a, n)
        else:
            a[m] = 1 - eval_branch_direct(gname, a, n)
    return a


def affine_eval(coeff, x, y):
    a1, a2, a0 = coeff
    return (a1 & x) ^ (a2 & y) ^ a0


def build_universal_dfao(f_coeff, g_coeff, a_small):
    """
    Build the 4- or 5-state MSB-first base-4 DFAO from the universal affine formulas.
    States:
      0..3 represent (x, y) in F_2^2 via id = x + 2*y.
      State 4 (if needed) represents the special initial state q_init for n = 0.
    """
    # Affine transitions on (x, y) for n >= 1:
    def T(r, x, y):
        fx = affine_eval(f_coeff, x, y)
        gx = affine_eval(g_coeff, x, y)
        if r == 0:
            return (fx, affine_eval(f_coeff, y, fx))
        elif r == 1:
            return (fx ^ 1, affine_eval(g_coeff, y, fx))
        elif r == 2:
            return (gx, affine_eval(f_coeff, y ^ 1, gx))
        else:
            return (gx ^ 1, affine_eval(g_coeff, y ^ 1, gx))

    # Build transitions on 0..3
    delta = {}
    out = {}
    for x in (0, 1):
        for y in (0, 1):
            sid = x + 2 * y
            out[sid] = x
            delta[sid] = tuple(T(r, x, y)[0] + 2 * T(r, x, y)[1] for r in range(4))

    # Actual s(d) for d = 0, 1, 2, 3 from a_small:
    s_init = [(a_small[d], a_small[2 * d]) for d in range(4)]
    s_init_ids = [x + 2 * y for x, y in s_init]
    # Check if state 0 = (0,0) already satisfies delta[0][d] == s_init_ids[d] for all d=0..3
    if tuple(s_init_ids) == delta[0]:
        init = 0
    else:
        init = 4
        out[4] = 0
        delta[4] = (4, s_init_ids[1], s_init_ids[2], s_init_ids[3])
    return init, delta, out, T


def minimize_dfao(init, delta, out, alphabet_size=4):
    """Standard reachable + Moore minimization of a DFAO. Returns (new_init, new_delta, new_out)."""
    # 1. Reachable states from init (BFS)
    reach = []
    seen = {init}
    q = deque([init])
    while q:
        u = q.popleft()
        reach.append(u)
        for d in range(alphabet_size):
            v = delta[u][d]
            if v not in seen:
                seen.add(v)
                q.append(v)

    # 2. Moore partition refinement
    part = {u: out[u] for u in reach}
    while True:
        sig_to_id = {}
        new_part = {}
        for u in reach:
            sig = (part[u], tuple(part[delta[u][d]] for d in range(alphabet_size)))
            if sig not in sig_to_id:
                sig_to_id[sig] = len(sig_to_id)
            new_part[u] = sig_to_id[sig]
        if len(set(new_part.values())) == len(set(part.values())):
            break
        part = new_part

    # Relabel classes in BFS order starting from init
    rep = {}
    for u in reach:
        c = part[u]
        if c not in rep:
            rep[c] = u
    order = []
    seen_c = set()
    q = deque([part[init]])
    seen_c.add(part[init])
    while q:
        c = q.popleft()
        order.append(c)
        u = rep[c]
        for d in range(alphabet_size):
            nc = part[delta[u][d]]
            if nc not in seen_c:
                seen_c.add(nc)
                q.append(nc)
    remap = {c: i for i, c in enumerate(order)}
    new_delta = {}
    new_out = {}
    for i, c in enumerate(order):
        u = rep[c]
        new_out[i] = out[u]
        new_delta[i] = tuple(remap[part[delta[u][d]]] for d in range(alphabet_size))
    return 0, new_delta, new_out


def eval_dfao(init, delta, out, n, base=4):
    if n == 0:
        return out[init]
    digits = []
    while n > 0:
        digits.append(n % base)
        n //= base
    st = init
    for d in reversed(digits):
        st = delta[st][d]
    return out[st]


def base4_to_base2_dfao(init4, delta4, out4):
    """
    Convert a base-4 MSB-first DFAO (ignoring leading zeros, delta[init][0] == init)
    into a base-2 MSB-first DFAO!
    Notice: reading binary digits MSB-first:
    Wait: for n >= 1, if binary length L is even, pairs of bits are base-4 digits.
    If binary length L is odd, we prepend a leading 0 bit!
    Equivalently, maintain BOTH possibilities (even length so far vs odd length so far)
    OR even simpler: track (state_if_even_len, state_if_odd_len)!!
    Let's check!
    Actually: if we read bit b_1, b_2, ..., b_L:
    - If L is even: base-4 digits are (2 b_1 + b_2), (2 b_3 + b_4), ...
    - If L is odd: base-4 digits are (0*2 + b_1), (2 b_2 + b_3), ...
    So after reading a prefix w of bits, we track:
      (q_even, pending_bit_for_odd) -- wait: if we don't know parity of remaining length,
      we track a pair of states:
      - `even_pending`: if total length turns out EVEN, current prefix has even length -> we are at a full base-4 state `qE`;
        if current prefix has odd length -> we have `(qE_prev, last_bit)` waiting for next bit!
      - `odd_pending`: if total length turns out ODD (i.e. prepend one 0 bit), then after an odd prefix we have an even number of bits -> full base-4 state `qO`;
        after an even prefix we have `(qO_prev, last_bit)`!
    Wait: since we read bits one by one, parity of prefix length alternates!
    At even prefix length: state is `(0, qE, qO_prev, last_bit)` -> output is `out4[qE]`!
      Wait: at empty prefix (n=0), leading 0s should loop!
      Wait: on leading 0, `(0)` has length 1, value 0! If we enforce `delta2[init][0] = init`:
      Let's start after reading the first `1` bit!
      At `init` (no `1` seen yet): on `0` -> `init` (output `out4[init4]`).
      On `1`: now we have read `"1"`!
      - If total length is ODD (1, 3, 5, ...): the padded string is `"01..."`, so after `"1"` we already completed base-4 digit `1`, landing at `qO = delta4[init4][1]`!
      - If total length is EVEN (2, 4, 6, ...): `"1"` is the high bit of the first base-4 digit, so we are at `(qE_prev=init4, hi=1)`!
      Now from ANY state of type A (odd number of bits read after first 1, so we have `(qO, qE_prev, hi)`):
      - Output is `out4[qO]`!
      - On next bit `b`:
        - Even-length interpretation completes base-4 digit `2*hi + b`, landing at `qE = delta4[qE_prev][2*hi + b]`.
        - Odd-length interpretation starts a new base-4 digit from `qO` with high bit `b`, giving `(qO, b)`.
        -> transitions to type B state `(qE, qO, b)`!
      From ANY state of type B (even number of bits read, `(qE, qO_prev, hi)`):
      - Output is `out4[qE]`!
      - On next bit `b`:
        - Odd-length interpretation completes base-4 digit `2*hi + b`, landing at `qO = delta4[qO_prev][2*hi + b]`.
        - Even-length interpretation starts a new base-4 digit from `qE` with high bit `b`, giving `(qE, b)`.
        -> transitions to type A state `(qO, qE, b)`!
    """
    # Construct reachable base-2 DFAO and minimize it!
    INIT = ("INIT",)
    first1 = ("A", delta4[init4][1], init4, 1)
    delta2 = {}
    out2 = {}
    q = deque([INIT, first1])
    seen = {INIT, first1}
    delta2[INIT] = (INIT, first1)
    out2[INIT] = out4[init4]
    while q:
        st = q.popleft()
        if st == INIT:
            continue
        kind, q_cur, q_prev, hi = st
        out2[st] = out4[q_cur]
        nxt = []
        for b in (0, 1):
            q_next_cur = delta4[q_prev][2 * hi + b]
            nkind = "B" if kind == "A" else "A"
            nst = (nkind, q_next_cur, q_cur, b)
            nxt.append(nst)
            if nst not in seen:
                seen.add(nst)
                q.append(nst)
        delta2[st] = tuple(nxt)
    return minimize_dfao(INIT, delta2, out2, alphabet_size=2)


def analyze_linear_semigroup(T_func):
    """
    Extract the 4 affine maps T_r(x,y) = A_r (x,y)^T + v_r on F_2^2,
    compute the affine semigroup <T_0,T_1,T_2,T_3> and linear semigroup <A_0,A_1,A_2,A_3>.
    """
    A_list = []
    v_list = []
    T_perms = []
    for r in range(4):
        v = T_func(r, 0, 0)
        c0 = T_func(r, 1, 0)
        c1 = T_func(r, 0, 1)
        A = ((c0[0] ^ v[0], c1[0] ^ v[0]), (c0[1] ^ v[1], c1[1] ^ v[1]))
        A_list.append(A)
        v_list.append(v)
        # Map on {0,1,2,3} where id = x + 2*y
        mp = tuple(T_func(r, x, y)[0] + 2 * T_func(r, x, y)[1] for y in (0, 1) for x in (0, 1))
        T_perms.append(mp)

    # Generate affine semigroup under composition (f o g)(s) = f(g(s))
    gens = set(T_perms)
    semi = set(gens)
    while True:
        new_elems = set()
        for f in semi:
            for g in gens:
                comp = tuple(f[g[i]] for i in range(4))
                if comp not in semi:
                    new_elems.add(comp)
        if not new_elems:
            break
        semi |= new_elems

    # Generate linear semigroup
    def matmul(M1, M2):
        return (
            ((M1[0][0] & M2[0][0]) ^ (M1[0][1] & M2[1][0]), (M1[0][0] & M2[0][1]) ^ (M1[0][1] & M2[1][1])),
            ((M1[1][0] & M2[0][0]) ^ (M1[1][1] & M2[1][0]), (M1[1][0] & M2[0][1]) ^ (M1[1][1] & M2[1][1])),
        )

    lgens = set(A_list)
    lsemi = set(lgens)
    while True:
        ne = set()
        for M1 in lsemi:
            for M2 in lgens:
                P = matmul(M1, M2)
                if P not in lsemi:
                    ne.add(P)
        if not ne:
            break
        lsemi |= ne

    uniform_A = (len(set(A_list)) == 1)
    all_invertible = all((M[0][0] & M[1][1]) ^ (M[0][1] & M[1][0]) == 1 for M in A_list)
    return A_list, v_list, len(semi), len(lsemi), uniform_A, all_invertible


def main():
    print(f"{'#':>2} {'F(n)':<14} {'G(n)':<14} {'N':>1} {'D4':>2} {'Tab1':>4} {'D2':>2} {'UnifA':>5} {'Inv':>3} {'|Aff|':>5} {'|Lin|':>5} {'RS range (n>=32)':<20} {'p(256), p(512), p(1024)'}")
    print("-" * 125)

    seqs = {}
    results = []
    idx = 0
    for fname, fnest, fcoeff in BRANCHES:
        for gname, gnest, gcoeff in BRANCHES:
            idx += 1
            a = generate_direct(fname, gname, N=4096)
            seqs[(fname, gname)] = a
            init4, delta4, out4, T_func = build_universal_dfao(fcoeff, gcoeff, a)
            # Verify universal DFAO against direct sequence for all 0 <= n < 4096
            for n in range(4096):
                assert eval_dfao(init4, delta4, out4, n, 4) == a[n], f"DFAO4 mismatch for ({fname},{gname}) at n={n}"

            m_init4, m_delta4, m_out4 = minimize_dfao(init4, delta4, out4, 4)
            # Verify minimized base-4 DFAO
            for n in range(1024):
                assert eval_dfao(m_init4, m_delta4, m_out4, n, 4) == a[n]

            # Build and verify minimized base-2 DFAO
            m_init2, m_delta2, m_out2 = base4_to_base2_dfao(m_init4, m_delta4, m_out4)
            for n in range(1024):
                assert eval_dfao(m_init2, m_delta2, m_out2, n, 2) == a[n], f"DFAO2 mismatch for ({fname},{gname}) at n={n}"

            A_list, v_list, aff_sz, lin_sz, unif_A, all_inv = analyze_linear_semigroup(T_func)

            # Exact factor complexity up to n = 1025 (k=5)
            _, _, p5, rs5 = exact_complexity(m_delta4, m_out4, m_init4, k=5)
            # Check if ultimately periodic
            rs_tail = sorted(set(rs5[32:1025]))
            tab1 = PAPER_TABLE1[(fname, gname)]
            tab1_str = "---" if tab1 is None else str(tab1)
            if tab1 is not None:
                assert len(m_delta4) == tab1, f"Table 1 mismatch for ({fname},{gname}): got {len(m_delta4)}, paper {tab1}"

            p_str = f"{p5[256]}, {p5[512]}, {p5[1024]}"
            print(
                f"{idx:2d} {fname:<14} {gname:<14} {fnest+gnest:>1} {len(m_delta4):>2} {tab1_str:>4} {len(m_delta2):>2} "
                f"{str(unif_A):>5} {str(all_inv):>3} {aff_sz:>5} {lin_sz:>5} {str(rs_tail):<20} {p_str}"
            )
            results.append((idx, fname, gname, fnest + gnest, m_delta4, m_out4, m_delta2, m_out2, A_list, v_list, p5, rs5))

    # Check sequence equivalences (exact equality, equality for n>=1, complement for n>=1)
    print("\n=== EQUIVALENCES AMONG THE 25 SEQUENCES ===")
    keys = list(seqs.keys())
    for i in range(len(keys)):
        for j in range(i + 1, len(keys)):
            a1, a2 = seqs[keys[i]], seqs[keys[j]]
            if a1 == a2:
                print(f"  EXACT EQUAL:   {keys[i]} == {keys[j]}")
            elif a1[1:] == a2[1:]:
                print(f"  EQUAL (n>=1):  {keys[i]} == {keys[j]}")
            elif all(a1[n] == 1 - a2[n] for n in range(1, len(a1))):
                print(f"  COMPLEMENT (n>=1): {keys[i]} == 1 - {keys[j]}")
            elif all(a1[n] == 1 - a2[n] for n in range(2, len(a1))):
                print(f"  COMPLEMENT (n>=2): {keys[i]} == 1 - {keys[j]}")
            elif a1[2:] == a2[2:]:
                print(f"  EQUAL (n>=2):  {keys[i]} == {keys[j]}")


if __name__ == "__main__":
    main()
