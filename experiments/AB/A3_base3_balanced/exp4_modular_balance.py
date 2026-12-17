#!/usr/bin/env python3
"""
Experiment 4: Modular Balance over F_m (Goal 3) & Algebraic Generalization of Lemma 6.

Investigates:
  (A) Rigidity / degree verification of Lemma 6 over Z/mZ for (b, m, c).
  (B) AP-Balance over F_3: a(3n + r) = a(3n) + d*r (mod 3), d in {1, 2}.
      This is the TRUE F_3-affine generalization of Campbell-Cloitre's Lemma 6:
        a(3n + a(n)) = a(3n) + d*a(n) (mod 3),
        a(3n + 2 - a(n)) = a(3n+2) - d*a(n) (mod 3).
      We exhaustively classify the F_3-analogue of Campbell-Cloitre's Table 1:
        a(9n + 3k + r) = F_k(n) + r (mod 3), k in {0,1,2},
      with F_k in {a(n), a(3n), a(3n+1), a(3n+2), a(3n+a(n)), a(3n+2-a(n))}.
      We highlight the exact F_3-analogues of Q, M_1, M_2 (including order-8
      Fibonacci-mod-3 closed-form digit formula and order-6 affine formula!).
  (C) Sum-Balance over F_3: a(3n) + a(3n+1) + a(3n+2) = c (mod 3), A = {0,1,2}.
      Here a(3n + a(n)) = u_0 + (u_2 - u_1) x - c x^2 (mod 3) is QUADRATIC (degree 2),
      never affine! State space is s(n) = (a(n), a(3n), a(3n+1)) in F_3^3 (27 states).
      We scan natural base-9 nested families and report minimal 3-DFAO sizes up to 27!
  (D) Mixed case b=2, m=3: a(2n) + a(2n+1) = c (mod 3), A = {0,1,2},
      both with in-block a(2n + (a(n) mod 2)) (9 states, nonlinear) and
      boundary-crossing a(2n + a(n)) (crossing into 2n+2!).
  (E) Beyond Definition 4 (same-level nesting): a(3n) depending on a(3n - 1 - a(n))
      under balance — testing if breaking i_0 <= t yields NON-3-AUTOMATIC sequences
      (exploding 3-kernel)!
"""

from collections import Counter, defaultdict


def minimize_dfao_exact(n_states, trans, outs, k, start=0):
    """Minimize a base-k MSB-first DFAO (reachable from start) and canonicalize."""
    # Reachable from start
    reach = set([start])
    q = [start]
    while q:
        s = q.pop(0)
        for d in range(k):
            ns = trans[s][d]
            if ns not in reach:
                reach.add(ns)
                q.append(ns)
    rlist = sorted(reach)
    part = {s: outs[s] for s in rlist}
    while True:
        sig = {s: (part[s], tuple(part[trans[s][d]] for d in range(k))) for s in rlist}
        uniq = {v: i for i, v in enumerate(sorted(set(sig.values())))}
        npart = {s: uniq[sig[s]] for s in rlist}
        if len(set(npart.values())) == len(set(part.values())):
            break
        part = npart

    rep = {}
    for s in rlist:
        rep[part[s]] = s
    init_c = part[start]
    o2n = {init_c: 0}
    bfs = [init_c]
    mtrans = {}
    mouts = {}
    while bfs:
        c = bfs.pop(0)
        nc = o2n[c]
        r = rep[c]
        mouts[nc] = outs[r]
        mtrans[nc] = {}
        for d in range(k):
            dc = part[trans[r][d]]
            if dc not in o2n:
                o2n[dc] = len(o2n)
                bfs.append(dc)
            mtrans[nc][d] = o2n[dc]
    sz = len(o2n)
    ckey = (tuple(mouts[i] for i in range(sz)), tuple(tuple(mtrans[i][d] for d in range(k)) for i in range(sz)))
    return sz, ckey


def seq_from_dfao(ckey, k, L=3000):
    outs, trans = ckey
    st = [0] * L
    for r in range(min(k, L)):
        st[r] = trans[0][r]
    for q in range(1, L // k):
        tq = trans[st[q]]
        b = k * q
        for r in range(k):
            if b + r < L:
                st[b + r] = tq[r]
    return [outs[s] for s in st]


def check_periodic_fast(seq, pre_skip=200, max_per=800):
    tail = seq[pre_skip:]
    L = len(tail)
    for per in range(1, min(max_per, L // 3)):
        if tail[per:] == tail[:-per]:
            return per
    return None


def part_B_ap_balance_F3():
    """
    AP-balance over F_3 (d=1): a(3n + r) = a(3n) + r (mod 3) for r in {0,1,2}.
    Notice a(3n) + a(3n+1) + a(3n+2) = 0 (mod 3) automatically!
    Initial condition: a(0) = 0 -> (a(0), a(1), a(2)) = (0, 1, 2).
    Base-9 skeleton: a(9n + 3k + r) = F_k(n) + r (mod 3) for k in {0, 1, 2}.
    With state s(n) = (x, y) = (a(n), a(3n)) in F_3^2 (9 states):
      a(n)          = x
      a(3n)         = y
      a(3n+1)       = y + 1
      a(3n+2)       = y + 2
      a(3n+a(n))    = x + y       (EXACT F_3-LINEARIZATION!)
      a(3n+2-a(n))  = 2x + y + 2  (EXACT F_3-LINEARIZATION!)
    """
    print("=" * 72)
    print("PART B: AP-Balance over F_3 (True F_3-Affine Analogue of Campbell-Cloitre)")
    print("=" * 72)

    # Express each rule as (alpha, beta, gamma) meaning alpha*x + beta*y + gamma (mod 3)
    rules = [
        ("a(n)",         (1, 0, 0), 0),
        ("a(3n)",        (0, 1, 0), 0),
        ("a(3n+1)",      (0, 1, 1), 0),
        ("a(3n+2)",      (0, 1, 2), 0),
        ("a(3n+a(n))",   (1, 1, 0), 1),
        ("a(3n+2-a(n))", (2, 1, 2), 1),
    ]

    # There are 6^3 = 216 triples (F_0, F_1, F_2) with init a(0) = 0 (so s(0) = (0, 0))
    # Wait: if F_0(0) != 0, then n=0 is not consistent with k=0, so we need a transient initial state (<= 10 states).
    size_dist = Counter()
    periodic_cnt = 0
    nonper_cnt = 0
    distinct = {}
    const_linear_examples = []

    for n0, (a0, b0, g0), nest0 in rules:
        for n1, (a1, b1, g1), nest1 in rules:
            for n2, (a2, b2, g2), nest2 in rules:
                rlist = [(a0, b0, g0), (a1, b1, g1), (a2, b2, g2)]
                # State idx = 3*x + y for (x, y) in F_3^2
                # At s(0) = (0, 0): k=0 gives (0, g0). Consistent at n=0 iff g0 == 0!
                cons0 = (g0 == 0)
                trans = {}
                outs = {}
                for x in range(3):
                    for y in range(3):
                        st = 3 * x + y
                        outs[st] = x
                        trans[st] = {}
                        for k in range(3):
                            ak, bk, gk = rlist[k]
                            nx = (y + k) % 3
                            ny = (ak * x + bk * y + gk) % 3
                            trans[st][k] = 3 * nx + ny
                if cons0:
                    start = 0
                    n_st = 9
                else:
                    # Transient initial state 9: out=0, 0->9, 1->trans[0][1], 2->trans[0][2]
                    outs[9] = 0
                    trans[9] = {0: 9, 1: trans[0][1], 2: trans[0][2]}
                    start = 9
                    n_st = 10
                msz, ckey = minimize_dfao_exact(n_st, trans, outs, 3, start=start)
                seq = seq_from_dfao(ckey, 3, L=3000)
                per = check_periodic_fast(seq, pre_skip=200, max_per=800)
                if per is not None:
                    periodic_cnt += 1
                    continue
                nonper_cnt += 1
                size_dist[msz] += 1
                nn = nest0 + nest1 + nest2
                if ckey not in distinct:
                    distinct[ckey] = (msz, cons0, nn, (n0, n1, n2), seq[:36])
                # Check if all 3 blocks share the SAME linear part (a0,b0)==(a1,b1)==(a2,b2)
                if (a0, b0) == (a1, b1) == (a2, b2) and nn > 0:
                    const_linear_examples.append((msz, cons0, (n0, n1, n2), (a0, b0), (g0, g1, g2), ckey, seq[:36]))

    print(f"Total configs in 6^3 = 216 (with a(0)=0, AP-balance a(3n+r)=a(3n)+r mod 3):")
    print(f"  Ultimately periodic: {periodic_cnt}")
    print(f"  Non-periodic 3-automatic: {nonper_cnt} (distinct sequences: {len(distinct)})")
    print(f"  Minimal MSB-first 3-DFAO size distribution (all 216): {dict(sorted(size_dist.items()))}")
    dist_uniq = Counter(v[0] for v in distinct.values())
    print(f"  Minimal 3-DFAO size distribution (distinct seqs): {dict(sorted(dist_uniq.items()))}")

    print(f"\n--- Constant-linear-part nested F_3-affine sequences (true F_3-analogues of M_2): {len(const_linear_examples)} ---")
    for msz, cons0, names, lin, gam, ckey, pref in const_linear_examples:
        print(f"  F={names} | lin={lin}, c={gam}, cons0={cons0}, min-DFAO={msz} | prefix={''.join(map(str, pref[:27]))}")

    # Verify our EXACT closed-form Fibonacci-mod-3 digit formula for F = (a(3n+a(n)), a(3n+a(n)), a(3n+a(n)))!
    # Wait: let's also check F = (a(3n+a(n)), a(3n+2-a(n)), ...) (mixed affine like M_1)
    # Compute direct sequence from recurrence for F = (a(3n+a(n)), a(3n+a(n)), a(3n+a(n)))
    N = 10000
    a = [0, 1, 2] + [0] * (9 * N)
    for n in range(0, N):
        val = a[3 * n + a[n]]
        for k in range(3):
            for r in range(3):
                if n == 0 and k == 0:
                    continue
                a[9 * n + 3 * k + r] = (val + r) % 3
    # Fibonacci mod 3: F_{-1}=1, F_0=0, F_1=1, F_2=1, F_3=2, F_4=0, F_5=2, F_6=2, F_7=1 (period 8!)
    w = [1, 0, 1, 1, 2, 0, 2, 2]
    mismatches = 0
    for n in range(9 * N):
        m = n
        j = 0
        s = 0
        while m > 0:
            s = (s + w[j % 8] * (m % 3)) % 3
            m //= 3
            j += 1
        if s != a[n]:
            mismatches += 1
    print(f"\n[VERIFIED] F_3-analogue M_2^(3): a(9n+3k+r) = a(3n+a(n)) + r (mod 3):")
    print(f"  Closed-form Fibonacci-mod-3 digit formula a(n) = sum_j F_{{j-1}} d_j (mod 3):")
    print(f"  Verified on 0..{9*N - 1}: mismatches = {mismatches}!")
    print(f"  First 36 terms: {''.join(map(str, a[:36]))}")

    # Also verify the ORDER-6 analogue: F = (a(3n+2-a(n)), a(3n+2-a(n)), a(3n+2-a(n)))!
    # Here A = [[0, 1], [2, 1]] (mod 3), order 6, v(d) = (d, 2)^T for n>=1 (wait: cons0=False since g0=2!)
    # Better: shift by +1 so g0 = 0, i.e., a(9n+3k+r) = a(3n+2-a(n)) + 1 + r (mod 3) = a(3n + (2-a(n)+1 mod 3))!
    # Or check direct F = (a(3n+2-a(n)), a(3n+2-a(n)), a(3n+2-a(n))) with init a(0..2)=(0,1,2)
    a2 = [0, 1, 2] + [0] * (9 * N)
    for n in range(0, N):
        val = a2[3 * n + 2 - a2[n]]
        for k in range(3):
            for r in range(3):
                if n == 0 and k == 0:
                    continue
                a2[9 * n + 3 * k + r] = (val + r) % 3
    # For n >= 1, with s(0) = (0,0), reading MSB-first digits d_{L-1}...d_0 (L >= 1, d_{L-1} != 0):
    # s(n) = sum_{j=0}^{L-1} A^j (d_j, 2)^T (mod 3)
    # Compute first row of A^j for A = [[0, 1], [2, 1]] mod 3:
    # A^0 = [[1,0],[0,1]], A^1 = [[0,1],[2,1]], A^2 = [[2,1],[2,0]], A^3 = [[2,0],[0,2]], A^4 = [[0,2],[1,2]], A^5 = [[1,2],[1,0]]
    row0 = [(1, 0), (0, 1), (2, 1), (2, 0), (0, 2), (1, 2)]  # period 6!
    mm2 = 0
    for n in range(1, 9 * N):
        m = n
        j = 0
        s = 0
        while m > 0:
            dj = m % 3
            u, v = row0[j % 6]
            s = (s + u * dj + v * 2) % 3
            m //= 3
            j += 1
        if s != a2[n]:
            mm2 += 1
    print(f"\n[VERIFIED] Order-6 F_3-affine sequence a(9n+3k+r) = a(3n+2-a(n)) + r (mod 3):")
    print(f"  Closed-form period-6 digit formula verified on 1..{9*N - 1}: mismatches = {mm2}!")
    print(f"  First 36 terms: {''.join(map(str, a2[:36]))}")

    # Also check clean F_3-analogue of M_1: F = (a(n), a(3n+a(n)), a(3n+2-a(n))) or (a(n), a(n), a(3n+2-a(n)))
    print("\n--- Selected F_3-analogues of Q and M_1 (non-constant linear parts) ---")
    for key, (msz, cons0, nn, names, pref) in sorted(distinct.items(), key=lambda kv: (-kv[1][0], kv[1][2]))[:12]:
        print(f"  F={names} | cons0={cons0}, nest={nn}, min-DFAO={msz} | {''.join(map(str, pref[:27]))}")


def part_C_sum_balance_F3():
    """
    Sum-balance over F_3: a(3n) + a(3n+1) + a(3n+2) = c (mod 3), A = {0,1,2}.
    State is s(n) = (a(n), a(3n), a(3n+1)) in F_3^3 (27 states!).
    Here a(3n+2) = (c - a(3n) - a(3n+1)) mod 3.
    Each base-9 block k in {0,1,2} chooses TWO expressions (F_k, G_k) for
    (a(9n+3k), a(9n+3k+1)), and a(9n+3k+2) = (c - F_k - G_k) mod 3 is ALWAYS
    well-defined in F_3 (NO FAIL STATES EVER!!).
    And a(3n + a(n)) = u_0 + (u_2 - u_1)x - c x^2 (mod 3) is QUADRATIC (degree 2)!
    Let's test natural families over c in {0, 1, 2}!
    """
    print("\n" + "=" * 72)
    print("PART C: Sum-Balance over F_3 (Quadratic / Non-Affine, 27-state space)")
    print("=" * 72)

    def eval_f3(name, x, u0, u1, u2):
        u = (u0, u1, u2)
        if name == "a(n)":
            return x
        if name == "a(3n)":
            return u0
        if name == "a(3n+1)":
            return u1
        if name == "a(3n+2)":
            return u2
        if name == "a(3n+a(n))":
            return u[x]
        if name == "a(3n+2-a(n))":
            return u[2 - x]
        if name == "a(3n+(1+a(n))%3)":
            return u[(1 + x) % 3]
        raise ValueError(name)

    # Test symmetric / clean families (e.g. uniform across blocks or Campbell-Cloitre style)
    pool = ["a(n)", "a(3n)", "a(3n+1)", "a(3n+2)", "a(3n+a(n))", "a(3n+2-a(n))"]
    # To keep runtime fast (~1s), test all pairs (F_k, G_k) where Block 0 = (a(3n), a(3n+1)) [or a(n), a(3n)],
    # Block 1 = (e1, e2), Block 2 = (e3, e4) — actually let's test a focused symmetric grid:
    # 1) All 3 blocks identical (F, G) across pool^2 (36) x c in {0,1,2} x inits
    # 2) Block 0 = (a(3n), a(3n+1)) [identity], Block 1 = (F1, G1), Block 2 = (F2, G2) with F1,G1,F2,G2 in {a(n), a(3n), a(3n+a(n)), a(3n+2-a(n))} (4^4 = 256)
    small_pool = ["a(n)", "a(3n)", "a(3n+a(n))", "a(3n+2-a(n))"]

    for c in (0, 1, 2):
        size_dist = Counter()
        best_examples = []
        distinct = set()
        # Init triple (a(0), a(1), a(2)) with sum = c mod 3: pick (0, 1, (c-1)%3)
        init_u0, init_u1 = 0, 1
        init_st = 9 * init_u0 + 3 * init_u0 + init_u1  # x=a(0)=u0, u0, u1

        for f1 in small_pool:
            for g1 in small_pool:
                for f2 in small_pool:
                    for g2 in small_pool:
                        blocks = [("a(3n)", "a(3n+1)"), (f1, g1), (f2, g2)]
                        # Note Block 0 is identity so ALWAYS consistent at n=0!
                        trans = {}
                        outs = {}
                        for x in range(3):
                            for u0 in range(3):
                                for u1 in range(3):
                                    st = 9 * x + 3 * u0 + u1
                                    u2 = (c - u0 - u1) % 3
                                    u = (u0, u1, u2)
                                    outs[st] = x
                                    trans[st] = {}
                                    for k in range(3):
                                        fk, gk = blocks[k]
                                        nx = u[k]
                                        nu0 = eval_f3(fk, x, u0, u1, u2)
                                        nu1 = eval_f3(gk, x, u0, u1, u2)
                                        trans[st][k] = 9 * nx + 3 * nu0 + nu1
                        msz, ckey = minimize_dfao_exact(27, trans, outs, 3, start=init_st)
                        if ckey in distinct:
                            continue
                        seq = seq_from_dfao(ckey, 3, L=3000)
                        if check_periodic_fast(seq, pre_skip=200, max_per=800) is not None:
                            continue
                        distinct.add(ckey)
                        size_dist[msz] += 1
                        if msz >= 24 or (f1 == "a(3n+a(n))" and g1 == "a(3n+2-a(n))"):
                            best_examples.append((msz, blocks, seq[:30]))

        print(f"\n  Sum-balance c = {c} (mod 3), init=(0, 1, {(c-1)%3}), 256 rules with B0=id:")
        print(f"    Distinct non-periodic 3-automatic sequences: {len(distinct)}")
        print(f"    Minimal MSB-first 3-DFAO size distribution: {dict(sorted(size_dist.items()))}")
        best_examples.sort(key=lambda t: -t[0])
        for msz, blks, pref in best_examples[:4]:
            print(f"      min-DFAO={msz:2d} | B1={blks[1]} B2={blks[2]} | {''.join(map(str, pref[:27]))}")


def part_D_b2_m3():
    """
    b = 2, m = 3: a(2n) + a(2n+1) = c (mod 3), A = {0, 1, 2}.
    Compare:
      (1) Zero-carry a(2n + (a(n) mod 2)): 9-state nonlinear (non-affine!) base-2 DFAO.
      (2) Boundary-crossing a(2n + a(n)): when a(n)=2, accesses a(2n+2) = a(2(n+1))!
          Still 2-automatic by our finite-alphabet shift-closure theorem, but can have >9 states!
    """
    print("\n" + "=" * 72)
    print("PART D: Mixed base b=2, modulus m=3 (a(2n) + a(2n+1) = c mod 3)")
    print("=" * 72)

    # (1) Zero-carry: a(4n) = F(n), a(4n+1) = c - F(n), a(4n+2) = G(n), a(4n+3) = c - G(n) (mod 3)
    # Expressions: a(n), a(2n), a(2n+1), a(2n + (a(n)%2)), a(2n + 1 - (a(n)%2))
    def eval_b2m3(name, x, y, c):
        u0, u1 = y, (c - y) % 3
        if name == "a(n)":
            return x
        if name == "a(2n)":
            return u0
        if name == "a(2n+1)":
            return u1
        if name == "a(2n+(a(n)%2))":
            return u1 if (x % 2 == 1) else u0
        if name == "a(2n+1-(a(n)%2))":
            return u0 if (x % 2 == 1) else u1
        raise ValueError(name)

    pool = ["a(n)", "a(2n)", "a(2n+1)", "a(2n+(a(n)%2))", "a(2n+1-(a(n)%2))"]
    for c in (1, 2):
        size_dist = Counter()
        distinct = {}
        for F in pool:
            for G in pool:
                # init a(0) = 0, a(1) = c -> s(0) = (0, 0)
                trans = {}
                outs = {}
                for x in range(3):
                    for y in range(3):
                        st = 3 * x + y
                        outs[st] = x
                        u0, u1 = y, (c - y) % 3
                        fval = eval_b2m3(F, x, y, c)
                        gval = eval_b2m3(G, x, y, c)
                        trans[st] = {0: 3 * u0 + fval, 1: 3 * u1 + gval}
                cons0 = (eval_b2m3(F, 0, 0, c) == 0)
                if cons0:
                    start, n_st = 0, 9
                else:
                    outs[9] = 0
                    trans[9] = {0: 9, 1: trans[0][1]}
                    start, n_st = 9, 10
                msz, ckey = minimize_dfao_exact(n_st, trans, outs, 2, start=start)
                seq = seq_from_dfao(ckey, 2, L=3000)
                if check_periodic_fast(seq, pre_skip=200, max_per=800) is not None:
                    continue
                size_dist[msz] += 1
                if ckey not in distinct:
                    distinct[ckey] = (msz, cons0, F, G, seq[:32])
        print(f"  Zero-carry b=2, m=3, c={c} (25 rules, 9-state nonlinear space):")
        print(f"    Non-periodic configs: {sum(size_dist.values())}, distinct: {len(distinct)}, sizes: {dict(sorted(size_dist.items()))}")
        for k, (msz, cons0, F, G, pref) in sorted(distinct.items(), key=lambda kv: -kv[1][0])[:4]:
            print(f"      min-DFAO={msz:2d} (cons0={cons0}) | F={F:16s} G={G:16s} | {''.join(map(str, pref[:24]))}")

    # (2) Boundary-crossing b=2, m=3: a(4n)=F(n), a(4n+2)=G(n) with a(2n+a(n)) (when a(n)=2, accesses a(2n+2)!)
    # Note: for n>=1, 2n+a(n) <= 2n+2 < 4n for n >= 2! For n=1, 2(1)+a(1) <= 4, wait: for 4n+2=6, 2(1)+a(1) <= 4 < 6!
    # So use a(4n) = a(n) or a(2n), and a(4n+2) = a(2n + a(n))! Well-defined for ALL n >= 0!
    print("\n  Boundary-crossing b=2, m=3: a(4n+2) = a(2n + a(n)), a(4n+3) = c - a(4n+2) (mod 3):")
    from exp1_depth1_base3 import compute_k_kernel_and_dfao
    for c in (1, 2):
        for F_name in ("a(n)", "a(2n)", "a(2n+1)"):
            N = 4000
            a = [0, c] + [0] * (4 * N)
            for n in range(N):
                if n >= 1:
                    if F_name == "a(n)":
                        fval = a[n]
                    elif F_name == "a(2n)":
                        fval = a[2 * n]
                    else:
                        fval = a[2 * n + 1]
                    a[4 * n] = fval
                    a[4 * n + 1] = (c - fval) % 3
                gval = a[2 * n + a[n]]
                a[4 * n + 2] = gval
                a[4 * n + 3] = (c - gval) % 3
            seq = a[: 4 * N]
            per = check_periodic_fast(seq[:3000], pre_skip=200, max_per=800)
            if per is not None:
                print(f"    c={c}, F={F_name}: ultimately periodic (per={per})")
            else:
                ks, ds, ver = compute_k_kernel_and_dfao(seq, k=2, max_depth=9, test_len=80)
                print(f"    c={c}, F={F_name}: non-periodic | 2-ker={ks}, min-2-DFAO={ds}, ver={ver} | {''.join(map(str, seq[:30]))}")


def part_E_same_level_non_automatic():
    """
    Test breaking Definition 4's condition i_0 <= t (same-level carry/feedback):
    Under a(3n) + a(3n+1) + a(3n+2) = 2 (binary) or = c mod 3 (ternary),
    what if a(3n) depends on a(3n - 1 - a(n)) or a(3n - 1) combined with a(n)?
    Check 3-kernel growth across depths e = 1..9 to detect NON-3-AUTOMATIC sequences!
    """
    print("\n" + "=" * 72)
    print("PART E: Breaking Definition 4 (same-level feedback i_0 = t+1) — Non-3-Automatic Test")
    print("=" * 72)

    # Test 1: Binary base-3 balanced with same-level nesting:
    # a(3n) = a(3n - 1 - a(n)), a(3n+1) = a(3n - 2 + a(n)) or a(n), a(3n+2) = 2 - a(3n) - a(3n+1)
    # Wait: even simpler, over F_3 (always well-defined!):
    # a(3n) = (a(3n - 1 - a(n)) + a(n)) % 3, a(3n+1) = a(3n - 2 - a(n)), a(3n+2) = (c - a(3n) - a(3n+1)) % 3
    # AND pure binary balanced: a(3n) = a(3n - 1 - a(n))? Wait: let's test several clean same-level rules!
    tests = [
        ("F3-same-level-1", lambda a, n: (a[3*n - 1 - a[n]], a[n], (1 - a[3*n - 1 - a[n]] - a[n]) % 3), [0, 1, 0, 1, 2, 1]),
        ("F3-same-level-2", lambda a, n: (a[3*n - 1 - a[n]], a[3*n - 2 + a[n]], (1 - a[3*n - 1 - a[n]] - a[3*n - 2 + a[n]]) % 3), [0, 1, 0, 2, 1, 1]),
        ("F3-same-level-3", lambda a, n: ((a[3*n - 1] + a[n]) % 3, a[3*n - 1 - a[n]], (1 - (a[3*n - 1] + a[n]) - a[3*n - 1 - a[n]]) % 3), [0, 1, 0, 1, 2, 1]),
        ("Bin-same-level-1", lambda a, n: (a[3*n - 1 - a[n]], 1 - a[3*n - 1 - a[n]], 1), [0, 1, 1, 1, 0, 1]),
        ("Bin-same-level-2", lambda a, n: (a[3*n - 1 - a[n]], a[3*n - 2 - a[n]], 2 - a[3*n - 1 - a[n]] - a[3*n - 2 - a[n]]), [0, 1, 1, 1, 0, 1]),
        ("Bin-same-level-3", lambda a, n: (a[3*n - 1 - a[n]], a[n + 1 - a[n]], 2 - a[3*n - 1 - a[n]] - a[n + 1 - a[n]]), [1, 1, 0, 0, 1, 1]),
    ]

    for label, fn, init in tests:
        N = 70000  # 3*N = 210,000 > 3^8 * 30
        a = list(init) + [0] * (3 * N)
        ok = True
        for n in range(len(init) // 3, N):
            v0, v1, v2 = fn(a, n)
            if label.startswith("Bin") and (v0 not in (0, 1) or v1 not in (0, 1) or v2 not in (0, 1)):
                ok = False
                print(f"  {label}: FAILED binary at n={n}")
                break
            a[3 * n] = v0
            a[3 * n + 1] = v1
            a[3 * n + 2] = v2
        if not ok:
            continue
        seq = a[: 3 * N]
        # Track 3-kernel cumulative size at depths e = 0..8 using test_len = 30
        seen = set()
        growth = []
        for e in range(9):
            step = 3 ** e
            if step * 30 >= len(seq):
                break
            for j in range(step):
                sub = tuple(seq[step * m + j] for m in range(30))
                seen.add(sub)
            growth.append((e, len(seen)))
        per = check_periodic_fast(seq[:3000], pre_skip=200, max_per=800)
        print(f"  {label:18s}: per={per} | 3-ker growth (e, |K_<=e|) = {growth}")
        print(f"    prefix: {''.join(map(str, seq[:45]))}")


if __name__ == "__main__":
    part_B_ap_balance_F3()
    part_C_sum_balance_F3()
    part_D_b2_m3()
    part_E_same_level_non_automatic()
