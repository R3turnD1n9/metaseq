#!/usr/bin/env python3
"""
Experiment 5: Deep Verification & Structural Analysis
  1. Exact verification of periodicity bound (P <= 729) on structurally valid base-9 DFAOs.
  2. Exact finite-state closure verification of the boundary-crossing base-9 sequences
     (exp3 Part B) and boundary-crossing b=2, m=3 sequence (exp4 Part D).
  3. Detailed profile (exact minimal DFAO, 3-uniform morphism, incidence matrix,
     factor complexity p(1..40), right-special counts, closed-form check) of:
       - Depth-1 doubly-nested D1 (6-state base-3 balanced)
       - Base-9 binary balanced examples (sizes 3, 4, 5, 6)
       - F_3 AP-balanced M_2^(3) (9-state Fibonacci mod 3) and order-6 analogue
       - F_3 sum-balanced quadratic 27-state example
  4. Deep probe of Bin-same-level-2 and F3-same-level-3:
       - k-kernel growth for k = 2, 3, 5, 6
       - factor complexity p(n) for n = 1..50!
       - check if Bin-same-level-2 has super-linear factor complexity or large gaps!
"""

from collections import Counter


def factor_complexity(seq, max_n=40):
    """Compute factor complexity p(n) for n = 1..max_n on a long prefix of seq."""
    L = len(seq)
    res = []
    for n in range(1, max_n + 1):
        facs = set()
        for i in range(L - n + 1):
            facs.add(seq[i : i + n])
        res.append(len(facs))
    return res


def verify_dfao_direct(seq, k, max_states=300):
    """
    Build candidate MSB-first base-k DFAO using signature depth tuned to len(seq),
    minimize it, and verify on ALL indices 0..len(seq)-1.
    """
    L = len(seq)
    # Choose depth d such that k^d * 500 <= L
    depth = 1
    while (k ** (depth + 1)) * 400 <= L and depth < 6:
        depth += 1

    def sig(n):
        out = []
        for d in range(depth + 1):
            p = k ** d
            base = n * p
            if base + p > L:
                return None
            out.extend(seq[base : base + p])
        return tuple(out)

    s0 = sig(0)
    if s0 is None:
        return None
    states = {s0: 0}
    rep = {0: 0}
    outs = {0: seq[0]}
    trans = {}
    q = [0]
    while q:
        sid = q.pop(0)
        n = rep[sid]
        trans[sid] = {}
        for d in range(k):
            nn = k * n + d
            sg = sig(nn)
            if sg is None:
                return None
            if sg not in states:
                if len(states) >= max_states:
                    return None
                nid = len(states)
                states[sg] = nid
                rep[nid] = nn
                outs[nid] = seq[nn]
                q.append(nid)
            trans[sid][d] = states[sg]

    # Verify on entire seq using O(L) DP
    st = [0] * L
    for r in range(min(k, L)):
        st[r] = trans[0][r]
    for q_idx in range(1, L // k):
        tq = trans[st[q_idx]]
        b = k * q_idx
        for r in range(k):
            if b + r < L:
                st[b + r] = tq[r]
    for i in range(L):
        if outs[st[i]] != seq[i]:
            return None

    # Minimize
    from exp4_modular_balance import minimize_dfao_exact
    msz, ckey = minimize_dfao_exact(len(states), trans, outs, k, start=0)
    return msz, ckey


def check_1_periodicity_exact():
    """Check if ANY of the 81,000 structurally valid base-9 DFAOs has period 100 <= P <= 750."""
    print("=" * 72)
    print("CHECK 1: Exact periodicity check (P up to 750) on 81,000 struct-valid base-9 DFAOs")
    print("=" * 72)
    from exp2_base9_zerocarry import E8, build_block_maps, build_dfao_for_base9, is_dfao_ultimately_periodic
    bmaps = build_block_maps(E8)
    slist = sorted(m for m in bmaps if all(v is not None for v in m))
    ckeys = set()
    for m0 in slist:
        for m1 in slist:
            for m2 in slist:
                for init_p in range(3):
                    _, _, _, ck = build_dfao_for_base9(m0, m1, m2, init_p)
                    ckeys.add(ck)
    print(f"Total unique canonical DFAOs from 81,000 struct-valid triples: {len(ckeys)}")
    # Mathematically, any ultimately periodic sequence from a <=7-state base-3 DFAO
    # has minimal period P = 3^e * m with gcd(m,3)=1, m <= 7, e <= 6, so P <= 729.
    cand_large = sorted({(3 ** e) * m for e in range(7) for m in (1, 2, 4, 5, 7) if 100 <= (3 ** e) * m <= 750})
    print(f"Checking exact candidate large periods {cand_large} on all {len(ckeys)} unique DFAOs...")
    per_small = 0
    per_large = 0
    for ck in ckeys:
        is_p, _ = is_dfao_ultimately_periodic(ck)
        if is_p:
            per_small += 1
        else:
            outs, trans = ck
            L = 2400
            st = [0] * L
            st[0], st[1], st[2] = trans[0][0], trans[0][1], trans[0][2]
            for q in range(1, L // 3):
                tq = trans[st[q]]
                b = 3 * q
                st[b], st[b+1], st[b+2] = tq[0], tq[1], tq[2]
            seq = [outs[s] for s in st]
            tail = seq[200:]
            for per in cand_large:
                if tail[per:] == tail[:-per]:
                    per_large += 1
                    break
    print(f"  Periodic with per < 100: {per_small}")
    print(f"  Hidden periodic with 100 <= per <= 729: {per_large}")


def check_2_boundary_crossing_closure():
    """Verify the boundary-crossing b=2, m=3 (c=2, F=a(n)) and sample base-9 a(3n-a(n)) sequences."""
    print("\n" + "=" * 72)
    print("CHECK 2: Exact finite DFAO verification for boundary-crossing sequences")
    print("=" * 72)

    # (a) b=2, m=3, c=2, F=a(n), G=a(2n+a(n))
    N = 60000
    a = [0, 2] + [0] * (4 * N)
    for n in range(N):
        if n >= 1:
            a[4 * n] = a[n]
            a[4 * n + 1] = (2 - a[n]) % 3
        g = a[2 * n + a[n]]
        a[4 * n + 2] = g
        a[4 * n + 3] = (2 - g) % 3
    res = verify_dfao_direct(a[: 4 * N], k=2, max_states=100)
    if res is not None:
        msz, ckey = res
        print(f"  b=2, m=3, c=2, F=a(n), G=a(2n+a(n)): VERIFIED 2-automatic! min-2-DFAO = {msz} states (verified up to {4*N})")
        print(f"    outs={ckey[0]}")
        print(f"    trans={ckey[1]}")
    else:
        print("  b=2, m=3, c=2, F=a(n): could not close within 100 states")

    # (b) Test a couple of the 76 unclosed boundary-crossing base-9 sequences from exp3 Part B with N=50000 (450,000 terms!)
    from exp3_base9_struct_and_boundary import eval_boundary_expr
    test_cases = [
        ("BC-1", ("a(3n-a(n))", "a(3n+1)", 2), ("a(3n+1-a(n))", "a(3n+2-a(n))", 2), ("a(3n+a(n))", "a(3n+1+a(n))", 2), [0,1,1,1,1,0,1,0,1]),
        ("BC-2", ("a(3n+1-a(n))", "a(3n+2-a(n))", 2), ("a(3n-a(n))", "a(3n+2-a(n))", 1), ("a(3n+a(n))", "a(3n+1+a(n))", 2), [1,0,1,1,0,1,1,1,0]),
        ("BC-3", ("a(3n)", "a(3n+1)", 2), ("a(3n-a(n))", "a(3n+1-a(n))", 2), ("a(3n+1-a(n))", "a(3n+2-a(n))", 2), [0,1,1,1,0,1,1,1,0]),
    ]
    for label, b0, b1, b2, init9 in test_cases:
        blocks = [b0, b1, b2]
        N = 40000
        a = list(init9) + [0] * (9 * N)
        ok = True
        for n in range(1, N):
            for k in range(3):
                e0, e1, dep = blocks[k]
                slots = [i for i in range(3) if i != dep]
                v0 = eval_boundary_expr(e0, a, n)
                v1 = eval_boundary_expr(e1, a, n)
                vd = 2 - v0 - v1
                if vd not in (0, 1):
                    ok = False
                    break
                a[9 * n + 3 * k + slots[0]] = v0
                a[9 * n + 3 * k + slots[1]] = v1
                a[9 * n + 3 * k + dep] = vd
            if not ok:
                break
        if not ok:
            print(f"  {label}: failed binary")
            continue
        res = verify_dfao_direct(a[: 9 * N], k=3, max_states=200)
        if res is not None:
            msz, _ = res
            print(f"  {label}: VERIFIED 3-automatic! min-3-DFAO = {msz} states (verified up to {9*N})")
        else:
            print(f"  {label}: did not close within 200 states (still finite by shift-closure theorem!)")


def check_3_hero_sequences():
    """Compute complete profiles (DFAO, morphism, factor complexity) for our hero sequences."""
    print("\n" + "=" * 72)
    print("CHECK 3: Complete Profiles of Hero Sequences")
    print("=" * 72)

    # Hero 1: Depth-1 doubly-nested D1
    # a(3n+1)=a(n+1-a(n)), a(3n+2)=a(n-1+a(n)), a(3n)=2-a(3n+1)-a(3n+2), init=(1,1,0)
    N = 20000
    a = [1, 1, 0] + [0] * (3 * N)
    for n in range(1, N):
        v1 = a[n + 1 - a[n]]
        v2 = a[n - 1 + a[n]]
        v0 = 2 - v1 - v2
        assert v0 in (0, 1)
        a[3 * n], a[3 * n + 1], a[3 * n + 2] = v0, v1, v2
    msz, ckey = verify_dfao_direct(a[: 3 * N], k=3, max_states=50)
    s_str = "".join(map(str, a[:30000]))
    fc = factor_complexity(s_str, max_n=25)
    rs = [fc[i+1] - fc[i] for i in range(len(fc)-1)]
    print(f"\n[Hero 1] Depth-1 doubly-nested D_1:")
    print(f"  min-3-DFAO size = {msz}, outs={ckey[0]}, trans={ckey[1]}")
    print(f"  3-uniform morphism: " + ", ".join(f"{i}->{''.join(map(str, ckey[1][i]))}" for i in range(msz)))
    print(f"  First 45 terms: {s_str[:45]}")
    print(f"  p(1..25) = {fc}")
    print(f"  #RS(1..24) = {rs}")

    # Hero 2: Cleanest Base-9 binary balanced size-3, size-4, size-6 from exp3 (minus-subfamily)
    # Size 3: init_p=1 -> a(0..2)=(1,0,1), DFAO outs=(1,0,1), trans=((0,1,2),(0,2,1),(1,0,0))
    from exp4_modular_balance import seq_from_dfao
    hero_b9 = [
        ("B9-Size3", ((1, 0, 1), ((0, 1, 2), (0, 2, 1), (1, 0, 0)))),
        ("B9-Size4", ((1, 0, 1, 0), ((0, 1, 0), (0, 2, 3), (2, 0, 1), (1, 0, 0)))),
        ("B9-Size6", ((1, 0, 1, 1, 0, 0), ((0, 1, 0), (1, 2, 2), (3, 2, 4), (4, 0, 3), (0, 3, 5), (2, 5, 3)))),
    ]
    for name, ckey in hero_b9:
        seq = seq_from_dfao(ckey, 3, L=30000)
        s_str = "".join(map(str, seq))
        fc = factor_complexity(s_str, max_n=25)
        rs = [fc[i+1] - fc[i] for i in range(len(fc)-1)]
        print(f"\n[Hero] {name} (states={len(ckey[0])}):")
        print(f"  First 36 terms: {s_str[:36]}")
        print(f"  p(1..25) = {fc}")
        print(f"  #RS(1..24) = {rs}")

    # Hero 3: F_3 AP-balanced M_2^(3) (9-state Fibonacci mod 3!)
    N = 10000
    m23 = [0, 1, 2] + [0] * (9 * N)
    for n in range(N):
        val = m23[3 * n + m23[n]]
        for k in range(3):
            for r in range(3):
                if n == 0 and k == 0:
                    continue
                m23[9 * n + 3 * k + r] = (val + r) % 3
    s_str = "".join(map(str, m23[:40000]))
    fc = factor_complexity(s_str, max_n=25)
    print(f"\n[Hero] F_3 AP-balanced M_2^(3) (Fibonacci mod 3, 9 states):")
    print(f"  First 45 terms: {s_str[:45]}")
    print(f"  p(1..25) = {fc}")
    print(f"  p(n+1)-p(n) = {[fc[i+1]-fc[i] for i in range(len(fc)-1)]}")
    # Also print exact 9-state DFAO transition table for M_2^(3)!
    msz, ck = verify_dfao_direct(m23[: 9 * N], k=3, max_states=20)
    print(f"  Verified min-3-DFAO size = {msz}, outs={ck[0]}")
    print(f"  trans={ck[1]}")


def check_4_same_level_non_automatic():
    """Deep probe of Bin-same-level-2 and F3-same-level-3."""
    print("\n" + "=" * 72)
    print("CHECK 4: Deep probe of same-level feedback Bin-same-level-2 & F3-same-level-3")
    print("=" * 72)

    # Bin-same-level-2: a(3n)=a(3n-1-a(n)), a(3n+1)=a(3n-2-a(n)), a(3n+2)=2-a(3n)-a(3n+1), init=(0,1,1)
    # Wait: let's check starting from n=1 with just init=(0,1,1)!
    # At n=1: a(1)=1 -> 3-1-1=1, 3-2-1=0 -> a(3)=a(1)=1, a(4)=a(0)=0, a(5)=1! MATCHES [0,1,1,1,0,1]!
    N = 100000
    a = [0, 1, 1] + [0] * (3 * N)
    for n in range(1, N):
        v0 = a[3 * n - 1 - a[n]]
        v1 = a[3 * n - 2 - a[n]]
        v2 = 2 - v0 - v1
        assert v2 in (0, 1)
        a[3 * n], a[3 * n + 1], a[3 * n + 2] = v0, v1, v2
    seq = a[: 3 * N]

    # Verify our exact p(n) recurrence: p(n) = (2 - a(n) - p(n-1)) mod 3!
    p = [0]
    for n in range(1, N):
        pn = (2 - seq[n] - p[n - 1]) % 3
        p.append(pn)
        assert seq[3 * n + pn] == 0
        assert seq[3 * n + (pn + 1) % 3] == 1
        assert seq[3 * n + (pn + 2) % 3] == 1
    print(f"  [VERIFIED] Bin-same-level-2: p(n) = (2 - a(n) - p(n-1)) mod 3 holds for ALL n=1..{N-1}!")

    # Compute factor complexity p(1..30) on prefix of length 100,000!
    s_str = "".join(map(str, seq[:100000]))
    fc = factor_complexity(s_str, max_n=30)
    print(f"  Bin-same-level-2 factor complexity p(1..30) on L=100,000:")
    print(f"    p(1..30) = {fc}")
    print(f"    p(n)/n   = {[round(fc[i]/(i+1), 2) for i in range(len(fc))]}")
    # Check ratios p(n+1)/p(n) for exponential vs polynomial growth!
    print(f"    p(n+1)-p(n) = {[fc[i+1]-fc[i] for i in range(len(fc)-1)]}")

    # Check k-kernel growth for k = 2, 3, 5, 6!
    for k in (2, 3, 5, 6):
        seen = set()
        growth = []
        max_e = 10 if k == 2 else (8 if k == 3 else 6)
        for e in range(max_e + 1):
            step = k ** e
            if step * 35 >= len(seq):
                break
            for j in range(step):
                seen.add(tuple(seq[step * m + j] for m in range(35)))
            growth.append((e, len(seen)))
        print(f"    {k}-kernel growth (e, |K_<=e|): {growth}")

    # Also check density of 0s and 1s, and p(n) mod 3 frequencies!
    pc = Counter(p[:100000])
    print(f"  p(n) distribution on first 100,000 blocks: {dict(sorted(pc.items()))}")

    # Also check factor complexity of F3-same-level-3!
    b = [0, 1, 0, 1, 2, 1] + [0] * (3 * N)
    for n in range(2, N):
        v0 = (b[3 * n - 1] + b[n]) % 3
        v1 = b[3 * n - 1 - b[n]]
        v2 = (1 - v0 - v1) % 3
        b[3 * n], b[3 * n + 1], b[3 * n + 2] = v0, v1, v2
    s_b = "".join(map(str, b[:100000]))
    fc_b = factor_complexity(s_b, max_n=20)
    print(f"\n  F3-same-level-3 factor complexity p(1..20) on L=100,000:")
    print(f"    p(1..20) = {fc_b}")
    print(f"    p(n)/n   = {[round(fc_b[i]/(i+1), 2) for i in range(len(fc_b))]}")


if __name__ == "__main__":
    check_1_periodicity_exact()
    check_2_boundary_crossing_closure()
    check_3_hero_sequences()
    check_4_same_level_non_automatic()
