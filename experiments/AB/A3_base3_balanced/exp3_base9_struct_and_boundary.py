#!/usr/bin/env python3
"""
Experiment 3:
(A) Deep algebraic analysis of the 30 structurally valid zero-carry base-9 block maps
    (81,000 triples) — exact minimal 3-DFAO sizes, transition monoid sizes,
    closed-form / affine-mod-3 cases, and Campbell-Cloitre's specific
    a(3n + r - a(n)) sub-family.
(B) Boundary-crossing base-9 balanced recurrences including r=0: a(3n - a(n))
    and r=3: a(3n + 3 - a(n)), checking if minimal 3-DFAO sizes exceed 7!
"""

from collections import Counter, defaultdict
from exp2_base9_zerocarry import E8, NESTED_E8, build_block_maps, build_dfao_for_base9, is_dfao_ultimately_periodic
from exp1_depth1_base3 import T2, check_ultimately_periodic, compute_k_kernel_and_dfao


def analyze_structurally_valid_base9():
    print("=" * 72)
    print("PART A: Complete analysis of 30 structurally valid zero-carry base-9 block maps")
    print("=" * 72)
    bmaps = build_block_maps(E8)
    struct_bmaps = {m: rules for m, rules in bmaps.items() if all(v is not None for v in m)}
    slist = sorted(struct_bmaps.keys())

    # Subfamily: ONLY Campbell-Cloitre's "-a(n)" expressions + plain 3n expressions
    # i.e. E_minus = {a(3n), a(3n+1), a(3n+2), a(3n+1-a(n)), a(3n+2-a(n))}
    E_minus = {"a(3n)", "a(3n+1)", "a(3n+2)", "a(3n+1-a(n))", "a(3n+2-a(n))"}
    minus_bmaps = []
    for m, rules in struct_bmaps.items():
        if any(e0 in E_minus and e1 in E_minus for (e0, e1, dep, nn) in rules):
            minus_bmaps.append(m)
    print(f"Structurally valid block maps using ONLY {{a(3n+r), a(3n+r-a(n))}}: {len(minus_bmaps)}")
    for m in sorted(minus_bmaps):
        r_m = [r for r in struct_bmaps[m] if r[0] in E_minus and r[1] in E_minus]
        best = max(r_m, key=lambda r: r[3])
        print(f"  map={m} | x=0:{m[:3]} x=1:{m[3:]} | rule={best[:3]} (nest={best[3]})")

    # Classify all 30^3 * 3 = 81,000 structurally valid triples
    per_cache = {}
    distinct = {}
    non_nested = set()
    min_nest = {m: min(r[3] for r in struct_bmaps[m]) for m in slist}

    for m0 in slist:
        for m1 in slist:
            for m2 in slist:
                mn = min_nest[m0] + min_nest[m1] + min_nest[m2]
                for init_p in range(3):
                    min_size, cons0, rcnt, ckey = build_dfao_for_base9(m0, m1, m2, init_p)
                    if ckey not in per_cache:
                        per_cache[ckey] = is_dfao_ultimately_periodic(ckey)
                    is_per, pref = per_cache[ckey]
                    if is_per:
                        continue
                    if mn == 0:
                        non_nested.add(ckey)
                    if ckey not in distinct or (cons0, mn) > (distinct[ckey][1], distinct[ckey][2]):
                        distinct[ckey] = (min_size, cons0, mn, (m0, m1, m2, init_p), pref)

    size_all = Counter(v[0] for v in distinct.values())
    truly_nested = set(distinct.keys()) - non_nested
    size_tn = Counter(distinct[k][0] for k in truly_nested)
    cons0_tn = [k for k in truly_nested if distinct[k][1]]
    size_cons0_tn = Counter(distinct[k][0] for k in cons0_tn)

    print(f"\nAll 81,000 structurally valid triples:")
    print(f"  Distinct non-periodic 3-automatic sequences: {len(distinct)}")
    print(f"  Minimal 3-DFAO size distribution: {dict(sorted(size_all.items()))}")
    print(f"  Achievable without nesting: {len(non_nested)}")
    print(f"  STRICTLY requiring nesting: {len(truly_nested)}, sizes: {dict(sorted(size_tn.items()))}")
    print(f"  Consistent at n=0 & strictly requiring nesting: {len(cons0_tn)}, sizes: {dict(sorted(size_cons0_tn.items()))}")

    # Check transition monoids and affine-mod-3 cyclic maps!
    # Look specifically at "cyclic shift" maps: p -> p + c + d*x (mod 3)
    def is_cyclic_map(m):
        # m[:3] is p -> p + c0 (mod 3) and m[3:] is p -> p + c1 (mod 3)
        c0 = (m[0] - 0) % 3
        c1 = (m[3] - 0) % 3
        return all(m[p] == (p + c0) % 3 for p in range(3)) and all(m[3 + p] == (p + c1) % 3 for p in range(3))

    cyclic_slist = [m for m in slist if is_cyclic_map(m)]
    print(f"\nCyclic-shift block maps (p -> p + c_0 + d*x mod 3): {len(cyclic_slist)} out of 30")
    for m in cyclic_slist:
        c0 = m[0] % 3
        c1 = m[3] % 3
        d = (c1 - c0) % 3
        best = max(struct_bmaps[m], key=lambda r: r[3])
        print(f"  p' = p + {c0} + {d}*x (mod 3) | map={m} | rep={best[:3]}")

    # Inspect cleanest Campbell-Cloitre "-a(n)" consistent-at-0 examples of sizes 2..6
    print("\n--- Cleanest consistent-at-0 examples in the {a(3n+r), a(3n+r-a(n))} subfamily ---")
    minus_set = set(minus_bmaps)
    by_size = defaultdict(list)
    for k in cons0_tn:
        ms, cons0, mn, (m0, m1, m2, init_p), pref = distinct[k]
        if m0 in minus_set and m1 in minus_set and m2 in minus_set:
            by_size[ms].append(k)
    for sz in sorted(by_size.keys()):
        print(f"\n  Size {sz} ({len(by_size[sz])} distinct consistent-at-0 strictly-nested seqs in minus-subfamily):")
        for k in by_size[sz][:2]:
            ms, cons0, mn, (m0, m1, m2, init_p), pref = distinct[k]
            def pick_minus(m):
                rs = [r for r in struct_bmaps[m] if r[0] in E_minus and r[1] in E_minus]
                return max(rs, key=lambda r: r[3])
            r0, r1, r2 = pick_minus(m0), pick_minus(m1), pick_minus(m2)
            # Compute transition monoid size of minimal DFAO
            outs, trans = k
            mon = compute_monoid_size(trans, 3)
            # Compute 3-uniform morphism (rows of trans)
            print(f"    init_p={init_p} (a(0..2)={[1 if r!=init_p else 0 for r in range(3)]}), |Mon|={mon}:")
            print(f"      Block 0 (9n+0..2): {fmt_block(r0)}")
            print(f"      Block 1 (9n+3..5): {fmt_block(r1)}")
            print(f"      Block 2 (9n+6..8): {fmt_block(r2)}")
            print(f"      DFAO outs={outs}, trans={trans}")
            print(f"      First 27 terms: {''.join(map(str, pref[:27]))}")


def fmt_block(rule):
    e0, e1, dep, nn = rule
    slots = [i for i in range(3) if i != dep]
    parts = [None, None, None]
    parts[slots[0]] = e0
    parts[slots[1]] = e1
    parts[dep] = "2-other2"
    return f"({parts[0]}, {parts[1]}, {parts[2]})"


def compute_monoid_size(trans, k):
    n = len(trans)
    gens = [tuple(trans[s][d] for s in range(n)) for d in range(k)]
    mon = set(gens)
    q = list(gens)
    while q:
        f = q.pop(0)
        for g in gens:
            comp = tuple(g[f[s]] for s in range(n))
            if comp not in mon:
                mon.add(comp)
                q.append(comp)
                if len(mon) > 5000:
                    return -1
    return len(mon)


def eval_boundary_expr(name, a, n):
    if name == "a(3n)":
        return a[3 * n]
    if name == "a(3n+1)":
        return a[3 * n + 1]
    if name == "a(3n+2)":
        return a[3 * n + 2]
    if name == "a(3n-a(n))":
        return a[3 * n - a[n]]
    if name == "a(3n+1-a(n))":
        return a[3 * n + 1 - a[n]]
    if name == "a(3n+2-a(n))":
        return a[3 * n + 2 - a[n]]
    if name == "a(3n+3-a(n))":
        return a[3 * n + 3 - a[n]]
    if name == "a(3n+a(n))":
        return a[3 * n + a[n]]
    if name == "a(3n+1+a(n))":
        return a[3 * n + 1 + a[n]]
    if name == "a(3n+2+a(n))":
        return a[3 * n + 2 + a[n]]
    raise ValueError(name)


def scan_boundary_crossing_base9():
    """
    Test base-9 balanced recurrences that INCLUDE r=0: a(3n - a(n))!
    For n >= 1, 3n - a(n) >= 3n - 1 >= 2, always < 9n!
    We need initial values a(0..8) (3 valid triples in T2, or n=0 given by init_p
    and blocks 1,2 using non-negative indices).
    Let's test a clean symmetric family where:
      - Block 0 (9n+0..2): (a(3n), a(3n+1), a(3n+2)) [identity] or a(3n-a(n))!
      - Specifically test pairs (e0, e1) containing a(3n - a(n)) combined with
        standard zero-carry blocks on the other two blocks!
    """
    print("\n" + "=" * 72)
    print("PART B: Boundary-crossing base-9 balanced rules with a(3n - a(n))")
    print("=" * 72)

    # Candidate pairs for Block 0/1/2 where one block uses a(3n - a(n))
    # To avoid trivial FAILs, pair a(3n - a(n)) with a(3n+1), a(3n+2), a(3n+1-a(n)), a(3n+2-a(n)), a(3n+1+a(n))
    boundary_block_rules = [
        ("a(3n-a(n))", "a(3n+1)", 2),
        ("a(3n-a(n))", "a(3n+2)", 1),
        ("a(3n-a(n))", "a(3n+1-a(n))", 2),
        ("a(3n-a(n))", "a(3n+2-a(n))", 1),
        ("a(3n-a(n))", "a(3n+1+a(n))", 2),
        ("a(3n+1)", "a(3n-a(n))", 0),
        ("a(3n+2)", "a(3n-a(n))", 0),
        ("a(3n+1-a(n))", "a(3n-a(n))", 0),
        ("a(3n+2-a(n))", "a(3n-a(n))", 0),
    ]
    # Standard structurally balanced zero-carry block rules for the other blocks
    std_blocks = [
        ("a(3n)", "a(3n+1)", 2),              # id
        ("a(3n+1)", "a(3n+2)", 2),            # cyclic shift +1
        ("a(3n+1-a(n))", "a(3n+2-a(n))", 2),  # nested cyclic shift
        ("a(3n+a(n))", "a(3n+1+a(n))", 2),    # nested +a(n)
    ]

    # Fix initial values a(0..8) as 3 triples in T2 (27 choices, or just test 3 simple inits)
    # Better: fix a(0..2) in T2 and a(3..5), a(6..8) from std_blocks or all 9 combos
    inits_9 = []
    for p0 in range(3):
        t0 = [1 if r != p0 else 0 for r in range(3)]
        for p1 in range(3):
            t1 = [1 if r != p1 else 0 for r in range(3)]
            t2 = [1 if r != ((p0 + 1) % 3) else 0 for r in range(3)]
            inits_9.append(t0 + t1 + t2)

    valid_cnt = 0
    nonper_records = []
    seen = set()

    for b_rule in boundary_block_rules:
        for b_pos in range(3):
            for sA in std_blocks:
                for sB in std_blocks:
                    blocks = [None, None, None]
                    blocks[b_pos] = b_rule
                    others = [i for i in range(3) if i != b_pos]
                    blocks[others[0]] = sA
                    blocks[others[1]] = sB
                    for init9 in inits_9[:6]:
                        N = 2000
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
                            continue
                        valid_cnt += 1
                        seq = a[: 9 * N]
                        if check_ultimately_periodic(seq[:2000]) is not None:
                            continue
                        key = tuple(seq[:300])
                        if key in seen:
                            continue
                        seen.add(key)
                        ks, ds, ver = compute_k_kernel_and_dfao(seq, k=3, max_depth=8, test_len=60)
                        nonper_records.append((ds if ds is not None else -1, ks, ver, blocks, init9, seq[:27]))

    print(f"Boundary-crossing configs valid: {valid_cnt}, distinct non-periodic: {len(nonper_records)}")
    dist = Counter(r[0] for r in nonper_records)
    print(f"Minimal MSB-first 3-DFAO size distribution (-1 means >200 or unverified): {dict(sorted(dist.items()))}")
    nonper_records.sort(key=lambda r: (-r[0], -r[1]))
    print("\nLargest verified 3-DFAOs from boundary-crossing a(3n - a(n)):")
    for r in nonper_records[:15]:
        ds, ks, ver, blocks, init9, pref = r
        print(f"  min-DFAO={ds:3d}, 3-ker={ks:3d}, ver={ver} | init={''.join(map(str,init9))} | "
              f"B0={blocks[0]} B1={blocks[1]} B2={blocks[2]}")


if __name__ == "__main__":
    analyze_structurally_valid_base9()
    scan_boundary_crossing_base9()
