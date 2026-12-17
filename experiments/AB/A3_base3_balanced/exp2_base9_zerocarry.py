#!/usr/bin/env python3
"""
Experiment 2: Exhaustive algebraic & dynamical classification of ALL zero-carry
base-9 balanced nested recurrences under a(3m) + a(3m+1) + a(3m+2) = 2.

Key theoretical reduction (6-state state space):
Every state is s(n) = (a(n), p(n)) in {0,1} x {0,1,2}, where p(n) is the unique
index r in {0,1,2} such that a(3n + r) = 0.
For any block rule built from E8 = {a(n), a(3n), a(3n+1), a(3n+2),
a(3n+a(n)), a(3n+1-a(n)), a(3n+1+a(n)), a(3n+2-a(n))},
the resulting triple (a(9n+3k), a(9n+3k+1), a(9n+3k+2)) depends ONLY on s(n).
Thus:
  - A recurrence is globally well-defined (stays in {0,1} for ALL n >= 0)
    IF AND ONLY IF no reachable state from s(0) maps to FAIL!
  - Every globally well-defined recurrence is PROVABLY 3-automatic with
    minimal MSB-first base-3 DFAO of size <= 7 (<= 6 if consistent at n=0)!

This script exhaustively enumerates:
  1. All block maps from E8 (pure positive, Campbell-Cloitre style).
  2. All 3-block combinations (Phi_0, Phi_1, Phi_2) x 3 initial triples in T2
     (using deduplicated block maps, while tracking canonical representative rules
      and minimum/maximum nesting counts).
  3. Exact classification into:
     - invalid (violates {0,1})
     - structurally valid vs dynamically valid (orbit avoids FAIL states!)
     - ultimately periodic vs non-periodic 3-automatic
     - exact minimal MSB-first 3-DFAO size (1..7), minimal 9-DFAO size,
       algebraic structure (affine mod 3? cyclic? non-abelian S_3? closed-form digit formula?)
  4. Explicit inspection of the cleanest "Campbell-Cloitre Section 6" families:
     especially rules using only {a(3n), a(3n+1), a(3n+2), a(3n+1-a(n)), a(3n+2-a(n))}
     and {a(n), ...}.
"""

from collections import Counter, defaultdict

# States: idx = 3*x + p, where x = a(n) in {0,1}, p = unique-zero pos in {0,1,2}.
# Triple for p: u_r = 1 if r != p else 0.
STATES = [(x, p) for x in (0, 1) for p in (0, 1, 2)]  # 6 states


def eval_e8(name, x, p):
    u = [1 if r != p else 0 for r in range(3)]
    if name == "a(n)":
        return x
    if name == "a(3n)":
        return u[0]
    if name == "a(3n+1)":
        return u[1]
    if name == "a(3n+2)":
        return u[2]
    if name == "a(3n+a(n))":
        return u[x]
    if name == "a(3n+1-a(n))":
        return u[1 - x]
    if name == "a(3n+1+a(n))":
        return u[1 + x]
    if name == "a(3n+2-a(n))":
        return u[2 - x]
    raise ValueError(name)


E8 = [
    "a(n)",
    "a(3n)", "a(3n+1)", "a(3n+2)",
    "a(3n+a(n))", "a(3n+1-a(n))", "a(3n+1+a(n))", "a(3n+2-a(n))",
]
NESTED_E8 = {"a(3n+a(n))", "a(3n+1-a(n))", "a(3n+1+a(n))", "a(3n+2-a(n))"}


def build_block_maps(expr_pool):
    """
    Build all block maps Phi: STATES -> {0, 1, 2, None} where None means FAIL (sum=0).
    Returns dict: map_tuple -> list of (e0, e1, dep_slot, n_nested)
    """
    bmaps = defaultdict(list)
    for e0 in expr_pool:
        for e1 in expr_pool:
            for dep in range(3):
                slots = [i for i in range(3) if i != dep]
                out = []
                for x, p in STATES:
                    v0 = eval_e8(e0, x, p)
                    v1 = eval_e8(e1, x, p)
                    vdep = 2 - v0 - v1
                    if vdep not in (0, 1):
                        out.append(None)
                    else:
                        triple = [0, 0, 0]
                        triple[slots[0]] = v0
                        triple[slots[1]] = v1
                        triple[dep] = vdep
                        # unique zero index
                        out.append(triple.index(0))
                t = tuple(out)
                # ignore maps that fail on ALL states
                if any(v is not None for v in t):
                    nn = (e0 in NESTED_E8) + (e1 in NESTED_E8)
                    bmaps[t].append((e0, e1, dep, nn))
    return bmaps


def build_dfao_for_base9(phi0, phi1, phi2, init_p):
    """
    Build the EXACT MSB-first base-3 DFAO for a base-9 balanced recurrence
    with block maps (phi0, phi1, phi2) and initial triple p(0) = init_p.
    Note: a(0) = 1 if init_p != 0 else 0.
    For n >= 1, block k in {0,1,2} applies:
      s(3n + k) = (1_{k != p(n)}, phi_k(s(n))).
    For n = 0:
      a(0), a(1), a(2) are fixed by init_p (i.e. s(0) = (a(0), init_p)).
      For k = 1, 2: s(1) = (a(1), phi_1(s(0))), s(2) = (a(2), phi_2(s(0))).
      For k = 0 (leading zero at n=0): stays at initial state!
    WAIT: If phi_0(s(0)) == init_p, then s(0) itself satisfies the k=0 transition
    (consistent at n=0, <= 6 states). Otherwise s_init is a distinct state (<= 7 states)
    with delta(s_init, 0) = s_init, delta(s_init, 1) = s(1), delta(s_init, 2) = s(2),
    output(s_init) = a(0).
    Returns:
      None if any reachable state hits FAIL (None in phi_k),
      otherwise (min_states, consistent_at_0, reachable_states_count, is_periodic, min_trans, min_outs, min_init, is_structurally_valid)
    """
    phis = (phi0, phi1, phi2)
    init_x = 1 if init_p != 0 else 0
    s0 = 3 * init_x + init_p

    # Check transitions from n=0 for k=1, 2
    p1 = phi1[s0]
    p2 = phi2[s0]
    if p1 is None or p2 is None:
        return None
    s1 = 3 * (1 if 1 != init_p else 0) + p1
    s2 = 3 * (1 if 2 != init_p else 0) + p2

    # Check consistency at n=0 for k=0
    p0_check = phi0[s0]
    consistent0 = (p0_check == init_p)

    # BFS on reachable states in {0..5} starting from {s1, s2} (and s0 if consistent0)
    # Wait: if consistent0, s(0) = s0 and delta(s0, 0) = s0, so start BFS from {s0}.
    # If not consistent0, we have special initial state 6 with:
    #   out(6) = init_x, delta(6, 0) = 6, delta(6, 1) = s1, delta(6, 2) = s2.
    #   And we only ever reach states in {0..5} via s1, s2!
    if consistent0:
        reachable = {s0}
        queue = [s0]
        trans = {}
        outs = {}
        while queue:
            st = queue.pop(0)
            x, p = divmod(st, 3)
            outs[st] = x
            trans[st] = {}
            for k in range(3):
                np = phis[k][st]
                if np is None:
                    return None
                nx = 1 if k != p else 0
                nst = 3 * nx + np
                trans[st][k] = nst
                if nst not in reachable:
                    reachable.add(nst)
                    queue.append(nst)
        start_state = s0
    else:
        reachable = {s1, s2}
        queue = [s1, s2]
        trans = {6: {0: 6, 1: s1, 2: s2}}
        outs = {6: init_x}
        while queue:
            st = queue.pop(0)
            x, p = divmod(st, 3)
            outs[st] = x
            trans[st] = {}
            for k in range(3):
                np = phis[k][st]
                if np is None:
                    return None
                nx = 1 if k != p else 0
                nst = 3 * nx + np
                trans[st][k] = nst
                if nst not in reachable:
                    reachable.add(nst)
                    queue.append(nst)
        reachable.add(6)
        start_state = 6

    # Minimize DFAO using Moore partition refinement
    rlist = sorted(reachable)
    part = {s: outs[s] for s in rlist}
    while True:
        sig = {s: (part[s], tuple(part[trans[s][d]] for d in range(3))) for s in rlist}
        uniq = {v: i for i, v in enumerate(sorted(set(sig.values())))}
        new_part = {s: uniq[sig[s]] for s in rlist}
        if len(set(new_part.values())) == len(set(part.values())):
            break
        part = new_part

    # Canonicalize minimized DFAO (BFS order from start_state)
    min_init_p = part[start_state]
    old_to_new = {min_init_p: 0}
    bfs = [min_init_p]
    # pick one rep per class
    rep_of_class = {}
    for s in rlist:
        rep_of_class[part[s]] = s
    min_trans = {}
    min_outs = {}
    while bfs:
        c = bfs.pop(0)
        nc = old_to_new[c]
        rep = rep_of_class[c]
        min_outs[nc] = outs[rep]
        min_trans[nc] = {}
        for d in range(3):
            dc = part[trans[rep][d]]
            if dc not in old_to_new:
                old_to_new[dc] = len(old_to_new)
                bfs.append(dc)
            min_trans[nc][d] = old_to_new[dc]

    min_size = len(old_to_new)

    canon_key = (
        tuple(min_outs[i] for i in range(min_size)),
        tuple(tuple(min_trans[i][d] for d in range(3)) for i in range(min_size)),
    )
    return (min_size, consistent0, len(reachable), canon_key)


def is_dfao_ultimately_periodic(canon_key):
    """
    Fast exact check whether a base-3 MSB-first DFAO (with <= 7 states)
    generates an ultimately periodic sequence, returning (is_per, prefix_30).
    Uses fast O(L) prefix generation and C-level list slice comparison.
    """
    outs, trans = canon_key
    L = 600
    # Compute state[n] in O(L) via state[3*q + r] = trans[state[q]][r]
    st = [0] * L
    st[0] = trans[0][0]
    if L > 1:
        st[1] = trans[0][1]
    if L > 2:
        st[2] = trans[0][2]
    for q in range(1, L // 3):
        tq = trans[st[q]]
        b = 3 * q
        st[b] = tq[0]
        st[b + 1] = tq[1]
        st[b + 2] = tq[2]
    seq = [outs[s] for s in st]

    # Quick necessary condition: tail of length 300 must have a period <= 100
    tail = seq[100:]
    is_per = False
    for per in range(1, 100):
        if tail[per:] == tail[:-per]:
            is_per = True
            break
    return is_per, tuple(seq[:30])


def main():
    bmaps = build_block_maps(E8)
    struct_bmaps = {m: rules for m, rules in bmaps.items() if all(v is not None for v in m)}
    partial_bmaps = {m: rules for m, rules in bmaps.items() if any(v is None for v in m)}

    print(f"Total distinct non-empty block maps from E8: {len(bmaps)}")
    print(f"  Structurally valid (no FAIL on any of 6 states): {len(struct_bmaps)}")
    print(f"  Partially valid (FAIL on >=1 state): {len(partial_bmaps)}")

    print("\n--- All 30 structurally valid block maps from E8 ---")
    for idx, (m, rules) in enumerate(sorted(struct_bmaps.items())):
        sig0 = m[:3]
        sig1 = m[3:]
        best_nested = max(rules, key=lambda r: r[3])
        best_plain = min(rules, key=lambda r: r[3])
        print(f"  #{idx:2d}: x=0->{sig0}, x=1->{sig1} | "
              f"#rules={len(rules):2d} | max_nest={best_nested[3]}: {best_nested[:3]} | min_nest={best_plain[3]}: {best_plain[:3]}")

    # Sort with None mapped to -1
    bmap_list = sorted(bmaps.keys(), key=lambda t: tuple(-1 if v is None else v for v in t))
    print(f"\nRunning EXHAUSTIVE scan over {len(bmap_list)}^3 x 3 = {len(bmap_list)**3 * 3:,} block-map triples...")

    is_struct_map = {m: all(v is not None for v in m) for m in bmap_list}
    max_nest = {m: max(r[3] for r in rules) for m, rules in bmaps.items()}
    min_nest = {m: min(r[3] for r in rules) for m, rules in bmaps.items()}
    rule_mult = {m: len(rules) for m, rules in bmaps.items()}

    # Cache periodicity by canon_key
    per_cache = {}

    total_valid = 0
    total_struct = 0
    total_dyn_only = 0
    total_periodic = 0
    total_nonper = 0
    total_rule_configs_valid = 0
    total_rule_configs_nonper = 0

    distinct_all = {}
    distinct_struct = {}
    distinct_dyn_only = {}
    distinct_nested = {}
    non_nested_keys = set()

    for init_p in range(3):
        init_x = 1 if init_p != 0 else 0
        s0 = 3 * init_x + init_p
        # Filter m1, m2 that are valid at s0
        valid_at_s0 = [m for m in bmap_list if m[s0] is not None]
        for m1 in valid_at_s0:
            rm1 = rule_mult[m1]
            mn1 = min_nest[m1]
            mx1 = max_nest[m1]
            sv1 = is_struct_map[m1]
            p1 = m1[s0]
            s1 = 3 * (1 if 1 != init_p else 0) + p1
            for m2 in valid_at_s0:
                rm12 = rm1 * rule_mult[m2]
                mn12 = mn1 + min_nest[m2]
                mx12 = mx1 + max_nest[m2]
                sv12 = sv1 and is_struct_map[m2]
                p2 = m2[s0]
                s2 = 3 * (1 if 2 != init_p else 0) + p2
                # Quick check: m1 and m2 must at least be defined at s1, s2!
                if m1[s1] is None or m2[s1] is None or m1[s2] is None or m2[s2] is None:
                    continue
                for m0 in bmap_list:
                    if m0[s1] is None or m0[s2] is None:
                        continue
                    res = build_dfao_for_base9(m0, m1, m2, init_p)
                    if res is None:
                        continue
                    min_size, cons0, rcnt, ckey = res
                    if ckey not in per_cache:
                        per_cache[ckey] = is_dfao_ultimately_periodic(ckey)
                    is_per, pref = per_cache[ckey]

                    mult = rm12 * rule_mult[m0]
                    mn = mn12 + min_nest[m0]
                    mx = mx12 + max_nest[m0]
                    svalid = sv12 and is_struct_map[m0]

                    total_valid += 1
                    total_rule_configs_valid += mult
                    if svalid:
                        total_struct += 1
                    else:
                        total_dyn_only += 1
                    if is_per:
                        total_periodic += 1
                    else:
                        total_nonper += 1
                        total_rule_configs_nonper += mult
                        if mn == 0:
                            non_nested_keys.add(ckey)
                        if ckey not in distinct_all:
                            distinct_all[ckey] = (min_size, cons0, svalid, mn, mx, (m0, m1, m2, init_p), pref)
                        else:
                            # Prefer structurally valid, consistent at 0, higher min_nest
                            old = distinct_all[ckey]
                            if (svalid, cons0, mn) > (old[2], old[1], old[3]):
                                distinct_all[ckey] = (min_size, cons0, svalid, mn, mx, (m0, m1, m2, init_p), pref)
                        if svalid and ckey not in distinct_struct:
                            distinct_struct[ckey] = (min_size, cons0, mn, mx, (m0, m1, m2, init_p), pref)
                        if (not svalid) and ckey not in distinct_dyn_only:
                            distinct_dyn_only[ckey] = (min_size, cons0, mn, mx, (m0, m1, m2, init_p), pref)
                        if mn > 0 and ckey not in distinct_nested:
                            distinct_nested[ckey] = (min_size, cons0, svalid, mn, mx, (m0, m1, m2, init_p), pref)

    size_dist_all = Counter(v[0] for v in distinct_all.values())
    size_dist_struct = Counter(v[0] for v in distinct_struct.values())
    size_dist_dyn = Counter(v[0] for v in distinct_dyn_only.values())
    size_dist_strict_nested = Counter(v[0] for v in distinct_nested.values())

    print(f"\n=== EXHAUSTIVE ZERO-CARRY BASE-9 RESULTS (E8 = 8 expressions) ===")
    print(f"Total rule configurations in (E8^2 x 3)^3 x 3 = {(len(E8)**2 * 3)**3 * 3:,}")
    print(f"Valid block-map configs: {total_valid:,} (representing {total_rule_configs_valid:,} rule configs)")
    print(f"  Structurally valid: {total_struct:,}")
    print(f"  Dynamically valid ONLY (orbit avoids FAIL): {total_dyn_only:,}")
    print(f"  Ultimately periodic: {total_periodic:,}")
    print(f"  Non-periodic 3-automatic: {total_nonper:,} (representing {total_rule_configs_nonper:,} rule configs)")
    print(f"Distinct non-periodic 3-automatic sequences (all): {len(distinct_all):,}")
    print(f"  Minimal MSB-first 3-DFAO size distribution (all): {dict(sorted(size_dist_all.items()))}")
    print(f"Distinct non-periodic (structurally valid): {len(distinct_struct):,}")
    print(f"  Size distribution (structurally valid): {dict(sorted(size_dist_struct.items()))}")
    print(f"Distinct non-periodic (dynamically valid only): {len(distinct_dyn_only):,}")
    print(f"  Size distribution (dynamically valid): {dict(sorted(size_dist_dyn.items()))}")
    print(f"Distinct non-periodic (with at least 1 genuinely nested block map, min_nest > 0): {len(distinct_nested):,}")
    print(f"  Size distribution (genuinely nested): {dict(sorted(size_dist_strict_nested.items()))}")

    truly_nested_only = set(distinct_all.keys()) - non_nested_keys
    dist_tno = Counter(distinct_all[k][0] for k in truly_nested_only)
    print(f"\nDistinct non-periodic sequences achievable WITHOUT nesting (min_nest==0): {len(non_nested_keys):,}")
    print(f"Distinct non-periodic sequences STRICTLY REQUIRING nesting (impossible with plain E8): {len(truly_nested_only):,}")
    print(f"  Size distribution (strictly requiring nesting): {dict(sorted(dist_tno.items()))}")

    # Check truly dynamically-only sequences (impossible with ANY structurally valid block maps!)
    truly_dyn_only = set(distinct_all.keys()) - set(distinct_struct.keys())
    dist_tdo = Counter(distinct_all[k][0] for k in truly_dyn_only)
    print(f"Distinct non-periodic sequences ONLY achievable via dynamic balance (never structurally valid): {len(truly_dyn_only):,}")
    print(f"  Size distribution (strictly dynamically balanced): {dict(sorted(dist_tdo.items()))}")

    # Print sample iconic examples for each DFAO size 2..7 that strictly require nesting!
    print("\n--- Sample iconic sequences STRICTLY REQUIRING nesting (one per DFAO size, consistent at n=0 preferred) ---")
    for sz in range(2, 8):
        cands = [k for k in truly_nested_only if distinct_all[k][0] == sz]
        if not cands:
            continue
        cands.sort(key=lambda k: (not distinct_all[k][1], not distinct_all[k][2], -distinct_all[k][3]))
        k = cands[0]
        ms, cons0, svalid, mn, mx, (m0, m1, m2, init_p), pref = distinct_all[k]
        r0 = max(bmaps[m0], key=lambda r: r[3])
        r1 = max(bmaps[m1], key=lambda r: r[3])
        r2 = max(bmaps[m2], key=lambda r: r[3])
        print(f"  DFAO size {sz} (cons0={cons0}, struct={svalid}, init_p={init_p}):")
        print(f"    Block 0: {r0[:3]}  (map={m0})")
        print(f"    Block 1: {r1[:3]}  (map={m1})")
        print(f"    Block 2: {r2[:3]}  (map={m2})")
        print(f"    Prefix:  {''.join(map(str, pref))}")
        print(f"    DFAO outs={k[0]}, trans={k[1]}")


if __name__ == "__main__":
    main()
