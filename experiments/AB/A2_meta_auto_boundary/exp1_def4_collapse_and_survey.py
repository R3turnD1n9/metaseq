#!/usr/bin/env python3
"""
Experiment 1: Computational verification of Theorem 1 (Collapse of Definition 4
q-meta-automatic sequences to q-automatic sequences) and systematic survey of
non-balanced binary & ternary Definition 4 recurrences.

Includes:
  - Exact constructive MSB-first q-DFAO builder from the self-closing window
    W(n) = (U(q^i n + s))_{0 <= i <= t, -A <= s <= B + q^i - 1},
  - Exact Moore minimization to compute minimal MSB-first q-DFAO state count,
  - Empirical q-kernel size computation on long prefixes for cross-validation,
  - Surveys 1A (non-balanced base-4, no carry), 1B (non-balanced base-4 with
    carry/borrow), 1C (base-2 binary/ternary + modular Stern b(n) mod m),
    and 1D (base-3 ternary).
"""

from collections import deque, Counter
import itertools
import math
import time


# ---------------------------------------------------------------------------
# General Moore minimization for a finite DFAO
# ---------------------------------------------------------------------------
def minimize_dfao(n_states, alphabet_size, trans, outputs, init_state=0):
    """
    Exact Moore minimization of a DFAO.
    trans[s][r] = next_state for 0 <= s < n_states, 0 <= r < alphabet_size.
    outputs[s] = output symbol of state s.
    Returns (min_n_states, min_trans, min_outputs, min_init).
    First restricts to states reachable from init_state.
    """
    # Reachability BFS
    reach = []
    seen = {init_state: 0}
    q = deque([init_state])
    while q:
        s = q.popleft()
        reach.append(s)
        for r in range(alphabet_size):
            ns = trans[s][r]
            if ns not in seen:
                seen[ns] = len(seen)
                q.append(ns)
    m = len(reach)
    r_trans = [[seen[trans[s][r]] for r in range(alphabet_size)] for s in reach]
    r_out = [outputs[s] for s in reach]

    # Partition refinement
    out_vals = {}
    part = []
    for o in r_out:
        if o not in out_vals:
            out_vals[o] = len(out_vals)
        part.append(out_vals[o])

    while True:
        sigs = {}
        new_part = [0] * m
        for s in range(m):
            sig = (part[s],) + tuple(part[r_trans[s][r]] for r in range(alphabet_size))
            cid = sigs.get(sig)
            if cid is None:
                cid = len(sigs)
                sigs[sig] = cid
            new_part[s] = cid
        if len(sigs) == len(set(part)):
            break
        part = new_part

    k = len(set(part))
    # Build quotient automaton, renumbered in BFS order from init_state
    rep = {}
    for s in range(m):
        if part[s] not in rep:
            rep[part[s]] = s
    q_init = part[0]
    order = []
    remap = {q_init: 0}
    dq = deque([q_init])
    while dq:
        c = dq.popleft()
        order.append(c)
        s = rep[c]
        for r in range(alphabet_size):
            nc = part[r_trans[s][r]]
            if nc not in remap:
                remap[nc] = len(remap)
                dq.append(nc)
    min_trans = [
        [remap[part[r_trans[rep[c]][r]]] for r in range(alphabet_size)]
        for c in order
    ]
    min_out = [r_out[rep[c]] for c in order]
    return len(order), min_trans, min_out, 0


def eval_dfao(n, q, trans, outputs, init_state=0):
    if n == 0:
        return outputs[init_state]
    digits = []
    x = n
    while x > 0:
        digits.append(x % q)
        x //= q
    s = init_state
    for d in reversed(digits):
        s = trans[s][d]
    return outputs[s]


def compute_empirical_kernel(seq, q, max_depth=6):
    """
    Compute the number of distinct subsequences (seq[q^e * n + j])_{n < L}
    for e <= max_depth, using a shared comparison length L = len(seq) // q^max_depth.
    Returns (counts_by_depth, stabilized_depth_or_None).
    """
    N = len(seq)
    L = N // (q ** max_depth)
    if L < 32:
        raise ValueError(f"Prefix too short: L={L}")
    seen = set()
    counts = []
    prev = 0
    stab = None
    for e in range(max_depth + 1):
        step = q ** e
        for j in range(step):
            sub = tuple(seq[j : j + step * L : step])
            seen.add(sub)
        counts.append(len(seen))
        if e >= 1 and len(seen) == prev and stab is None:
            stab = e - 1
        prev = len(seen)
    return counts, stab


# ---------------------------------------------------------------------------
# Exact constructive Theorem 1 compiler: recurrence -> exact minimal q-DFAO
# ---------------------------------------------------------------------------
def minimal_window_bounds(q, t, M, N):
    """
    Find smallest nonnegative integers A, B satisfying the exact discrete
    closure conditions of Theorem 1:
      q^t * ceil(A / q^(t+1)) + M <= A,
      q^t * (1 + floor((B - 1) / q^(t+1))) + N <= B + q^t - 1.
    Also require A >= M and B >= N (so every term of the recurrence fits when d=0).
    """
    Q = q ** (t + 1)
    qt = q ** t
    A = M
    while qt * ((A + Q - 1) // Q) + M > A:
        A += 1
    B = max(N, 0)
    while True:
        d_max = (Q + B - 1) // Q  # floor((q^t*(q-1) + B + q^t - 1) / q^(t+1))
        ok = True
        for l in range(t + 1):
            ql = q ** l
            if ql * d_max + N > B + ql - 1:
                ok = False
                break
        if ok:
            break
        B += 1
    return A, B


def compile_def4_to_dfao(q, t, M, N, n1, init_seq, eval_rule_from_window, max_states=200000):
    """
    Exact constructive implementation of Theorem 1.
    Parameters:
      q, t: base q >= 2, level t >= 0 (LHS is U(q^(t+1)*n + j)).
      M, N: offset bounds so that for all n >= n1 and 0 <= j < q^(t+1),
            U(q^(t+1)*n + j) depends ONLY on {U(q^i*n + s) : 0 <= i <= t, -M <= s <= N}.
      n1: threshold where the recurrence (and all window accesses >= 0) holds.
      init_seq: function(n) returning U(n) for small n (at least up to q*N0 + B + q^t).
      eval_rule_from_window: function(j, get_val) where get_val(i, s) returns
            U(q^i * n' + s) for 0 <= i <= t, -M <= s <= N; returns U(q^(t+1)*n' + j).
    Returns:
      (min_n_states, min_trans, min_out, raw_reachable_states, (A, B, N0, D))
    """
    Q = q ** (t + 1)
    A, B = minimal_window_bounds(q, t, M, N)
    d_min = -((A + Q - 1) // Q)
    N0 = max(1, A, n1 - d_min)

    # Index list for W(n): pairs (i, s) for 0 <= i <= t, -A <= s <= B + q^i - 1
    coords = []
    coord_idx = {}
    for i in range(t + 1):
        for s in range(-A, B + (q ** i)):
            coord_idx[(i, s)] = len(coords)
            coords.append((i, s))
    D = len(coords)

    # Ensure init_seq covers all indices needed for W(m) up to m = q*N0 - 1
    max_needed = (q ** t) * (q * N0 - 1) + B + (q ** t) - 1
    U_init = init_seq(max_needed + 1)

    def make_W(m):
        return tuple(U_init[(q ** i) * m + s] for (i, s) in coords)

    def step_W(vec, r):
        new_vec = [0] * D
        for idx, (i, s) in enumerate(coords):
            if i < t:
                new_vec[idx] = vec[coord_idx[(i + 1, (q ** i) * r + s)]]
            else:
                u = (q ** t) * r + s
                d, j = divmod(u, Q)
                # U(Q*(n+d) + j) via eval_rule_from_window
                def get_val(ll, s0, _d=d):
                    return vec[coord_idx[(ll, (q ** ll) * _d + s0)]]
                new_vec[idx] = eval_rule_from_window(j, get_val)
        return tuple(new_vec)

    # BFS on reachable states starting from ('small', 0)
    init_key = ('small', 0)
    state_id = {init_key: 0}
    state_list = [init_key]
    trans = []
    outputs = []
    idx00 = coord_idx[(0, 0)]

    dq = deque([init_key])
    while dq:
        if len(state_list) > max_states:
            return None, None, None, len(state_list), (A, B, N0, D)
        key = dq.popleft()
        kind, payload = key
        if kind == 'small':
            outputs.append(U_init[payload])
            row = []
            for r in range(q):
                nxt = q * payload + r
                if nxt < N0:
                    nkey = ('small', nxt)
                else:
                    nkey = ('steady', make_W(nxt))
                nid = state_id.get(nkey)
                if nid is None:
                    nid = len(state_list)
                    state_id[nkey] = nid
                    state_list.append(nkey)
                    dq.append(nkey)
                row.append(nid)
            trans.append(row)
        else:
            outputs.append(payload[idx00])
            row = []
            for r in range(q):
                nkey = ('steady', step_W(payload, r))
                nid = state_id.get(nkey)
                if nid is None:
                    nid = len(state_list)
                    state_id[nkey] = nid
                    state_list.append(nkey)
                    dq.append(nkey)
                row.append(nid)
            trans.append(row)

    min_k, min_t, min_o, _ = minimize_dfao(len(state_list), q, trans, outputs, 0)
    return min_k, min_t, min_o, len(state_list), (A, B, N0, D)


# ---------------------------------------------------------------------------
# Survey 1A: Non-balanced base-4 recurrences (no carry/borrow), Campbell-Cloitre atoms
# ---------------------------------------------------------------------------
def run_survey_1A():
    print("=" * 76)
    print("SURVEY 1A: Non-balanced base-4 (q=2, t=1), Campbell-Cloitre nested atoms")
    print("  a(4n + j) = F_j(n) for j=0,1,2,3; init a(0)=0, a(1)=1, a(2)=b2, a(3)=b3")
    print("=" * 76)
    # 10 atoms:
    # 0: a(n), 1: 1-a(n), 2: a(2n), 3: 1-a(2n), 4: a(2n+1), 5: 1-a(2n+1),
    # 6: a(2n+a(n)), 7: 1-a(2n+a(n)), 8: a(2n+1-a(n)), 9: 1-a(2n+1-a(n))
    atom_names = [
        "a(n)", "1-a(n)",
        "a(2n)", "1-a(2n)",
        "a(2n+1)", "1-a(2n+1)",
        "a(2n+a(n))", "1-a(2n+a(n))",
        "a(2n+1-a(n))", "1-a(2n+1-a(n))",
    ]

    def eval_atom(atom_id, x, y0, y1):
        if atom_id == 0: return x
        if atom_id == 1: return 1 - x
        if atom_id == 2: return y0
        if atom_id == 3: return 1 - y0
        if atom_id == 4: return y1
        if atom_id == 5: return 1 - y1
        if atom_id == 6: return y0 if x == 0 else y1
        if atom_id == 7: return 1 - (y0 if x == 0 else y1)
        if atom_id == 8: return y1 if x == 0 else y0
        if atom_id == 9: return 1 - (y1 if x == 0 else y0)

    # Notice: for ANY tuple (f0, f1, f2, f3) and ANY init (a0, a1, a2, a3) with
    # recurrence holding for n >= 1, V(n) = (a(n), a(2n), a(2n+1)) satisfies:
    #   V(2n) = (a(2n), a(4n), a(4n+1)) = func(V(n))
    #   V(2n+1) = (a(2n+1), a(4n+2), a(4n+3)) = func(V(n))
    # for all n >= 1! So there are AT MOST 2^3 = 8 steady states + state 0 = 9 states!
    # Let's exhaustively check ALL 10^4 = 10,000 rules with init (0, 1, 0, 0) and (0, 1, 1, 0)
    # and also check exact minimal 2-DFAO and 4-DFAO sizes, balance status, densities!
    max_2dfao = 0
    max_4dfao = 0
    hist_2dfao = Counter()
    hist_nonbal_2dfao = Counter()
    examples_by_size = {}

    for init_vals in [(0, 1, 0, 0), (0, 1, 1, 1)]:
        a0, a1, a2, a3 = init_vals
        for f0, f1, f2, f3 in itertools.product(range(10), repeat=4):
            # Require at least one nested atom (>= 6)
            if max(f0, f1, f2, f3) < 6:
                continue
            # Build exact 9-state 2-DFAO: state 0 is '0', states 1..8 are V(n) in {0,1}^3
            # Wait: for n=1, V(1) = (a1, a2, a3).
            # From state 0: on 0 -> state 0; on 1 -> V(1) = (a1, a2, a3).
            # From V=(x, y0, y1):
            #   on 0 -> (y0, F0(V), F1(V))
            #   on 1 -> (y1, F2(V), F3(V))
            # Output of state 0 is a0; output of V=(x,y0,y1) is x.
            trans = [[0, 0] for _ in range(9)]
            outs = [0] * 9
            outs[0] = a0
            v1_id = 1 + (a1 * 4 + a2 * 2 + a3)
            trans[0][0] = 0
            trans[0][1] = v1_id
            for x in (0, 1):
                for y0 in (0, 1):
                    for y1 in (0, 1):
                        sid = 1 + (x * 4 + y0 * 2 + y1)
                        outs[sid] = x
                        z0 = eval_atom(f0, x, y0, y1)
                        z1 = eval_atom(f1, x, y0, y1)
                        z2 = eval_atom(f2, x, y0, y1)
                        z3 = eval_atom(f3, x, y0, y1)
                        trans[sid][0] = 1 + (y0 * 4 + z0 * 2 + z1)
                        trans[sid][1] = 1 + (y1 * 4 + z2 * 2 + z3)

            min_k, min_t, min_o, _ = minimize_dfao(9, 2, trans, outs, 0)
            # Check if balanced (a(2n)+a(2n+1)==1 for all n < 256)
            seq = [eval_dfao(n, 2, min_t, min_o, 0) for n in range(512)]
            is_bal = all(seq[2 * n] + seq[2 * n + 1] == 1 for n in range(256))
            # Check if ultimately periodic (naive period check up to 32)
            is_per = False
            for p in range(1, 33):
                if all(seq[n] == seq[n + p] for n in range(128, 512 - p)):
                    is_per = True
                    break

            hist_2dfao[min_k] += 1
            if not is_bal and not is_per:
                hist_nonbal_2dfao[min_k] += 1
                if min_k > max_2dfao:
                    max_2dfao = min_k
                if min_k not in examples_by_size:
                    # Also verify directly against recurrence for n < 4096
                    rec_seq = list(init_vals) + [0] * (4096 - 4)
                    for n in range(1, 1024):
                        x, y0, y1 = rec_seq[n], rec_seq[2 * n], rec_seq[2 * n + 1]
                        rec_seq[4 * n] = eval_atom(f0, x, y0, y1)
                        rec_seq[4 * n + 1] = eval_atom(f1, x, y0, y1)
                        rec_seq[4 * n + 2] = eval_atom(f2, x, y0, y1)
                        rec_seq[4 * n + 3] = eval_atom(f3, x, y0, y1)
                    assert all(rec_seq[n] == eval_dfao(n, 2, min_t, min_o, 0) for n in range(4096))
                    # Compute 4-DFAO size by squaring transitions
                    trans4 = [[min_t[min_t[s][d // 2]][d % 2] for d in range(4)] for s in range(min_k)]
                    min_k4, _, _, _ = minimize_dfao(min_k, 4, trans4, min_o, 0)
                    ones = sum(rec_seq)
                    examples_by_size[min_k] = (
                        init_vals,
                        tuple(atom_names[f] for f in (f0, f1, f2, f3)),
                        min_k,
                        min_k4,
                        ones / 4096,
                    )

    print("Distribution of minimal 2-DFAO sizes (all nested rules):", sorted(hist_2dfao.items()))
    print("Distribution (non-balanced, non-periodic):", sorted(hist_nonbal_2dfao.items()))
    print("Sharpest non-balanced examples achieving each 2-DFAO size (up to theoretical max 9):")
    for sz in sorted(examples_by_size):
        init_v, rules, k2, k4, dens = examples_by_size[sz]
        print(f"  2-DFAO={k2}, 4-DFAO={k4}, init={init_v}, dens(4096)={dens:.5f}, rules={rules}")


# ---------------------------------------------------------------------------
# Survey 1B: Non-balanced base-4 WITH carry/borrow nesting (a(2n-a(n)), a(2n+1+a(n)))
# ---------------------------------------------------------------------------
def run_survey_1B():
    print("\n" + "=" * 76)
    print("SURVEY 1B: Non-balanced base-4 WITH carry/borrow (q=2, t=1)")
    print("  Testing rules with a(2n - a(n)) [borrow] and a(2n + 1 + a(n)) [carry]")
    print("=" * 76)
    # Atoms:
    #   'x'   : a(n)
    #   '1-x' : 1 - a(n)
    #   'bm'  : a(2n - a(n))        (accesses 2n-1, 2n)
    #   '1-bm': 1 - a(2n - a(n))
    #   'cp'  : a(2n + 1 + a(n))    (accesses 2n+1, 2n+2)
    #   '1-cp': 1 - a(2n + 1 + a(n))
    #   'p0'  : a(2n + a(n))        (accesses 2n, 2n+1)
    #   'm1'  : a(2n + 1 - a(n))    (accesses 2n, 2n+1)
    #   'xor_bm': a(n) ^ a(2n - a(n))
    #   'xor_cp': a(n) ^ a(2n + 1 + a(n))
    # Note: for n >= 1, 2n - a(n) >= 1 and 2n + 1 + a(n) <= 2n + 2 < 4n for n >= 2!
    # So recurrence holds for all n >= 2 (init a(0)..a(7)).
    candidates = [
        ("B1: borrow-only (a(n), a(2n-a(n)), 1-a(2n-a(n)), a(2n+a(n)))",
         (0, 1, 0, 1, 1, 0, 1, 0),
         ("x", "bm", "1-bm", "p0")),
        ("B2: borrow+carry (bm, 1-cp, cp, 1-bm)",
         (0, 1, 1, 0, 1, 0, 0, 1),
         ("bm", "1-cp", "cp", "1-bm")),
        ("B3: borrow+carry asym (bm, x, 1-cp, m1)",
         (0, 1, 0, 0, 1, 1, 0, 1),
         ("bm", "x", "1-cp", "m1")),
        ("B4: borrow+carry asym2 (1-bm, cp, x, 1-p0)",
         (0, 1, 0, 1, 0, 0, 1, 1),
         ("1-bm", "cp", "x", "1-p0")),
        ("B5: double-carry (cp, 1-x, bm, 1-cp)",
         (0, 1, 1, 0, 0, 1, 1, 0),
         ("cp", "1-x", "bm", "1-cp")),
        ("B6: borrow+xor (xor_bm, 1-cp, bm, 1-x)",
         (0, 1, 0, 1, 1, 1, 0, 0),
         ("xor_bm", "1-cp", "bm", "1-x")),
        ("B7: carry+xor (1-bm, xor_cp, cp, p0)",
         (0, 1, 1, 0, 1, 0, 1, 1),
         ("1-bm", "xor_cp", "cp", "p0")),
        ("B8: all-borrow/carry (bm, cp, 1-bm, 1-cp) init2",
         (0, 1, 0, 0, 1, 0, 1, 1),
         ("bm", "cp", "1-bm", "1-cp")),
    ]

    def eval_rule_name(name, get_val):
        x = get_val(0, 0)
        if name == "x": return x
        if name == "1-x": return 1 - x
        if name == "bm": return get_val(1, -x)
        if name == "1-bm": return 1 - get_val(1, -x)
        if name == "cp": return get_val(1, 1 + x)
        if name == "1-cp": return 1 - get_val(1, 1 + x)
        if name == "p0": return get_val(1, x)
        if name == "1-p0": return 1 - get_val(1, x)
        if name == "m1": return get_val(1, 1 - x)
        if name == "xor_bm": return x ^ get_val(1, -x)
        if name == "xor_cp": return x ^ get_val(1, 1 + x)
        raise ValueError(name)

    for label, init8, rules in candidates:
        def make_seq(length, _init8=init8, _rules=rules):
            a = list(_init8) + [0] * max(0, length - 8)
            for n in range(2, (length + 3) // 4):
                def gv(i, s, _n=n):
                    return a[(2 ** i) * _n + s]
                for j in range(4):
                    if 4 * n + j < length:
                        a[4 * n + j] = eval_rule_name(_rules[j], gv)
            return a[:length]

        def rule_fn(j, gv, _rules=rules):
            return eval_rule_name(_rules[j], gv)

        # Offsets: i=0 uses s=0; i=1 uses s in [-1, 2]. So M=1, N=2, n1=2.
        t0 = time.time()
        min_k, min_t, min_o, raw_n, meta = compile_def4_to_dfao(
            q=2, t=1, M=1, N=2, n1=2, init_seq=make_seq, eval_rule_from_window=rule_fn,
            max_states=250000
        )
        dt = time.time() - t0
        seq = make_seq(65536)
        k_counts, k_stab = compute_empirical_kernel(seq, q=2, max_depth=7)
        if min_k is not None:
            mismatches = sum(1 for n in range(16384) if seq[n] != eval_dfao(n, 2, min_t, min_o, 0))
            assert mismatches == 0, f"Mismatch in {label}!"
            dens = sum(seq) / len(seq)
            print(f"  {label}")
            print(f"    Window (A,B,N0,D)={meta}, raw_reach={raw_n}, EXACT min 2-DFAO={min_k}, "
                  f"2-kernel(d<=7)={k_counts} (stab={k_stab}), dens={dens:.5f}, time={dt:.2f}s")
        else:
            print(f"  {label}: exceeded raw state cap {raw_n} (window={meta}), 2-kernel(d<=7)={k_counts}")


# ---------------------------------------------------------------------------
# Survey 1C: Base-2 (q=2, t=0) binary & ternary + modular Stern b(n) mod m
# ---------------------------------------------------------------------------
def run_survey_1C():
    print("\n" + "=" * 76)
    print("SURVEY 1C: Base-2 (q=2, t=0) binary, ternary, and Modular Stern b(n) mod m")
    print("=" * 76)

    # 1. Campbell-Cloitre Example 5: T(2n) = T(n - T(n-1)), T(2n+1) = 1 - T(n), T(0)=0
    def make_T(length):
        a = [0] * length
        if length > 1:
            a[1] = 1 - a[0]
        for n in range(1, (length + 1) // 2):
            if 2 * n < length:
                a[2 * n] = a[n - a[n - 1]]
            if 2 * n + 1 < length:
                a[2 * n + 1] = 1 - a[n]
        return a

    def rule_T(j, gv):
        if j == 0:
            return gv(0, -gv(0, -1))
        return 1 - gv(0, 0)

    min_k, min_t, min_o, raw_n, meta = compile_def4_to_dfao(2, 0, 1, 0, 1, make_T, rule_T)
    seqT = make_T(16384)
    assert all(seqT[n] == eval_dfao(n, 2, min_t, min_o, 0) for n in range(16384))
    kc, ks = compute_empirical_kernel(seqT, 2, 6)
    print(f"  Example 5 (A039982): window={meta}, raw={raw_n}, EXACT min 2-DFAO={min_k}, 2-kernel={kc}")

    # 2. Modular Stern b(2n) = b(n), b(2n+1) = (b(n) + b(n + b(n))) mod m
    #    Init from Stern-like: b(0)=0, b(1)=1, and b(2n)=b(n), b(2n+1)=(b(n)+b(n+b(n)))%m
    #    Wait: for n=1, n + b(1) = 2 = 2*1, well-defined since b(2)=b(1)=1!
    #    For general n >= m, n + b(n) <= n + m - 1 < 2n + 1!
    #    Let's check m = 2, 3, 4, 5!
    print("\n  Modular Stern (Problem 5 feedback mod m): b(2n)=b(n), b(2n+1)=(b(n)+b(n+b(n))) mod m")
    for m in [2, 3, 4, 5]:
        def make_mod_stern(length, _m=m):
            # Need b(0)=0, b(1)=1, and compute iteratively.
            # Note: at n, b(2n)=b(n) is computed BEFORE b(2n+1), and for n < m,
            # n + b(n) might exceed 2n! Check carefully:
            # For n=1: b(2)=b(1)=1, then n+b(1)=2 <= 2, so b(3)=(b(1)+b(2))%m = 2%m.
            # For n=2: b(4)=b(2)=1, n+b(2)=3 < 5, so b(5)=(b(2)+b(3))%m.
            # For n=3: b(6)=b(3), n+b(3)=3+(2%m) <= 5 < 7!
            # Wait: check if n + b(n) <= 2n for ALL n >= 1!
            a = [0] * length
            a[0] = 0
            a[1] = 1
            for n in range(1, length):
                if 2 * n < length:
                    a[2 * n] = a[n]
                if 2 * n + 1 < length:
                    idx = n + a[n]
                    assert idx <= 2 * n, f"Not well-defined at m={_m}, n={n}, idx={idx}"
                    a[2 * n + 1] = (a[n] + a[idx]) % _m
            return a

        def rule_ms(j, gv, _m=m):
            if j == 0:
                return gv(0, 0)
            x = gv(0, 0)
            return (x + gv(0, x)) % _m

        seq_ms = make_mod_stern(65536)
        kc, ks = compute_empirical_kernel(seq_ms, 2, 7)
        t0 = time.time()
        min_k, min_t, min_o, raw_n, meta = compile_def4_to_dfao(
            q=2, t=0, M=0, N=m - 1, n1=m, init_seq=make_mod_stern, eval_rule_from_window=rule_ms,
            max_states=200000
        )
        dt = time.time() - t0
        if min_k is not None:
            assert all(seq_ms[n] == eval_dfao(n, 2, min_t, min_o, 0) for n in range(16384))
            print(f"    m={m}: window={meta}, raw={raw_n}, EXACT min 2-DFAO={min_k}, "
                  f"2-kernel(d<=7)={kc} (stab={ks}), time={dt:.2f}s")
        else:
            print(f"    m={m}: raw>{raw_n} (window={meta}), 2-kernel(d<=7)={kc} (stab={ks}), time={dt:.2f}s")

    # 3. General base-2 binary nested with shifts in [-1, 1]
    print("\n  Searching base-2 (q=2, t=0) non-balanced binary rules with nested shifts:")
    # a(2n) = F0(a(n-1), a(n), a(n+1), a(n - a(n-1)), a(n + a(n)))
    # Test interesting families
    b2_rules = [
        ("T1: a(2n)=a(n-a(n-1)), a(2n+1)=a(n+a(n))^1",
         (0, 1, 1, 0),
         lambda j, gv: gv(0, -gv(0, -1)) if j == 0 else (1 ^ gv(0, gv(0, 0)))),
        ("T2: a(2n)=a(n-a(n-1))^a(n), a(2n+1)=a(n+a(n-1))^1",
         (0, 1, 0, 1),
         lambda j, gv: (gv(0, -gv(0, -1)) ^ gv(0, 0)) if j == 0 else (1 ^ gv(0, gv(0, -1)))),
        ("T3: a(2n)=a(n+a(n-1)), a(2n+1)=1-a(n-a(n))",
         (0, 1, 1, 0),
         lambda j, gv: gv(0, gv(0, -1)) if j == 0 else (1 - gv(0, -gv(0, 0)))),
        ("T4: a(2n)=a(n+1-a(n-1)), a(2n+1)=a(n-1+a(n))^1",
         (0, 1, 0, 0),
         lambda j, gv: gv(0, 1 - gv(0, -1)) if j == 0 else (1 ^ gv(0, -1 + gv(0, 0)))),
        ("T5: a(2n)=a(n-2*a(n-1)), a(2n+1)=1-a(n+a(n-1))",
         (0, 1, 0, 1, 1, 0),
         lambda j, gv: gv(0, -2 * gv(0, -1)) if j == 0 else (1 - gv(0, gv(0, -1)))),
        ("T6: a(2n)=a(n-2*a(n-1))^a(n+1), a(2n+1)=a(n+2*a(n-1))^1",
         (0, 1, 1, 0, 0, 1, 1, 0),
         lambda j, gv: (gv(0, -2 * gv(0, -1)) ^ gv(0, 1)) if j == 0 else (1 ^ gv(0, 2 * gv(0, -1)))),
    ]
    for label, init_v, rfn in b2_rules:
        M_val = 2 if "2*" in label else 1
        N_val = 2 if "+2*" in label else 1
        n1_val = max(2, len(init_v) // 2)
        def make_b2(length, _init=init_v, _rfn=rfn, _n1=n1_val):
            a = list(_init) + [0] * max(0, length - len(_init))
            for n in range(_n1, (length + 1) // 2):
                def gv(i, s, _n=n):
                    return a[_n + s]
                if 2 * n < length:
                    a[2 * n] = _rfn(0, gv)
                if 2 * n + 1 < length:
                    a[2 * n + 1] = _rfn(1, gv)
            return a[:length]

        seq = make_b2(65536)
        kc, ks = compute_empirical_kernel(seq, 2, 7)
        min_k, min_t, min_o, raw_n, meta = compile_def4_to_dfao(
            2, 0, M_val, N_val, n1_val, make_b2, rfn, max_states=200000
        )
        if min_k is not None:
            assert all(seq[n] == eval_dfao(n, 2, min_t, min_o, 0) for n in range(16384))
            print(f"    {label}")
            print(f"      window={meta}, raw={raw_n}, EXACT min 2-DFAO={min_k}, 2-kernel={kc} (stab={ks}), dens={sum(seq)/len(seq):.5f}")
        else:
            print(f"    {label}: raw>{raw_n} (window={meta}), 2-kernel={kc}")


# ---------------------------------------------------------------------------
# Survey 1D: Base-3 (q=3, t=1) ternary nested (including Campbell-Cloitre Sec 6)
# ---------------------------------------------------------------------------
def run_survey_1D():
    print("\n" + "=" * 76)
    print("SURVEY 1D: Base-3 (q=3, t=1) ternary & generalized balanced binary rules")
    print("=" * 76)
    # 1. Ternary A={0,1,2}, q=3, t=1: a(9n+j) uses a(3n + r - a(n)) or a(3n + a(n))
    #    For a(3n + a(n)): since a(n) in {0,1,2}, 3n+a(n) in {3n, 3n+1, 3n+2} (NO carry!)
    #    So V(n) = (a(n), a(3n), a(3n+1), a(3n+2)) in {0,1,2}^4 has <= 81 steady states!
    #    What if we add carry/borrow, e.g., a(3n - a(n)) (borrows up to 2: 3n-2)?
    t3_cases = [
        ("G1 (Sec 6 balanced binary, a(3n)+a(3n+1)+a(3n+2)=2): a(9n+j)",
         3, 1, 0, 2, 1, (0, 1, 1, 1, 0, 1, 1, 1, 0),
         # a(9n)=a(n), a(9n+1)=a(3n+2-a(n)), a(9n+2)=2-a(9n)-a(9n+1)? Wait: need in {0,1}!
         # Better: binary non-balanced base-3!
         None),
    ]
    # Let's test clean ternary A={0,1,2} rules with q=3, t=1 (base 9) and q=3, t=0 (base 3)
    # Base-3 (q=3, t=0), A={0,1,2}:
    #   a(3n) = a(n - a(n-1))
    #   a(3n+1) = (a(n) + a(n + a(n))) % 3
    #   a(3n+2) = (2 - a(n + a(n-1))) % 3
    def make_q3_a(length):
        a = [0, 1, 2, 1, 2, 0] + [0] * max(0, length - 6)
        for n in range(2, (length + 2) // 3):
            if 3 * n < length:
                a[3 * n] = a[n - a[n - 1]]
            if 3 * n + 1 < length:
                a[3 * n + 1] = (a[n] + a[n + a[n]]) % 3
            if 3 * n + 2 < length:
                a[3 * n + 2] = (2 - a[n + a[n - 1]]) % 3
        return a[:length]

    def rule_q3_a(j, gv):
        if j == 0:
            return gv(0, -gv(0, -1))
        if j == 1:
            return (gv(0, 0) + gv(0, gv(0, 0))) % 3
        return (2 - gv(0, gv(0, -1))) % 3

    seq3 = make_q3_a(59049)  # 3^10
    kc, ks = compute_empirical_kernel(seq3, 3, 5)
    t0 = time.time()
    min_k, min_t, min_o, raw_n, meta = compile_def4_to_dfao(
        3, 0, 2, 2, 2, make_q3_a, rule_q3_a, max_states=200000
    )
    dt = time.time() - t0
    if min_k is not None:
        assert all(seq3[n] == eval_dfao(n, 3, min_t, min_o, 0) for n in range(19683))
        print(f"  Q3-A (ternary, q=3, t=0, shifts in [-2,2]):")
        print(f"    window={meta}, raw={raw_n}, EXACT min 3-DFAO={min_k}, 3-kernel(d<=5)={kc} (stab={ks}), time={dt:.2f}s")
    else:
        print(f"  Q3-A: raw>{raw_n} (window={meta}), 3-kernel(d<=5)={kc} (stab={ks})")

    # Base-3 ternary WITHOUT carry/borrow (q=3, t=1, A={0,1,2}):
    #   a(9n + 0..8) from a(3n + a(n)), a(3n + 2 - a(n)), etc.
    def make_q3_b(length):
        a = [0, 1, 2, 1, 2, 0, 2, 0, 1] + [0] * max(0, length - 9)
        for n in range(1, (length + 8) // 9):
            x = a[n]
            vals = [
                a[3 * n + x],
                (a[3 * n + 2 - x] + 1) % 3,
                (x + a[3 * n + ((x + 1) % 3)]) % 3,
                a[3 * n + ((2 * x) % 3)],
                (2 - a[3 * n + x]) % 3,
                (a[3 * n] + a[3 * n + x]) % 3,
                a[3 * n + ((x + 2) % 3)],
                (1 + a[3 * n + 2 - x] + x) % 3,
                (a[3 * n + 1] + a[3 * n + 2 - x]) % 3,
            ]
            for j, v in enumerate(vals):
                if 9 * n + j < length:
                    a[9 * n + j] = v
        return a[:length]

    def rule_q3_b(j, gv):
        x = gv(0, 0)
        if j == 0: return gv(1, x)
        if j == 1: return (gv(1, 2 - x) + 1) % 3
        if j == 2: return (x + gv(1, (x + 1) % 3)) % 3
        if j == 3: return gv(1, (2 * x) % 3)
        if j == 4: return (2 - gv(1, x)) % 3
        if j == 5: return (gv(1, 0) + gv(1, x)) % 3
        if j == 6: return gv(1, (x + 2) % 3)
        if j == 7: return (1 + gv(1, 2 - x) + x) % 3
        return (gv(1, 1) + gv(1, 2 - x)) % 3

    seq3b = make_q3_b(59049)
    kc3b, ks3b = compute_empirical_kernel(seq3b, 3, 5)
    min_k3b, min_t3b, min_o3b, raw3b, meta3b = compile_def4_to_dfao(
        3, 1, 0, 2, 1, make_q3_b, rule_q3_b, max_states=200000
    )
    if min_k3b is not None:
        assert all(seq3b[n] == eval_dfao(n, 3, min_t3b, min_o3b, 0) for n in range(19683))
        print(f"  Q3-B (ternary, q=3, t=1, no carry): window={meta3b}, raw={raw3b}, "
              f"EXACT min 3-DFAO={min_k3b}, 3-kernel(d<=5)={kc3b} (stab={ks3b})")


if __name__ == "__main__":
    run_survey_1A()
    run_survey_1B()
    run_survey_1C()
    run_survey_1D()
