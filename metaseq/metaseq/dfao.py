"""
Finite-alphabet q-DFAO representation, Moore minimization, exact algebraic LSB-kernel
enumeration, and constructive Theorem 1 compilation for generalized q-meta-automatic
recurrences.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass, field
import time
from typing import Callable, Iterable, Sequence


@dataclass
class DFAO:
    """Deterministic finite automaton with output (MSB-first, base q)."""

    q: int
    n_states: int
    init_state: int
    transitions: list[list[int]]
    outputs: list[int]
    metadata: dict = field(default_factory=dict)

    def eval(self, n: int) -> int:
        if n < 0:
            raise ValueError("n must be >= 0")
        if n == 0:
            return self.outputs[self.init_state]
        digits = []
        x = n
        q = self.q
        while x > 0:
            digits.append(x % q)
            x //= q
        s = self.init_state
        trans = self.transitions
        for d in reversed(digits):
            s = trans[s][d]
        return self.outputs[s]

    def eval_word(self, digits: Sequence[int]) -> int:
        s = self.init_state
        trans = self.transitions
        for d in digits:
            s = trans[s][d]
        return self.outputs[s]

    def eval_prefix(self, length: int) -> list[int]:
        if length <= 0:
            return []
        states = [self.init_state] * length
        q = self.q
        trans = self.transitions
        out = self.outputs
        for n in range(1, length):
            d = n % q
            p = n // q
            states[n] = trans[states[p]][d]
        return [out[s] for s in states]

    def minimize(self) -> "DFAO":
        """Reachability BFS + Moore partition refinement, canonicalized with init_state=0."""
        reach: list[int] = []
        seen: dict[int, int] = {self.init_state: 0}
        dq = deque([self.init_state])
        q = self.q
        while dq:
            s = dq.popleft()
            reach.append(s)
            for r in range(q):
                ns = self.transitions[s][r]
                if ns not in seen:
                    seen[ns] = len(seen)
                    dq.append(ns)
        m = len(reach)
        r_trans = [[seen[self.transitions[s][r]] for r in range(q)] for s in reach]
        r_out = [self.outputs[s] for s in reach]

        out_map: dict[int, int] = {}
        part: list[int] = []
        for o in r_out:
            cid = out_map.get(o)
            if cid is None:
                cid = len(out_map)
                out_map[o] = cid
            part.append(cid)

        num_parts = len(out_map)
        while True:
            sigs: dict[tuple, int] = {}
            new_part = [0] * m
            for s in range(m):
                sig = (part[s],) + tuple(part[r_trans[s][r]] for r in range(q))
                cid = sigs.get(sig)
                if cid is None:
                    cid = len(sigs)
                    sigs[sig] = cid
                new_part[s] = cid
            if len(sigs) == num_parts:
                break
            part = new_part
            num_parts = len(sigs)

        rep: dict[int, int] = {}
        for s in range(m):
            if part[s] not in rep:
                rep[part[s]] = s

        q_init = part[0]
        order: list[int] = []
        remap: dict[int, int] = {q_init: 0}
        odq = deque([q_init])
        while odq:
            c = odq.popleft()
            order.append(c)
            s = rep[c]
            for r in range(q):
                nc = part[r_trans[s][r]]
                if nc not in remap:
                    remap[nc] = len(remap)
                    odq.append(nc)

        min_trans = [
            [remap[part[r_trans[rep[c]][r]]] for r in range(q)] for c in order
        ]
        min_out = [r_out[rep[c]] for c in order]
        return DFAO(
            q=q,
            n_states=len(order),
            init_state=0,
            transitions=min_trans,
            outputs=min_out,
            metadata=dict(self.metadata),
        )

    def ensure_leading_zero_loop(self) -> "DFAO":
        """
        Return an equivalent DFAO whose initial state q0 satisfies delta(q0, 0) == q0.
        If delta(init, 0) == init already holds, returns a copy (or self).
        Otherwise adjoins a fresh initial state duplicating transitions/output of init_state
        except self-looping on digit 0.
        """
        if self.transitions[self.init_state][0] == self.init_state:
            return DFAO(
                q=self.q,
                n_states=self.n_states,
                init_state=self.init_state,
                transitions=[list(row) for row in self.transitions],
                outputs=list(self.outputs),
                metadata=dict(self.metadata),
            )
        new_init = self.n_states
        new_trans = [list(row) for row in self.transitions]
        new_row = [self.transitions[self.init_state][r] for r in range(self.q)]
        new_row[0] = new_init
        new_trans.append(new_row)
        new_out = list(self.outputs) + [self.outputs[self.init_state]]
        return DFAO(
            q=self.q,
            n_states=self.n_states + 1,
            init_state=new_init,
            transitions=new_trans,
            outputs=new_out,
            metadata=dict(self.metadata),
        )

    def exact_lsb_kernel_size(self, max_states: int = 50000) -> tuple[int, bool]:
        """
        Compute the exact q-kernel cardinality |K_q(a)| (number of distinct subsequences
        n -> a(q^e n + j) over all e >= 0, 0 <= j < q^e) algebraically from the DFAO.

        When the DFAO is minimal, reachable, and satisfies delta(q0, 0) == q0,
        the function F_{e,j}(s) := tau(delta*(s, pad_q(j, e))) gives
        a(q^e n + j) = F_{e,j}(delta*(q0, canon_q(n))) for all n >= 0,
        and two kernel slices coincide iff their state maps F_{e,j}: Q -> A coincide.
        """
        d = self.ensure_leading_zero_loop().minimize()
        if d.transitions[d.init_state][0] != d.init_state:
            # Should not happen after ensure_leading_zero_loop + minimize if output(init) is consistent
            d = d.ensure_leading_zero_loop()
        q = d.q
        n = d.n_states
        trans = d.transitions
        root = tuple(d.outputs)
        seen = {root}
        dq = deque([root])
        while dq:
            vec = dq.popleft()
            for r in range(q):
                nxt = tuple(vec[trans[s][r]] for s in range(n))
                if nxt not in seen:
                    seen.add(nxt)
                    if len(seen) >= max_states:
                        return len(seen), False
                    dq.append(nxt)
        return len(seen), True

    def transition_monoid_size(self, max_size: int = 10000) -> tuple[int, bool]:
        """Compute size of transition monoid generated by {delta(., r) : 0 <= r < q}."""
        n = self.n_states
        q = self.q
        ident = tuple(range(n))
        gens = [tuple(self.transitions[s][r] for s in range(n)) for r in range(q)]
        seen = {ident}
        dq = deque([ident])
        while dq:
            f = dq.popleft()
            for g in gens:
                fg = tuple(g[f[s]] for s in range(n))
                if fg not in seen:
                    seen.add(fg)
                    if len(seen) >= max_size:
                        return len(seen), False
                    dq.append(fg)
        return len(seen), True


def minimal_window_bounds(q: int, t: int, M: int, N: int) -> tuple[int, int]:
    """
    Find smallest integers A >= M and B >= max(N, 0) satisfying the discrete
    1/q-contraction window closure inequalities of Paper A Lemma 2:
      q^t * ceil(A / q^(t+1)) + M <= A,
      q^l * (1 + floor((B - 1) / q^(t+1))) + N <= B + q^l - 1  (0 <= l <= t).
    """
    if q < 2 or t < 0:
        raise ValueError("Require q >= 2 and t >= 0")
    Q = q ** (t + 1)
    qt = q ** t
    A = max(M, 0)
    while qt * ((A + Q - 1) // Q) + M > A:
        A += 1
    B = max(N, 0)
    while True:
        d_max = (Q + B - 1) // Q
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


def analytic_window_bounds(q: int, t: int, M: int, N: int) -> tuple[int, int]:
    """Analytic ceiling bounds A >= q(q^t + M)/(q - 1), B >= q(N + 1)/(q - 1)."""
    A = (q * (q ** t + M) + (q - 2)) // (q - 1)
    B = (q * (N + 1) + (q - 2)) // (q - 1)
    return max(A, M, 0), max(B, N, 0)


@dataclass
class MetaAutoSpec:
    """Compiled specification of a generalized q-meta-automatic recurrence."""

    q: int
    t: int
    alphabet: tuple[int, ...]
    M: int
    N: int
    n1: int
    init_values: tuple[int, ...]
    eval_prefix_fn: Callable[[int], list[int]]
    eval_from_window: Callable[[int, Callable[[int, int], int]], int]
    name: str = "sequence"


def compile_meta_auto(
    spec: MetaAutoSpec,
    max_states: int = 250000,
    verify_length: int = 10000,
) -> tuple[DFAO, dict]:
    """
    Constructively compile a generalized q-meta-automatic recurrence into its
    minimal MSB-first q-DFAO via Theorem 1 (finite shifted-window closure + Moore
    minimization), returning (min_dfao, stats).
    """
    t0 = time.perf_counter()
    q = spec.q
    t = spec.t
    Q = q ** (t + 1)
    A, B = minimal_window_bounds(q, t, spec.M, spec.N)
    A_ana, B_ana = analytic_window_bounds(q, t, spec.M, spec.N)
    N0 = max(1, A, spec.n1 + (A + Q - 1) // Q)

    # Precompute enough direct terms for all initial states n < q*N0
    prefix_len = max(verify_length, q ** t * (q * N0 + 1) + B + q ** t + 16)
    init_arr = spec.eval_prefix_fn(prefix_len)

    # Validate alphabet membership on initial prefix
    aset = set(spec.alphabet)
    for idx, val in enumerate(init_arr[: min(len(init_arr), q * N0 + B + q ** t + 4)]):
        if val not in aset:
            raise ValueError(f"Sequence value {val} at n={idx} outside declared alphabet {spec.alphabet}")

    # Window coordinates: list of (i, s) for 0 <= i <= t, -A <= s <= B + q^i - 1
    coords: list[tuple[int, int]] = []
    coord_index: dict[tuple[int, int], int] = {}
    for i in range(t + 1):
        for s in range(-A, B + (q ** i)):
            coord_index[(i, s)] = len(coords)
            coords.append((i, s))
    D = len(coords)
    out_coord_idx = coord_index[(0, 0)]

    def make_window(n: int) -> tuple[int, ...]:
        return tuple(init_arr[(q ** i) * n + s] for (i, s) in coords)

    def step_window(win: tuple[int, ...], r: int) -> tuple[int, ...]:
        # Cache evaluations at each (d, j) inside this step
        cache: dict[tuple[int, int], int] = {}

        def eval_at(d: int, j: int) -> int:
            key = (d, j)
            val = cache.get(key)
            if val is not None:
                return val

            def gv(ell: int, s0: int) -> int:
                return win[coord_index[(ell, (q ** ell) * d + s0)]]

            val = spec.eval_from_window(j, gv)
            cache[key] = val
            return val

        nxt = [0] * D
        for idx, (i, s) in enumerate(coords):
            if i < t:
                nxt[idx] = win[coord_index[(i + 1, (q ** i) * r + s)]]
            else:
                u = (q ** t) * r + s
                d, j = divmod(u, Q)
                nxt[idx] = eval_at(d, j)
        return tuple(nxt)

    state_to_id: dict[tuple, int] = {}
    states: list[tuple] = []
    trans: list[list[int]] = []
    outputs: list[int] = []

    def get_id(st: tuple) -> int:
        sid = state_to_id.get(st)
        if sid is None:
            sid = len(states)
            if sid >= max_states:
                raise RuntimeError(f"Exceeded max_states={max_states} during raw window BFS")
            state_to_id[st] = sid
            states.append(st)
            trans.append([-1] * q)
            if st[0] == 0:
                outputs.append(init_arr[st[1]])
            else:
                outputs.append(st[1][out_coord_idx])
        return sid

    init_id = get_id((0, 0))
    dq = deque([init_id])
    while dq:
        sid = dq.popleft()
        st = states[sid]
        for r in range(q):
            if st[0] == 0:
                nk = q * st[1] + r
                if nk < N0:
                    nst = (0, nk)
                else:
                    nst = (1, make_window(nk))
            else:
                nst = (1, step_window(st[1], r))
            nsid = get_id(nst)
            trans[sid][r] = nsid
            if trans[nsid][0] == -1:
                dq.append(nsid)

    raw_dfao = DFAO(
        q=q,
        n_states=len(states),
        init_state=init_id,
        transitions=trans,
        outputs=outputs,
        metadata={"name": spec.name, "raw_states": len(states)},
    )
    min_dfao = raw_dfao.minimize()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0

    # Cross-check on verify_length terms
    mismatches = 0
    if verify_length > 0:
        got = min_dfao.eval_prefix(verify_length)
        mismatches = sum(1 for a, b in zip(got, init_arr[:verify_length]) if a != b)
        if mismatches != 0:
            raise AssertionError(f"Compilation verification failed: {mismatches} mismatches on [0, {verify_length})")

    D_ana = (t + 1) * (A_ana + B_ana) + (Q - 1) // (q - 1)
    stats = {
        "name": spec.name,
        "q": q,
        "t": t,
        "alphabet_size": len(spec.alphabet),
        "M": spec.M,
        "N": spec.N,
        "n1": spec.n1,
        "A": A,
        "B": B,
        "N0": N0,
        "D": D,
        "A_analytic": A_ana,
        "B_analytic": B_ana,
        "D_analytic": D_ana,
        "raw_states": len(states),
        "raw_window_states": sum(1 for s in states if s[0] == 1),
        "min_msb_states": min_dfao.n_states,
        "verify_length": verify_length,
        "mismatches": mismatches,
        "compile_ms": round(elapsed_ms, 3),
    }
    min_dfao.metadata.update(stats)
    return min_dfao, stats
