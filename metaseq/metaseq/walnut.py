"""
Walnut Word Automata Library (.txt) exporter, parser, and predicate query generator.
"""

from __future__ import annotations

from .dfao import DFAO


def export_walnut(dfao: DFAO, name: str = "A") -> str:
    """
    Export an MSB-first q-DFAO to Walnut's Word Automata Library format (`msd_q`).
    Walnut expects state 0 to be the initial state with self-loop 0 -> 0 for leading zeros.
    """
    d = dfao.ensure_leading_zero_loop().minimize()
    # Ensure init_state == 0 and self-loop on 0 (in case minimization kept init=0, check transition[0][0]==0)
    if d.init_state != 0 or d.transitions[0][0] != 0:
        d = d.ensure_leading_zero_loop()
        # Reorder so init_state is index 0
        if d.init_state != 0:
            perm = [d.init_state] + [i for i in range(d.n_states) if i != d.init_state]
            inv = {old: new for new, old in enumerate(perm)}
            new_trans = [[inv[d.transitions[old][r]] for r in range(d.q)] for old in perm]
            new_out = [d.outputs[old] for old in perm]
            d = DFAO(q=d.q, n_states=d.n_states, init_state=0, transitions=new_trans, outputs=new_out)

    lines = [f"msd_{d.q}"]
    for s in range(d.n_states):
        lines.append("")
        lines.append(f"{s} {d.outputs[s]}")
        for r in range(d.q):
            lines.append(f"{r} -> {d.transitions[s][r]}")
    lines.append("")
    return "\n".join(lines)


def parse_walnut(walnut_text: str) -> DFAO:
    """Parse a Walnut `msd_q` DFAO file back into a DFAO object."""
    lines = [ln.strip() for ln in walnut_text.splitlines() if ln.strip()]
    if not lines or not lines[0].startswith("msd_"):
        raise ValueError("Expected 'msd_q' header in Walnut automaton")
    q = int(lines[0].split("_", 1)[1])

    state_outputs: dict[int, int] = {}
    state_trans: dict[int, list[int]] = {}
    cur_state: int | None = None

    for ln in lines[1:]:
        if "->" in ln:
            if cur_state is None:
                raise ValueError(f"Transition before state header: {ln}")
            lhs, rhs = [p.strip() for p in ln.split("->", 1)]
            nxt = int(rhs)
            for tok in lhs.split():
                digit = int(tok)
                state_trans[cur_state][digit] = nxt
        else:
            parts = ln.split()
            if len(parts) != 2:
                raise ValueError(f"Invalid state line in Walnut file: {ln}")
            cur_state = int(parts[0])
            out_val = int(parts[1])
            state_outputs[cur_state] = out_val
            state_trans[cur_state] = [-1] * q

    n_states = len(state_outputs)
    trans = [state_trans[s] for s in range(n_states)]
    outs = [state_outputs[s] for s in range(n_states)]
    for s in range(n_states):
        if any(t < 0 for t in trans[s]):
            raise ValueError(f"Incomplete transitions for state {s}")
    return DFAO(q=q, n_states=n_states, init_state=0, transitions=trans, outputs=outs)


def export_walnut_predicates(
    name: str,
    q: int,
    balanced: bool = False,
    lsb_kernel_states: int | None = None,
) -> str:
    """Emit standard Walnut first-order verification commands for automaton `name`."""
    cmds = [f"# Walnut verification script for {name} (base msd_{q})"]
    if lsb_kernel_states is not None and lsb_kernel_states > 256:
        cmds.append(
            f"# Note: exact LSB kernel has {lsb_kernel_states} states; avoid variable m+p shift blow-up via constant-period disjunction"
        )
        disj = " | ".join(
            f"(En0 Am (m >= n0) => {name}[m] = {name}[m+{p}])" for p in range(1, 9)
        )
        cmds.append(f'[strategy * BRZ-CCLS]eval {name}_periodic_bounded "?msd_{q} {disj}":')
    else:
        cmds.append(
            f'[strategy * BRZ-CCLS]eval {name}_periodic "?msd_{q} Ep (p >= 1) & En0 Am (m >= n0) => {name}[m] = {name}[m+p]":'
        )
    cmds.append(f'eval {name}_eq_factors "?msd_{q} Ai Aj {name}[i] = {name}[j]":')
    if balanced and q == 2:
        cmds.append(f'eval {name}_bal "?msd_2 An ({name}[2*n] + {name}[2*n+1] = 1)":')
    elif balanced and q == 3:
        cmds.append(f'eval {name}_bal "?msd_3 An ({name}[3*n] + {name}[3*n+1] + {name}[3*n+2] = 2)":')
    return "\n".join(cmds) + "\n"
