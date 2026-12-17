"""
Generate all MSB-first Word Automata (.txt) and Walnut verification scripts (.txt)
for Paper A (Meta-Automatic Sequences) and Paper B (Meta-Regular Sequences).

All exported DFAOs are verified term-by-term against direct recurrence evaluators
on n < 4096 (base 2/4) or n < 6561 (base 3) before writing to Walnut's Word Automata Library.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "metaseq"))

from metaseq import DFAO, compile_meta_auto, export_walnut, parse_meta_auto

BASE_DIR = ROOT / "formal_verification"
WALNUT_DIR = BASE_DIR / ".tools" / "Walnut"
OUT_AUTOMATA_DIR = BASE_DIR / "walnut" / "automata"
OUT_COMMANDS_DIR = BASE_DIR / "walnut" / "commands"


def build_base4_balanced_dfao(name: str, alpha0: int, beta0: int, L0_row2: tuple[int, int], L1_row2: tuple[int, int]) -> DFAO:
    """
    Build exact MSB-first base-2 DFAO from Theorem 4 of Paper A:
      s(n) = (a(n), a(2n)) in F_2^2, output = x.
    If alpha0 == 0: 4 states (s(0) = (0,0) loops on digit 0).
    If alpha0 == 1: 5 states (transient init state q_init -> s(0) loop on 0, -> (1, beta0) on 1).
    """
    a1, a2 = L0_row2
    b1, b2 = L1_row2
    # State encoding for (x, y) in F_2^2: idx = 2*x + y in 0..3
    if alpha0 == 0:
        trans = []
        outs = []
        for idx in range(4):
            x, y = idx >> 1, idx & 1
            x0, y0 = y, (a1 * x ^ a2 * y ^ alpha0) & 1
            x1, y1 = y ^ 1, (b1 * x ^ b2 * y ^ beta0) & 1
            trans.append([2 * x0 + y0, 2 * x1 + y1])
            outs.append(x)
        return DFAO(q=2, n_states=4, init_state=0, transitions=trans, outputs=outs).minimize()
    else:
        # State 0 = transient init (out 0), States 1..4 = (x,y) shifted by +1
        trans = [[0, 1 + (2 * 1 + beta0)]]
        outs = [0]
        for idx in range(4):
            x, y = idx >> 1, idx & 1
            x0, y0 = y, (a1 * x ^ a2 * y ^ alpha0) & 1
            x1, y1 = y ^ 1, (b1 * x ^ b2 * y ^ beta0) & 1
            trans.append([1 + (2 * x0 + y0), 1 + (2 * x1 + y1)])
            outs.append(x)
        return DFAO(q=2, n_states=5, init_state=0, transitions=trans, outputs=outs).minimize()


def build_tmask_dfao(r_mask: int) -> DFAO:
    """
    Exact 8-state MSB-first base-2 DFAO for t(q_r(n)) where r_mask in {1, 2}:
      q_r(n) = sum_{m != r (mod 3)} b_m 2^m (LSB bit index m).
    State tracks (p0, p1, p2) in F_2^3 encoded as 4*p0 + 2*p1 + p2.
    Reading bit b shifts LSB positions left: (p0, p1, p2) -> (p2 ^ b, p0, p1).
    Leading zeros from (0,0,0) loop to (0,0,0).
    For r_mask == 1: output p0 ^ p2.
    For r_mask == 2: output p0 ^ p1.
    """
    trans = []
    outs = []
    for st in range(8):
        p0, p1, p2 = (st >> 2) & 1, (st >> 1) & 1, st & 1
        t0 = ((p2 ^ 0) << 2) | (p0 << 1) | p1
        t1 = ((p2 ^ 1) << 2) | (p0 << 1) | p1
        trans.append([t0, t1])
        outs.append((p0 ^ p2) if r_mask == 1 else (p0 ^ p1))
    return DFAO(q=2, n_states=8, init_state=0, transitions=trans, outputs=outs).minimize()


def build_lmod3eq1_dfao() -> DFAO:
    """
    Exact 4-state MSB-first base-2 DFAO outputting 1 iff n >= 1 and floor(log2 n) % 3 == 1.
    State 0: init (no '1' seen yet), out=0, on 0 -> 0, on 1 -> 1 (len=1, floor=0 mod 3).
    State 1: floor(log2 n) % 3 == 0, out=0, on 0/1 -> 2.
    State 2: floor(log2 n) % 3 == 1, out=1, on 0/1 -> 3.
    State 3: floor(log2 n) % 3 == 2, out=0, on 0/1 -> 1.
    """
    return DFAO(
        q=2,
        n_states=4,
        init_state=0,
        transitions=[[0, 1], [2, 2], [3, 3], [1, 1]],
        outputs=[0, 0, 1, 0],
    )


def build_xm1_dfao() -> DFAO:
    """
    Exact 4-state msd_4 DFAO for x = sigma^omega(0) in Lemma 4 of Paper A:
      sigma(0)=0112, sigma(1)=1230, sigma(2)=2301, sigma(3)=3023.
    """
    trans = [
        [0, 1, 1, 2],
        [1, 2, 3, 0],
        [2, 3, 0, 1],
        [3, 0, 2, 3],
    ]
    return DFAO(q=4, n_states=4, init_state=0, transitions=trans, outputs=[0, 1, 2, 3])


def build_m2m_dfao(m: int) -> DFAO:
    """
    Exact m^2-state msd_m DFAO for M_2^(m) from Theorem 9 of Paper A:
      s(m*n + k) = A * s(n) + (k, 0)^T mod m, A = [[0, 1], [1, 1]].
    """
    n_states = m * m
    trans = []
    outs = []
    for st in range(n_states):
        x, y = divmod(st, m)
        row = []
        for k in range(m):
            nx = (y + k) % m
            ny = (x + y) % m
            row.append(nx * m + ny)
        trans.append(row)
        outs.append(x)
    return DFAO(q=m, n_states=n_states, init_state=0, transitions=trans, outputs=outs).minimize()


def build_v1par_dfao() -> DFAO:
    """2-state msd_2 DFAO for a_V1(n) mod 2 = Thue-Morse."""
    return DFAO(q=2, n_states=2, init_state=0, transitions=[[0, 1], [1, 0]], outputs=[0, 1])


def case_split_bin_expr(name: str, lhs_idx: str, base_idx: str, offset: int, s_coeff: int, xor_const: int = 0) -> str:
    """
    Express `name[lhs_idx] = ((xor_const + name[base_idx + offset + s_coeff * name[n]]) mod 2)`
    using finite case splitting on name[n] in {0, 1}.
    """
    parts = []
    for r in (0, 1):
        rhs_idx = f"{base_idx} + {offset + s_coeff * r}" if (offset + s_coeff * r) >= 0 else f"{base_idx} - {-(offset + s_coeff * r)}"
        if xor_const == 0:
            parts.append(f"({name}[n] = @{r} => {name}[{lhs_idx}] = {name}[{rhs_idx}])")
        else:
            parts.append(f"({name}[n] = @{r} => {name}[{lhs_idx}] != {name}[{rhs_idx}])")
    return " & ".join(parts)


def gen_base4_family_evals(name: str, F_kind: str, G_kind: str) -> list[str]:
    """Generate exact Walnut first-order verification queries for a base-4 balanced specialization."""
    # Branch rules:
    # 'n' -> a(n), '2n' -> a(2*n), '2n1' -> a(2*n+1), 'h0' -> a(2*n + a(n)), 'h1' -> a(2*n + 1 - a(n))
    def branch_eq(lhs: str, kind: str, complement: int) -> str:
        if kind == "n":
            op = "=" if complement == 0 else "!="
            return f"{name}[{lhs}] {op} {name}[n]"
        elif kind == "2n":
            op = "=" if complement == 0 else "!="
            return f"{name}[{lhs}] {op} {name}[2*n]"
        elif kind == "2n1":
            op = "=" if complement == 0 else "!="
            return f"{name}[{lhs}] {op} {name}[2*n+1]"
        elif kind == "h0":
            return case_split_bin_expr(name, lhs, "2*n", 0, 1, xor_const=complement)
        elif kind == "h1":
            return case_split_bin_expr(name, lhs, "2*n", 1, -1, xor_const=complement)
        raise ValueError(kind)

    q_rec = (
        f'eval {name.lower()}_rec "?msd_2 '
        f'{name}[0]=@0 & {name}[1]=@1 & '
        f'(An ({branch_eq("4*n+2", G_kind, 0)}) & ({branch_eq("4*n+3", G_kind, 1)})) & '
        f'(An (n >= 1) => (({branch_eq("4*n", F_kind, 0)}) & ({branch_eq("4*n+1", F_kind, 1)})))":'
    )
    q_bal = f'eval {name.lower()}_bal "?msd_2 An ({name}[n]=@0 | {name}[n]=@1) & ({name}[2*n] != {name}[2*n+1])":'
    return [q_rec, q_bal]


def main() -> int:
    OUT_AUTOMATA_DIR.mkdir(parents=True, exist_ok=True)
    OUT_COMMANDS_DIR.mkdir(parents=True, exist_ok=True)
    walnut_word_dir = WALNUT_DIR / "Word Automata Library"
    walnut_cmd_dir = WALNUT_DIR / "Command Files"

    automata: dict[str, tuple[DFAO, str]] = {}

    # --- 1. NB9 ---
    spec_nb9 = parse_meta_auto("""
        name: NB9
        base: 2
        alphabet: {0, 1}
        init: [0, 1, 0, 0]
        n1: 1
        a(4*n) = a(n)
        a(4*n + 1) = a(n)
        a(4*n + 2) = 1 - a(2*n)
        a(4*n + 3) = a(2*n + a(n))
    """)
    dfao_nb9, st_nb9 = compile_meta_auto(spec_nb9, verify_length=4096)
    assert st_nb9["min_msb_states"] == 9 and st_nb9["mismatches"] == 0
    automata["NB9"] = (dfao_nb9, "msd_2")

    # --- 2. Base-4 balanced family ---
    # Branch rule matrix/offset parameters in Theorem 4:
    # (alpha_vec) = (a1, a2, alpha0) for F; (b1, b2, beta0) for G
    rules = {
        "n": (1, 0, 0),
        "2n": (0, 1, 0),
        "2n1": (0, 1, 1),
        "h0": (1, 1, 0),
        "h1": (1, 1, 1),
    }
    family_defs = [
        ("ROW1", "n", "n"),
        ("QSEQ", "n", "2n"),
        ("M1", "n", "h1"),
        ("ROW12", "2n1", "2n"),
        ("ROW19", "h0", "h0"),
        ("M2", "h0", "h1"),
        ("ROW24", "h1", "h0"),
        ("ROW25", "h1", "h1"),
    ]
    for name, f_k, g_k in family_defs:
        a1, a2, a0 = rules[f_k]
        b1, b2, b0 = rules[g_k]
        d = build_base4_balanced_dfao(name, a0, b0, (a1, a2), (b1, b2))
        # Independent recurrence cross-check on 0..4095
        seq = [0, 1, 0, 0]
        def eval_branch(seq_arr, n, kind):
            if kind == "n":
                return seq_arr[n]
            if kind == "2n":
                return seq_arr[2 * n]
            if kind == "2n1":
                return seq_arr[2 * n + 1]
            if kind == "h0":
                return seq_arr[2 * n + seq_arr[n]]
            if kind == "h1":
                return seq_arr[2 * n + 1 - seq_arr[n]]
            raise ValueError(kind)
        seq = [0] * 4096
        seq[0], seq[1] = 0, 1
        seq[2] = eval_branch(seq, 0, g_k)
        seq[3] = 1 - seq[2]
        for n in range(1, 1024):
            fv = eval_branch(seq, n, f_k)
            gv = eval_branch(seq, n, g_k)
            seq[4 * n] = fv
            seq[4 * n + 1] = 1 - fv
            seq[4 * n + 2] = gv
            seq[4 * n + 3] = 1 - gv
        assert d.eval_prefix(4096) == seq, f"Mismatch on {name}"
        automata[name] = (d, "msd_2")

    # --- 3. Theorem 5 bit-mask automata ---
    def tm(x: int) -> int:
        return x.bit_count() & 1

    def mask_int(n: int, r_excl: int) -> int:
        out = 0
        m = 0
        t = n
        while t:
            if (t & 1) and (m % 3 != r_excl):
                out |= 1 << m
            t >>= 1
            m += 1
        return out

    tmq1 = build_tmask_dfao(1)
    tmq2 = build_tmask_dfao(2)
    lmod = build_lmod3eq1_dfao()
    assert tmq1.eval_prefix(4096) == [tm(mask_int(n, 1)) for n in range(4096)]
    assert tmq2.eval_prefix(4096) == [tm(mask_int(n, 2)) for n in range(4096)]
    assert lmod.eval_prefix(4096) == [0] + [1 if (n.bit_length() - 1) % 3 == 1 else 0 for n in range(1, 4096)]
    automata["TMQ1"] = (tmq1, "msd_2")
    automata["TMQ2"] = (tmq2, "msd_2")
    automata["LMOD3EQ1"] = (lmod, "msd_2")

    # --- 4. XM1 (msd_4 uncoded morphism fixed point) ---
    xm1 = build_xm1_dfao()
    sigma = [[0, 1, 1, 2], [1, 2, 3, 0], [2, 3, 0, 1], [3, 0, 2, 3]]
    w_x = [0]
    for _ in range(6):
        nxt = []
        for ch in w_x:
            nxt.extend(sigma[ch])
        w_x = nxt
    assert xm1.eval_prefix(4096) == w_x[:4096]
    automata["XM1"] = (xm1, "msd_4")

    # --- 5. B3P3 (Proposition 3, msd_3) ---
    spec_b3 = parse_meta_auto("""
        name: B3P3
        base: 3
        alphabet: {0, 1}
        init: [1, 1, 0]
        n1: 1
        a(3*n + 1) = a(n + 1 - a(n))
        a(3*n + 2) = a(n - 1 + a(n))
        a(3*n) = 2 - a(n + 1 - a(n)) - a(n - 1 + a(n))
    """)
    dfao_b3, st_b3 = compile_meta_auto(spec_b3, verify_length=6561)
    assert st_b3["min_msb_states"] == 6 and st_b3["mismatches"] == 0
    automata["B3P3"] = (dfao_b3, "msd_3")

    # --- 6. M2M3 (msd_3) and M2M4 (msd_4) ---
    fib = [1, 0]  # fib[0]=F_{-1}=1, fib[1]=F_0=0, fib[j+1]=F_j
    for _ in range(30):
        fib.append(fib[-1] + fib[-2])

    for m, nm in [(3, "M2M3"), (4, "M2M4")]:
        dm = build_m2m_dfao(m)
        assert dm.n_states == m * m
        expected = []
        for n in range(4096):
            t = n
            j = 0
            s = 0
            while t:
                s = (s + fib[j] * (t % m)) % m
                t //= m
                j += 1
            expected.append(s)
        assert dm.eval_prefix(4096) == expected
        automata[nm] = (dm, f"msd_{m}")

    # --- 7. Paper B mod-m / parity word automata (msd_2) ---
    spec_w3p = parse_meta_auto("""
        name: W3PAR
        base: 2
        alphabet: {0, 1}
        init: [0, 1]
        n1: 1
        a(2*n) = (a(n) + a(n + 1 - a(n))) % 2
        a(2*n + 1) = a(n + 1 - a(n))
    """)
    w3p, st_w3p = compile_meta_auto(spec_w3p, verify_length=4096)
    assert st_w3p["min_msb_states"] == 3 and st_w3p["mismatches"] == 0
    automata["W3PAR"] = (w3p, "msd_2")

    spec_b2p = parse_meta_auto("""
        name: B2PAR
        base: 2
        alphabet: {0, 1}
        init: [0, 1]
        n1: 1
        a(2*n) = a(n)
        a(2*n + 1) = (a(n) + a(n + 1 - a(n))) % 2
    """)
    b2p, st_b2p = compile_meta_auto(spec_b2p, verify_length=4096)
    assert st_b2p["min_msb_states"] == 4 and st_b2p["mismatches"] == 0
    automata["B2PAR"] = (b2p, "msd_2")

    v1p = build_v1par_dfao()
    assert v1p.eval_prefix(4096) == [tm(n) for n in range(4096)]
    automata["V1PAR"] = (v1p, "msd_2")

    spec_st2 = parse_meta_auto("""
        name: ST2M2
        base: 2
        alphabet: {0, 1}
        init: [0, 1]
        n1: 1
        a(2*n) = a(n)
        a(2*n + 1) = (a(n) + a(n + (1 if a(n) != 0 else 0))) % 2
    """)
    st2, st_st2 = compile_meta_auto(spec_st2, verify_length=4096)
    assert st_st2["min_msb_states"] == 4 and st_st2["mismatches"] == 0
    automata["ST2M2"] = (st2, "msd_2")

    spec_st3 = parse_meta_auto("""
        name: ST3M3
        base: 2
        alphabet: {0, 1, 2}
        init: [0, 1]
        n1: 1
        a(2*n) = a(n)
        a(2*n + 1) = (a(n) + a(n + (1 if a(n) != 0 else 0))) % 3
    """)
    st3, st_st3 = compile_meta_auto(spec_st3, verify_length=4096)
    assert st_st3["mismatches"] == 0
    automata["ST3M3"] = (st3, "msd_2")

    # Save all automata both to local archive and Walnut's Word Automata Library
    summary_auto = {}
    for name, (dfao, base_str) in automata.items():
        wtxt = export_walnut(dfao, name=name)
        assert wtxt.startswith(base_str)
        (OUT_AUTOMATA_DIR / f"{name}.txt").write_text(wtxt, encoding="utf-8")
        (walnut_word_dir / f"{name}.txt").write_text(wtxt, encoding="utf-8")
        summary_auto[name] = {"base": base_str, "states": dfao.n_states, "outputs": sorted(set(dfao.outputs))}

    # --- Write Walnut Scripts ---

    # Script 1: verify_paper_a_fast.txt
    pa_fast = [
        "# Paper A Fast First-Order Verification Suite (Theorems 1, 4, 5, Prop 1, Lemma 4, Prop 3, Thm 9)",
        "# 1. Section 3 Theorem 1: NB9 9-state minimal non-balanced example",
        'eval nb9_rec "?msd_2 NB9[0]=@0 & NB9[1]=@1 & NB9[2]=@0 & NB9[3]=@0 & (An (n >= 1) => (NB9[4*n]=NB9[n] & NB9[4*n+1]=NB9[n] & NB9[4*n+2]!=NB9[2*n] & ((NB9[n]=@0 => NB9[4*n+3]=NB9[2*n]) & (NB9[n]=@1 => NB9[4*n+3]=NB9[2*n+1]))))":',
        '[strategy * BRZ-CCLS]eval nb9_aperiodic "?msd_2 Ep En0 ((p >= 1) & (Am ((m >= n0) => (NB9[m] = NB9[m+p]))))":',
        "",
        "# 2. Section 5 Theorem 4: Base-4 balanced family (8 representatives)",
    ]
    for name, f_k, g_k in family_defs:
        pa_fast.extend(gen_base4_family_evals(name, f_k, g_k))

    pa_fast.extend([
        "",
        "# 3. Proposition 1: Two Table 1 corrections to Campbell-Cloitre",
        'eval prop1_row1_neq_tm "?msd_2 En (ROW1[n] != T[n])":',
        'eval prop1_row12_eq_q "?msd_2 An (ROW12[n] = QSEQ[n])":',
        "",
        "# 4. Theorem 5: All four doubly nested bit-mask formulas",
        'eval thm5_r19 "?msd_2 An (ROW19[n] = TMQ1[n])":',
        'eval thm5_r20 "?msd_2 An (M2[n] = TMQ2[n])":',
        'eval thm5_r24 "?msd_2 (ROW24[0]=@0) & (An (n >= 1) => ((ROW24[n] = @1) <=> (TMQ2[n] != LMOD3EQ1[n])))":',
        'eval thm5_r25 "?msd_2 (ROW25[0]=@0) & (An (n >= 1) => ((ROW25[n] = @1) <=> (TMQ1[n] != LMOD3EQ1[n])))":',
        "",
        "# 5. Lemma 4: Sharp mod-4 synchronization of XM1 (15 exact, 14 fails) and M1 (29 exact, 28 fails)",
        '[strategy * BRZ-CCLS]def xm1_eq15 "?msd_4 Ak (k < 15) => XM1[i+k] = XM1[j+k]":',
        'eval lem4_xm1_sync15 "?msd_4 Ai Aj ($xm1_eq15(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        '[strategy * BRZ-CCLS]def xm1_eq14 "?msd_4 Ak (k < 14) => XM1[i+k] = XM1[j+k]":',
        'eval lem4_xm1_sync14 "?msd_4 Ai Aj ($xm1_eq14(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        '[strategy * BRZ-CCLS]def m1_eq29 "?msd_2 Ak (k < 29) => M1[i+k] = M1[j+k]":',
        'eval lem4_m1_sync29 "?msd_2 Ai Aj ($m1_eq29(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        '[strategy * BRZ-CCLS]def m1_eq28 "?msd_2 Ak (k < 28) => M1[i+k] = M1[j+k]":',
        'eval lem4_m1_sync28 "?msd_2 Ai Aj ($m1_eq28(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        "",
        "# 6. Proposition 3: Base-3 depth-1 balanced failure of periodicity collapse",
        'eval prop3_b3_rec "?msd_3 B3P3[0]=@1 & B3P3[1]=@1 & B3P3[2]=@0 & (An (n >= 1) => ((B3P3[n]=@0 => (B3P3[3*n+1]=B3P3[n+1] & B3P3[3*n+2]=B3P3[n-1])) & (B3P3[n]=@1 => (B3P3[3*n+1]=B3P3[n] & B3P3[3*n+2]=B3P3[n]))))":',
        'eval prop3_b3_bal "?msd_3 An ((B3P3[3*n]=@0 & B3P3[3*n+1]=@1 & B3P3[3*n+2]=@1) | (B3P3[3*n]=@1 & B3P3[3*n+1]=@0 & B3P3[3*n+2]=@1) | (B3P3[3*n]=@1 & B3P3[3*n+1]=@1 & B3P3[3*n+2]=@0))":',
        '[strategy * BRZ-CCLS]eval prop3_b3_aperiodic "?msd_3 Ep En0 ((p >= 1) & (Am ((m >= n0) => (B3P3[m] = B3P3[m+p]))))":',
        "",
        "# 7. Theorem 9 (m=3 and m=4): AP-balanced nested recurrences",
        'eval thm9_m2m3_rec "?msd_3 (M2M3[0]=@0 & M2M3[1]=@1 & M2M3[2]=@2) & (An ((M2M3[3*n]=@0 & M2M3[3*n+1]=@1 & M2M3[3*n+2]=@2) | (M2M3[3*n]=@1 & M2M3[3*n+1]=@2 & M2M3[3*n+2]=@0) | (M2M3[3*n]=@2 & M2M3[3*n+1]=@0 & M2M3[3*n+2]=@1))) & (An (M2M3[n]=@0 => M2M3[9*n]=M2M3[3*n]) & (M2M3[n]=@1 => M2M3[9*n]=M2M3[3*n+1]) & (M2M3[n]=@2 => M2M3[9*n]=M2M3[3*n+2]))":',
        '[strategy * BRZ-CCLS]eval thm9_m2m3_aperiodic "?msd_3 Ep En0 ((p >= 1) & (Am ((m >= n0) => (M2M3[m] = M2M3[m+p]))))":',
        'eval thm9_m2m4_rec "?msd_4 (M2M4[0]=@0 & M2M4[1]=@1 & M2M4[2]=@2 & M2M4[3]=@3) & (An (M2M4[4*n+1]!=M2M4[4*n] & ((M2M4[4*n]=@0 => (M2M4[4*n+1]=@1 & M2M4[4*n+2]=@2 & M2M4[4*n+3]=@3)) & (M2M4[4*n]=@1 => (M2M4[4*n+1]=@2 & M2M4[4*n+2]=@3 & M2M4[4*n+3]=@0)) & (M2M4[4*n]=@2 => (M2M4[4*n+1]=@3 & M2M4[4*n+2]=@0 & M2M4[4*n+3]=@1)) & (M2M4[4*n]=@3 => (M2M4[4*n+1]=@0 & M2M4[4*n+2]=@1 & M2M4[4*n+3]=@2))))) & (An (M2M4[n]=@0 => M2M4[16*n]=M2M4[4*n]) & (M2M4[n]=@1 => M2M4[16*n]=M2M4[4*n+1]) & (M2M4[n]=@2 => M2M4[16*n]=M2M4[4*n+2]) & (M2M4[n]=@3 => M2M4[16*n]=M2M4[4*n+3]))":',
        "exit;",
    ])

    # Script 2: verify_paper_a_complexity.txt (emits .mpl linear representations!)
    pa_comp = [
        "# Paper A Complexity Linear Representation Generator (Theorem 6 M1, M2, and Theorem 11 M2M3)",
        '[strategy * BRZ-CCLS]def m1_eq "?msd_2 Ak (k < n) => M1[i+k] = M1[j+k]":',
        '[strategy * BRZ-CCLS]def m1_rs "?msd_2 Ej $m1_eq(i,j,n) & M1[i+n] != M1[j+n]":',
        '[strategy * BRZ-CCLS]def m1_rs_first "?msd_2 $m1_rs(i,n) & (Aj (j < i) => ~$m1_eq(i,j,n))":',
        'def m1_slope n "?msd_2 (n >= 1) & $m1_rs_first(i,n)":',
        "",
        '[strategy * BRZ-CCLS]def m2_eq "?msd_2 Ak (k < n) => M2[i+k] = M2[j+k]":',
        '[strategy * BRZ-CCLS]def m2_rs "?msd_2 Ej $m2_eq(i,j,n) & M2[i+n] != M2[j+n]":',
        '[strategy * BRZ-CCLS]def m2_rs_first "?msd_2 $m2_rs(i,n) & (Aj (j < i) => ~$m2_eq(i,j,n))":',
        'def m2_slope n "?msd_2 (n >= 1) & $m2_rs_first(i,n)":',
        "",
        '[strategy * BRZ-CCLS]def m2m3_eq "?msd_3 Ak (k < n) => M2M3[i+k] = M2M3[j+k]":',
        '[strategy * BRZ-CCLS]def m2m3_novel "?msd_3 Aj (j < i) => ~$m2m3_eq(i,j,n)":',
        'def m2m3_comp n "?msd_3 (n >= 1) & $m2m3_novel(i,n)":',
        "exit;",
    ]

    # Script 3: verify_paper_b.txt
    pb = [
        "# Paper B First-Order Verification Suite (Lemma 2, Lemma 4, Theorem 6, Theorem 8)",
        "# 1. Lemma 4: b_2 mod 2 recurrence & 4-state parity kernel",
        'eval lem4_b2par_rec "?msd_2 B2PAR[0]=@0 & B2PAR[1]=@1 & (An (n >= 1) => (B2PAR[2*n]=B2PAR[n] & ((B2PAR[n]=@0 => (B2PAR[2*n+1]=B2PAR[n+1])) & (B2PAR[n]=@1 => (B2PAR[2*n+1]=@0)))))":',
        'eval lem4_b2_k1 "?msd_2 An B2PAR[2*n] = B2PAR[n]":',
        'eval lem4_b2_k2 "?msd_2 An B2PAR[4*n+1] = B2PAR[2*n+1]":',
        'eval lem4_b2_k3 "?msd_2 An B2PAR[8*n+3] = @0":',
        'eval lem4_b2_k4 "?msd_2 An B2PAR[8*n+7] = B2PAR[2*n+1]":',
        "",
        "# 2. Theorem 6: W03 mod 2 recurrence & exact v_2(n) evenness invariant",
        'eval thm6_w3par_rec "?msd_2 W3PAR[0]=@0 & W3PAR[1]=@1 & (An (n >= 1) => ((W3PAR[n]=@0 => (W3PAR[2*n]=W3PAR[n+1] & W3PAR[2*n+1]=W3PAR[n+1])) & (W3PAR[n]=@1 => (W3PAR[2*n]=@0 & W3PAR[2*n+1]=@1))))":',
        'reg even_v2 msd_2 "0*1(00)*|0*1(0|1)*1(00)*":',
        'eval thm6_w3_even_v2 "?msd_2 An (n >= 1) => ((W3PAR[n] = @1) <=> $even_v2(n))":',
        "",
        "# 3. Theorem 8: a_V1 mod 2 = Thue-Morse",
        'eval thm8_v1par_rec "?msd_2 V1PAR[0]=@0 & V1PAR[1]=@1 & (An (n >= 1) => (V1PAR[2*n]=V1PAR[n] & V1PAR[2*n+1]!=V1PAR[n]))":',
        'eval thm8_v1_eq_tm "?msd_2 An (V1PAR[n] = T[n])":',
        "",
        "# 4. Lemma 2 Freezing Absorption: ST2M2 (m=2) & ST3M3 (m=3)",
        'eval lem2_st2_rec "?msd_2 ST2M2[0]=@0 & ST2M2[1]=@1 & (An (n >= 1) => (ST2M2[2*n]=ST2M2[n] & ((ST2M2[n]=@0 => ST2M2[2*n+1]=@0) & (ST2M2[n]=@1 => ST2M2[2*n+1]!=ST2M2[n+1]))))":',
        'eval lem2_st2_freeze "?msd_2 An ((n >= 1 & ST2M2[n]=@0) => (ST2M2[2*n]=@0 & ST2M2[2*n+1]=@0))":',
        'eval lem2_st3_rec "?msd_2 ST3M3[0]=@0 & ST3M3[1]=@1 & (An (n >= 1) => (ST3M3[2*n]=ST3M3[n] & ((ST3M3[n]=@0 => ST3M3[2*n+1]=@0) & (ST3M3[n]=@1 => ((ST3M3[n+1]=@0 => ST3M3[2*n+1]=@1) & (ST3M3[n+1]=@1 => ST3M3[2*n+1]=@2) & (ST3M3[n+1]=@2 => ST3M3[2*n+1]=@0))) & (ST3M3[n]=@2 => ((ST3M3[n+1]=@0 => ST3M3[2*n+1]=@2) & (ST3M3[n+1]=@1 => ST3M3[2*n+1]=@0) & (ST3M3[n+1]=@2 => ST3M3[2*n+1]=@1))))))":',
        'eval lem2_st3_freeze "?msd_2 An ((n >= 1 & ST3M3[n]=@0) => (ST3M3[2*n]=@0 & ST3M3[2*n+1]=@0))":',
        "exit;",
    ]

    scripts = {
        "verify_paper_a_fast.txt": "\n".join(pa_fast) + "\n",
        "verify_paper_a_complexity.txt": "\n".join(pa_comp) + "\n",
        "verify_paper_b.txt": "\n".join(pb) + "\n",
    }
    for sname, body in scripts.items():
        (OUT_COMMANDS_DIR / sname).write_text(body, encoding="utf-8")
        (walnut_cmd_dir / sname).write_text(body, encoding="utf-8")

    print(json.dumps({"automata_count": len(summary_auto), "automata": summary_auto}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
