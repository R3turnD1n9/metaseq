"""
Generate all MSB-first Word Automata (.txt) and Walnut verification scripts (.txt)
for Paper C (Abelian Complexity, Generalized Lucas AP-Balanced, S4 & Row 24/25)
and Paper D (MetaSeq Compiler Round-Trip & Suite 1 Verification).

Note: Walnut reserves uppercase 'A' and 'E' at the start of identifiers inside
formulas as universal/existential quantifiers, so row #16 and row #21 automata
are named ROW16, ROW16B4, ROW21, ROW21B4, and a_2's morphism automaton is MORPH2A.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "metaseq"))
sys.path.insert(0, str(ROOT / "formal_verification" / "walnut"))
sys.path.insert(0, str(ROOT / "experiments" / "C_abelian_and_lucas"))
sys.path.insert(0, str(ROOT / "experiments" / "D_compiler_benchmarks"))

from metaseq import DFAO, compile_meta_auto, export_walnut, parse_meta_auto, parse_walnut
from generate_walnut_suite import build_base4_balanced_dfao, gen_base4_family_evals
from exp2_generalized_lucas_rulers import build_lucas_dfao, gen_lucas_ap_seq
from run_benchmarks import AUTO_SPECS

BASE_DIR = ROOT / "formal_verification"
WALNUT_DIR = BASE_DIR / ".tools" / "Walnut"
OUT_AUTOMATA_DIR = BASE_DIR / "walnut" / "automata"
OUT_COMMANDS_DIR = BASE_DIR / "walnut" / "commands"


def build_s4_morphism_dfao(sigma: list[list[int]], outputs: list[int]) -> DFAO:
    return DFAO(
        q=4,
        n_states=len(sigma),
        init_state=0,
        transitions=[list(row) for row in sigma],
        outputs=list(outputs),
    )


def eval_morphism_word(sigma: list[list[int]], start: int, steps: int) -> list[int]:
    w = [start]
    for _ in range(steps):
        nxt = []
        for ch in w:
            nxt.extend(sigma[ch])
        w = nxt
    return w


def main() -> int:
    OUT_AUTOMATA_DIR.mkdir(parents=True, exist_ok=True)
    OUT_COMMANDS_DIR.mkdir(parents=True, exist_ok=True)
    walnut_word_dir = WALNUT_DIR / "Word Automata Library"
    walnut_cmd_dir = WALNUT_DIR / "Command Files"

    automata: dict[str, tuple[DFAO, str]] = {}

    # 1. Paper D round-trip verify metaseq/examples/walnut_exports/*.txt
    walnut_exports_dir = ROOT / "metaseq" / "examples" / "walnut_exports"
    roundtrip_summary = {}
    for fname in ("M1.txt", "M2.txt", "NB9.txt", "ModStern3.txt"):
        raw_txt = (walnut_exports_dir / fname).read_text(encoding="utf-8")
        d_rt = parse_walnut(raw_txt)
        lib_name = fname[:-4]
        roundtrip_summary[lib_name] = {"q": d_rt.q, "states": d_rt.n_states}
        (walnut_word_dir / fname).write_text(raw_txt, encoding="utf-8")
        (OUT_AUTOMATA_DIR / f"export_{fname}").write_text(raw_txt, encoding="utf-8")

    auto_spec_map = {nm: txt for nm, txt, _ in AUTO_SPECS}
    for lib_name, spec_key in [("MODSTERN2", "ModStern2"), ("DEPTH2BIN", "Depth2Bin")]:
        sp = parse_meta_auto(auto_spec_map[spec_key])
        d_comp, st_comp = compile_meta_auto(sp, verify_length=4096)
        assert st_comp["mismatches"] == 0, f"Mismatch compiling {spec_key}"
        automata[lib_name] = (d_comp, f"msd_{d_comp.q}")

    # 2. Paper C Theorem 6: ROW16, X16, ROW16B4, ROW21, X21, ROW21B4
    row16 = build_base4_balanced_dfao("ROW16", 0, 0, (1, 1), (1, 0))
    seq16 = [0] * 4096
    seq16[0], seq16[1] = 0, 1
    seq16[2], seq16[3] = seq16[0], 1 - seq16[0]
    for n in range(1, 1024):
        fv = seq16[2 * n + seq16[n]]
        gv = seq16[n]
        seq16[4 * n], seq16[4 * n + 1] = fv, 1 - fv
        seq16[4 * n + 2], seq16[4 * n + 3] = gv, 1 - gv
    assert row16.eval_prefix(4096) == seq16
    automata["ROW16"] = (row16, "msd_2")

    sigma16 = [[0, 1, 2, 3], [3, 0, 1, 2], [1, 2, 0, 1], [2, 3, 3, 0]]
    tau16 = [0, 1, 0, 1]
    x16 = build_s4_morphism_dfao(sigma16, [0, 1, 2, 3])
    row16_b4 = build_s4_morphism_dfao(sigma16, tau16)
    wx16 = eval_morphism_word(sigma16, 0, 6)
    assert x16.eval_prefix(4096) == wx16[:4096]
    assert row16_b4.eval_prefix(4096) == seq16
    automata["X16"] = (x16, "msd_4")
    automata["ROW16B4"] = (row16_b4, "msd_4")

    row21 = build_base4_balanced_dfao("ROW21", 1, 0, (1, 1), (1, 0))
    seq21 = [0] * 4096
    seq21[0], seq21[1] = 0, 1
    seq21[2], seq21[3] = seq21[0], 1 - seq21[0]
    for n in range(1, 1024):
        fv = seq21[2 * n + 1 - seq21[n]]
        gv = seq21[n]
        seq21[4 * n], seq21[4 * n + 1] = fv, 1 - fv
        seq21[4 * n + 2], seq21[4 * n + 3] = gv, 1 - gv
    assert row21.eval_prefix(4096) == seq21
    automata["ROW21"] = (row21, "msd_2")

    sigma21 = [[0, 1, 2, 3], [4, 1, 3, 4], [1, 2, 2, 3], [3, 4, 1, 2], [2, 3, 4, 1]]
    tau21 = [0, 1, 0, 1, 0]
    x21 = build_s4_morphism_dfao(sigma21, [0, 1, 2, 3, 4])
    row21_b4 = build_s4_morphism_dfao(sigma21, tau21)
    wx21 = eval_morphism_word(sigma21, 0, 6)
    assert x21.eval_prefix(4096) == wx21[:4096]
    assert row21_b4.eval_prefix(4096) == seq21
    automata["X21"] = (x21, "msd_4")
    automata["ROW21B4"] = (row21_b4, "msd_4")

    # 3. Paper C Theorem 3 Part 2: a_2 mod 2 == 4-state 2-uniform morphism MORPH2A
    a2par = parse_walnut((walnut_word_dir / "ST2M2.txt").read_text(encoding="utf-8"))
    morph2a = DFAO(
        q=2,
        n_states=4,
        init_state=0,
        transitions=[[0, 1], [2, 3], [1, 2], [3, 3]],
        outputs=[0, 1, 1, 0],
    )
    assert morph2a.eval_prefix(4096) == a2par.eval_prefix(4096)
    automata["MORPH2A"] = (morph2a, "msd_2")

    # 4. Paper C Theorem 4: PELL3 (m=3, P=2, Q=-1, d=1) and DEGFIB6D3 (m=6, P=1, Q=-1, d=3)
    pell3 = build_lucas_dfao(3, 2, -1, 1)
    assert pell3.n_states == 9
    assert pell3.eval_prefix(6561) == gen_lucas_ap_seq(3, 2, -1, 1, 6561)
    automata["PELL3"] = (pell3, "msd_3")

    degfib = build_lucas_dfao(6, 1, -1, 3)
    assert degfib.n_states == 4
    assert degfib.eval_prefix(4096) == gen_lucas_ap_seq(6, 1, -1, 3, 4096)
    automata["DEGFIB6D3"] = (degfib, "msd_6")

    summary_auto = {}
    for name, (dfao, base_str) in automata.items():
        wtxt = export_walnut(dfao, name=name)
        assert wtxt.startswith(base_str)
        (OUT_AUTOMATA_DIR / f"{name}.txt").write_text(wtxt, encoding="utf-8")
        (walnut_word_dir / f"{name}.txt").write_text(wtxt, encoding="utf-8")
        summary_auto[name] = {"base": base_str, "states": dfao.n_states, "outputs": sorted(set(dfao.outputs))}

    # 5. Write Walnut Command Scripts
    pd_lines = [
        "# Paper D Round-Trip Verification of metaseq/examples/walnut_exports/ & Suite 1",
        'eval M1_periodic "?msd_2 Ep (p >= 1) & En0 Am (m >= n0) => M1[m] = M1[m+p]":',
        'eval M1_eq_factors "?msd_2 Ai Aj M1[i] = M1[j]":',
        'eval M1_bal "?msd_2 An (M1[2*n] + M1[2*n+1] = 1)":',
        'eval M1_bal_explicit "?msd_2 An ((M1[2*n]=@0 & M1[2*n+1]=@1) | (M1[2*n]=@1 & M1[2*n+1]=@0))":',
        "",
        'eval M2_periodic "?msd_2 Ep (p >= 1) & En0 Am (m >= n0) => M2[m] = M2[m+p]":',
        'eval M2_eq_factors "?msd_2 Ai Aj M2[i] = M2[j]":',
        'eval M2_bal "?msd_2 An (M2[2*n] + M2[2*n+1] = 1)":',
        'eval M2_bal_explicit "?msd_2 An ((M2[2*n]=@0 & M2[2*n+1]=@1) | (M2[2*n]=@1 & M2[2*n+1]=@0))":',
        "",
        '[strategy * BRZ-CCLS]eval NB9_periodic "?msd_2 Ep (p >= 1) & En0 Am (m >= n0) => NB9[m] = NB9[m+p]":',
        'eval NB9_eq_factors "?msd_2 Ai Aj NB9[i] = NB9[j]":',
        'eval NB9_not_bal "?msd_2 An ((NB9[2*n]=@0 & NB9[2*n+1]=@1) | (NB9[2*n]=@1 & NB9[2*n+1]=@0))":',
        "",
        "# ModStern3 (15 MSB states, 984 LSB kernel states): verify defining recurrence, non-constancy,",
        "# and structural freezing + pow2-nonzero certificate (which implies non-ultimate-periodicity in Lean 4!)",
        'reg is_pow2 msd_2 "0*10*":',
        'eval ModStern3_eq_factors "?msd_2 Ai Aj ModStern3[i] = ModStern3[j]":',
        'eval modstern3_rec "?msd_2 ModStern3[0]=@0 & ModStern3[1]=@1 & (An (n >= 1) => (ModStern3[2*n]=ModStern3[n] & ((ModStern3[n]=@0 => ModStern3[2*n+1]=@0) & (ModStern3[n]=@1 => ((ModStern3[n+1]=@0 => ModStern3[2*n+1]=@1) & (ModStern3[n+1]=@1 => ModStern3[2*n+1]=@2) & (ModStern3[n+1]=@2 => ModStern3[2*n+1]=@0))) & (ModStern3[n]=@2 => ((ModStern3[n+2]=@0 => ModStern3[2*n+1]=@2) & (ModStern3[n+2]=@1 => ModStern3[2*n+1]=@0) & (ModStern3[n+2]=@2 => ModStern3[2*n+1]=@1))))))":',
        'eval modstern3_pow2_one "?msd_2 An ($is_pow2(n) => ModStern3[n]=@1)":',
        'eval modstern3_freeze "?msd_2 An ((n >= 1 & ModStern3[n]=@0) => (ModStern3[2*n]=@0 & ModStern3[2*n+1]=@0))":',
        'eval modstern3_has_zero "?msd_2 En (n >= 1 & ModStern3[n]=@0)":',
        "",
        'eval modstern2_rec "?msd_2 MODSTERN2[0]=@0 & MODSTERN2[1]=@1 & (An (n >= 1) => (MODSTERN2[2*n]=MODSTERN2[n] & ((MODSTERN2[n]=@0 => MODSTERN2[2*n+1]=@0) & (MODSTERN2[n]=@1 => MODSTERN2[2*n+1]!=MODSTERN2[n+1]))))":',
        '[strategy * BRZ-CCLS]eval modstern2_periodic "?msd_2 Ep (p >= 1) & En0 Am (m >= n0) => MODSTERN2[m] = MODSTERN2[m+p]":',
        'eval depth2bin_rec "?msd_2 DEPTH2BIN[0]=@0 & DEPTH2BIN[1]=@1 & DEPTH2BIN[2]=@1 & DEPTH2BIN[3]=@0 & DEPTH2BIN[4]=@1 & DEPTH2BIN[5]=@0 & '
        '(An (n >= 3) => ('
        '(((DEPTH2BIN[n-2]=@0 & DEPTH2BIN[n-1]=@0) => DEPTH2BIN[2*n]=DEPTH2BIN[n]) & '
        '((DEPTH2BIN[n-2]=@0 & DEPTH2BIN[n-1]=@1) => DEPTH2BIN[2*n]=DEPTH2BIN[n-1]) & '
        '(DEPTH2BIN[n-2]=@1 => DEPTH2BIN[2*n]=DEPTH2BIN[n-1])) & '
        '(((DEPTH2BIN[n-1]=@0 & DEPTH2BIN[n]=@0) => DEPTH2BIN[2*n+1]!=DEPTH2BIN[n]) & '
        '((DEPTH2BIN[n-1]=@0 & DEPTH2BIN[n]=@1) => DEPTH2BIN[2*n+1]!=DEPTH2BIN[n+1]) & '
        '(DEPTH2BIN[n-1]=@1 => DEPTH2BIN[2*n+1]!=DEPTH2BIN[n+1]))'
        '))":',
        '[strategy * BRZ-CCLS]eval depth2bin_periodic "?msd_2 Ep (p >= 1) & En0 Am (m >= n0) => DEPTH2BIN[m] = DEPTH2BIN[m+p]":',
        "exit;",
    ]

    pc_fast = [
        "# Paper C Fast First-Order Verification Suite (Theorems 3, 4, 5, 6)",
        "# 1. Theorem 5 Part 1: Exact dyadic-shell ruler first-difference identity (eq:diff_24_25)",
        'reg pow2m1_not3 msd_2 "0*1(111)*|0*11(111)*":',
        'eval thm5_diff_24 "?msd_2 An (((ROW24[n+1] != ROW24[n]) <=> (M2[n+1] != M2[n])) <=> ~$pow2m1_not3(n))":',
        'eval thm5_diff_25 "?msd_2 An (((ROW25[n+1] != ROW25[n]) <=> (ROW19[n+1] != ROW19[n])) <=> ~$pow2m1_not3(n))":',
        "",
        "# 2. Theorem 6 Parts 1 & 2: S4 families ROW16 and ROW21 recurrences, balance, and sharp mod-4 sync at 15 vs 14",
    ]
    pc_fast.extend(gen_base4_family_evals("ROW16", "h0", "n"))
    pc_fast.extend(gen_base4_family_evals("ROW21", "h1", "n"))
    pc_fast.extend([
        '[strategy * BRZ-CCLS]def x16_eq15 "?msd_4 Ak (k < 15) => X16[i+k] = X16[j+k]":',
        'eval thm6_x16_sync15 "?msd_4 Ai Aj ($x16_eq15(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        '[strategy * BRZ-CCLS]def x16_eq14 "?msd_4 Ak (k < 14) => X16[i+k] = X16[j+k]":',
        'eval thm6_x16_sync14 "?msd_4 Ai Aj ($x16_eq14(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        '[strategy * BRZ-CCLS]def r16_eq15 "?msd_4 Ak (k < 15) => ROW16B4[i+k] = ROW16B4[j+k]":',
        'eval thm6_a16_sync15 "?msd_4 Ai Aj ($r16_eq15(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        '[strategy * BRZ-CCLS]def r16_eq14 "?msd_4 Ak (k < 14) => ROW16B4[i+k] = ROW16B4[j+k]":',
        'eval thm6_a16_sync14 "?msd_4 Ai Aj ($r16_eq14(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        "",
        '[strategy * BRZ-CCLS]def x21_eq15 "?msd_4 Ak (k < 15) => X21[i+k] = X21[j+k]":',
        'eval thm6_x21_sync15 "?msd_4 Ai Aj ($x21_eq15(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        '[strategy * BRZ-CCLS]def x21_eq14 "?msd_4 Ak (k < 14) => X21[i+k] = X21[j+k]":',
        'eval thm6_x21_sync14 "?msd_4 Ai Aj ($x21_eq14(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        '[strategy * BRZ-CCLS]def r21_eq15 "?msd_4 Ak (k < 15) => ROW21B4[i+k] = ROW21B4[j+k]":',
        'eval thm6_a21_sync15 "?msd_4 Ai Aj ($r21_eq15(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        '[strategy * BRZ-CCLS]def r21_eq14 "?msd_4 Ak (k < 14) => ROW21B4[i+k] = ROW21B4[j+k]":',
        'eval thm6_a21_sync14 "?msd_4 Ai Aj ($r21_eq14(i,j) => (Et (j = i + 4*t | i = j + 4*t)))":',
        "",
        "# 3. Theorem 3 Part 2: a_2 mod 2 == 4-state 2-uniform morphism coding MORPH2A",
        'eval thm3_a2_morph_eq "?msd_2 An (ST2M2[n] = MORPH2A[n])":',
        "",
        "# 4. Theorem 4: Generalized Lucas Pell m=3 (PELL3) & Degenerate Fib m=6 d=3 (DEGFIB6D3)",
        'eval thm4_pell3_rec "?msd_3 (PELL3[0]=@0 & PELL3[1]=@1 & PELL3[2]=@2) & '
        '(An ((PELL3[3*n]=@0 & PELL3[3*n+1]=@1 & PELL3[3*n+2]=@2) | (PELL3[3*n]=@1 & PELL3[3*n+1]=@2 & PELL3[3*n+2]=@0) | (PELL3[3*n]=@2 & PELL3[3*n+1]=@0 & PELL3[3*n+2]=@1))) & '
        '(An (PELL3[n]=@0 => ((PELL3[3*n]=@0 => PELL3[9*n]=@0) & (PELL3[3*n]=@1 => PELL3[9*n]=@2) & (PELL3[3*n]=@2 => PELL3[9*n]=@1))) & '
        '(PELL3[n]=@1 => ((PELL3[3*n+1]=@0 => PELL3[9*n]=@2) & (PELL3[3*n+1]=@1 => PELL3[9*n]=@1) & (PELL3[3*n+1]=@2 => PELL3[9*n]=@0))) & '
        '(PELL3[n]=@2 => ((PELL3[3*n+2]=@0 => PELL3[9*n]=@1) & (PELL3[3*n+2]=@1 => PELL3[9*n]=@0) & (PELL3[3*n+2]=@2 => PELL3[9*n]=@2))))":',
        '[strategy * BRZ-CCLS]eval thm4_pell3_aperiodic "?msd_3 Ep En0 ((p >= 1) & (Am ((m >= n0) => (PELL3[m] = PELL3[m+p]))))":',
        "",
        'eval thm4_degfib_rec "?msd_6 (DEGFIB6D3[0]=@0 & DEGFIB6D3[1]=@3 & DEGFIB6D3[2]=@0 & DEGFIB6D3[3]=@3 & DEGFIB6D3[4]=@0 & DEGFIB6D3[5]=@3) & '
        '(An ((DEGFIB6D3[6*n]=@0 & DEGFIB6D3[6*n+1]=@3 & DEGFIB6D3[6*n+2]=@0 & DEGFIB6D3[6*n+3]=@3 & DEGFIB6D3[6*n+4]=@0 & DEGFIB6D3[6*n+5]=@3) | '
        '(DEGFIB6D3[6*n]=@3 & DEGFIB6D3[6*n+1]=@0 & DEGFIB6D3[6*n+2]=@3 & DEGFIB6D3[6*n+3]=@0 & DEGFIB6D3[6*n+4]=@3 & DEGFIB6D3[6*n+5]=@0))) & '
        '(An (DEGFIB6D3[n]=@0 => DEGFIB6D3[36*n]=DEGFIB6D3[6*n]) & (DEGFIB6D3[n]=@3 => DEGFIB6D3[36*n]=DEGFIB6D3[6*n+3]))":',
        '[strategy * BRZ-CCLS]eval thm4_degfib_aperiodic "?msd_6 Ep En0 ((p >= 1) & (Am ((m >= n0) => (DEGFIB6D3[m] = DEGFIB6D3[m+p]))))":',
        "exit;",
    ])

    pc_comp = [
        "# Paper C Complexity Linear Representation Generator (Theorem 5 a24/a25, Theorem 6 a16/a21)",
    ]
    for cname, aut in [("a16", "ROW16"), ("a21", "ROW21"), ("a24", "ROW24"), ("a25", "ROW25")]:
        pc_comp.extend([
            f'[strategy * BRZ-CCLS]def {cname}_eq "?msd_2 Ak (k < n) => {aut}[i+k] = {aut}[j+k]":',
            f'[strategy * BRZ-CCLS]def {cname}_rs "?msd_2 Ej ${cname}_eq(i,j,n) & {aut}[i+n] != {aut}[j+n]":',
            f'[strategy * BRZ-CCLS]def {cname}_rs_first "?msd_2 ${cname}_rs(i,n) & (Aj (j < i) => ~${cname}_eq(i,j,n))":',
            f'def {cname}_slope n "?msd_2 (n >= 1) & ${cname}_rs_first(i,n)":',
            "",
        ])
    pc_comp.append("exit;")

    # Also include metaseq/examples/walnut_exports/queries.txt check script
    exported_queries = (walnut_exports_dir / "queries.txt").read_text(encoding="utf-8")
    scripts = {
        "verify_paper_d.txt": "\n".join(pd_lines) + "\n",
        "verify_paper_d_queries.txt": exported_queries + "\nexit;\n",
        "verify_paper_c_fast.txt": "\n".join(pc_fast) + "\n",
        "verify_paper_c_complexity.txt": "\n".join(pc_comp) + "\n",
    }
    for sname, body in scripts.items():
        (OUT_COMMANDS_DIR / sname).write_text(body, encoding="utf-8")
        (walnut_cmd_dir / sname).write_text(body, encoding="utf-8")

    print(json.dumps({"roundtrip_exports": roundtrip_summary, "new_automata": summary_auto}, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
