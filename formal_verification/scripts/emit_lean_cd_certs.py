"""
Audit Paper C and Paper D (plus static LaTeX checks across Papers A, B, C, D)
and emit exact multi-block Q(sqrt(D)) JSR polytope certificates for ALL 8
Suite 3 benchmark instances in Paper D Table 4 (plus rho_ab(a_2 mod 2) from Paper C).

Outputs:
  - formal_verification/latex_audit_findings.json (unified across Papers A-D)
  - formal_verification/lean4/MetaSeqFormal/PolytopeCertsCD.lean
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "metaseq"))
sys.path.insert(0, str(ROOT / "experiments" / "D_compiler_benchmarks"))
sys.path.insert(0, str(ROOT / "experiments" / "C_abelian_and_lucas"))

from metaseq import (
    certify_jsr_polytope,
    compile_meta_regular,
    discover_linear_rep_from_prefix,
    parse_meta_regular,
)
from metaseq.jsr import QExt, _mat_mul_frac, invert_matrix_frac
from run_benchmarks import REGULAR_SPECS
from verify_latex import verify_paper
from exp1_abelian_dichotomy import exact_m2m_parikh_count, closed_form_full_m2m, sliding_abelian_complexity

OUT_LEAN = ROOT / "formal_verification" / "lean4" / "MetaSeqFormal" / "PolytopeCertsCD.lean"
AUDIT_JSON = ROOT / "formal_verification" / "latex_audit_findings.json"


def invert_qext_matrix(M: list[list[QExt]], D: int) -> list[list[QExt]]:
    n = len(M)
    aug = [
        [M[i][j] for j in range(n)] + [QExt(1 if i == j else 0, 0, D) for j in range(n)]
        for i in range(n)
    ]
    for c in range(n):
        piv = next((r for r in range(c, n) if aug[r][c] != 0), None)
        if piv is None:
            raise ValueError("Singular matrix over Q(sqrt(D))")
        aug[c], aug[piv] = aug[piv], aug[c]
        inv = QExt(1, 0, D) / aug[c][c]
        aug[c] = [x * inv for x in aug[c]]
        for r in range(n):
            if r != c and aug[r][c] != 0:
                fac = aug[r][c]
                aug[r] = [aug[r][j] - fac * aug[c][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def find_full_rank_vertex_subset(verts: list[list[QExt]], dim: int, D: int) -> tuple[list[int], list[list[QExt]]]:
    """Select `dim` linearly independent vertices over Q(sqrt(D)) and return (indices, V_sub^{-1})."""
    K = len(verts)
    # Column-wise Gaussian elimination on [verts[0]^T, ..., verts[K-1]^T] to pick pivot columns
    mat = [[verts[c][r] for c in range(K)] for r in range(dim)]
    piv_cols: list[int] = []
    row = 0
    for c in range(K):
        if row >= dim:
            break
        piv = next((r for r in range(row, dim) if mat[r][c] != 0), None)
        if piv is None:
            continue
        mat[row], mat[piv] = mat[piv], mat[row]
        inv = QExt(1, 0, D) / mat[row][c]
        mat[row] = [x * inv for x in mat[row]]
        for r in range(dim):
            if r != row and mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [mat[r][cc] - fac * mat[row][cc] for cc in range(K)]
        piv_cols.append(c)
        row += 1
    assert len(piv_cols) == dim, f"Vertices only have rank {len(piv_cols)} < {dim}"
    v_sub = [verts[i] for i in piv_cols]
    v_sub_inv = invert_qext_matrix(v_sub, D)
    # Double check V_sub * V_sub_inv == I_{dim}
    for i in range(dim):
        for j in range(dim):
            s = sum((v_sub[i][k] * v_sub_inv[k][j] for k in range(dim)), QExt(0, 0, D))
            assert s == QExt(1 if i == j else 0, 0, D)
    return piv_cols, v_sub_inv


def transpose_frac(A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def lean_qrat(q: Fraction) -> str:
    return f"{{ num := {q.numerator}, den := {q.denominator} }}"


def lean_qsqrt(x: QExt) -> str:
    return f"⟨{lean_qrat(x.a)}, {lean_qrat(x.b)}⟩"


def lean_qrat_mat(mat: list[list[Fraction]], indent: str = "  ") -> str:
    rows = ",\n".join(indent + "  [" + ", ".join(lean_qrat(x) for x in row) + "]" for row in mat)
    return "[\n" + rows + "\n" + indent + "]"


def lean_qsqrt_mat(mat: list[list[QExt]], indent: str = "  ") -> str:
    rows = ",\n".join(indent + "  [" + ", ".join(lean_qsqrt(x) for x in row) + "]" for row in mat)
    return "[\n" + rows + "\n" + indent + "]"


def lean_qsqrt_vec(vec: list[QExt]) -> str:
    return "[" + ", ".join(lean_qsqrt(x) for x in vec) + "]"


def build_cert_bundle(lean_name: str, matrices_msb: list[list[list[Fraction]]], max_smp_len: int) -> tuple[dict, str]:
    """
    Certify exact JSR on column-action matrices M_r = matrices_msb[r]^T
    (matching Paper B Appendix A and Paper D Section 5 convention).
    Note: certify_jsr_polytope takes matrices and multiplies M_u * v in word order!
    Let's check metaseq/jsr.py: enum_u does curM * block_matrices[r] (left-to-right!),
    which matches wordProdQRatLeft B0 B1 w!
    """
    cert = certify_jsr_polytope(matrices_msb, max_smp_len=max_smp_len)
    assert cert.verified, f"{lean_name} JSR certification failed!"

    d_full = cert.d
    D = cert.dominant_D
    L = cert.dominant_L
    P = cert.P
    P_inv = invert_matrix_frac(P)

    words = []
    for mask in range(1 << L):
        words.append("".join("1" if (mask >> (L - 1 - b)) & 1 else "0" for b in range(L)))

    blocks_data = []
    offset = 0
    for bc in cert.block_certs:
        piv_idx, v_sub_inv = find_full_rank_vertex_subset(bc.vertices, bc.dim, D)
        w_list = []
        for w in words:
            w_rows = [bc.witnesses[(w, j)] for j in range(len(bc.vertices))]
            w_list.append(w_rows)
        blocks_data.append({
            "offset": offset,
            "dim": bc.dim,
            "K": len(bc.vertices),
            "B0": bc.block_matrices[0],
            "B1": bc.block_matrices[1],
            "verts": bc.vertices,
            "pivIndices": piv_idx,
            "vSubInv": v_sub_inv,
            "witnesses": w_list,
        })
        offset += bc.dim
    assert offset == d_full

    meta = {
        "lean_name": lean_name,
        "dim": d_full,
        "block_dims": [b["dim"] for b in blocks_data],
        "L": L,
        "D": D,
        "smp": cert.dominant_smp_word,
        "rate": round(cert.dominant_rate_float, 6),
        "vertices": [b["K"] for b in blocks_data],
        "total_inclusions": sum(len(words) * b["K"] for b in blocks_data),
    }
    return {
        "lean_name": lean_name,
        "D": D,
        "dimFull": d_full,
        "L": L,
        "lam": cert.dominant_lam_L,
        "M0": cert.matrices[0],
        "M1": cert.matrices[1],
        "P": P,
        "P_inv": P_inv,
        "words": words,
        "blocks": blocks_data,
    }, json.dumps(meta)


def emit_polytope_certs_cd_lean(entries: list[dict]) -> None:
    lines = [
        "import MetaSeqFormal.Basic",
        "",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 20000000",
        "",
        "/-!",
        "Auto-generated exact Q(sqrt(D)) multi-block JSR polytope certificates for ALL 8",
        "Suite 3 benchmark instances of Paper D (Table 4) plus Paper C Theorem 3 (rho_ab(a_2 mod 2)).",
        "Zero floating-point numbers: ready for pure Lean 4 kernel `decide` certification.",
        "-/",
        "",
        "namespace MetaSeqFormal.PolytopeCertsCD",
        "",
        "open MetaSeqFormal",
        "",
        "structure BlockPolytopeData (D : Int) where",
        "  offset : Nat",
        "  dim : Nat",
        "  K : Nat",
        "  B0 : List (List QRat)",
        "  B1 : List (List QRat)",
        "  verts : List (List (QSqrt D))",
        "  pivIndices : List Nat",
        "  vSubInv : List (List (QSqrt D))",
        "  witnesses : List (List (List (QSqrt D)))",
        "  deriving Repr",
        "",
        "structure MultiBlockJSRData (D : Int) where",
        "  dimFull : Nat",
        "  L : Nat",
        "  lam : QSqrt D",
        "  M0 : List (List QRat)",
        "  M1 : List (List QRat)",
        "  P : List (List QRat)",
        "  PInv : List (List QRat)",
        "  words : List (List (Fin 2))",
        "  blocks : List (BlockPolytopeData D)",
        "  deriving Repr",
        "",
    ]

    for e in entries:
        cname = e["lean_name"]
        D = e["D"]
        bnames = []
        for bi, blk in enumerate(e["blocks"]):
            bname = f"{cname}_blk{bi}"
            lines.append(f"private def {bname} : BlockPolytopeData {D} where")
            lines.append(f"  offset := {blk['offset']}")
            lines.append(f"  dim := {blk['dim']}")
            lines.append(f"  K := {blk['K']}")
            lines.append(f"  B0 := {lean_qrat_mat(blk['B0'], '  ')}")
            lines.append(f"  B1 := {lean_qrat_mat(blk['B1'], '  ')}")
            lines.append("  verts := [\n" + ",\n".join("    " + lean_qsqrt_vec(v) for v in blk["verts"]) + "\n  ]")
            lines.append("  pivIndices := [" + ", ".join(str(x) for x in blk["pivIndices"]) + "]")
            lines.append(f"  vSubInv := {lean_qsqrt_mat(blk['vSubInv'], '  ')}")
            wblocks = []
            for w_rows in blk["witnesses"]:
                rstrs = ",\n".join("      " + lean_qsqrt_vec(row) for row in w_rows)
                wblocks.append("    [\n" + rstrs + "\n    ]")
            lines.append("  witnesses := [\n" + ",\n".join(wblocks) + "\n  ]")
            lines.append("")
            bnames.append(bname)

        lines.append(f"def {cname} : MultiBlockJSRData {D} where")
        lines.append(f"  dimFull := {e['dimFull']}")
        lines.append(f"  L := {e['L']}")
        lines.append(f"  lam := {lean_qsqrt(e['lam'])}")
        lines.append(f"  M0 := {lean_qrat_mat(e['M0'], '  ')}")
        lines.append(f"  M1 := {lean_qrat_mat(e['M1'], '  ')}")
        lines.append(f"  P := {lean_qrat_mat(e['P'], '  ')}")
        lines.append(f"  PInv := {lean_qrat_mat(e['P_inv'], '  ')}")
        wlist = ", ".join("[" + ", ".join("0" if ch == "0" else "1" for ch in w) + "]" for w in e["words"])
        lines.append(f"  words := [{wlist}]")
        lines.append("  blocks := [" + ", ".join(bnames) + "]")
        lines.append("")

    lines.append("end MetaSeqFormal.PolytopeCertsCD")
    OUT_LEAN.parent.mkdir(parents=True, exist_ok=True)
    OUT_LEAN.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"[ok] Emitted {OUT_LEAN}")


def audit_all_latex_and_tables() -> dict:
    # 1. Static LaTeX checks on merged AB and standalone C, D
    for pname in ("Paper_AB", "Paper_C", "Paper_D"):
        verify_paper(ROOT / pname)

    # 2. Verify Paper C Table 1 (m=2..8 Parikh counts)
    expected_tab1_diag = {2: 3, 3: 7, 4: 17, 5: 31, 6: 55, 7: 85, 8: 113}
    for m, exp_v in expected_tab1_diag.items():
        got = exact_m2m_parikh_count(m, m)
        assert got == exp_v, f"Paper C Table 1 mismatch at m={m}: {got} vs {exp_v}"
        if m != 8:
            assert got == closed_form_full_m2m(m, m)

    paper_ab_tex = (ROOT / "Paper_AB" / "main.tex").read_text(encoding="utf-8")
    paper_c_tex = (ROOT / "Paper_C" / "main.tex").read_text(encoding="utf-8")
    paper_d_tex = (ROOT / "Paper_D" / "main.tex").read_text(encoding="utf-8")
    walnut_py = (ROOT / "metaseq" / "metaseq" / "walnut.py").read_text(encoding="utf-8")
    queries_txt = (ROOT / "metaseq" / "examples" / "walnut_exports" / "queries.txt").read_text(encoding="utf-8")

    # Assert ALL previously audited issues are resolved in source manuscripts / metaseq!
    assert "-3/2 & -3/2 & 9/2 & -1 & 1/2" in paper_ab_tex
    assert "Z(1) = (1, 4, 10, 13, 13)^T" in paper_ab_tex
    assert "Wait:" not in paper_c_tex and "wait:" not in paper_c_tex
    assert "$|\\RS_{a_{21}}(2^k)| = 12$ for all $k \\Ge 4$ (with $p_{a_{21}}(16) = 164$), and for all $k \\Ge 5$:" in paper_c_tex
    assert "interior difference factors lift $2$-to-$1$" in paper_c_tex
    assert "\\texttt{TernaryCarry} & $(3, 0, 3)$ & $(2, 2)$" in paper_d_tex
    assert "\\sum_i \\Delta_i(8 - c_i) = 5" in paper_c_tex
    assert "\\tau(c, e) := (c F_e - F_{e+2}) \\bmod 8" in paper_c_tex
    assert "113" in paper_c_tex and "121" in paper_c_tex and "129" in paper_c_tex
    assert "\\mathcal{L}_2 := \\{\\mathsf{01}, \\mathsf{12}, \\mathsf{23}, \\mathsf{31}, \\mathsf{32}, \\mathsf{33}\\}" in paper_c_tex
    assert "P^{-1} M_0 P" in paper_c_tex
    assert "D(t, d)" in paper_c_tex
    assert "-Q d y'" in paper_c_tex
    assert "[strategy * BRZ-CCLS]" in walnut_py
    assert "ModStern3_periodic_bounded" in queries_txt

    audit_data = {
        "open_findings_count": 0,
        "paper_a_findings": [],
        "paper_b_findings": [],
        "paper_c_findings": [],
        "paper_d_findings": [],
        "resolved_findings": [
            {
                "id": "PB-1",
                "location": "Paper_B/main.tex line 617 (eq:v1_mats row 4 of A_0^(V1))",
                "status": "fixed_in_manuscript",
                "fix": "Corrected printed row [-1, -1, 4, -1, 0] to exact [-3/2, -3/2, 9/2, -1, 1/2].",
            },
            {
                "id": "PB-2",
                "location": "Paper_B/main.tex line 637 (proof of Theorem 8, Z(1))",
                "status": "fixed_in_manuscript",
                "fix": "Corrected Z(1) = (1, 4, 10, 13, 25)^T to exact (1, 4, 10, 13, 13)^T.",
            },
            {
                "id": "PC-1",
                "location": "Paper_C/main.tex lines 372-379 (thm:c16_21 Part 2, eq:p21_pow2)",
                "status": "fixed_in_manuscript",
                "fix": "Clarified |RS_{a21}(2^k)| = 12 for k >= 4 (with p_{a21}(16) = 164) and eq:p21_pow2 valid for all k >= 5.",
            },
            {
                "id": "PC-2",
                "location": "Paper_C/main.tex lines 327 & 358 (prose around thm:c24_25)",
                "status": "fixed_in_manuscript",
                "fix": "Clarified 2-to-1 lifting on M2/a19 vs shell-parity-pinned 1-to-1 boundary lifting on a24/a25.",
            },
            {
                "id": "PC-3",
                "location": "Paper_C/main.tex lines 170, 176, 178, 227, 387",
                "status": "fixed_in_manuscript",
                "fix": "Replaced all 5 informal inline working remarks with polished mathematical prose.",
            },
            {
                "id": "PC-4",
                "location": "Paper_C/main.tex line 386 (proof of thm:c16_21 Part 2)",
                "status": "fixed_in_manuscript",
                "fix": "Corrected weighted jump sum 1 -> 5, offset sign -(-1)^k*2, and delta p = 12*4q + 5q + (-1)^k*2 = (53/4)*2^k + (-1)^k*2.",
            },
            {
                "id": "PD-1",
                "location": "Paper_D/main.tex line 165 (Table 2, TernaryCarry row)",
                "status": "fixed_in_manuscript",
                "fix": "Corrected (M, N) = (1, 1) to exact (2, 2).",
            },
            {
                "id": "PD-2",
                "location": "metaseq/metaseq/walnut.py & metaseq/examples/walnut_exports/queries.txt",
                "status": "fixed_in_metaseq",
                "fix": "Added [strategy * BRZ-CCLS] to exported periodicity predicates and bounded periodicity handling when exact LSB kernel > 256 states.",
            },
            {
                "id": "PC-5",
                "location": "Paper_C/main.tex (Theorem 1(3), Remark 2, Table 1)",
                "status": "fixed_in_manuscript",
                "fix": "Replaced incorrect uniform Delta_8(c*8^e) = {0,1,2,4,6,7} claim with exact coset-shift law tau(c, e) + {0,1,2,3,5,7} and three-level split {113, 121, 129}; completed m=11, 12 rows of Table 1.",
            },
            {
                "id": "PC-6",
                "location": "Paper_C/main.tex (Theorem 2(2), Table 2)",
                "status": "fixed_in_manuscript",
                "fix": "Replaced false prefix-density claim with 6-legal-pair inductive proof over {01,12,23,31,32,33}, fixed state labels, and gave explicit 5x5 matrices M_0, M_1 and unimodular P.",
            },
            {
                "id": "PC-7",
                "location": "Paper_C/main.tex (Theorem 1(2)-(3) proof, Remark 1, Theorem 2(2), Table 2 prose)",
                "status": "fixed_in_manuscript",
                "fix": "Replaced 2-representation antipodal shortcut with exact 4-representation modular-difference criterion D(t, d) = {t, m-t, d, m-d} mod m (formalized in PaperC.lean), unified Remark 1 m=11, 12 counts, and refined minor wording/notation.",
            },
            {
                "id": "PC-8",
                "location": "Paper_C/main.tex (Proof of Theorem 3(1), 2-step state reachability)",
                "status": "fixed_in_manuscript",
                "fix": "Corrected 2-step state reachability congruence dy' == gy to -Q dy' == gy (mod m) matching s(my' + x') = (dx', -Q dy')^T, and formalized lucas_two_step_state_eq in PaperC.lean.",
            },
        ],
    }
    AUDIT_JSON.write_text(json.dumps(audit_data, indent=2), encoding="utf-8")
    print(f"[audit] Saved unified A-D LaTeX audit findings to {AUDIT_JSON}")
    return audit_data


def main() -> int:
    audit_all_latex_and_tables()

    spec_map = {nm: txt for nm, txt in REGULAR_SPECS}
    targets = [
        ("a2ProtoFullCert", "a_2 (Proto)", 2),
        ("w03m2FullCert", "W03_m2", 2),
        ("b2FullCert", "b_2", 3),
        ("v1FullCert", "V1_TM_Stern", 4),
        ("b214FullCert", "B2_14", 2),
        ("m2Mul3FullCert", "M2_mul3_both", 4),
        ("m2AddC2FullCert", "M2_add_c2_2", 2),
    ]

    entries: list[dict] = []
    meta_list: list[dict] = []
    for lean_name, spec_name, smp_len in targets:
        sp = parse_meta_regular(spec_map[spec_name])
        rep, st = compile_meta_regular(sp, verify_length=4096)
        assert st["mismatches"] == 0
        entry, mstr = build_cert_bundle(lean_name, rep.matrices, smp_len)
        entries.append(entry)
        meta_list.append(json.loads(mstr))
        print(f"[PASS] Suite 3 {lean_name}: {mstr}")

    # 8th Suite 3 instance: Paper C Theorem 3 Part 2 rho_ab(a_2 mod 2)
    N_ab = 16384
    a2_mod2 = [0] * N_ab
    a2_mod2[1] = 1
    for n in range(1, N_ab // 2):
        a2_mod2[2 * n] = a2_mod2[n]
        a2_mod2[2 * n + 1] = (a2_mod2[n] + a2_mod2[n + (a2_mod2[n] & 1)]) & 1
    pref = [0] * (N_ab + 1)
    for i, v in enumerate(a2_mod2):
        pref[i + 1] = pref[i] + v
    ac_a2 = [1] + [
        max(pref[i + L] - pref[i] for i in range(N_ab - L + 1))
        - min(pref[i + L] - pref[i] for i in range(N_ab - L + 1))
        + 1
        for L in range(1, 513)
    ]
    rep_ab = discover_linear_rep_from_prefix(ac_a2, k=2, max_depth=8, window=32, max_rank=15)
    assert rep_ab is not None and rep_ab.d == 5
    entry_ab, mstr_ab = build_cert_bundle("rhoAbA2FullCert", rep_ab.matrices, max_smp_len=2)
    entries.append(entry_ab)
    meta_list.append(json.loads(mstr_ab))
    print(f"[PASS] Suite 3 rhoAbA2FullCert: {mstr_ab}")

    emit_polytope_certs_cd_lean(entries)
    cd_meta_path = ROOT / "formal_verification" / "scripts" / "suite3_cd_summary.json"
    cd_meta_path.write_text(json.dumps(meta_list, indent=2), encoding="utf-8")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
