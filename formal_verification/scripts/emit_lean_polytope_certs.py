"""
Direct LaTeX Parser & Exact Algebraic Polytope Witness Emitter for Paper B Appendix A.

Parses A_r^(b2), A_r^(V1), P_{b2}, P_{V1}, dominant blocks B_r^(b2), Q_r, B_r^(V1),
and extremal polytope vertex tables (Tables 3 and 4) directly from Paper_B/main.tex
(no hardcoded copies!), computes exact rational inverses and Q(sqrt(D)) simplex
convex-combination weights for all 64 + 160 inclusions, verifies 0 discrepancies,
and emits formal_verification/lean4/MetaSeqFormal/PolytopeCerts.lean.
"""

from __future__ import annotations

from fractions import Fraction
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "metaseq"))

from metaseq.jsr import QExt, _in_sym_polytope_exact, _mat_mul_frac, invert_matrix_frac

PAPER_B_TEX = ROOT / "Paper_AB" / "main.tex"
OUT_LEAN = ROOT / "formal_verification" / "lean4" / "MetaSeqFormal" / "PolytopeCerts.lean"


def parse_frac_token(tok: str) -> Fraction:
    s = tok.strip()
    if s.startswith("+"):
        s = s[1:].strip()
    m = re.fullmatch(r"([+-]?)\s*\\frac\{([^{}]+)\}\{([^{}]+)\}", s)
    if m:
        sgn = -1 if m.group(1) == "-" else 1
        return Fraction(sgn * int(m.group(2)), int(m.group(3)))
    if "/" in s:
        a, b = s.split("/", 1)
        return Fraction(int(a), int(b))
    return Fraction(int(s), 1)


def parse_pmatrix_after(tex: str, anchor: str) -> list[list[Fraction]]:
    idx = tex.find(anchor)
    if idx < 0:
        raise ValueError(f"Anchor not found in Paper_B/main.tex: {anchor}")
    m = re.search(r"\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}", tex[idx:], re.DOTALL)
    if not m:
        raise ValueError(f"No pmatrix after anchor: {anchor}")
    body = m.group(1).strip()
    rows = []
    for raw_row in re.split(r"\\\\", body):
        r = raw_row.strip()
        if not r:
            continue
        cols = [parse_frac_token(c) for c in r.split("&")]
        rows.append(cols)
    return rows


def parse_qsqrt_entry(cell: str, D: int) -> QExt:
    s = cell.strip().replace("$", "").strip()
    if s == "0":
        return QExt(0, 0, D)
    sq_pat = rf"\\sqrt\{{{D}\}}"
    if f"\\sqrt{{{D}}}" not in s:
        return QExt(parse_frac_token(s), 0, D)
    # Split terms around + or - (not inside braces)
    s_norm = s.replace(" ", "")
    # Find coeff before \sqrt{D}
    m_sq = re.search(rf"([+-]?(?:\\frac\{{[^{{}}]+\}}\{{[^{{}}]+\}}|\d+)?)" + sq_pat + r"$", s_norm)
    if not m_sq:
        raise ValueError(f"Cannot parse Q(sqrt({D})) cell: {cell}")
    sq_coeff_str = m_sq.group(1)
    prefix = s_norm[: m_sq.start()]
    a_val = parse_frac_token(prefix) if prefix else Fraction(0)
    if sq_coeff_str in ("", "+"):
        b_val = Fraction(1)
    elif sq_coeff_str == "-":
        b_val = Fraction(-1)
    else:
        b_val = parse_frac_token(sq_coeff_str)
    return QExt(a_val, b_val, D)


def parse_vertex_table(tex: str, label: str, D: int, expected_count: int) -> list[list[QExt]]:
    idx = tex.find(label)
    if idx < 0:
        raise ValueError(f"Table label not found: {label}")
    m = re.search(r"\\midrule(.*?)\\bottomrule", tex[idx:], re.DOTALL)
    if not m:
        raise ValueError(f"Could not extract table body for {label}")
    body = m.group(1).strip()
    verts: list[list[QExt]] = []
    for raw_line in body.splitlines():
        ln = raw_line.strip()
        if not ln:
            continue
        ln = re.sub(r"\\\\\s*$", "", ln)
        parts = [p.strip() for p in ln.split("&")]
        if len(parts) != 5:
            raise ValueError(f"Expected 5 columns in {label} row: {raw_line}")
        verts.append([parse_qsqrt_entry(c, D) for c in parts[1:]])
    if len(verts) != expected_count:
        raise ValueError(f"Expected {expected_count} vertices in {label}, got {len(verts)}")
    return verts


def transpose_frac(A: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    m = len(A[0])
    return [[A[j][i] for j in range(n)] for i in range(m)]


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
    K = len(verts)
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
    return piv_cols, v_sub_inv


def verify_and_collect_cert(
    name: str,
    M0: list[list[Fraction]],
    M1: list[list[Fraction]],
    P: list[list[Fraction]],
    B0: list[list[Fraction]],
    B1: list[list[Fraction]],
    verts: list[list[QExt]],
    lam: QExt,
    L: int,
    D: int,
    extra_check_block_fn,
) -> dict:
    d = len(M0)
    P_inv = invert_matrix_frac(P)
    ident = _mat_mul_frac(P, P_inv)
    for i in range(d):
        for j in range(d):
            assert ident[i][j] == Fraction(1 if i == j else 0)

    T0 = _mat_mul_frac(P_inv, _mat_mul_frac(M0, P))
    T1 = _mat_mul_frac(P_inv, _mat_mul_frac(M1, P))
    # Verify upper-left 4x4 diagonal block == B0, B1 and lower-left (4..d-1, 0..3) == 0
    for i in range(4):
        for j in range(4):
            assert T0[i][j] == B0[i][j], f"{name} B0 mismatch at ({i},{j}): {T0[i][j]} vs {B0[i][j]}"
            assert T1[i][j] == B1[i][j], f"{name} B1 mismatch at ({i},{j}): {T1[i][j]} vs {B1[i][j]}"
    for i in range(4, d):
        for j in range(4):
            assert T0[i][j] == 0 and T1[i][j] == 0, f"{name} non-zero lower block at ({i},{j})"
    extra_check_block_fn(T0, T1)

    # Enumerate all words u in {0, 1}^L and certify lambda^{-1} B_u v_j in conv(+/- verts)
    words = []
    for mask in range(1 << L):
        w = "".join("1" if (mask >> (L - 1 - b)) & 1 else "0" for b in range(L))
        M_u = [[Fraction(1 if i == j else 0) for j in range(4)] for i in range(4)]
        for ch in w:
            M_u = _mat_mul_frac(M_u, B0 if ch == "0" else B1)
        words.append((w, M_u))

    witnesses: list[list[list[QExt]]] = []  # [word_idx][vert_idx][coeff_idx]
    for w, M_u in words:
        w_rows = []
        for j, v in enumerate(verts):
            # target = lam^{-1} * M_u * v
            Mv = [sum((QExt(M_u[r][c], 0, D) * v[c] for c in range(4)), QExt(0, 0, D)) for r in range(4)]
            target = [x / lam for x in Mv]
            ok, sol = _in_sym_polytope_exact(target, verts, D)
            if not ok or sol is None:
                raise AssertionError(f"{name} polytope inclusion failed at word={w}, v_{j+1}")
            # Double check exact reconstruction & l1 <= 1
            for r in range(4):
                lhs = Mv[r]
                rhs = lam * sum((sol[i] * verts[i][r] for i in range(len(verts))), QExt(0, 0, D))
                assert lhs == rhs
            l1 = sum((c.abs() for c in sol), QExt(0, 0, D))
            assert l1 <= QExt(1, 0, D)
            w_rows.append(sol)
        witnesses.append(w_rows)

    piv_indices, v_sub_inv = find_full_rank_vertex_subset(verts, 4, D)
    print(f"[PASS] {name}: verified P in GL_{d}(Q), block upper-triangularization, full Q(sqrt({D})) rank, and all {len(words) * len(verts)} exact Q(sqrt({D})) inclusions!")
    return {
        "name": name,
        "D": D,
        "L": L,
        "lam": lam,
        "M0": M0,
        "M1": M1,
        "P": P,
        "P_inv": P_inv,
        "B0": B0,
        "B1": B1,
        "T0": T0,
        "T1": T1,
        "verts": verts,
        "pivIndices": piv_indices,
        "vSubInv": v_sub_inv,
        "words": [w for w, _ in words],
        "witnesses": witnesses,
    }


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


def emit_lean_file(b2: dict, v1: dict, Ps: list[list[Fraction]], Q0: list[list[Fraction]], Q1: list[list[Fraction]]) -> None:
    lines = [
        "import MetaSeqFormal.Basic",
        "",
        "/-!",
        "Auto-generated DIRECTLY from Paper_B/main.tex (Section 6 & Appendix A Tables 3–4).",
        "Zero floating-point numbers: every matrix entry and polytope coordinate is exact",
        "over Q or Q(sqrt(D)), ready for Lean 4 kernel `decide` certification.",
        "-/",
        "",
        "namespace MetaSeqFormal.PolytopeCerts",
        "",
        "open MetaSeqFormal",
        "",
        "structure PolytopeJSRData (D : Int) where",
        "  dimFull : Nat",
        "  L : Nat",
        "  K : Nat",
        "  lam : QSqrt D",
        "  M0 : List (List QRat)",
        "  M1 : List (List QRat)",
        "  P : List (List QRat)",
        "  PInv : List (List QRat)",
        "  B0 : List (List QRat)",
        "  B1 : List (List QRat)",
        "  verts : List (List (QSqrt D))",
        "  pivIndices : List Nat",
        "  vSubInv : List (List (QSqrt D))",
        "  words : List (List (Fin 2))",
        "  witnesses : List (List (List (QSqrt D)))",
        "  deriving Repr",
        "",
    ]

    def emit_entry(cname: str, d: dict):
        lines.append(f"def {cname} : PolytopeJSRData {d['D']} where")
        lines.append(f"  dimFull := {len(d['M0'])}")
        lines.append(f"  L := {d['L']}")
        lines.append(f"  K := {len(d['verts'])}")
        lines.append(f"  lam := {lean_qsqrt(d['lam'])}")
        lines.append(f"  M0 := {lean_qrat_mat(d['M0'], '  ')}")
        lines.append(f"  M1 := {lean_qrat_mat(d['M1'], '  ')}")
        lines.append(f"  P := {lean_qrat_mat(d['P'], '  ')}")
        lines.append(f"  PInv := {lean_qrat_mat(d['P_inv'], '  ')}")
        lines.append(f"  B0 := {lean_qrat_mat(d['B0'], '  ')}")
        lines.append(f"  B1 := {lean_qrat_mat(d['B1'], '  ')}")
        lines.append("  verts := [\n" + ",\n".join("    " + lean_qsqrt_vec(v) for v in d["verts"]) + "\n  ]")
        lines.append("  pivIndices := [" + ", ".join(str(x) for x in d["pivIndices"]) + "]")
        lines.append(f"  vSubInv := {lean_qsqrt_mat(d['vSubInv'], '  ')}")
        wlist = ", ".join("[" + ", ".join("0" if ch == "0" else "1" for ch in w) + "]" for w in d["words"])
        lines.append(f"  words := [{wlist}]")
        wblocks = []
        for w_rows in d["witnesses"]:
            rstrs = ",\n".join("      " + lean_qsqrt_vec(row) for row in w_rows)
            wblocks.append("    [\n" + rstrs + "\n    ]")
        lines.append("  witnesses := [\n" + ",\n".join(wblocks) + "\n  ]")
        lines.append("")

    emit_entry("b2Cert", b2)
    emit_entry("v1Cert", v1)

    # Also emit Q0, Q1, and P_S for b2's 2x2 Stern quotient block
    Ps_inv = invert_matrix_frac(Ps)
    lines.append(f"def b2Q0 : List (List QRat) := {lean_qrat_mat(Q0, '  ')}")
    lines.append(f"def b2Q1 : List (List QRat) := {lean_qrat_mat(Q1, '  ')}")
    lines.append(f"def b2PS : List (List QRat) := {lean_qrat_mat(Ps, '  ')}")
    lines.append(f"def b2PSInv : List (List QRat) := {lean_qrat_mat(Ps_inv, '  ')}")
    lines.append("")
    lines.append("end MetaSeqFormal.PolytopeCerts")

    OUT_LEAN.parent.mkdir(parents=True, exist_ok=True)
    OUT_LEAN.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"[ok] Emitted {OUT_LEAN}")


def main() -> int:
    tex = PAPER_B_TEX.read_text(encoding="utf-8")

    # 1. Extract b_2 objects directly from Paper_B/main.tex
    A0_b2 = parse_pmatrix_after(tex, "A_0^{(b_2)} :=")
    A1_b2 = parse_pmatrix_after(tex, "A_1^{(b_2)} :=")
    P_b2 = parse_pmatrix_after(tex, "P_{b_2} :=")
    B0_b2 = parse_pmatrix_after(tex, "B_0^{(b_2)} :=")
    B1_b2 = parse_pmatrix_after(tex, "B_1^{(b_2)} :=")
    Q0 = parse_pmatrix_after(tex, "Q_0 :=")
    Q1 = parse_pmatrix_after(tex, "Q_1 :=")
    Ps = parse_pmatrix_after(tex, r"P_{\mathrm{S}} :=")
    verts_b2 = parse_vertex_table(tex, r"\label{tab:b2_verts}", D=17, expected_count=8)

    # Check Paper B Section 6 claim: P_S^{-1} Q_r P_S = S_r
    Ps_inv = invert_matrix_frac(Ps)
    S0 = [[Fraction(1), Fraction(0)], [Fraction(1), Fraction(1)]]
    S1 = [[Fraction(1), Fraction(1)], [Fraction(0), Fraction(1)]]
    assert _mat_mul_frac(Ps_inv, _mat_mul_frac(Q0, Ps)) == S0
    assert _mat_mul_frac(Ps_inv, _mat_mul_frac(Q1, Ps)) == S1

    def check_b2_quotient(T0, T1):
        # Rows/cols 4..5 should be Q_0/Q_1, row/col 6 should be [1], [0], and T[6][4..5] == 0
        for i in range(2):
            for j in range(2):
                assert T0[4 + i][4 + j] == Q0[i][j]
                assert T1[4 + i][4 + j] == Q1[i][j]
        assert T0[6][4] == 0 and T0[6][5] == 0 and T0[6][6] == 1
        assert T1[6][4] == 0 and T1[6][5] == 0 and T1[6][6] == 0

    b2_cert = verify_and_collect_cert(
        "b_2 (Theorem 7, Q(sqrt(17)))",
        transpose_frac(A0_b2),
        transpose_frac(A1_b2),
        P_b2,
        B0_b2,
        B1_b2,
        verts_b2,
        QExt(Fraction(5, 2), Fraction(1, 2), 17),
        L=3,
        D=17,
        extra_check_block_fn=check_b2_quotient,
    )

    # 2. Extract s_TM objects directly from Paper_AB/main.tex and audit eq:v1_mats / Z(1)
    A0_v1_tex = parse_pmatrix_after(tex, r"A_0^{(\mathrm{TM})} :=")
    A1_v1_tex = parse_pmatrix_after(tex, r"A_1^{(\mathrm{TM})} :=")
    P_v1 = parse_pmatrix_after(tex, r"P_{\mathrm{TM}} :=")
    B0_v1 = parse_pmatrix_after(tex, r"B_0^{(\mathrm{TM})} :=")
    B1_v1 = parse_pmatrix_after(tex, r"B_1^{(\mathrm{TM})} :=")
    verts_v1 = parse_vertex_table(tex, r"\label{tab:v1_verts}", D=577, expected_count=10)

    # Directly generate a_V1 recurrence and check A0_v1_tex, A1_v1_tex, Z(0), Z(1)
    av1 = [0] * 4096
    av1[0], av1[1] = 0, 1
    for n in range(1, 2048):
        r = av1[n] % 2
        av1[2 * n] = av1[n]
        av1[2 * n + 1] = av1[n] + 2 * av1[n + r] + 1
    Z = lambda n: [Fraction(av1[n]), Fraction(av1[2*n+1]), Fraction(av1[4*n+1]), Fraction(av1[4*n+3]), Fraction(av1[8*n+5])]
    assert Z(0) == [Fraction(0), Fraction(1), Fraction(1), Fraction(4), Fraction(10)]
    Z1_actual = Z(1)
    assert Z1_actual == [Fraction(1), Fraction(4), Fraction(10), Fraction(13), Fraction(13)]
    A1_Z0 = [sum(A1_v1_tex[i][j] * Z(0)[j] for j in range(5)) for i in range(5)]
    assert A1_Z0 == Z1_actual

    # Assert zero discrepancies in Paper_AB/main.tex
    findings = []
    exact_row4 = [Fraction(-3, 2), Fraction(-3, 2), Fraction(9, 2), Fraction(-1), Fraction(1, 2)]
    assert A0_v1_tex[3] == exact_row4, f"Paper_AB A0^(TM) row 4 mismatch: {A0_v1_tex[3]} vs {exact_row4}"
    assert "Z(1) = (1, 4, 10, 13, 13)^T" in tex, "Paper_AB Z(1) proof text mismatch"

    for n in range(120):
        assert [sum(A0_v1_tex[i][j] * Z(n)[j] for j in range(5)) for i in range(5)] == Z(2 * n)
        assert [sum(A1_v1_tex[i][j] * Z(n)[j] for j in range(5)) for i in range(5)] == Z(2 * n + 1)

    audit_path = ROOT / "formal_verification" / "latex_audit_findings.json"
    audit_path.write_text(json.dumps({"paper_b_findings": findings}, indent=2), encoding="utf-8")
    print(f"[audit] Paper_AB/main.tex exact check: {len(findings)} discrepancies")

    def check_v1_quotient(T0, T1):
        assert T0[4][4] == 1 and T1[4][4] == 1

    v1_cert = verify_and_collect_cert(
        "a_V1 (Theorem 8, Q(sqrt(577)))",
        transpose_frac(A0_v1_tex),
        transpose_frac(A1_v1_tex),
        P_v1,
        B0_v1,
        B1_v1,
        verts_v1,
        QExt(Fraction(25, 2), Fraction(1, 2), 577),
        L=4,
        D=577,
        extra_check_block_fn=check_v1_quotient,
    )

    emit_lean_file(b2_cert, v1_cert, Ps, Q0, Q1)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
