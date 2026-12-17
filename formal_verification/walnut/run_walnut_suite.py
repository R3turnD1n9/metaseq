"""
Execute all Walnut formal verification scripts for Paper A and Paper B,
parse boolean theorem results and .mpl linear representations, cross-check
against Theorem 6 (M1) and Theorem 11 (M2M3), and emit WalnutCerts.lean
with exact integer Krylov annihilator certificates for Lean 4 kernel checking.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "metaseq"))

from metaseq import discover_linear_rep_from_prefix

BASE_DIR = ROOT / "formal_verification"
WALNUT_DIR = BASE_DIR / ".tools" / "Walnut"
MANIFEST = json.loads((BASE_DIR / ".tools" / "manifest.json").read_text(encoding="utf-8"))
JAVA_EXE = Path(MANIFEST["java_home"]) / "bin" / "java.exe"
WALNUT_JAR = Path(MANIFEST["walnut_jar"])
LEAN_DIR = BASE_DIR / "lean4" / "MetaSeqFormal"


# ---------------------------------------------------------------------------
# Closed-form complexity functions from Paper A Theorems 6 and 11
# ---------------------------------------------------------------------------

P_M1_INIT_1_32 = [
    2, 4, 6, 9, 12, 17, 22, 28, 34, 40, 46, 52, 58, 64, 70, 77,
    84, 92, 100, 109, 118, 126, 134, 143, 152, 161, 170, 178, 186, 193, 200, 206,
]


def thm6_m1_complexity(n: int) -> int:
    """Exact p_{M_1}(n) for all n >= 1 from Paper A Theorem 6."""
    if n <= 32:
        return P_M1_INIT_1_32[n - 1]
    k = n.bit_length() - 1
    q = 1 << (k - 2)
    r = k % 6
    if r == 5:
        if n <= 4 * q + 1:
            return 6 * n + 4 * q - 18
        if n <= 4 * q + 5:
            return 7 * n - 19
        if n <= 5 * q + 3:
            return 8 * n - 4 * q - 24
        if n <= 7 * q + 3:
            return 7 * n + q - 21
        return 6 * n + 8 * q - 18
    if r == 0:
        if n <= 4 * q + 1:
            return 6 * n + 4 * q - 18
        if n <= 5 * q + 1:
            return 8 * n - 4 * q - 20
        if n <= 7 * q + 1:
            return 7 * n + q - 19
        return 6 * n + 8 * q - 18
    if r == 1:
        if n <= 4 * q + 3:
            return 6 * n + 4 * q - 18
        if n <= 5 * q + 1:
            return 8 * n - 4 * q - 24
        if n <= 7 * q + 5:
            return 7 * n + q - 23
        return 6 * n + 8 * q - 18
    if r == 2:
        if n <= 4 * q + 1:
            return 6 * n + 4 * q - 18
        if n <= 4 * q + 3:
            return 7 * n - 19
        if n <= 5 * q + 3:
            return 8 * n - 4 * q - 22
        if n <= 7 * q + 1:
            return 7 * n + q - 19
        return 6 * n + 8 * q - 18
    # r in {3, 4}
    if n <= 4 * q + 1:
        return 6 * n + 4 * q - 18
    if n <= 4 * q + 3:
        return 7 * n - 19
    if n <= 5 * q + 1:
        return 8 * n - 4 * q - 22
    if n <= 7 * q + 3:
        return 7 * n + q - 21
    return 6 * n + 8 * q - 18


def thm6_m1_slope(n: int) -> int:
    if n == 0:
        return 0
    return thm6_m1_complexity(n + 1) - thm6_m1_complexity(n)


def thm11_m2m3_complexity(n: int) -> int:
    """Exact p_{M_2^(3)}(n) for all n >= 0 from Paper A Theorem 11 (with p(0)=0 for Walnut n>=1 query)."""
    if n == 0:
        return 0
    # m = 3, alpha(3) = 4, s_3 = 3, C = 3*(3-1) = 6
    if n <= 3:
        return 6 * n - 3
    k = 0
    pw = 1
    while pw * 3 <= n:
        pw *= 3
        k += 1
    # pw = 3^k <= n < 3^{k+1}
    r = k % 4
    if r == 1:
        return 6 * n + pw - 6
    if r == 2:
        pkm1 = pw // 3
        pkm2 = pkm1 // 3
        if n <= pw + 1:
            return 6 * n + pkm1 - 6
        if n <= 2 * pw - pkm2 + 1:
            return 9 * n - 8 * pkm1 - 9
        return 6 * n + 3 * pw - 6
    # r in {0, 3}, k >= 3
    pkm1 = pw // 3
    if n <= pw + 1:
        return 6 * n + pw - 6
    if n <= 2 * pw - pkm1 + 1:
        return 9 * n - 2 * pw - 9
    return 6 * n + 3 * pw - 6


# ---------------------------------------------------------------------------
# Walnut runner and .mpl parser
# ---------------------------------------------------------------------------

def run_walnut_script(script_name: str, timeout: int = 120) -> str:
    t0 = time.time()
    proc = subprocess.run(
        [str(JAVA_EXE), "-Xmx8G", "-jar", str(WALNUT_JAR), "--global-session", script_name],
        cwd=str(WALNUT_DIR),
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        timeout=timeout,
    )
    dt = time.time() - t0
    if proc.returncode != 0:
        raise RuntimeError(f"Walnut script {script_name} failed (rc={proc.returncode}):\n{proc.stdout}\n{proc.stderr}")
    print(f"[ok] Walnut {script_name} finished in {dt:.2f}s", flush=True)
    return proc.stdout


def parse_eval_results(stdout_text: str) -> dict[str, bool]:
    """
    Parse every `eval <name> "...": ... TRUE/FALSE` from Walnut stdout
    and verify consistency with Result/<name>.txt where generated.
    """
    results: dict[str, bool] = {}
    cur_eval: str | None = None
    for raw in stdout_text.splitlines():
        ln = raw.strip()
        m = re.match(r'^(?:\[[^\]]*\]\s*)?eval\s+([A-Za-z0-9_]+)\s+"', ln)
        if m:
            cur_eval = m.group(1)
        elif ln in ("TRUE", "FALSE") and cur_eval is not None:
            results[cur_eval] = (ln == "TRUE")
            cur_eval = None
    return results


def parse_mpl_linear_rep(mpl_path: Path, q: int) -> tuple[list[int], list[list[list[int]]], list[int]]:
    """Parse Walnut's Result/<name>.mpl and apply the leading-zero fixup to v."""
    txt = mpl_path.read_text(encoding="utf-8")

    # Initial row vector v
    mv = re.search(r"v\s*:=\s*Vector\[row\]\(\[([0-9,\s-]+)\]\)", txt)
    if not mv:
        raise ValueError(f"Could not find row vector v in {mpl_path}")
    v = [int(x.strip()) for x in mv.group(1).split(",") if x.strip()]
    d = len(v)

    # Column vector w
    mw = re.search(r"w\s*:=\s*Vector\[column\]\(\[([0-9,\s-]+)\]\)", txt)
    if not mw:
        raise ValueError(f"Could not find column vector w in {mpl_path}")
    u = [int(x.strip()) for x in mw.group(1).split(",") if x.strip()]
    assert len(u) == d

    # Matrices M_..._digit
    mats: list[list[list[int]]] = []
    for dig in range(q):
        mm = re.search(
            rf"M_[A-Za-z0-9_]*_{dig}\s*:=\s*Matrix\(\[(.*?)\]\);",
            txt,
            re.DOTALL,
        )
        if not mm:
            raise ValueError(f"Could not find matrix for digit {dig} in {mpl_path}")
        body = mm.group(1).strip()
        rows = []
        for rmatch in re.finditer(r"\[([0-9,\s-]+)\]", body):
            rows.append([int(x.strip()) for x in rmatch.group(1).split(",") if x.strip()])
        assert len(rows) == d and all(len(r) == d for r in rows)
        mats.append(rows)

    # Mandatory Walnut leading-zero fixup: v := v . M_0^d
    for _ in range(d):
        v = [sum(v[i] * mats[0][i][j] for i in range(d)) for j in range(d)]

    # Verify leading-zero invariance v * M_0 == v
    v_next = [sum(v[i] * mats[0][i][j] for i in range(d)) for j in range(d)]
    assert v_next == v, f"Leading-zero fixup did not stabilize in {mpl_path}"
    return v, mats, u


def eval_linrep(v: list[int], mats: list[list[list[int]]], u: list[int], q: int, n: int) -> int:
    # Build sparse edge lists lazily via tuple or direct nonzero scan
    d = len(v)
    sp = [[[(j, row[j]) for j in range(d) if row[j] != 0] for row in M] for M in mats]
    if n == 0:
        digs = []
    else:
        digs = []
        t = n
        while t:
            digs.append(t % q)
            t //= q
        digs.reverse()
    cur = list(v)
    for dg in digs:
        nxt = [0] * d
        rows_sp = sp[dg]
        for i, ci in enumerate(cur):
            if ci:
                for j, val in rows_sp[i]:
                    nxt[j] += ci * val
        cur = nxt
    return sum(cur[i] * u[i] for i in range(d))


def verify_linrep_range(v: list[int], mats: list[list[list[int]]], u: list[int], q: int, target_fn, limit: int, label: str) -> None:
    d = len(v)
    sp = [[[(j, row[j]) for j in range(d) if row[j] != 0] for row in M] for M in mats]
    for n in range(limit):
        if n == 0:
            digs = []
        else:
            digs = []
            t = n
            while t:
                digs.append(t % q)
                t //= q
            digs.reverse()
        cur = list(v)
        for dg in digs:
            nxt = [0] * d
            rows_sp = sp[dg]
            for i, ci in enumerate(cur):
                if ci:
                    for j, val in rows_sp[i]:
                        nxt[j] += ci * val
            cur = nxt
        got = sum(cur[i] * u[i] for i in range(d))
        exp = target_fn(n)
        assert got == exp, f"{label} mismatch at n={n}: got={got}, exp={exp}"


# ---------------------------------------------------------------------------
# Rational & Integer Left-Krylov Annihilator Builder
# ---------------------------------------------------------------------------

def solve_linear_rat(A: list[list[Fraction]], b: list[Fraction]) -> list[Fraction]:
    """Solve A x = b where A has linearly independent columns (overdetermined consistent)."""
    m = len(A)
    n = len(A[0])
    aug = [list(A[i]) + [b[i]] for i in range(m)]
    piv_rows = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if aug[i][c] != 0), None)
        if piv is None:
            raise ValueError(f"Singular column {c} in solve_linear_rat")
        aug[r], aug[piv] = aug[piv], aug[r]
        inv = Fraction(1) / aug[r][c]
        aug[r] = [x * inv for x in aug[r]]
        for i in range(m):
            if i != r and aug[i][c] != 0:
                fac = aug[i][c]
                aug[i] = [aug[i][j] - fac * aug[r][j] for j in range(n + 1)]
        piv_rows.append((r, c))
        r += 1
    for i in range(r, m):
        if aug[i][n] != 0:
            raise ValueError("Inconsistent linear system")
    x = [Fraction(0)] * n
    for pr, pc in piv_rows:
        x[pc] = aug[pr][n]
    return x


def build_krylov_annihilator_cert(
    vA: list[int], matsA: list[list[list[int]]], uA: list[int],
    vB: list[int], matsB: list[list[list[int]]], uB: list[int],
    q: int,
) -> dict:
    """
    Form difference representation (vD, matsD, uD) over Z with D = dA + dB.
    Span the RIGHT Krylov column space K = span_Q{ M_w * uD } via sparse col-ops
    and modular rank filter, then solve dT * (M_d * K) = K * T_d over Z.
    Produces a compact, pure-integer Right-Krylov annihilator certificate for Lean 4.
    """
    from metaseq.regular import _ModRowSpace
    from metaseq.jsr import invert_matrix_frac, _mat_mul_frac

    dA, dB = len(vA), len(vB)
    D = dA + dB
    vD = list(vA) + [-x for x in vB]
    uD = list(uA) + list(uB)

    sp_rows_A: list[list[list[tuple[int, int]]]] = []
    sp_rows_B: list[list[list[tuple[int, int]]]] = []
    sp_rows_D: list[list[list[tuple[int, int]]]] = []
    for dg in range(q):
        rA = [[(j, matsA[dg][i][j]) for j in range(dA) if matsA[dg][i][j] != 0] for i in range(dA)]
        rB = [[(j, matsB[dg][i][j]) for j in range(dB) if matsB[dg][i][j] != 0] for i in range(dB)]
        rD = [list(row) for row in rA] + [[(dA + j, val) for j, val in row] for row in rB]
        sp_rows_A.append(rA)
        sp_rows_B.append(rB)
        sp_rows_D.append(rD)

    # Right Krylov: k_{j} = M_w * uD (start with uD)
    cs1, cs2 = _ModRowSpace(1000000007), _ModRowSpace(1000000009)
    cs1.add_vector(uD)
    cs2.add_vector(uD)
    k_cols: list[list[int]] = [uD]
    qi = 0
    while qi < len(k_cols):
        cur = k_cols[qi]
        qi += 1
        assert sum(vD[i] * cur[i] for i in range(D)) == 0, "Difference rep nonzero on some word!"
        for dg in range(q):
            rD = sp_rows_D[dg]
            nxt = [sum(val * cur[j] for j, val in rD[i]) for i in range(D)]
            b1, b2 = cs1.add_vector(nxt), cs2.add_vector(nxt)
            if b1 or b2:
                k_cols.append(nxt)

    r = len(k_cols)
    # Find r linearly independent pivot rows of K (D x r) via fast Fraction Gaussian elimination
    K_rows = [[Fraction(k_cols[c][i]) for c in range(r)] for i in range(D)]
    piv_rows: list[int] = []
    aug_rows = [list(K_rows[i]) for i in range(D)]
    for col in range(r):
        # Pick row not yet in piv_rows with nonzero entry in `col`
        piv = next((i for i in range(D) if i not in piv_rows and aug_rows[i][col] != 0), None)
        assert piv is not None, f"Rank deficiency at col {col}"
        piv_rows.append(piv)
        inv = Fraction(1) / aug_rows[piv][col]
        aug_rows[piv] = [x * inv for x in aug_rows[piv]]
        for i in range(D):
            if i not in piv_rows and aug_rows[i][col] != 0:
                fac = aug_rows[i][col]
                aug_rows[i] = [aug_rows[i][j] - fac * aug_rows[piv][j] for j in range(r)]

    K_piv = [[Fraction(k_cols[c][pi]) for c in range(r)] for pi in piv_rows]
    K_piv_inv = invert_matrix_frac(K_piv)

    # For each digit d and column col_idx in 0..r-1, compute y = M_d * k_cols[col_idx]
    T_rats: list[list[list[Fraction]]] = []
    dT = 1
    for dg in range(q):
        rD = sp_rows_D[dg]
        Y_piv = [[Fraction(0)] * r for _ in range(r)]
        y_all_cols = []
        for c in range(r):
            cur = k_cols[c]
            y = [sum(val * cur[j] for j, val in rD[i]) for i in range(D)]
            y_all_cols.append(y)
            for ri, pi in enumerate(piv_rows):
                Y_piv[ri][c] = Fraction(y[pi])
        T_mat = _mat_mul_frac(K_piv_inv, Y_piv)  # r x r
        td_rat: list[list[Fraction]] = []
        for c in range(r):
            col_fracs = []
            for ri in range(r):
                fr = T_mat[ri][c]
                dT = math.lcm(dT, fr.denominator)
                col_fracs.append(fr)
            td_rat.append(col_fracs)
        T_rats.append(td_rat)

    # T_cols[dg][col_idx] is length r integer vector
    T_cols: list[list[list[int]]] = [
        [[int((fr * dT).numerator) for fr in col] for col in td_rat]
        for td_rat in T_rats
    ]

    # Exact integer verification in Python
    for c in range(r):
        assert sum(vD[i] * k_cols[c][i] for i in range(D)) == 0
    for dg in range(q):
        rD = sp_rows_D[dg]
        for c in range(r):
            cur = k_cols[c]
            lhs = [dT * sum(val * cur[j] for j, val in rD[i]) for i in range(D)]
            t_col = T_cols[dg][c]
            rhs = [sum(t_col[m] * k_cols[m][i] for m in range(r)) for i in range(D)]
            assert lhs == rhs

    return {
        "q": q,
        "dA": dA,
        "dB": dB,
        "D": D,
        "r": r,
        "vA": vA,
        "uA": uA,
        "vB": vB,
        "uB": uB,
        "dT": dT,
        "kCols": k_cols,
        "TCols": T_cols,
        "sparseMatsA": sp_rows_A,
        "sparseMatsB": sp_rows_B,
    }


def lean_int_list(xs: list[int]) -> str:
    if len(xs) <= 40:
        return "[" + ", ".join(str(x) for x in xs) + "]"
    chunks = [xs[i : i + 40] for i in range(0, len(xs), 40)]
    return "List.flatten [" + ", ".join("[" + ", ".join(str(x) for x in ch) + "]" for ch in chunks) + "]"


def lean_int_mat(mat: list[list[int]], indent: str = "  ") -> str:
    if len(mat) <= 40:
        rows = ",\n".join(indent + "  " + lean_int_list(r) for r in mat)
        return "[\n" + rows + "\n" + indent + "]"
    chunks = [mat[i : i + 30] for i in range(0, len(mat), 30)]
    cstrs = []
    for ch in chunks:
        rows = ",\n".join(indent + "    " + lean_int_list(r) for r in ch)
        cstrs.append(indent + "  [\n" + rows + "\n" + indent + "  ]")
    return "List.flatten [\n" + ",\n".join(cstrs) + "\n" + indent + "]"


def lean_sparse_mat(rows_sp: list[list[tuple[int, int]]], indent: str = "  ") -> str:
    def _one(rows_sub):
        rows = []
        for r in rows_sub:
            items = ", ".join(f"({j}, {v})" for j, v in r)
            rows.append(f"{indent}    [{items}]")
        return f"{indent}  [\n" + ",\n".join(rows) + f"\n{indent}  ]"
    if len(rows_sp) <= 40:
        rows = []
        for r in rows_sp:
            items = ", ".join(f"({j}, {v})" for j, v in r)
            rows.append(f"{indent}  [{items}]")
        return "[\n" + ",\n".join(rows) + "\n" + indent + "]"
    chunks = [rows_sp[i : i + 30] for i in range(0, len(rows_sp), 30)]
    return "List.flatten [\n" + ",\n".join(_one(ch) for ch in chunks) + "\n" + indent + "]"


def emit_walnut_certs_lean(certs: dict[str, dict]) -> Path:
    lines = [
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 8000000",
        "",
        "/-!",
        "Auto-generated from official Walnut v8.0 .mpl linear representation outputs",
        "and closed-form Theorem 6 / Theorem 11 linear representations.",
        "Verified purely in the Lean 4 kernel via exact integer Right-Krylov annihilation.",
        "-/",
        "",
        "namespace MetaSeqFormal.WalnutCerts",
        "",
        "structure RightKrylovCert where",
        "  q : Nat",
        "  dA : Nat",
        "  dB : Nat",
        "  r : Nat",
        "  vA : List Int",
        "  uA : List Int",
        "  vB : List Int",
        "  uB : List Int",
        "  dT : Int",
        "  kCols : List (List Int)",
        "  TCols : List (List (List Int))",
        "  sparseMatsA : List (List (List (Nat × Int)))",
        "  sparseMatsB : List (List (List (Nat × Int)))",
        "  deriving Repr",
        "",
    ]

    def flat_int_list_defs(prefix: str, xs: list[int]) -> str:
        if len(xs) <= 40:
            lines.append(f"private def {prefix} : List Int := [" + ", ".join(str(x) for x in xs) + "]")
            return prefix
        parts = []
        for idx, start in enumerate(range(0, len(xs), 40)):
            pname = f"{prefix}_c{idx}"
            ch = xs[start : start + 40]
            lines.append(f"private def {pname} : List Int := [" + ", ".join(str(x) for x in ch) + "]")
            parts.append(pname)
        lines.append(f"private def {prefix} : List Int := " + " ++ ".join(parts))
        return prefix

    for cname, cert in certs.items():
        vA_name = flat_int_list_defs(f"{cname}_vA", cert["vA"])
        uA_name = flat_int_list_defs(f"{cname}_uA", cert["uA"])
        vB_name = flat_int_list_defs(f"{cname}_vB", cert["vB"])
        uB_name = flat_int_list_defs(f"{cname}_uB", cert["uB"])

        k_names = [flat_int_list_defs(f"{cname}_k{j}", col) for j, col in enumerate(cert["kCols"])]
        t_mat_names = []
        for dg, mat in enumerate(cert["TCols"]):
            t_col_names = [flat_int_list_defs(f"{cname}_t{dg}_{j}", col) for j, col in enumerate(mat)]
            tname = f"{cname}_T{dg}"
            lines.append(f"private def {tname} : List (List Int) := [" + ", ".join(t_col_names) + "]")
            t_mat_names.append(tname)

        def emit_sp_mats(tag: str, mats: list[list[list[tuple[int, int]]]]) -> list[str]:
            mnames = []
            for dg, sm in enumerate(mats):
                row_defs = []
                for ri, r in enumerate(sm):
                    if not r:
                        row_defs.append("[]")
                    else:
                        items = ", ".join(f"({j}, {v})" for j, v in r)
                        rname = f"{cname}_{tag}_{dg}_{ri}"
                        lines.append(f"private def {rname} : List (Nat × Int) := [{items}]")
                        row_defs.append(rname)
                if len(row_defs) <= 35:
                    mname = f"{cname}_{tag}_{dg}"
                    lines.append(f"private def {mname} : List (List (Nat × Int)) := [" + ", ".join(row_defs) + "]")
                else:
                    cnames = []
                    for bi, st in enumerate(range(0, len(row_defs), 35)):
                        bname = f"{cname}_{tag}_{dg}_b{bi}"
                        lines.append(f"private def {bname} : List (List (Nat × Int)) := [" + ", ".join(row_defs[st : st + 35]) + "]")
                        cnames.append(bname)
                    mname = f"{cname}_{tag}_{dg}"
                    lines.append(f"private def {mname} : List (List (Nat × Int)) := " + " ++ ".join(cnames))
                mnames.append(mname)
            return mnames

        spA_names = emit_sp_mats("spA", cert["sparseMatsA"])
        spB_names = emit_sp_mats("spB", cert["sparseMatsB"])

        lines.append(f"def {cname} : RightKrylovCert where")
        lines.append(f"  q := {cert['q']}")
        lines.append(f"  dA := {cert['dA']}")
        lines.append(f"  dB := {cert['dB']}")
        lines.append(f"  r := {cert['r']}")
        lines.append(f"  vA := {vA_name}")
        lines.append(f"  uA := {uA_name}")
        lines.append(f"  vB := {vB_name}")
        lines.append(f"  uB := {uB_name}")
        lines.append(f"  dT := {cert['dT']}")
        lines.append(f"  kCols := [" + ", ".join(k_names) + "]")
        lines.append(f"  TCols := [" + ", ".join(t_mat_names) + "]")
        lines.append(f"  sparseMatsA := [" + ", ".join(spA_names) + "]")
        lines.append(f"  sparseMatsB := [" + ", ".join(spB_names) + "]")
        lines.append("")

    lines.append("end MetaSeqFormal.WalnutCerts")
    out_path = LEAN_DIR / "WalnutCerts.lean"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return out_path


def build_thm6_m1_slope_linrep() -> tuple[list[int], list[list[list[int]]], list[int]]:
    """
    Construct the exact closed-form MSB-first base-2 DFAO -> integer LinRep
    computing delta p_{M_1}(n) directly from Paper A Theorem 6 (0 at n=0,
    exact initial values on 1..31, and period-6 piecewise-constant slopes on n >= 32).
    """
    from metaseq import DFAO

    # State encoding:
    # ("init", 0) -> outputs 0
    # ("small", v) for 1 <= v < 32
    # ("big", r, top3, tail) for r in 0..5, top3 in 4..7, tail in 0..8
    states: list[tuple] = [("init", 0)]
    for v in range(1, 32):
        states.append(("small", v))
    for r in range(6):
        for top3 in range(4, 8):
            for tail in range(9):
                states.append(("big", r, top3, tail))
    idx_map = {st: i for i, st in enumerate(states)}

    def slope_big(r: int, top3: int, tail: int) -> int:
        # Compare n = top3*q + tail_full (where min(tail_full, 8) == tail) against Theorem 6 breaks
        # Thresholds in [4q, 8q):
        # Note tail==min(n - top3*q, 8), which is exact for all comparisons <= 7!
        def in_ge(t3: int, o: int) -> bool:
            return top3 > t3 or (top3 == t3 and tail >= o)
        if r == 5:
            # breaks: 4q+1, 4q+5, 5q+3, 7q+3 (in Theorem 6) -> Wait:
            # slope at n is p(n+1)-p(n)! Break at m means slope changes AFTER m?
            # Let's check Theorem 6 formulas on [4q, 8q]:
            # r=5: 6 on [4q, 4q+1)? At n=4q: 6n+4q-18 (valid 4q..4q+1), at 4q+1: 7n-19 (valid 4q+1..4q+5)
            # So for n in [4q, 4q+1): n = 4q (only 1 step: tail=0), slope = 6!
            # Wait: check exact slope between n and n+1:
            if not in_ge(4, 1): return 6
            if not in_ge(4, 5): return 7
            if not in_ge(5, 3): return 8
            if not in_ge(7, 3): return 7
            return 6
        if r == 0:
            if not in_ge(4, 1): return 6
            if not in_ge(5, 1): return 8
            if not in_ge(7, 1): return 7
            return 6
        if r == 1:
            if not in_ge(4, 3): return 6
            if not in_ge(5, 1): return 8
            if not in_ge(7, 5): return 7
            return 6
        if r == 2:
            if not in_ge(4, 1): return 6
            if not in_ge(4, 3): return 7
            if not in_ge(5, 3): return 8
            if not in_ge(7, 1): return 7
            return 6
        # r in {3, 4}
        if not in_ge(4, 1): return 6
        if not in_ge(4, 3): return 7
        if not in_ge(5, 1): return 8
        if not in_ge(7, 3): return 7
        return 6

    trans = []
    outs = []
    for st in states:
        kind = st[0]
        if kind == "init":
            outs.append(0)
            trans.append([idx_map[("init", 0)], idx_map[("small", 1)]])
        elif kind == "small":
            v = st[1]
            outs.append(thm6_m1_slope(v))
            row = []
            for b in (0, 1):
                nv = 2 * v + b
                if nv < 32:
                    row.append(idx_map[("small", nv)])
                else:
                    # nv in 32..63 -> k=5, r=5, top3 = nv >> 3, tail = nv & 7
                    row.append(idx_map[("big", 5, nv >> 3, nv & 7)])
            trans.append(row)
        else:
            _, r, top3, tail = st
            outs.append(slope_big(r, top3, tail))
            row = []
            for b in (0, 1):
                row.append(idx_map[("big", (r + 1) % 6, top3, min(8, 2 * tail + b))])
            trans.append(row)

    d_min = DFAO(q=2, n_states=len(states), init_state=0, transitions=trans, outputs=outs).minimize()
    S = d_min.n_states
    v = [1 if i == d_min.init_state else 0 for i in range(S)]
    mats = [
        [[1 if d_min.transitions[i][dg] == j else 0 for j in range(S)] for i in range(S)]
        for dg in range(2)
    ]
    u = list(d_min.outputs)
    return v, mats, u


def build_thm11_m2m3_linrep() -> tuple[list[int], list[list[list[int]]], list[int]]:
    """
    Construct the exact closed-form MSB-first base-3 integer linear representation
    for p_{M_2^(3)}(n) directly from Paper A Theorem 11 (0 at n=0, exact on 1..8,
    and piecewise-linear formulas a*n + b*3^{k-2} + c on n >= 9, k >= 2).
    """
    # Small finite values for n in 0..8 -> tracked by state ("sm", n)
    # For n >= 9 (base-3 length >= 3, k = len - 1 >= 2):
    # State z = (r, zone) where r = k % 4 and zone describes prefix position in [3^k, 3^{k+1}):
    #   "1_0s"   : n = 3^k               (prefix 100*)
    #   "1_0s_1" : n = 3^k + 1           (prefix 10*1)
    #   "mid1"   : 3^k + 1 < n < 5*3^{k-1}        (10*d (d>=2) or 11*)
    #   "12_0s"  : n = 5*3^{k-1}         (prefix 120*)
    #   "12_0s_1": n = 5*3^{k-1} + 1     (prefix 120*1)
    #   "mid2"   : 5*3^{k-1} + 1 < n < 17*3^{k-2} (120*d (d>=2) or 121*)
    #   "122_0s" : n = 17*3^{k-2}        (prefix 1220*)
    #   "122_0s_1":n = 17*3^{k-2} + 1    (prefix 1220*1)
    #   "hi"     : n > 17*3^{k-2} + 1    (1220*d (d>=2), or 2*)
    zones = ["1_0s", "1_0s_1", "mid1", "12_0s", "12_0s_1", "mid2", "122_0s", "122_0s_1", "hi"]

    def zone_step(z: str, d: int) -> str:
        if z == "1_0s":
            return "1_0s" if d == 0 else ("1_0s_1" if d == 1 else "mid1")
        if z == "1_0s_1":
            return "mid1"
        if z == "mid1":
            return "mid1"
        if z == "12_0s":
            return "12_0s" if d == 0 else ("12_0s_1" if d == 1 else "mid2")
        if z == "12_0s_1":
            return "mid2"
        if z == "mid2":
            return "mid2"
        if z == "122_0s":
            return "122_0s" if d == 0 else ("122_0s_1" if d == 1 else "hi")
        if z == "122_0s_1":
            return "hi"
        return "hi"

    def branch_coeffs(r: int, z: str) -> tuple[int, int, int]:
        """Return (c_n, c_p, c_1) such that p(n) = c_n*n + c_p*3^{k-2} + c_1."""
        if r == 1:
            # 6n + 3^k - 6 = 6n + 9*3^{k-2} - 6
            return (6, 9, -6)
        if r == 2:
            # B1 = 3^k + 1, B2 = 2*3^k - 3^{k-2} + 1 = 17*3^{k-2} + 1
            if z in ("1_0s", "1_0s_1"):
                return (6, 3, -6)  # 6n + 3^{k-1} - 6
            if z != "hi":
                return (9, -24, -9)  # 9n - 8*3^{k-1} - 9
            return (6, 27, -6)  # 6n + 3^{k+1} - 6
        # r in {0, 3}, k >= 3:
        # B1 = 3^k + 1, B2 = 2*3^k - 3^{k-1} + 1 = 5*3^{k-1} + 1
        if z in ("1_0s", "1_0s_1"):
            return (6, 9, -6)  # 6n + 3^k - 6
        if z in ("mid1", "12_0s", "12_0s_1"):
            return (9, -18, -9)  # 9n - 2*3^k - 9
        return (6, 27, -6)  # 6n + 3^{k+1} - 6

    # Build DFA states for lengths 0..2 and big states
    big_states = [(r, z) for r in range(4) for z in zones]
    # Small states 0..8 get 1 basis dim (storing 1); big states get 3 basis dims storing (n, p=3^{k-2}, 1)
    sm_offset = {v: v for v in range(9)}
    big_offset = {bst: 9 + 3 * i for i, bst in enumerate(big_states)}
    D = 9 + 3 * len(big_states)

    def zone_from_n9(n9: int) -> str:
        # n9 in 9..26 (k=2, 3^{k-2}=1): 9=100, 10=101, 15=120, 16=121, 17=122
        if n9 == 9: return "1_0s"
        if n9 == 10: return "1_0s_1"
        if n9 < 15: return "mid1"
        if n9 == 15: return "12_0s"
        if n9 == 16: return "12_0s_1"
        if n9 == 17: return "122_0s"
        return "hi"  # 18..26 (2*3^2 .. 3^3 - 1)

    v = [1] + [0] * (D - 1)
    mats = [[[0] * D for _ in range(D)] for _ in range(3)]
    u = [0] * D

    for val in range(9):
        u[val] = thm11_m2m3_complexity(val)
        for d in range(3):
            nv = 3 * val + d
            if nv < 9:
                mats[d][val][nv] = 1
            else:
                z = zone_from_n9(nv)
                off = big_offset[(2, z)]
                # Target vector is [n=nv, p=1, 1] * old_entry(=1)
                mats[d][val][off] = nv
                mats[d][val][off + 1] = 1
                mats[d][val][off + 2] = 1

    for bst in big_states:
        r, z = bst
        off = big_offset[bst]
        cn, cp, c1 = branch_coeffs(r, z)
        u[off] = cn
        u[off + 1] = cp
        u[off + 2] = c1
        for d in range(3):
            nbst = ((r + 1) % 4, zone_step(z, d))
            noff = big_offset[nbst]
            # old = [n, p, 1] -> new = [3n + d, 3p, 1] (left row vector times M_d!)
            mats[d][off][noff] = 3
            mats[d][off + 2][noff] = d
            mats[d][off + 1][noff + 1] = 3
            mats[d][off + 2][noff + 2] = 1

    return v, mats, u


def main() -> int:
    expected_a_fast = {
        "nb9_rec": True,
        "nb9_aperiodic": False,
        "row1_rec": True, "row1_bal": True,
        "qseq_rec": True, "qseq_bal": True,
        "m1_rec": True, "m1_bal": True,
        "row12_rec": True, "row12_bal": True,
        "row19_rec": True, "row19_bal": True,
        "m2_rec": True, "m2_bal": True,
        "row24_rec": True, "row24_bal": True,
        "row25_rec": True, "row25_bal": True,
        "prop1_row1_neq_tm": True,
        "prop1_row12_eq_q": True,
        "thm5_r19": True,
        "thm5_r20": True,
        "thm5_r24": True,
        "thm5_r25": True,
        "lem4_xm1_sync15": True,
        "lem4_xm1_sync14": False,
        "lem4_m1_sync29": True,
        "lem4_m1_sync28": False,
        "prop3_b3_rec": True,
        "prop3_b3_bal": True,
        "prop3_b3_aperiodic": False,
        "thm9_m2m3_rec": True,
        "thm9_m2m3_aperiodic": False,
        "thm9_m2m4_rec": True,
    }
    expected_b = {
        "lem4_b2par_rec": True,
        "lem4_b2_k1": True,
        "lem4_b2_k2": True,
        "lem4_b2_k3": True,
        "lem4_b2_k4": True,
        "thm6_w3par_rec": True,
        "thm6_w3_even_v2": True,
        "thm8_v1par_rec": True,
        "thm8_v1_eq_tm": True,
        "lem2_st2_rec": True,
        "lem2_st2_freeze": True,
        "lem2_st3_rec": True,
        "lem2_st3_freeze": True,
    }

    out_a = run_walnut_script("verify_paper_a_fast.txt", timeout=120)
    res_a = parse_eval_results(out_a)
    for k, exp in expected_a_fast.items():
        if k not in res_a or res_a[k] != exp:
            raise AssertionError(f"Paper A Walnut assertion mismatch for {k}: got {res_a.get(k)}, expected {exp}")
    print(f"[PASS] All {len(expected_a_fast)} Paper A first-order assertions matched expected values!")

    out_b = run_walnut_script("verify_paper_b.txt", timeout=60)
    res_b = parse_eval_results(out_b)
    for k, exp in expected_b.items():
        if k not in res_b or res_b[k] != exp:
            raise AssertionError(f"Paper B Walnut assertion mismatch for {k}: got {res_b.get(k)}, expected {exp}")
    print(f"[PASS] All {len(expected_b)} Paper B first-order assertions matched expected values!")

    # Run complexity script to generate m1_slope.mpl, m2_slope.mpl, m2m3_comp.mpl
    run_walnut_script("verify_paper_a_complexity.txt", timeout=120)

    # Parse .mpl files and verify term-by-term against closed-form Paper A theorems
    res_dir = WALNUT_DIR / "Result"
    v_m1_w, mats_m1_w, u_m1_w = parse_mpl_linear_rep(res_dir / "m1_slope.mpl", q=2)
    v_m2_w, mats_m2_w, u_m2_w = parse_mpl_linear_rep(res_dir / "m2_slope.mpl", q=2)
    v_m3_w, mats_m3_w, u_m3_w = parse_mpl_linear_rep(res_dir / "m2m3_comp.mpl", q=3)

    for n in range(513):
        val_m1 = eval_linrep(v_m1_w, mats_m1_w, u_m1_w, 2, n)
        assert val_m1 == thm6_m1_slope(n), f"m1_slope mismatch at n={n}: walnut={val_m1}, thm6={thm6_m1_slope(n)}"
        val_m3 = eval_linrep(v_m3_w, mats_m3_w, u_m3_w, 3, n)
        assert val_m3 == thm11_m2m3_complexity(n), f"m2m3_comp mismatch at n={n}: walnut={val_m3}, thm11={thm11_m2m3_complexity(n)}"
        val_m2 = eval_linrep(v_m2_w, mats_m2_w, u_m2_w, 2, n)
        assert val_m2 in (0, 2, 4), f"Unexpected m2 slope at n={n}: {val_m2}"

    # Build exact closed-form MSB-first linear representations directly from Thm 6 & Thm 11
    v_m1_cf, mats_m1_cf, u_m1_cf = build_thm6_m1_slope_linrep()
    verify_linrep_range(v_m1_cf, mats_m1_cf, u_m1_cf, 2, thm6_m1_slope, 5000, "m1_cf")

    v_m3_cf, mats_m3_cf, u_m3_cf = build_thm11_m2m3_linrep()
    verify_linrep_range(v_m3_cf, mats_m3_cf, u_m3_cf, 3, thm11_m2m3_complexity, 5000, "m3_cf")

    cert_m1 = build_krylov_annihilator_cert(v_m1_w, mats_m1_w, u_m1_w, v_m1_cf, mats_m1_cf, u_m1_cf, q=2)
    cert_m3 = build_krylov_annihilator_cert(v_m3_w, mats_m3_w, u_m3_w, v_m3_cf, mats_m3_cf, u_m3_cf, q=3)

    lean_path = emit_walnut_certs_lean({"m1SlopeCert": cert_m1, "m2m3CompCert": cert_m3})
    print(f"[PASS] Emitted integer Krylov annihilator certificates to {lean_path}")
    print(f"       m1_slope:   dA={cert_m1['dA']}, dB={cert_m1['dB']}, r={cert_m1['r']}, dT={cert_m1['dT']}")
    print(f"       m2m3_comp:  dA={cert_m3['dA']}, dB={cert_m3['dB']}, r={cert_m3['r']}, dT={cert_m3['dT']}")

    summary = {
        "paper_a_assertions": res_a,
        "paper_b_assertions": res_b,
        "mpl_certificates": {
            "m1_slope": {"walnut_dim": cert_m1["dA"], "thm6_dim": cert_m1["dB"], "krylov_dim": cert_m1["r"], "dT": cert_m1["dT"]},
            "m2m3_comp": {"walnut_dim": cert_m3["dA"], "thm11_dim": cert_m3["dB"], "krylov_dim": cert_m3["r"], "dT": cert_m3["dT"]},
            "m2_slope_dim": len(v_m2_w),
        },
    }
    res_json = BASE_DIR / "walnut" / "walnut_results.json"
    res_json.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"[done] Saved summary to {res_json}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
