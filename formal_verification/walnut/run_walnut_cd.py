"""
Execute all Walnut v8.0 formal verification scripts for Paper C and Paper D,
parse boolean theorem results and .mpl linear representations, cross-check
against Paper C Theorem 5 (a24, a25) and Theorem 6 + Table 4 (a16, a21),
and emit WalnutCertsCD.lean with exact integer Right-Krylov certificates
for pure Lean 4 kernel checking.
"""

from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "metaseq"))
sys.path.insert(0, str(ROOT / "formal_verification" / "walnut"))

from metaseq import DFAO
from run_walnut_suite import (
    BASE_DIR,
    LEAN_DIR,
    WALNUT_DIR,
    build_krylov_annihilator_cert,
    eval_linrep,
    parse_eval_results,
    parse_mpl_linear_rep,
    run_walnut_script,
    verify_linrep_range,
)

# ---------------------------------------------------------------------------
# Closed-form complexity functions from Paper C Theorems 5 and 6 + Table 4
# ---------------------------------------------------------------------------

P_A16_INIT_1_32 = [
    2, 4, 6, 10, 14, 22, 30, 43, 56, 70, 84, 101, 118, 135, 152, 164,
    176, 189, 202, 216, 230, 244, 258, 271, 284, 297, 310, 323, 336, 348, 360, 372,
]

P_A21_INIT_1_32 = [
    2, 4, 6, 10, 14, 22, 30, 43, 56, 70, 84, 101, 118, 135, 152, 164,
    176, 189, 202, 217, 232, 247, 262, 276, 290, 304, 318, 331, 344, 356, 368, 380,
]

P_A24_INIT_1_16 = [2, 4, 6, 10, 14, 17, 20, 22, 24, 28, 32, 36, 40, 44, 48, 50]

P_A25_INIT_1_64 = [
    2, 4, 6, 8, 10, 14, 18, 22, 26, 31, 36, 40, 44, 46, 48, 50,
    52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82,
    84, 88, 92, 96, 100, 104, 108, 112, 116, 120, 124, 128, 132, 136, 140, 144,
    148, 152, 156, 160, 164, 168, 172, 176, 180, 184, 188, 192, 196, 200, 204, 208,
]

TAB4_A16_JUMPS = {
    5: [(4, 0, 1), (4, 4, 1), (5, 2, -1), (7, 2, -1)],
    0: [(4, 0, 2), (5, 0, -1), (7, 0, -1)],
    1: [(4, 2, 2), (5, 4, -1), (7, 0, -1)],
    2: [(4, 0, 1), (4, 2, 1), (5, 0, -1), (7, 2, -1)],
    3: [(4, 0, 1), (4, 2, 1), (5, 2, -1), (7, 0, -1)],
    4: [(4, 0, 1), (4, 2, 1), (5, 2, -1), (7, 0, -1)],
}

TAB4_A21_JUMPS = {
    5: [(4, 0, 1), (4, 2, 1), (4, 4, 1), (5, 0, -1), (5, 2, -1), (7, 2, -1)],
    0: [(4, 0, 2), (4, 2, 1), (5, 0, -1), (5, 4, -1), (7, 0, -1)],
    1: [(4, 2, 2), (4, 4, 1), (5, 2, -1), (5, 4, -1), (7, 0, -1)],
    2: [(4, 0, 2), (4, 2, 1), (5, 0, -1), (5, 2, -1), (7, 2, -1)],
    3: [(4, 0, 1), (4, 2, 1), (4, 4, 1), (5, 2, -2), (7, 0, -1)],
    4: [(4, 0, 1), (4, 2, 2), (5, 2, -1), (5, 4, -1), (7, 0, -1)],
}


def s4_slope_from_table4(sched: dict[int, list[tuple[int, int, int]]], r: int, top3: int, tail: int) -> int:
    s = 12
    for c, off, dj in sched[r]:
        if top3 > c or (top3 == c and tail > off):
            s += dj
    return s


def thm6_a16_slope(n: int) -> int:
    if n == 0:
        return 0
    if n < 32:
        return P_A16_INIT_1_32[n] - P_A16_INIT_1_32[n - 1]
    k = n.bit_length() - 1
    q = 1 << (k - 2)
    return s4_slope_from_table4(TAB4_A16_JUMPS, k % 6, n // q, n % q)


def thm6_a21_slope(n: int) -> int:
    if n == 0:
        return 0
    if n < 32:
        return P_A21_INIT_1_32[n] - P_A21_INIT_1_32[n - 1]
    k = n.bit_length() - 1
    q = 1 << (k - 2)
    return s4_slope_from_table4(TAB4_A21_JUMPS, k % 6, n // q, n % q)


def thm5_a24_complexity(n: int) -> int:
    if n == 0:
        return 0
    if n <= 16:
        return P_A24_INIT_1_16[n - 1]
    k = n.bit_length() - 1
    q = 1 << (k - 2)
    r = k % 3
    if r == 0:
        if n <= 4 * q + 1:
            return 2 * n + 4 * q - 2
        if n <= 7 * q + 1:
            return 4 * n - 4 * q - 4
        return 2 * n + 10 * q - 2
    if r == 1:
        if n <= 4 * q + 1:
            return 2 * n + 5 * q - 2
        if n <= 7 * q + 1:
            return 4 * n - 3 * q - 4
        return 3 * n + 4 * q - 3
    if n <= 6 * q + 1:
        return 3 * n + 2 * q - 3
    return 2 * n + 8 * q - 2


def thm5_a24_slope(n: int) -> int:
    if n == 0:
        return 0
    return thm5_a24_complexity(n + 1) - thm5_a24_complexity(n)


def thm5_a25_complexity(n: int) -> int:
    if n == 0:
        return 0
    if n <= 64:
        return P_A25_INIT_1_64[n - 1]
    k = n.bit_length() - 1
    u = 1 << (k - 4)
    r = k % 3
    if r == 0:
        if n <= 16 * u + 1:
            return 4 * n - 11 * u - 4
        if n <= 19 * u + 1:
            return 5 * n - 27 * u - 5
        if n <= 24 * u + 1:
            return 4 * n - 8 * u - 4
        return 2 * n + 40 * u - 2
    if r == 1:
        return 2 * n + 20 * u - 2
    if n <= 16 * u + 1:
        return 2 * n + 10 * u - 2
    return 4 * n - 22 * u - 4


def thm5_a25_slope(n: int) -> int:
    if n == 0:
        return 0
    return thm5_a25_complexity(n + 1) - thm5_a25_complexity(n)


def _dfao_to_linrep(d: DFAO) -> tuple[list[int], list[list[list[int]]], list[int]]:
    d_min = d.minimize()
    S = d_min.n_states
    v = [1 if i == d_min.init_state else 0 for i in range(S)]
    mats = [
        [[1 if d_min.transitions[i][dg] == j else 0 for j in range(S)] for i in range(S)]
        for dg in range(d_min.q)
    ]
    u = list(d_min.outputs)
    return v, mats, u


def build_thm6_s4_slope_linrep(sched: dict[int, list[tuple[int, int, int]]], slope_fn) -> tuple[list[int], list[list[list[int]]], list[int]]:
    states: list[tuple] = [("init", 0)]
    for v in range(1, 32):
        states.append(("small", v))
    for r in range(6):
        for top3 in range(4, 8):
            for tail in range(8):
                states.append(("big", r, top3, tail))
    idx_map = {st: i for i, st in enumerate(states)}

    trans = []
    outs = []
    for st in states:
        kind = st[0]
        if kind == "init":
            outs.append(0)
            trans.append([idx_map[("init", 0)], idx_map[("small", 1)]])
        elif kind == "small":
            v = st[1]
            outs.append(slope_fn(v))
            row = []
            for b in (0, 1):
                nv = 2 * v + b
                if nv < 32:
                    row.append(idx_map[("small", nv)])
                else:
                    row.append(idx_map[("big", 5, nv >> 3, min(7, nv & 7))])
            trans.append(row)
        else:
            _, r, top3, tail = st
            outs.append(s4_slope_from_table4(sched, r, top3, tail))
            trans.append([
                idx_map[("big", (r + 1) % 6, top3, min(7, 2 * tail + b))]
                for b in (0, 1)
            ])
    return _dfao_to_linrep(DFAO(q=2, n_states=len(states), init_state=0, transitions=trans, outputs=outs))


def build_thm5_a24_slope_linrep() -> tuple[list[int], list[list[list[int]]], list[int]]:
    def slope_big(r: int, top3: int, tail_zero: bool) -> int:
        if r == 0:
            if top3 == 4 and tail_zero:
                return 2
            if top3 < 7 or (top3 == 7 and tail_zero):
                return 4
            return 2
        if r == 1:
            if top3 == 4 and tail_zero:
                return 2
            if top3 < 7 or (top3 == 7 and tail_zero):
                return 4
            return 3
        if top3 < 6 or (top3 == 6 and tail_zero):
            return 3
        return 2

    states: list[tuple] = [("init", 0)]
    for v in range(1, 16):
        states.append(("small", v))
    for r in range(3):
        for top3 in range(4, 8):
            for tz in (False, True):
                states.append(("big", r, top3, tz))
    idx_map = {st: i for i, st in enumerate(states)}

    trans = []
    outs = []
    for st in states:
        kind = st[0]
        if kind == "init":
            outs.append(0)
            trans.append([idx_map[("init", 0)], idx_map[("small", 1)]])
        elif kind == "small":
            v = st[1]
            outs.append(thm5_a24_slope(v))
            row = []
            for b in (0, 1):
                nv = 2 * v + b
                if nv < 16:
                    row.append(idx_map[("small", nv)])
                else:
                    row.append(idx_map[("big", 4 % 3, nv >> 2, (nv & 3) == 0)])
            trans.append(row)
        else:
            _, r, top3, tz = st
            outs.append(slope_big(r, top3, tz))
            trans.append([
                idx_map[("big", (r + 1) % 3, top3, tz and (b == 0))]
                for b in (0, 1)
            ])
    return _dfao_to_linrep(DFAO(q=2, n_states=len(states), init_state=0, transitions=trans, outputs=outs))


def build_thm5_a25_slope_linrep() -> tuple[list[int], list[list[list[int]]], list[int]]:
    def slope_big(r: int, top5: int, tail_zero: bool) -> int:
        if r == 1:
            return 2
        if r == 2:
            return 2 if (top5 == 16 and tail_zero) else 4
        # r == 0: breaks at 16u+1, 19u+1, 24u+1
        if top5 == 16 and tail_zero:
            return 4
        if top5 < 19 or (top5 == 19 and tail_zero):
            return 5
        if top5 < 24 or (top5 == 24 and tail_zero):
            return 4
        return 2

    states: list[tuple] = [("init", 0)]
    for v in range(1, 64):
        states.append(("small", v))
    for r in range(3):
        for top5 in range(16, 32):
            for tz in (False, True):
                states.append(("big", r, top5, tz))
    idx_map = {st: i for i, st in enumerate(states)}

    trans = []
    outs = []
    for st in states:
        kind = st[0]
        if kind == "init":
            outs.append(0)
            trans.append([idx_map[("init", 0)], idx_map[("small", 1)]])
        elif kind == "small":
            v = st[1]
            outs.append(thm5_a25_slope(v))
            row = []
            for b in (0, 1):
                nv = 2 * v + b
                if nv < 64:
                    row.append(idx_map[("small", nv)])
                else:
                    row.append(idx_map[("big", 6 % 3, nv >> 2, (nv & 3) == 0)])
            trans.append(row)
        else:
            _, r, top5, tz = st
            outs.append(slope_big(r, top5, tz))
            trans.append([
                idx_map[("big", (r + 1) % 3, top5, tz and (b == 0))]
                for b in (0, 1)
            ])
    return _dfao_to_linrep(DFAO(q=2, n_states=len(states), init_state=0, transitions=trans, outputs=outs))


def emit_walnut_certs_cd_lean(certs: dict[str, dict]) -> Path:
    lines = [
        "import MetaSeqFormal.WalnutCerts",
        "",
        "set_option maxRecDepth 8192",
        "set_option maxHeartbeats 20000000",
        "",
        "/-!",
        "Auto-generated from official Walnut v8.0 .mpl linear representation outputs",
        "for Paper C Theorem 5 (a24, a25) and Theorem 6 + Table 4 (a16, a21).",
        "Verified purely in the Lean 4 kernel via exact integer Right-Krylov annihilation.",
        "-/",
        "",
        "namespace MetaSeqFormal.WalnutCertsCD",
        "",
        "open MetaSeqFormal.WalnutCerts",
        "",
    ]

    def flat_int_list_defs(prefix: str, xs: list[int]) -> str:
        if len(xs) <= 35:
            lines.append(f"private def {prefix} : List Int := [" + ", ".join(str(x) for x in xs) + "]")
            return prefix
        parts = []
        for idx, start in enumerate(range(0, len(xs), 35)):
            pname = f"{prefix}_c{idx}"
            ch = xs[start : start + 35]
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

    lines.append("end MetaSeqFormal.WalnutCertsCD")
    out_path = LEAN_DIR / "WalnutCertsCD.lean"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return out_path


def main() -> int:
    import generate_walnut_cd
    rc_gen = generate_walnut_cd.main()
    if rc_gen != 0:
        raise RuntimeError(f"generate_walnut_cd.main() returned {rc_gen}")

    expected_d = {
        "M1_periodic": False,
        "M1_eq_factors": False,
        "M1_bal": True,
        "M1_bal_explicit": True,
        "M2_periodic": False,
        "M2_eq_factors": False,
        "M2_bal": True,
        "M2_bal_explicit": True,
        "NB9_periodic": False,
        "NB9_eq_factors": False,
        "NB9_not_bal": False,
        "ModStern3_eq_factors": False,
        "modstern3_rec": True,
        "modstern3_pow2_one": True,
        "modstern3_freeze": True,
        "modstern3_has_zero": True,
        "modstern2_rec": True,
        "modstern2_periodic": False,
        "depth2bin_rec": True,
        "depth2bin_periodic": False,
    }
    expected_c_fast = {
        "thm5_diff_24": True,
        "thm5_diff_25": True,
        "row16_rec": True,
        "row16_bal": True,
        "row21_rec": True,
        "row21_bal": True,
        "thm6_x16_sync15": True,
        "thm6_x16_sync14": False,
        "thm6_a16_sync15": True,
        "thm6_a16_sync14": False,
        "thm6_x21_sync15": True,
        "thm6_x21_sync14": False,
        "thm6_a21_sync15": True,
        "thm6_a21_sync14": False,
        "thm3_a2_morph_eq": True,
        "thm4_pell3_rec": True,
        "thm4_pell3_aperiodic": False,
        "thm4_degfib_rec": True,
        "thm4_degfib_aperiodic": False,
    }

    out_d = run_walnut_script("verify_paper_d.txt", timeout=120)
    res_d = parse_eval_results(out_d)
    for k, exp in expected_d.items():
        if k not in res_d or res_d[k] != exp:
            raise AssertionError(f"Paper D Walnut assertion mismatch for {k}: got {res_d.get(k)}, expected {exp}")
    print(f"[PASS] All {len(expected_d)} Paper D first-order assertions matched expected values!")

    out_dq = run_walnut_script("verify_paper_d_queries.txt", timeout=120)
    res_dq = parse_eval_results(out_dq)
    expected_dq = {
        "M1_periodic": False, "M1_eq_factors": False, "M1_bal": True,
        "M2_periodic": False, "M2_eq_factors": False, "M2_bal": True,
        "NB9_periodic": False, "NB9_eq_factors": False,
        "ModStern3_periodic_bounded": False, "ModStern3_eq_factors": False,
    }
    for k, exp in expected_dq.items():
        if k not in res_dq or res_dq[k] != exp:
            raise AssertionError(f"queries.txt Walnut assertion mismatch for {k}: got {res_dq.get(k)}, expected {exp}")
    print(f"[PASS] Executed metaseq/examples/walnut_exports/queries.txt ({len(expected_dq)}/{len(expected_dq)} PASS)!")

    out_c = run_walnut_script("verify_paper_c_fast.txt", timeout=120)
    res_c = parse_eval_results(out_c)
    for k, exp in expected_c_fast.items():
        if k not in res_c or res_c[k] != exp:
            raise AssertionError(f"Paper C Walnut assertion mismatch for {k}: got {res_c.get(k)}, expected {exp}")
    print(f"[PASS] All {len(expected_c_fast)} Paper C first-order assertions matched expected values!")

    # Generate a16_slope.mpl, a21_slope.mpl, a24_slope.mpl, a25_slope.mpl
    run_walnut_script("verify_paper_c_complexity.txt", timeout=120)

    res_dir = WALNUT_DIR / "Result"
    specs_cf = [
        ("a16SlopeCert", "a16_slope.mpl", thm6_a16_slope, build_thm6_s4_slope_linrep(TAB4_A16_JUMPS, thm6_a16_slope)),
        ("a21SlopeCert", "a21_slope.mpl", thm6_a21_slope, build_thm6_s4_slope_linrep(TAB4_A21_JUMPS, thm6_a21_slope)),
        ("a24SlopeCert", "a24_slope.mpl", thm5_a24_slope, build_thm5_a24_slope_linrep()),
        ("a25SlopeCert", "a25_slope.mpl", thm5_a25_slope, build_thm5_a25_slope_linrep()),
    ]

    certs: dict[str, dict] = {}
    mpl_meta: dict[str, dict] = {}
    for cert_name, mpl_file, slope_fn, (v_cf, mats_cf, u_cf) in specs_cf:
        v_w, mats_w, u_w = parse_mpl_linear_rep(res_dir / mpl_file, q=2)
        for n in range(1025):
            got_w = eval_linrep(v_w, mats_w, u_w, 2, n)
            exp_cf = slope_fn(n)
            assert got_w == exp_cf, f"{mpl_file} mismatch at n={n}: walnut={got_w}, cf={exp_cf}"
        verify_linrep_range(v_cf, mats_cf, u_cf, 2, slope_fn, 8192, cert_name)
        cert = build_krylov_annihilator_cert(v_w, mats_w, u_w, v_cf, mats_cf, u_cf, q=2)
        certs[cert_name] = cert
        mpl_meta[cert_name] = {
            "walnut_dim": cert["dA"],
            "closed_form_dim": cert["dB"],
            "krylov_dim": cert["r"],
            "dT": cert["dT"],
        }
        print(f"[PASS] {cert_name}: dA={cert['dA']}, dB={cert['dB']}, r={cert['r']}, dT={cert['dT']}")

    lean_path = emit_walnut_certs_cd_lean(certs)
    print(f"[PASS] Emitted Paper C Right-Krylov certificates to {lean_path}")

    summary = {
        "paper_d_assertions": res_d,
        "paper_c_assertions": res_c,
        "paper_c_mpl_certificates": mpl_meta,
    }
    res_json = BASE_DIR / "walnut" / "walnut_cd_results.json"
    res_json.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"[done] Saved summary to {res_json}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
