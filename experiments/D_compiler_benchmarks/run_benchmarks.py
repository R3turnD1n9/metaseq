#!/usr/bin/env python3
"""
Benchmark Suite and Walnut Exporter for Paper D (MetaSeq Tool Paper).
Runs Suites 1, 2, and 3, exports Walnut .txt files + query templates,
and saves results to benchmark_results.json and report_D.md.
"""

from __future__ import annotations

import json
import math
import os
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "metaseq"))

from metaseq import (
    certify_jsr_polytope,
    compile_meta_auto,
    compile_meta_regular,
    discover_linear_rep_from_prefix,
    export_walnut,
    export_walnut_predicates,
    parse_meta_auto,
    parse_meta_regular,
    parse_walnut,
)


AUTO_SPECS = [
    (
        "M1",
        """
        name: M1
        base: 2
        alphabet: {0, 1}
        init: [0, 1, 1, 0]
        n1: 1
        a(4*n) = a(n)
        a(4*n + 1) = 1 - a(n)
        a(4*n + 2) = a(2*n + 1 - a(n))
        a(4*n + 3) = 1 - a(2*n + 1 - a(n))
        """,
        True,
    ),
    (
        "M2",
        """
        name: M2
        base: 2
        alphabet: {0, 1}
        init: [0, 1, 1, 0]
        n1: 1
        a(4*n) = a(2*n + a(n))
        a(4*n + 1) = 1 - a(2*n + a(n))
        a(4*n + 2) = a(2*n + 1 - a(n))
        a(4*n + 3) = 1 - a(2*n + 1 - a(n))
        """,
        True,
    ),
    (
        "NB9",
        """
        name: NB9
        base: 2
        alphabet: {0, 1}
        init: [0, 1, 0, 0]
        n1: 1
        a(4*n) = a(n)
        a(4*n + 1) = a(n)
        a(4*n + 2) = 1 - a(2*n)
        a(4*n + 3) = a(2*n + a(n))
        """,
        False,
    ),
    (
        "ModStern2",
        """
        name: ModStern2
        base: 2
        alphabet: {0, 1}
        init: [0, 1]
        n1: 1
        a(2*n) = a(n)
        a(2*n + 1) = (a(n) + a(n + a(n))) % 2
        """,
        False,
    ),
    (
        "ModStern3",
        """
        name: ModStern3
        base: 2
        alphabet: {0, 1, 2}
        init: [0, 1]
        n1: 1
        a(2*n) = a(n)
        a(2*n + 1) = (a(n) + a(n + a(n))) % 3
        """,
        False,
    ),
    (
        "ModStern4",
        """
        name: ModStern4
        base: 2
        alphabet: {0, 1, 2, 3}
        init: [0, 1]
        n1: 1
        a(2*n) = a(n)
        a(2*n + 1) = (a(n) + a(n + a(n))) % 4
        """,
        False,
    ),
    (
        "ModStern5",
        """
        name: ModStern5
        base: 2
        alphabet: {0, 1, 2, 3, 4}
        init: [0, 1]
        n1: 1
        a(2*n) = a(n)
        a(2*n + 1) = (a(n) + a(n + a(n))) % 5
        """,
        False,
    ),
    (
        "T6",
        """
        name: T6
        base: 2
        alphabet: {0, 1}
        init: [0, 1, 1, 0, 0, 1, 1, 0]
        n1: 2
        a(2*n) = a(n - 2 * a(n - 1)) ^ a(n + 1)
        a(2*n + 1) = 1 ^ a(n + 2 * a(n - 1))
        """,
        False,
    ),
    (
        "Depth2Bin",
        """
        name: Depth2Bin
        base: 2
        alphabet: {0, 1}
        init: [0, 1, 1, 0, 1, 0]
        n1: 3
        a(2*n) = a(n - a(n - 1 - a(n - 2)))
        a(2*n + 1) = 1 - a(n + a(n - a(n - 1)))
        """,
        False,
    ),
    (
        "TernaryCarry",
        """
        name: TernaryCarry
        base: 3
        alphabet: {0, 1, 2}
        init: [0, 1, 2, 1, 2, 0]
        n1: 2
        a(3*n) = a(n - a(n - 1))
        a(3*n + 1) = (a(n) + a(n + a(n))) % 3
        a(3*n + 2) = (2 - a(n + a(n - 1))) % 3
        """,
        False,
    ),
]


REGULAR_SPECS = [
    (
        "a_2 (Proto)",
        """
        name: a_2
        base: 2
        modulus: 2
        init: [0, 1]
        n0: 1
        a(2*n) = a(n)
        a(2*n + 1) = a(n) + a(n + (0 if (a(n) % 2) == 0 else 1))
        """,
    ),
    (
        "a_3",
        """
        name: a_3
        base: 2
        modulus: 3
        init: [0, 1]
        n0: 1
        a(2*n) = a(n)
        a(2*n + 1) = a(n) + a(n + (0 if (a(n) % 3) == 0 else 1))
        """,
    ),
    (
        "a_4",
        """
        name: a_4
        base: 2
        modulus: 4
        init: [0, 1]
        n0: 1
        a(2*n) = a(n)
        a(2*n + 1) = a(n) + a(n + (0 if (a(n) % 4) == 0 else 1))
        """,
    ),
    (
        "a_5",
        """
        name: a_5
        base: 2
        modulus: 5
        init: [0, 1]
        n0: 1
        a(2*n) = a(n)
        a(2*n + 1) = a(n) + a(n + (0 if (a(n) % 5) == 0 else 1))
        """,
    ),
    (
        "a_6",
        """
        name: a_6
        base: 2
        modulus: 6
        init: [0, 1]
        n0: 1
        a(2*n) = a(n)
        a(2*n + 1) = a(n) + a(n + (0 if (a(n) % 6) == 0 else 1))
        """,
    ),
    (
        "Proto_m3",
        """
        name: Proto_m3
        base: 2
        modulus: 3
        init: [0, 1]
        n0: 1
        a(2*n) = a(n)
        a(2*n + 1) = a(n) + a(n + (a(n) % 3))
        """,
    ),
    (
        "W03_m2",
        """
        name: W03_m2
        base: 2
        modulus: 2
        init: [0, 1]
        n0: 1
        a(2*n) = a(n) + a(n + 1 - (a(n) % 2))
        a(2*n + 1) = 2*a(n) + a(n + 1 - (a(n) % 2))
        """,
    ),
    (
        "W39_m2",
        """
        name: W39_m2
        base: 2
        modulus: 2
        init: [0, 1]
        n0: 1
        a(2*n) = a(n) + a(n - 1 + (a(n) % 2))
        a(2*n + 1) = 2*a(n) + a(n + 1 - (a(n) % 2))
        """,
    ),
    (
        "b_2",
        """
        name: b_2
        base: 2
        modulus: 2
        init: [0, 1]
        n0: 1
        a(2*n) = a(n)
        a(2*n + 1) = a(n) + a(n + 1 - (a(n) % 2))
        """,
    ),
    (
        "b_4",
        """
        name: b_4
        base: 2
        modulus: 4
        init: [0, 1]
        n0: 1
        a(2*n) = a(n)
        a(2*n + 1) = a(n) + a(n + (1 if (a(n) % 4) == 0 else 0))
        """,
    ),
    (
        "V1_TM_Stern",
        """
        name: V1_TM_Stern
        base: 2
        modulus: 2
        init: [0, 1]
        n0: 1
        a(2*n) = a(n)
        a(2*n + 1) = a(n) + 2*a(n + (a(n) % 2)) + 1
        """,
    ),
    (
        "B2_14",
        """
        name: B2_14
        base: 2
        modulus: 2
        init: [0, 1, 1, 2]
        n0: 1
        a(4*n) = a(2*n + (a(n) % 2))
        a(4*n + 1) = a(2*n + (a(n) % 2))
        a(4*n + 2) = a(2*n + 1 - (a(n) % 2)) + a(n)
        a(4*n + 3) = a(2*n + (a(n) % 2)) + a(n)
        """,
    ),
    (
        "M2_min_lift",
        """
        name: M2_min_lift
        base: 2
        modulus: 2
        init: [0, 1, 1, 0]
        n0: 1
        a(4*n) = a(2*n + (a(n) % 2))
        a(4*n + 1) = a(2*n + (a(n) % 2)) + 1
        a(4*n + 2) = a(2*n + 1 - (a(n) % 2))
        a(4*n + 3) = a(2*n + 1 - (a(n) % 2)) + 1
        """,
    ),
    (
        "M2_mul3_both",
        """
        name: M2_mul3_both
        base: 2
        modulus: 2
        init: [0, 1, 1, 0]
        n0: 1
        a(4*n) = a(2*n + (a(n) % 2))
        a(4*n + 1) = 3*a(2*n + (a(n) % 2)) + 1
        a(4*n + 2) = a(2*n + 1 - (a(n) % 2))
        a(4*n + 3) = 3*a(2*n + 1 - (a(n) % 2)) + 1
        """,
    ),
    (
        "M2_add_c2_2",
        """
        name: M2_add_c2_2
        base: 2
        modulus: 2
        init: [0, 1, 1, 0]
        n0: 1
        a(4*n) = a(2*n + (a(n) % 2)) + 4*a(n)
        a(4*n + 1) = a(2*n + (a(n) % 2)) + 4*a(n) + 1
        a(4*n + 2) = a(2*n + 1 - (a(n) % 2)) + 4*a(n)
        a(4*n + 3) = a(2*n + 1 - (a(n) % 2)) + 4*a(n) + 1
        """,
    ),
    (
        "M2_S1_shift_in_diff",
        """
        name: M2_S1_shift_in_diff
        base: 2
        modulus: 2
        init: [0, 1, 1, 0]
        n0: 1
        a(4*n) = a(2*n + (a(n) % 2))
        a(4*n + 1) = a(2*n + (a(n) % 2)) + 2*a(n + 1) + 1
        a(4*n + 2) = a(2*n + 1 - (a(n) % 2))
        a(4*n + 3) = a(2*n + 1 - (a(n) % 2)) + 2*a(n + 1) + 1
        """,
    ),
]


def main():
    walnut_dir = ROOT / "metaseq" / "examples" / "walnut_exports"
    walnut_dir.mkdir(parents=True, exist_ok=True)
    results = {"suite1": [], "suite2": [], "suite3": []}

    print("=" * 76)
    print("SUITE 1: Finite-Alphabet Compilation, Exact LSB Kernel, & Walnut Export")
    print("=" * 76)
    query_chunks = []
    for name, txt, bal in AUTO_SPECS:
        spec = parse_meta_auto(txt)
        dfao, st = compile_meta_auto(spec, verify_length=4096)
        lsb_sz, lsb_exact = dfao.exact_lsb_kernel_size(max_states=10000)
        wtxt = export_walnut(dfao, name=name)
        parsed = parse_walnut(wtxt)
        assert parsed.eval_prefix(2048) == dfao.eval_prefix(2048)
        if name in ("M1", "M2", "NB9", "ModStern3"):
            (walnut_dir / f"{name}.txt").write_text(wtxt, encoding="utf-8")
            query_chunks.append(
                export_walnut_predicates(name, dfao.q, balanced=bal, lsb_kernel_states=lsb_sz)
            )
        row = {
            **st,
            "exact_lsb_kernel": lsb_sz,
            "lsb_complete": lsb_exact,
            "walnut_roundtrip": True,
        }
        results["suite1"].append(row)
        lsb_label = str(lsb_sz) if lsb_exact else f">={lsb_sz}"
        print(
            f"  {name:14s}: q={st['q']} t={st['t']} |A|={st['alphabet_size']} "
            f"D_opt={st['D']:2d} (D_ana={st['D_analytic']:2d}) raw={st['raw_states']:4d} "
            f"MSB={st['min_msb_states']:3d} LSB={lsb_label:>7s} time={st['compile_ms']:7.2f}ms"
        )
    (walnut_dir / "queries.txt").write_text("\n".join(query_chunks), encoding="utf-8")

    print("\n" + "=" * 76)
    print("SUITE 2: Constructive Skew-Product Compilation & Hankel Minimization")
    print("=" * 76)
    compiled_reps = {}
    for name, txt in REGULAR_SPECS:
        spec = parse_meta_regular(txt)
        rep, st = compile_meta_regular(spec, verify_length=4096)
        compiled_reps[name] = rep
        results["suite2"].append(st)
        print(
            f"  {name:20s}: k={st['k']} t={st['t']} m={st['modulus']} mod_MSB={st['mod_msb_states']:2d} "
            f"raw_dim={st['raw_tensor_dim']:4d} rank_K={st['rank_K']:2d} rank_k={st['rank_k']:2d} "
            f"mism={st['mismatches']} time={st['compile_ms']:7.2f}ms"
        )

    print("\n" + "=" * 76)
    print("SUITE 3: Automated Block-Triangularization & Q(sqrt(D)) JSR Certification")
    print("=" * 76)
    jsr_targets = [
        ("a_2 (Proto)", 2),
        ("W03_m2", 2),
        ("b_2", 3),
        ("V1_TM_Stern", 4),
        ("B2_14", 2),
        ("M2_mul3_both", 4),
        ("M2_add_c2_2", 2),
    ]
    for name, smp_len in jsr_targets:
        rep = compiled_reps[name]
        t0 = time.perf_counter()
        cert = certify_jsr_polytope(rep.matrices, max_smp_len=smp_len)
        ms = round((time.perf_counter() - t0) * 1000.0, 2)
        b_dims = [bc.dim for bc in cert.block_certs]
        k_verts = [len(bc.vertices) for bc in cert.block_certs]
        wits_cnt = sum(len(bc.witnesses) for bc in cert.block_certs)
        entry = {
            "name": name,
            "rank": rep.d,
            "block_dims": b_dims,
            "smp_word": cert.dominant_smp_word,
            "L": cert.dominant_L,
            "D": cert.dominant_D,
            "lam_L": str(cert.dominant_lam_L),
            "rate": round(cert.dominant_rate_float, 6),
            "exponent": round(math.log2(cert.dominant_rate_float), 6),
            "vertices": k_verts,
            "witnesses": wits_cnt,
            "verified": cert.verified,
            "cert_ms": ms,
        }
        results["suite3"].append(entry)
        print(
            f"  {name:16s}: d={rep.d} blocks={b_dims} smp={cert.dominant_smp_word} (L={cert.dominant_L}) "
            f"D={cert.dominant_D:3d} rate={entry['rate']:.6f} exp={entry['exponent']:.6f} "
            f"K={k_verts} wits={wits_cnt} verified={cert.verified} time={ms}ms"
        )

    # Also certify Paper C's rank-5 abelian complexity representation of a_2 mod 2!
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
    assert rep_ab is not None
    t0 = time.perf_counter()
    cert_ab = certify_jsr_polytope(rep_ab.matrices, max_smp_len=2)
    ms_ab = round((time.perf_counter() - t0) * 1000.0, 2)
    entry_ab = {
        "name": "rho_ab(a_2 mod 2)",
        "rank": rep_ab.d,
        "block_dims": [bc.dim for bc in cert_ab.block_certs],
        "smp_word": cert_ab.dominant_smp_word,
        "L": cert_ab.dominant_L,
        "D": cert_ab.dominant_D,
        "lam_L": str(cert_ab.dominant_lam_L),
        "rate": round(cert_ab.dominant_rate_float, 6),
        "exponent": round(math.log2(cert_ab.dominant_rate_float), 6),
        "vertices": [len(bc.vertices) for bc in cert_ab.block_certs],
        "witnesses": sum(len(bc.witnesses) for bc in cert_ab.block_certs),
        "verified": cert_ab.verified,
        "cert_ms": ms_ab,
    }
    results["suite3"].append(entry_ab)
    print(
        f"  {'rho_ab(a2 mod 2)':16s}: d={rep_ab.d} blocks={entry_ab['block_dims']} smp={cert_ab.dominant_smp_word} "
        f"D={cert_ab.dominant_D:3d} rate={entry_ab['rate']:.6f} exp={entry_ab['exponent']:.6f} "
        f"K={entry_ab['vertices']} wits={entry_ab['witnesses']} verified={cert_ab.verified} time={ms_ab}ms"
    )

    out_dir = Path(__file__).resolve().parent
    (out_dir / "benchmark_results.json").write_text(json.dumps(results, indent=2), encoding="utf-8")

    # Write report_D.md
    lines = [
        "# Paper D Benchmark Report (`MetaSeq`)",
        "",
        "## Suite 1: Finite-Alphabet Compilation, Window Tightening, Exact LSB Kernel, & Walnut Export",
        "",
        "| Name | $(q,t,|\\mathcal{A}|)$ | $(M,N)$ | $D_{\\mathrm{opt}}$ ($D_{\\mathrm{ana}}$) | Raw | Min MSB | Exact LSB Kernel | Time (ms) |",
        "| :--- | :---: | :---: | :---: | ---: | ---: | ---: | ---: |",
    ]
    for r in results["suite1"]:
        lsb_s = str(r["exact_lsb_kernel"]) if r["lsb_complete"] else f"$\\ge {r['exact_lsb_kernel']}$"
        lines.append(
            f"| `{r['name']}` | $({r['q']},{r['t']},{r['alphabet_size']})$ | $({r['M']},{r['N']})$ | "
            f"${r['D']}$ (${r['D_analytic']}$) | {r['raw_states']} | {r['min_msb_states']} | {lsb_s} | {r['compile_ms']} |"
        )
    lines.extend([
        "",
        "## Suite 2: Skew-Product Block-Tensor Compilation & Exact Hankel Minimization",
        "",
        "| Name | $(k,t,m)$ | Mod MSB | Raw Tensor Dim | $\\operatorname{rank}_K$ | $\\operatorname{rank}_k$ | Time (ms) |",
        "| :--- | :---: | ---: | ---: | ---: | ---: | ---: |",
    ])
    for r in results["suite2"]:
        lines.append(
            f"| `{r['name']}` | $({r['k']},{r['t']},{r['modulus']})$ | {r['mod_msb_states']} | "
            f"{r['raw_tensor_dim']} | {r['rank_K']} | {r['rank_k']} | {r['compile_ms']} |"
        )
    lines.extend([
        "",
        "## Suite 3: Automated Block-Triangularization & Exact $\\mathbb{Q}(\\sqrt{D})$ JSR Certification",
        "",
        "| Name | Rank $d$ | Blocks | SMP $w$ ($L$) | Field $D$ | Exact $\\rho^*$ | Exp | Vertices $K$ | Witnesses | Verified | Time (ms) |",
        "| :--- | ---: | :---: | :---: | ---: | ---: | ---: | :---: | ---: | :---: | ---: |",
    ])
    for r in results["suite3"]:
        lines.append(
            f"| `{r['name']}` | {r['rank']} | `{r['block_dims']}` | `{r['smp_word']}` ({r['L']}) | {r['D']} | "
            f"{r['rate']} | {r['exponent']} | `{r['vertices']}` | {r['witnesses']} | {r['verified']} | {r['cert_ms']} |"
        )
    (out_dir / "report_D.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\nSaved benchmark_results.json and report_D.md successfully.")


if __name__ == "__main__":
    main()
