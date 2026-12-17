"""
Command-line interface for MetaSeq.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path

from .dfao import compile_meta_auto
from .dsl import parse_meta_auto, parse_meta_regular
from .jsr import certify_jsr_polytope
from .regular import compile_meta_regular
from .walnut import export_walnut, export_walnut_predicates


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="metaseq",
        description="Compile self-referential divide-and-conquer recurrences to minimal DFAOs, Walnut automata, minimal k-regular representations, and exact JSR certificates.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p_auto = sub.add_parser("compile-auto", help="Compile a meta-automatic spec to a minimal q-DFAO")
    p_auto.add_argument("spec_file", type=Path, help="Path to declarative recurrence spec")
    p_auto.add_argument("--walnut", type=Path, default=None, help="Output Walnut .txt path")
    p_auto.add_argument("--name", type=str, default="A", help="Automaton name for Walnut")
    p_auto.add_argument("--lsb-kernel", action="store_true", help="Also compute exact LSB kernel size")
    p_auto.add_argument("--prefix", type=int, default=20, help="Number of initial terms to print")

    p_reg = sub.add_parser("compile-regular", help="Compile a mod-m meta-regular spec to minimal k-regular representation")
    p_reg.add_argument("spec_file", type=Path, help="Path to declarative meta-regular spec")
    p_reg.add_argument("--certify-jsr", action="store_true", help="Attempt exact Q(sqrt(D)) JSR polytope certification")
    p_reg.add_argument("--max-smp-len", type=int, default=4, help="Maximum SMP length for JSR search")
    p_reg.add_argument("--prefix", type=int, default=20, help="Number of initial terms to print")

    args = parser.parse_args(argv)
    text = args.spec_file.read_text(encoding="utf-8")

    if args.command == "compile-auto":
        spec = parse_meta_auto(text)
        dfao, stats = compile_meta_auto(spec)
        if args.lsb_kernel:
            lsb_sz, complete = dfao.exact_lsb_kernel_size()
            stats["exact_lsb_kernel_size"] = lsb_sz
            stats["lsb_kernel_complete"] = complete
        if args.walnut is not None:
            args.walnut.parent.mkdir(parents=True, exist_ok=True)
            args.walnut.write_text(export_walnut(dfao, name=args.name), encoding="utf-8")
        stats["prefix"] = dfao.eval_prefix(args.prefix)
        print(json.dumps(stats, indent=2))
        return 0

    if args.command == "compile-regular":
        spec = parse_meta_regular(text)
        rep, stats = compile_meta_regular(spec)
        stats["prefix"] = rep.eval_prefix(args.prefix)
        if args.certify_jsr:
            cert = certify_jsr_polytope(rep.matrices, max_smp_len=args.max_smp_len)
            stats["jsr_verified"] = cert.verified
            stats["jsr_smp"] = cert.dominant_smp_word
            stats["jsr_rate"] = cert.dominant_rate_float
            stats["jsr_field_D"] = cert.dominant_D
            stats["jsr_lam_L"] = str(cert.dominant_lam_L)
        print(json.dumps(stats, indent=2))
        return 0

    return 1


if __name__ == "__main__":
    raise SystemExit(main())
