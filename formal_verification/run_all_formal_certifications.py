"""
Master Layer-4 Formal Machine Certification Runner for Papers A, B, C, & D.
Executes:
1. `metaseq` existing unit test suite (15/15 tests)
2. Direct `Paper_B` Appendix A polytope extractor & audit, PLUS unified A-D LaTeX audit &
   all 8 Suite 3 multi-block Q(sqrt(D)) JSR polytope certificates (`Paper_C` & `Paper_D`)
3. Official Walnut v8.0 theorem prover verification for `Paper_A` & `Paper_B`
   AND `Paper_C` & `Paper_D` (including .mpl -> Right-Krylov bridges)
4. Lean 4 standalone zero-sorry, zero-native_decide build (`lake build`) + `#print axioms` audit
"""

from __future__ import annotations

import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
FORMAL_DIR = ROOT / "formal_verification"
LEAN_DIR = FORMAL_DIR / "lean4"
ELAN_HOME = FORMAL_DIR / ".tools" / "elan"
LAKE_EXE = ELAN_HOME / "bin" / "lake.exe"


def run_step(name: str, cmd: list[str], cwd: Path, extra_env: dict[str, str] | None = None) -> tuple[float, str]:
    t0 = time.time()
    env = os.environ.copy()
    if extra_env:
        env.update(extra_env)
    proc = subprocess.run(cmd, cwd=str(cwd), env=env, capture_output=True, text=True, encoding="utf-8", errors="replace")
    dt = time.time() - t0
    out = (proc.stdout or "") + ("\n" + proc.stderr if proc.stderr else "")
    if proc.returncode != 0:
        raise RuntimeError(f"[{name}] FAILED (rc={proc.returncode}, {dt:.2f}s):\n{out}")
    print(f"[PASS] {name} ({dt:.2f}s)")
    return dt, out


def collect_public_theorems() -> list[str]:
    lean_files = sorted((LEAN_DIR / "MetaSeqFormal").glob("*.lean"))
    theorems: list[str] = []
    for lf in lean_files:
        if lf.name == "AuditAxioms.lean":
            continue
        ns: list[str] = []
        for line in lf.read_text(encoding="utf-8").splitlines():
            m_ns = re.match(r"^\s*namespace\s+([A-Za-z0-9_.]+)", line)
            m_end = re.match(r"^\s*end\s+([A-Za-z0-9_.]+)", line)
            m_thm = re.match(r"^\s*theorem\s+([A-Za-z0-9_.\']+)", line)
            if m_ns:
                ns.extend(m_ns.group(1).split("."))
            elif m_end:
                parts = m_end.group(1).split(".")
                ns = ns[: -len(parts)]
            elif m_thm:
                theorems.append(".".join(ns + [m_thm.group(1)]))
    return theorems


def check_lean_source_hygiene() -> dict[str, int]:
    lean_files = sorted((LEAN_DIR / "MetaSeqFormal").glob("*.lean")) + [LEAN_DIR / "MetaSeqFormal.lean"]
    counts = {
        "files": 0,
        "sorry": 0,
        "native_decide": 0,
        "axiom_decl": 0,
        "unused_binders": 0,
        "public_theorems": 0,
    }
    for lf in lean_files:
        if lf.name == "AuditAxioms.lean":
            continue
        txt = lf.read_text(encoding="utf-8")
        counts["files"] += 1
        stripped = re.sub(r"/-.*?-/", "", txt, flags=re.DOTALL)
        stripped = re.sub(r"--[^\n]*", "", stripped)
        if re.search(r"\bsorry\b", stripped):
            counts["sorry"] += 1
            raise AssertionError(f"Found forbidden `sorry` in {lf}")
        if re.search(r"\bnative_decide\b", stripped):
            counts["native_decide"] += 1
            raise AssertionError(f"Found forbidden `native_decide` in {lf}")
        if re.search(r"^\s*axiom\b", stripped, flags=re.MULTILINE):
            counts["axiom_decl"] += 1
            raise AssertionError(f"Found forbidden `axiom` declaration in {lf}")
        unused_matches = re.findall(r"\(_[A-Za-z0-9_']+\s*:", stripped)
        if unused_matches:
            counts["unused_binders"] += len(unused_matches)
            raise AssertionError(f"Found unused hypothesis binder(s) {unused_matches} in {lf}")

    pub_theorems = collect_public_theorems()
    audit_txt = (LEAN_DIR / "MetaSeqFormal" / "AuditAxioms.lean").read_text(encoding="utf-8")
    audited_cmds = set(re.findall(r"^\s*#print axioms\s+([A-Za-z0-9_.']+)", audit_txt, flags=re.MULTILINE))
    missing = [t for t in pub_theorems if t not in audited_cmds]
    if missing:
        raise AssertionError(f"AuditAxioms.lean is missing {len(missing)} public theorem(s): {missing[:10]}")
    counts["public_theorems"] = len(pub_theorems)
    return counts


def main() -> int:
    summary: dict[str, object] = {}

    # 1. Existing metaseq unit test suite
    dt_tests, _ = run_step(
        "metaseq unit tests",
        [sys.executable, "-m", "unittest", "discover", "-s", "tests", "-v"],
        cwd=ROOT / "metaseq",
    )
    summary["metaseq_tests"] = {"duration_s": round(dt_tests, 2), "passed": True}

    # 2. LaTeX audits & exact Q(sqrt(D)) polytope emitters (Paper B + unified A-D / Suite 3)
    dt_poly_b, _ = run_step(
        "Paper_B LaTeX Appendix A audit",
        [sys.executable, str(FORMAL_DIR / "scripts" / "emit_lean_polytope_certs.py")],
        cwd=ROOT,
    )
    dt_poly_cd, _ = run_step(
        "Unified A-D LaTeX audit & Suite 3 polytopes",
        [sys.executable, str(FORMAL_DIR / "scripts" / "emit_lean_cd_certs.py")],
        cwd=ROOT,
    )
    audit_json = json.loads((FORMAL_DIR / "latex_audit_findings.json").read_text(encoding="utf-8"))
    if audit_json.get("open_findings_count", -1) != 0:
        raise AssertionError(f"Expected 0 open LaTeX/metaseq findings, got: {audit_json}")
    summary["polytope_and_latex_audit"] = {
        "paper_b_duration_s": round(dt_poly_b, 2),
        "paper_cd_duration_s": round(dt_poly_cd, 2),
        "findings": audit_json,
    }

    # 3. Official Walnut v8.0 suites & .mpl Krylov bridges (A+B and C+D)
    dt_walnut_ab, _ = run_step(
        "Walnut v8.0 suite (Paper A & Paper B)",
        [sys.executable, str(FORMAL_DIR / "walnut" / "run_walnut_suite.py")],
        cwd=FORMAL_DIR / "walnut",
    )
    walnut_ab_json = json.loads((FORMAL_DIR / "walnut" / "walnut_results.json").read_text(encoding="utf-8"))

    dt_walnut_cd, _ = run_step(
        "Walnut v8.0 suite (Paper C & Paper D)",
        [sys.executable, str(FORMAL_DIR / "walnut" / "run_walnut_cd.py")],
        cwd=FORMAL_DIR / "walnut",
    )
    walnut_cd_json = json.loads((FORMAL_DIR / "walnut" / "walnut_cd_results.json").read_text(encoding="utf-8"))
    summary["walnut"] = {
        "ab_duration_s": round(dt_walnut_ab, 2),
        "cd_duration_s": round(dt_walnut_cd, 2),
        "ab_results": walnut_ab_json,
        "cd_results": walnut_cd_json,
    }

    # 4. Lean 4 source hygiene + full lake build + axiom audit
    hygiene = check_lean_source_hygiene()
    print(f"[PASS] Lean 4 source hygiene: {hygiene}")
    lean_env = {"ELAN_HOME": str(ELAN_HOME)}
    dt_lean, _ = run_step(
        "Lean 4 full build (MetaSeqFormal A-D)",
        [str(LAKE_EXE), "build"],
        cwd=LEAN_DIR,
        extra_env=lean_env,
    )
    dt_axioms, out_axioms = run_step(
        "Lean 4 #print axioms audit (A-D)",
        [str(LAKE_EXE), "env", "lean", str(LEAN_DIR / "MetaSeqFormal" / "AuditAxioms.lean")],
        cwd=LEAN_DIR,
        extra_env=lean_env,
    )
    ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
    re_none = re.compile(r"^'([^']+)' does not depend on any axioms$")
    re_deps = re.compile(r"^'([^']+)' depends on axioms: \[([^\]]+)\]$")

    audited_theorems: list[str] = []
    axioms_observed: set[str] = set()
    axiom_free_count = 0
    standard_axiom_count = 0

    logical_lines: list[str] = []
    for raw_ln in out_axioms.splitlines():
        if not raw_ln.strip():
            continue
        if (
            logical_lines
            and raw_ln.startswith(" ")
            and "depends on axioms: [" in logical_lines[-1]
            and not logical_lines[-1].endswith("]")
        ):
            logical_lines[-1] = logical_lines[-1] + " " + raw_ln.strip()
        else:
            logical_lines.append(raw_ln.strip())

    for ln in logical_lines:
        m_none = re_none.match(ln)
        m_deps = re_deps.match(ln)
        if m_none:
            audited_theorems.append(m_none.group(1))
            axiom_free_count += 1
        elif m_deps:
            thm_name = m_deps.group(1)
            axs = {a.strip() for a in m_deps.group(2).split(",") if a.strip()}
            disallowed = axs - ALLOWED_AXIOMS
            if disallowed:
                raise AssertionError(
                    f"Theorem {thm_name} uses disallowed axiom(s) {sorted(disallowed)} (full line: {ln})"
                )
            audited_theorems.append(thm_name)
            axioms_observed.update(axs)
            standard_axiom_count += 1
        else:
            raise AssertionError(f"Unexpected line/warning in AuditAxioms output: {ln}")

    if len(audited_theorems) != hygiene["public_theorems"]:
        raise AssertionError(
            f"Expected {hygiene['public_theorems']} audited theorem outputs, got {len(audited_theorems)}"
        )

    print(
        f"[PASS] Audited ALL {len(audited_theorems)} public theorems (Papers A-D): "
        f"axiom_free={axiom_free_count}, standard_axioms={standard_axiom_count}, "
        f"observed={sorted(axioms_observed)}, 0 sorryAx, 0 Lean.ofReduceBool, 0 custom axioms!"
    )

    summary["lean4"] = {
        "build_duration_s": round(dt_lean, 2),
        "axiom_audit_duration_s": round(dt_axioms, 2),
        "hygiene": hygiene,
        "audited_theorem_count": len(audited_theorems),
        "axiom_free_theorem_count": axiom_free_count,
        "standard_axiom_theorem_count": standard_axiom_count,
        "axioms_observed": sorted(axioms_observed),
        "allowed_axioms_only": True,
        "sorryAx_count": 0,
        "ofReduceBool_count": 0,
    }

    out_path = FORMAL_DIR / "formal_certification_summary.json"
    out_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"[DONE] Wrote unified A-D summary to {out_path}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
