#!/usr/bin/env python3
"""
Strict static verifier for LaTeX manuscripts and BibTeX bibliographies:
  - Checks balanced {} braces (ignoring escaped \\{, \\})
  - Checks balanced inline $ math delimiters per paragraph/environment
  - Checks exact stack matching of \\begin{...} / \\end{...}
  - Checks zero duplicate \\label{...} and zero unresolved \\ref / \\eqref
  - Checks every \\citep / \\citet / \\cite key resolves in references.bib
  - Checks every tabular row has matching '&' column count
"""

from __future__ import annotations

from pathlib import Path
import re
import sys


def strip_comments(text: str) -> str:
    out = []
    for line in text.splitlines():
        # Strip unescaped %
        i = 0
        while i < len(line):
            if line[i] == "\\" and i + 1 < len(line):
                i += 2
                continue
            if line[i] == "%":
                line = line[:i]
                break
            i += 1
        out.append(line)
    return "\n".join(out)


def count_tabular_cols(spec: str) -> int:
    # Remove @{...}, >{...}, <{...}, *{n}{...}
    clean = re.sub(r"@\{[^}]*\}", "", spec)
    clean = re.sub(r">[ ]*\{[^}]*\}", "", clean)
    clean = re.sub(r"<[ ]*\{[^}]*\}", "", clean)
    # Expand *{n}{body}
    while True:
        m = re.search(r"\*\{(\d+)\}\{([^}]*)\}", clean)
        if not m:
            break
        clean = clean[: m.start()] + m.group(2) * int(m.group(1)) + clean[m.end() :]
    return sum(1 for ch in clean if ch in "lcrpbmX")


def check_bib(bib_path: Path) -> set[str]:
    text = bib_path.read_text(encoding="utf-8")
    # Check brace balance
    depth = 0
    i = 0
    while i < len(text):
        if text[i] == "\\" and i + 1 < len(text):
            i += 2
            continue
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth < 0:
                raise AssertionError(f"{bib_path}: negative brace depth")
        i += 1
    if depth != 0:
        raise AssertionError(f"{bib_path}: unclosed braces (depth={depth})")
    keys = set(re.findall(r"@\w+\s*\{\s*([^,\s]+)\s*,", text))
    if not keys:
        raise AssertionError(f"{bib_path}: no BibTeX keys found")
    return keys


def verify_paper(paper_dir: Path) -> None:
    tex_path = paper_dir / "main.tex"
    bib_path = paper_dir / "references.bib"
    raw = tex_path.read_text(encoding="utf-8")
    text = strip_comments(raw)

    # 1. Brace balance
    depth = 0
    i = 0
    while i < len(text):
        if text[i] == "\\" and i + 1 < len(text):
            i += 2
            continue
        if text[i] == "{":
            depth += 1
        elif text[i] == "}":
            depth -= 1
            if depth < 0:
                raise AssertionError(f"{tex_path}: negative brace depth at char {i}")
        i += 1
    if depth != 0:
        raise AssertionError(f"{tex_path}: unbalanced braces (final depth={depth})")

    # 2. Inline $ balance (ignoring \$, and checking no $$)
    in_dollar = False
    i = 0
    while i < len(text):
        if text[i] == "\\" and i + 1 < len(text):
            i += 2
            continue
        if text[i] == "$":
            if i + 1 < len(text) and text[i + 1] == "$":
                raise AssertionError(f"{tex_path}: found unrecommended $$ at char {i}")
            in_dollar = not in_dollar
        i += 1
    if in_dollar:
        raise AssertionError(f"{tex_path}: unmatched $ delimiter")

    # 3. Environment matching
    env_stack: list[str] = []
    for m in re.finditer(r"\\(begin|end)\{([^}]+)\}", text):
        kind, env = m.group(1), m.group(2)
        if kind == "begin":
            env_stack.append(env)
        else:
            if not env_stack or env_stack[-1] != env:
                raise AssertionError(f"{tex_path}: mismatched \\end{{{env}}}, stack={env_stack}")
            env_stack.pop()
    if env_stack:
        raise AssertionError(f"{tex_path}: unclosed environments {env_stack}")

    # 4. Labels and references
    labels = re.findall(r"\\label\{([^}]+)\}", text)
    if len(labels) != len(set(labels)):
        dups = [l for l in labels if labels.count(l) > 1]
        raise AssertionError(f"{tex_path}: duplicate labels {set(dups)}")
    label_set = set(labels)
    refs = re.findall(r"\\(?:eq)?ref\{([^}]+)\}", text)
    missing_refs = [r for r in refs if r not in label_set]
    if missing_refs:
        raise AssertionError(f"{tex_path}: unresolved references {missing_refs}")

    # 5. BibTeX citations
    bib_keys = check_bib(bib_path)
    cites = []
    for grp in re.findall(r"\\cite[tp]?(?:\[[^\]]*\])?\{([^}]+)\}", text):
        for k in grp.split(","):
            cites.append(k.strip())
    missing_cites = [c for c in cites if c not in bib_keys]
    if missing_cites:
        raise AssertionError(f"{tex_path}: unresolved citations {missing_cites}")

    # 6. Tabular column count audit (use balanced-brace parser for column spec!)
    tab_checked = 0
    pos = 0
    marker = "\\begin{tabular}"
    while True:
        idx = text.find(marker, pos)
        if idx == -1:
            break
        i = idx + len(marker)
        while i < len(text) and text[i].isspace():
            i += 1
        assert text[i] == "{", f"{tex_path}: expected {{ after \\begin{{tabular}}"
        d = 1
        start_spec = i + 1
        i += 1
        while i < len(text) and d > 0:
            if text[i] == "\\" and i + 1 < len(text):
                i += 2
                continue
            if text[i] == "{":
                d += 1
            elif text[i] == "}":
                d -= 1
            i += 1
        spec = text[start_spec : i - 1]
        end_idx = text.find("\\end{tabular}", i)
        assert end_idx != -1, f"{tex_path}: missing \\end{{tabular}}"
        body = text[i:end_idx]
        pos = end_idx + len("\\end{tabular}")
        tab_checked += 1
        ncols = count_tabular_cols(spec)
        rows = re.split(r"\\\\(?:\[[^\]]*\])?", body)
        for r in rows:
            rc = re.sub(r"\\(?:toprule|midrule|bottomrule|hline|cline\{[^}]*\})", "", r).strip()
            if not rc or "\\multicolumn" in rc:
                continue
            amps = len(re.findall(r"(?<!\\)&", rc))
            if amps + 1 != ncols:
                raise AssertionError(
                    f"{tex_path}: tabular row has {amps+1} cols, expected {ncols}: {rc[:80]}"
                )

    print(
        f"[LATEX VERIFIED] {tex_path.name} ({paper_dir.name}): "
        f"labels={len(labels)}, refs={len(refs)}, cites={len(set(cites))}/{len(bib_keys)}, "
        f"tables={tab_checked}, braces=OK, envs=OK"
    )


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[2]
    verify_paper(root / "Paper_C")
    verify_paper(root / "Paper_D")
