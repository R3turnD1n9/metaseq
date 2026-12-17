# MetaSeq

**MetaSeq** is a dependency-free Python 3.10+ symbolic compiler, benchmark suite, and formal-verification artifact platform for self-referential divide-and-conquer sequences ($q$-meta-automatic and $k$-meta-regular sequences).

## Repository Layout

- `metaseq/`: Core pure-Python library and CLI (`metaseq.dsl`, `metaseq.dfao`, `metaseq.walnut`, `metaseq.regular`, `metaseq.jsr`), unit tests (`metaseq/tests/`), and example `.msq` / Walnut specifications (`metaseq/examples/`).
- `experiments/`: Reproducible evaluation and discovery suites, including the 34-instance compiler benchmark platform (`experiments/D_compiler_benchmarks/run_benchmarks.py`, `benchmark_results.json`, `report_D.md`) alongside companion experimental scripts in `experiments/AB/` and `experiments/C_abelian_and_lucas/`.
- `formal_verification/`: Machine-checked verification suite containing the standalone Lean 4 library `MetaSeqFormal` (`formal_verification/lean4/`, 306 public theorems), Walnut v8.0 theorem-prover scripts (`formal_verification/walnut/`), and the unified runner (`formal_verification/run_all_formal_certifications.py`).

## Installation

Requires Python `>= 3.10` with zero third-party runtime dependencies:

```bash
pip install -e ./metaseq
```

You can also run directly without installing by setting `PYTHONPATH=metaseq`.

## Quickstart CLI

Compile a finite-alphabet $q$-meta-automatic recurrence, compute its exact algebraic LSB $q$-kernel cardinality, and export a Walnut `msd_q` automaton:

```bash
python -m metaseq compile-auto metaseq/examples/M1.msq --lsb-kernel --walnut M1_out.txt --name M1
```

Compile a modulo-$m$ $k$-meta-regular recurrence to its minimal linear representation and generate an exact $\mathbb{Q}(\sqrt{D})$ invariant polytope JSR certificate:

```bash
python -m metaseq compile-regular metaseq/examples/b2.msq --certify-jsr --max-smp-len 3
```

## Verification and Benchmarks

1. **Unit tests (15 tests)**:

   ```bash
   python -m unittest discover -s metaseq/tests -v
   ```

2. **34-instance compiler benchmark platform** (10 meta-automatic DFAOs, 16 skew-product Hankel minimizations, and 8 multi-block $\mathbb{Q}(\sqrt{D})$ JSR certifications):

   ```bash
   python experiments/D_compiler_benchmarks/run_benchmarks.py
   ```

3. **Lean 4 formalization** (inside `formal_verification/lean4/` with Lean 4 installed):

   ```bash
   cd formal_verification/lean4
   lake build
   lake env lean MetaSeqFormal/AuditAxioms.lean
   ```

## License

Released under the [MIT License](LICENSE).
