# MetaSeq

**MetaSeq** is a pure-Python symbolic compiler and algebraic certifier for self-referential divide-and-conquer sequences ($q$-meta-automatic and $k$-meta-regular sequences).

## Capabilities

- **Declarative DSL & Static Contractivity Analysis (`metaseq.dsl`)**: Parses finite-alphabet meta-automatic and mod-$m$ meta-regular recurrences, infers sound nested offset intervals, and catches boundary violations (`non_power_scaling`, `same_level_feedback`).
- **Constructive DFAO Compiler & Walnut Export (`metaseq.dfao`, `metaseq.walnut`)**: Compiles strictly contractive finite-alphabet nested recurrences directly into minimal MSB-first $q$-DFAOs, computes exact algebraic LSB $q$-kernel sizes without empirical prefix truncation, and emits Walnut `msd_q` automaton and predicate files.
- **Constructive Skew-Product Compiler & Exact Hankel Minimization (`metaseq.regular`)**: Compiles strictly contractive mod-$m$ feedback (or externally switched) $k$-meta-regular recurrences via sparse block-monomial tensor lifting, exact LSB-transpose base-$k^t \to k$ unfolding, and two-sided $\mathbb{Q}$-Krylov minimization.
- **Exact Quadratic-Field JSR Certification (`metaseq.jsr`)**: Performs rational block-triangularization, SMP search, and exact Protasov–Guglielmi extremal polytope certification in $\mathbb{Q}(\sqrt{D})$ arithmetic.

## Quick Verification

```bash
pip install -e .
python -m unittest discover -s tests -v
python -m metaseq compile-auto examples/M1.msq --lsb-kernel
python -m metaseq compile-regular examples/b2.msq --certify-jsr --max-smp-len 3
```
