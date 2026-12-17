"""
MetaSeq: Constructive Automata Compilation, Exact Hankel Minimization,
and Algebraic JSR Certification for Self-Referential Sequences.
"""

from .dfao import (
    DFAO,
    MetaAutoSpec,
    analytic_window_bounds,
    compile_meta_auto,
    minimal_window_bounds,
)
from .dsl import (
    BoundaryViolationError,
    MetaRegularSpec,
    SpecParseError,
    parse_meta_auto,
    parse_meta_regular,
)
from .jsr import (
    BlockJSRCertificate,
    FullJSRCertificate,
    QExt,
    block_triangularize,
    certify_jsr_polytope,
    charpoly_exact,
    find_candidate_smp,
    verify_polytope_certificate,
)
from .regular import (
    LinearRepresentation,
    compile_external_switch_stern,
    compile_meta_regular,
    discover_linear_rep_from_prefix,
)
from .walnut import (
    export_walnut,
    export_walnut_predicates,
    parse_walnut,
)

__all__ = [
    "DFAO",
    "MetaAutoSpec",
    "MetaRegularSpec",
    "LinearRepresentation",
    "QExt",
    "BlockJSRCertificate",
    "FullJSRCertificate",
    "SpecParseError",
    "BoundaryViolationError",
    "parse_meta_auto",
    "parse_meta_regular",
    "minimal_window_bounds",
    "analytic_window_bounds",
    "compile_meta_auto",
    "compile_meta_regular",
    "compile_external_switch_stern",
    "discover_linear_rep_from_prefix",
    "export_walnut",
    "export_walnut_predicates",
    "parse_walnut",
    "charpoly_exact",
    "block_triangularize",
    "find_candidate_smp",
    "certify_jsr_polytope",
    "verify_polytope_certificate",
]
