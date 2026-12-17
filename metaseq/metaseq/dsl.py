"""
Safe AST-based declarative DSL parser and static contractivity / boundary analyzer
for generalized q-meta-automatic and mod-m k-meta-regular recurrences.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
import re
from typing import Callable

from .dfao import MetaAutoSpec


class SpecParseError(ValueError):
    """Raised on malformed declarative recurrence specification."""


class BoundaryViolationError(ValueError):
    """Raised when a specification violates strict contractivity or q-power scaling."""

    def __init__(self, kind: str, message: str):
        self.kind = kind
        super().__init__(f"[{kind}] {message}")


def _is_power_of(val: int, base: int) -> tuple[bool, int]:
    if val < 1:
        return False, -1
    if val == 1:
        return True, 0
    e = 0
    x = val
    while x % base == 0:
        x //= base
        e += 1
    return x == 1, e


def _eval_const_ast(node: ast.AST) -> int:
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return node.value
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -_eval_const_ast(node.operand)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.UAdd):
        return _eval_const_ast(node.operand)
    if isinstance(node, ast.BinOp):
        l = _eval_const_ast(node.left)
        r = _eval_const_ast(node.right)
        if isinstance(node.op, ast.Add):
            return l + r
        if isinstance(node.op, ast.Sub):
            return l - r
        if isinstance(node.op, ast.Mult):
            return l * r
        if isinstance(node.op, ast.Pow):
            return l ** r
        if isinstance(node.op, ast.FloorDiv):
            return l // r
        if isinstance(node.op, ast.Mod):
            return l % r
    raise SpecParseError(f"Expected integer constant expression, got {ast.dump(node)}")


def _extract_linear_n_expr(node: ast.AST) -> tuple[int, ast.AST | None]:
    """
    Decompose an index expression into (coeff_of_n, remaining_offset_ast_or_None).
    For example: 2*n + 1 - a(n) -> (2, 1 - a(n)), n -> (1, None), 2*n -> (2, None).
    """
    # Collect additive terms with signs
    terms: list[tuple[int, ast.AST]] = []

    def walk(cur: ast.AST, sign: int):
        if isinstance(cur, ast.BinOp) and isinstance(cur.op, ast.Add):
            walk(cur.left, sign)
            walk(cur.right, sign)
        elif isinstance(cur, ast.BinOp) and isinstance(cur.op, ast.Sub):
            walk(cur.left, sign)
            walk(cur.right, -sign)
        elif isinstance(cur, ast.UnaryOp) and isinstance(cur.op, ast.USub):
            walk(cur.operand, -sign)
        elif isinstance(cur, ast.UnaryOp) and isinstance(cur.op, ast.UAdd):
            walk(cur.operand, sign)
        else:
            terms.append((sign, cur))

    walk(node, 1)
    n_coeff = 0
    off_parts: list[tuple[int, ast.AST]] = []
    for sign, t in terms:
        if isinstance(t, ast.Name) and t.id == "n":
            n_coeff += sign
        elif (
            isinstance(t, ast.BinOp)
            and isinstance(t.op, ast.Mult)
            and (
                (isinstance(t.right, ast.Name) and t.right.id == "n")
                or (isinstance(t.left, ast.Name) and t.left.id == "n")
            )
        ):
            other = t.left if (isinstance(t.right, ast.Name) and t.right.id == "n") else t.right
            c = _eval_const_ast(other)
            n_coeff += sign * c
        else:
            off_parts.append((sign, t))

    if not off_parts:
        return n_coeff, None

    def signed_ast(sign: int, expr: ast.AST) -> ast.AST:
        if sign == 1:
            return expr
        return ast.UnaryOp(op=ast.USub(), operand=expr)

    acc = signed_ast(off_parts[0][0], off_parts[0][1])
    for sign, expr in off_parts[1:]:
        if sign == 1:
            acc = ast.BinOp(left=acc, op=ast.Add(), right=expr)
        else:
            acc = ast.BinOp(left=acc, op=ast.Sub(), right=expr)
    return n_coeff, acc


def _contains_bare_n(node: ast.AST) -> bool:
    """Return True iff 'n' appears outside any sequence call argument."""
    if isinstance(node, ast.Name) and node.id == "n":
        return True
    if isinstance(node, ast.Call):
        return False
    return any(_contains_bare_n(ch) for ch in ast.iter_child_nodes(node))


def _eval_index_expr(
    node: ast.AST,
    eval_call: Callable[[int, int], int],
    n_val: int | None = None,
    direct_arr: list[int] | None = None,
) -> int:
    """Evaluate an integer/boolean/mod expression with recursive sequence calls."""
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return int(node.value)
    if isinstance(node, ast.UnaryOp):
        v = _eval_index_expr(node.operand, eval_call, n_val, direct_arr)
        if isinstance(node.op, ast.USub):
            return -v
        if isinstance(node.op, ast.UAdd):
            return +v
        if isinstance(node.op, ast.Invert):
            return ~v
        if isinstance(node.op, ast.Not):
            return int(not v)
        raise SpecParseError(f"Unsupported unary op {node.op}")
    if isinstance(node, ast.BinOp):
        l = _eval_index_expr(node.left, eval_call, n_val, direct_arr)
        r = _eval_index_expr(node.right, eval_call, n_val, direct_arr)
        op = node.op
        if isinstance(op, ast.Add):
            return l + r
        if isinstance(op, ast.Sub):
            return l - r
        if isinstance(op, ast.Mult):
            return l * r
        if isinstance(op, ast.FloorDiv):
            return l // r
        if isinstance(op, ast.Mod):
            return l % r
        if isinstance(op, ast.BitXor):
            return l ^ r
        if isinstance(op, ast.BitAnd):
            return l & r
        if isinstance(op, ast.BitOr):
            return l | r
        if isinstance(op, ast.Pow):
            return l ** r
        raise SpecParseError(f"Unsupported binary op {op}")
    if isinstance(node, ast.Compare) and len(node.ops) == 1 and len(node.comparators) == 1:
        l = _eval_index_expr(node.left, eval_call, n_val, direct_arr)
        r = _eval_index_expr(node.comparators[0], eval_call, n_val, direct_arr)
        op = node.ops[0]
        if isinstance(op, ast.Eq):
            return int(l == r)
        if isinstance(op, ast.NotEq):
            return int(l != r)
        if isinstance(op, ast.Lt):
            return int(l < r)
        if isinstance(op, ast.LtE):
            return int(l <= r)
        if isinstance(op, ast.Gt):
            return int(l > r)
        if isinstance(op, ast.GtE):
            return int(l >= r)
        raise SpecParseError(f"Unsupported compare op {op}")
    if isinstance(node, ast.IfExp):
        cond = _eval_index_expr(node.test, eval_call, n_val, direct_arr)
        branch = node.body if cond else node.orelse
        return _eval_index_expr(branch, eval_call, n_val, direct_arr)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and len(node.args) == 1:
        arg = node.args[0]
        if n_val is not None and direct_arr is not None:
            idx = _eval_direct_ast(arg, n_val, direct_arr, node.func.id)
            if idx < 0 or idx >= len(direct_arr):
                raise IndexError(f"Out-of-range recursive access {node.func.id}({idx})")
            return direct_arr[idx]
        coeff, off_ast = _extract_linear_n_expr(arg)
        off_val = 0 if off_ast is None else _eval_index_expr(off_ast, eval_call)
        return eval_call(coeff, off_val)
    raise SpecParseError(f"Unsupported AST node in expression: {ast.dump(node)}")


def _eval_direct_ast(node: ast.AST, n_val: int, arr: list[int], seq_name: str) -> int:
    if isinstance(node, ast.Name) and node.id == "n":
        return n_val
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        return int(node.value)
    if isinstance(node, ast.UnaryOp):
        v = _eval_direct_ast(node.operand, n_val, arr, seq_name)
        if isinstance(node.op, ast.USub):
            return -v
        if isinstance(node.op, ast.UAdd):
            return +v
        if isinstance(node.op, ast.Not):
            return int(not v)
        raise SpecParseError(f"Unsupported unary op {node.op}")
    if isinstance(node, ast.BinOp):
        l = _eval_direct_ast(node.left, n_val, arr, seq_name)
        r = _eval_direct_ast(node.right, n_val, arr, seq_name)
        op = node.op
        if isinstance(op, ast.Add):
            return l + r
        if isinstance(op, ast.Sub):
            return l - r
        if isinstance(op, ast.Mult):
            return l * r
        if isinstance(op, ast.FloorDiv):
            return l // r
        if isinstance(op, ast.Mod):
            return l % r
        if isinstance(op, ast.BitXor):
            return l ^ r
        if isinstance(op, ast.BitAnd):
            return l & r
        if isinstance(op, ast.BitOr):
            return l | r
        if isinstance(op, ast.Pow):
            return l ** r
        raise SpecParseError(f"Unsupported binary op {op}")
    if isinstance(node, ast.Compare) and len(node.ops) == 1 and len(node.comparators) == 1:
        l = _eval_direct_ast(node.left, n_val, arr, seq_name)
        r = _eval_direct_ast(node.comparators[0], n_val, arr, seq_name)
        op = node.ops[0]
        if isinstance(op, ast.Eq):
            return int(l == r)
        if isinstance(op, ast.NotEq):
            return int(l != r)
        if isinstance(op, ast.Lt):
            return int(l < r)
        if isinstance(op, ast.LtE):
            return int(l <= r)
        if isinstance(op, ast.Gt):
            return int(l > r)
        if isinstance(op, ast.GtE):
            return int(l >= r)
    if isinstance(node, ast.IfExp):
        cond = _eval_direct_ast(node.test, n_val, arr, seq_name)
        return _eval_direct_ast(node.body if cond else node.orelse, n_val, arr, seq_name)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and len(node.args) == 1:
        if node.func.id != seq_name:
            raise SpecParseError(f"Unknown function call {node.func.id}")
        idx = _eval_direct_ast(node.args[0], n_val, arr, seq_name)
        if idx < 0:
            raise BoundaryViolationError("negative_index", f"Negative index {idx} at n={n_val}")
        return arr[idx]
    raise SpecParseError(f"Unsupported AST node {ast.dump(node)}")


def _interval_bounds(
    node: ast.AST, seq_name: str, a_min: int, a_max: int
) -> tuple[int, int]:
    """Compute sound integer interval [lo, hi] for an offset expression over alphabet [a_min, a_max]."""
    if isinstance(node, ast.Constant) and isinstance(node.value, int):
        v = int(node.value)
        return v, v
    if isinstance(node, ast.Name) and node.id == "n":
        raise SpecParseError("Unexpected bare 'n' inside offset expression")
    if isinstance(node, ast.UnaryOp):
        lo, hi = _interval_bounds(node.operand, seq_name, a_min, a_max)
        if isinstance(node.op, ast.USub):
            return -hi, -lo
        if isinstance(node.op, ast.UAdd):
            return lo, hi
        if isinstance(node.op, ast.Not):
            return 0, 1
        raise SpecParseError(f"Unsupported unary op in offset: {node.op}")
    if isinstance(node, ast.BinOp):
        l1, l2 = _interval_bounds(node.left, seq_name, a_min, a_max)
        r1, r2 = _interval_bounds(node.right, seq_name, a_min, a_max)
        op = node.op
        if isinstance(op, ast.Add):
            return l1 + r1, l2 + r2
        if isinstance(op, ast.Sub):
            return l1 - r2, l2 - r1
        if isinstance(op, ast.Mult):
            prods = [l1 * r1, l1 * r2, l2 * r1, l2 * r2]
            return min(prods), max(prods)
        if isinstance(op, ast.Mod):
            if r1 == r2 and r1 > 0:
                return 0, r1 - 1
            raise SpecParseError("Modulo offset requires positive constant modulus")
        if isinstance(op, ast.BitXor) or isinstance(op, ast.BitOr) or isinstance(op, ast.BitAnd):
            if l1 >= 0 and r1 >= 0:
                hi = (1 << max(l2, r2).bit_length()) - 1
                return 0, hi
            raise SpecParseError("Bitwise offset requires nonnegative bounds")
        raise SpecParseError(f"Unsupported binary op in offset: {op}")
    if isinstance(node, ast.Compare):
        return 0, 1
    if isinstance(node, ast.IfExp):
        _interval_bounds(node.test, seq_name, a_min, a_max)
        b1, b2 = _interval_bounds(node.body, seq_name, a_min, a_max)
        e1, e2 = _interval_bounds(node.orelse, seq_name, a_min, a_max)
        return min(b1, e1), max(b2, e2)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == seq_name:
        return a_min, a_max
    raise SpecParseError(f"Unsupported AST in offset: {ast.dump(node)}")


def _collect_auto_calls(
    node: ast.AST,
    seq_name: str,
    q: int,
    t: int,
    a_min: int,
    a_max: int,
    bounds: list[int],
) -> None:
    """
    Static analysis of all nested calls a(mult * n + off) in a meta-automatic RHS.
    Enforces:
      - mult == q^i (else raises BoundaryViolationError("non_power_scaling"))
      - 0 <= i <= t (else raises BoundaryViolationError("same_level_feedback"))
    Updates bounds = [M, N] sound for all nesting depths.
    """
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and len(node.args) == 1:
        if node.func.id != seq_name:
            raise SpecParseError(f"Unknown sequence symbol '{node.func.id}', expected '{seq_name}'")
        arg = node.args[0]
        coeff, off_ast = _extract_linear_n_expr(arg)
        ok_pow, exp_i = _is_power_of(coeff, q)
        if not ok_pow:
            raise BoundaryViolationError(
                "non_power_scaling",
                f"Index multiplier {coeff} in '{ast.unparse(arg)}' is not a power of base q={q}",
            )
        if exp_i > t:
            raise BoundaryViolationError(
                "same_level_feedback",
                f"Scale q^{exp_i} exceeds strict contraction ceiling q^{t} in '{ast.unparse(arg)}'",
            )
        if off_ast is not None:
            if _contains_bare_n(off_ast):
                raise SpecParseError(f"Nested offset cannot depend explicitly on n: {ast.unparse(off_ast)}")
            lo, hi = _interval_bounds(off_ast, seq_name, a_min, a_max)
            bounds[0] = max(bounds[0], -lo)
            bounds[1] = max(bounds[1], hi)
            # Recurse into nested calls inside off_ast
            _collect_auto_calls(off_ast, seq_name, q, t, a_min, a_max, bounds)
        return
    for child in ast.iter_child_nodes(node):
        _collect_auto_calls(child, seq_name, q, t, a_min, a_max, bounds)


def _parse_header_and_rules(spec_text: str) -> tuple[dict[str, str], list[tuple[str, str]]]:
    headers: dict[str, str] = {}
    rules: list[tuple[str, str]] = []
    for raw_line in spec_text.splitlines():
        line = raw_line.split("#", 1)[0].strip()
        if not line:
            continue
        if ":" in line and "=" not in line.split(":", 1)[0]:
            k, v = line.split(":", 1)
            headers[k.strip().lower()] = v.strip()
        elif "=" in line:
            lhs, rhs = line.split("=", 1)
            rules.append((lhs.strip(), rhs.strip()))
        else:
            raise SpecParseError(f"Cannot parse line: {raw_line}")
    return headers, rules


def _parse_int_list(text: str) -> list[int]:
    val = ast.literal_eval(text)
    if not isinstance(val, (list, tuple)) or not all(isinstance(x, int) for x in val):
        raise SpecParseError(f"Expected list of ints, got {text}")
    return list(val)


def _parse_alphabet(text: str) -> tuple[int, ...]:
    val = ast.literal_eval(text)
    if isinstance(val, (set, list, tuple)):
        items = sorted(set(int(x) for x in val))
        return tuple(items)
    raise SpecParseError(f"Expected set/list of ints for alphabet, got {text}")


def _parse_branch_lhs(lhs: str) -> tuple[str, int, int]:
    """Parse LHS like 'a(4*n + 2)' -> ('a', 4, 2)."""
    tree = ast.parse(lhs, mode="eval").body
    if not (isinstance(tree, ast.Call) and isinstance(tree.func, ast.Name) and len(tree.args) == 1):
        raise SpecParseError(f"Invalid LHS '{lhs}', expected e.g. a(2*n + 1)")
    seq_name = tree.func.id
    coeff, off_ast = _extract_linear_n_expr(tree.args[0])
    j = 0 if off_ast is None else _eval_const_ast(off_ast)
    return seq_name, coeff, j


def parse_meta_auto(spec_text: str) -> MetaAutoSpec:
    """
    Parse a declarative meta-automatic specification into a MetaAutoSpec,
    performing static contractivity & q-power scaling validation and computing
    exact sound offset bounds (M, N).
    """
    headers, rules = _parse_header_and_rules(spec_text)
    if "base" not in headers or "alphabet" not in headers or "init" not in headers:
        raise SpecParseError("Meta-automatic spec requires 'base:', 'alphabet:', and 'init:' headers")
    q = int(headers["base"])
    alphabet = _parse_alphabet(headers["alphabet"])
    init_vals = tuple(_parse_int_list(headers["init"]))
    name = headers.get("name", "meta_auto")
    if not rules:
        raise SpecParseError("No recurrence equations provided")

    parsed_lhs = [_parse_branch_lhs(lhs) for lhs, _ in rules]
    seq_names = {s for s, _, _ in parsed_lhs}
    if len(seq_names) != 1:
        raise SpecParseError(f"Expected single sequence symbol on LHS, got {seq_names}")
    seq_name = next(iter(seq_names))
    lh_mults = {m for _, m, _ in parsed_lhs}
    if len(lh_mults) != 1:
        raise SpecParseError(f"All LHS rules must share the same q^(t+1) multiplier, got {lh_mults}")
    Q = next(iter(lh_mults))
    ok_q, t_plus_1 = _is_power_of(Q, q)
    if not ok_q or t_plus_1 < 1:
        raise BoundaryViolationError("non_power_scaling", f"LHS multiplier {Q} is not q^(t+1) for q={q}")
    t = t_plus_1 - 1

    branch_asts: dict[int, ast.AST] = {}
    for (_, _, j), (_, rhs) in zip(parsed_lhs, rules):
        if not (0 <= j < Q):
            raise SpecParseError(f"Branch residue j={j} out of [0, {Q})")
        if j in branch_asts:
            raise SpecParseError(f"Duplicate branch j={j}")
        branch_asts[j] = ast.parse(rhs, mode="eval").body
    if len(branch_asts) != Q:
        missing = sorted(set(range(Q)) - set(branch_asts))
        raise SpecParseError(f"Missing branches for residues {missing} modulo {Q}")

    a_min, a_max = min(alphabet), max(alphabet)
    bounds = [0, 0]
    for j in range(Q):
        _collect_auto_calls(branch_asts[j], seq_name, q, t, a_min, a_max, bounds)
    M, N = bounds[0], bounds[1]

    n1 = int(headers["n1"]) if "n1" in headers else max(1, (len(init_vals) + Q - 1) // Q)
    # Ensure threshold n1 keeps q^i * n + s >= 0 for all 0 <= i <= t, s >= -M -> n1 >= M
    if n1 < M:
        n1 = max(n1, M)
    if len(init_vals) < Q * n1:
        # Check if explicit init already covers up to Q*n1; if n1 was given smaller than M, user should provide enough init
        if "n1" in headers and int(headers["n1"]) < M and len(init_vals) < Q * n1:
            raise SpecParseError(
                f"Initial values length {len(init_vals)} < Q*max(n1, M)={Q*n1} needed for safe negative offset M={M}"
            )

    def eval_prefix_fn(length: int) -> list[int]:
        arr = [0] * max(length, len(init_vals))
        for idx, v in enumerate(init_vals):
            arr[idx] = v
        start_n = int(headers.get("n1", (len(init_vals) + Q - 1) // Q))
        for n_val in range(start_n, (length + Q - 1) // Q + 1):
            for j in range(Q):
                idx = Q * n_val + j
                if idx < len(init_vals):
                    continue
                if idx >= len(arr):
                    continue
                arr[idx] = _eval_direct_ast(branch_asts[j], n_val, arr, seq_name)
        return arr[:length]

    def eval_from_window(j: int, gv: Callable[[int, int], int]) -> int:
        def eval_call(coeff: int, off_val: int) -> int:
            _, exp_i = _is_power_of(coeff, q)
            return gv(exp_i, off_val)

        return _eval_index_expr(branch_asts[j], eval_call)

    return MetaAutoSpec(
        q=q,
        t=t,
        alphabet=alphabet,
        M=M,
        N=N,
        n1=n1,
        init_values=init_vals,
        eval_prefix_fn=eval_prefix_fn,
        eval_from_window=eval_from_window,
        name=name,
    )


@dataclass
class LinearBranchTerm:
    """One outer linear term c(r) * a(k^i * n + offset(r))."""

    coeff_expr: ast.AST
    scale_i: int
    offset_expr: ast.AST | None


@dataclass
class MetaRegularSpec:
    """Compiled specification of a strictly contractive mod-m k-meta-regular recurrence."""

    k: int
    t: int
    m: int
    n0: int
    init_values: tuple[int, ...]
    M: int
    N: int
    # branch_terms[j] = (list of LinearBranchTerm, const_term_expr_or_None)
    branch_terms: dict[int, tuple[list[LinearBranchTerm], ast.AST | None]]
    raw_branch_asts: dict[int, ast.AST]
    seq_name: str = "a"
    name: str = "meta_regular"

    def eval_prefix(self, length: int) -> list[int]:
        K = self.k ** self.t
        arr = [0] * max(length, len(self.init_values))
        for idx, v in enumerate(self.init_values):
            arr[idx] = v
        for n_val in range(self.n0, (length + K - 1) // K + 1):
            for j in range(K):
                idx = K * n_val + j
                if idx < len(self.init_values) or idx >= len(arr):
                    continue
                arr[idx] = _eval_direct_ast(self.raw_branch_asts[j], n_val, arr, self.seq_name)
        return arr[:length]

    def eval_branch(self, j: int, switch_r: int, get_val: Callable[[int, int], int]) -> int:
        """Evaluate a(k^t n + j) using switch_r = a(n) mod m and get_val(i, s) = a(k^i n + s)."""
        terms, const_ast = self.branch_terms[j]

        def eval_switch_only(node: ast.AST) -> int:
            if isinstance(node, ast.Constant) and isinstance(node.value, int):
                return int(node.value)
            if isinstance(node, ast.UnaryOp):
                v = eval_switch_only(node.operand)
                if isinstance(node.op, ast.USub):
                    return -v
                if isinstance(node.op, ast.UAdd):
                    return +v
                if isinstance(node.op, ast.Not):
                    return int(not v)
            if isinstance(node, ast.BinOp):
                if (
                    isinstance(node.op, ast.Mod)
                    and isinstance(node.left, ast.Call)
                    and isinstance(node.left.func, ast.Name)
                    and node.left.func.id == self.seq_name
                    and len(node.left.args) == 1
                    and isinstance(node.left.args[0], ast.Name)
                    and node.left.args[0].id == "n"
                ):
                    mod_val = _eval_const_ast(node.right)
                    if mod_val != self.m:
                        raise SpecParseError(f"Expected modulus {self.m}, got {mod_val}")
                    return switch_r
                l = eval_switch_only(node.left)
                r = eval_switch_only(node.right)
                op = node.op
                if isinstance(op, ast.Add):
                    return l + r
                if isinstance(op, ast.Sub):
                    return l - r
                if isinstance(op, ast.Mult):
                    return l * r
                if isinstance(op, ast.FloorDiv):
                    return l // r
                if isinstance(op, ast.Mod):
                    return l % r
                if isinstance(op, ast.BitXor):
                    return l ^ r
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                l = eval_switch_only(node.left)
                r = eval_switch_only(node.comparators[0])
                op = node.ops[0]
                if isinstance(op, ast.Eq):
                    return int(l == r)
                if isinstance(op, ast.NotEq):
                    return int(l != r)
                if isinstance(op, ast.Lt):
                    return int(l < r)
                if isinstance(op, ast.LtE):
                    return int(l <= r)
                if isinstance(op, ast.Gt):
                    return int(l > r)
                if isinstance(op, ast.GtE):
                    return int(l >= r)
            if isinstance(node, ast.IfExp):
                return eval_switch_only(node.body if eval_switch_only(node.test) else node.orelse)
            raise SpecParseError(f"Unsupported switch-dependent expression: {ast.dump(node)}")

        total = 0 if const_ast is None else eval_switch_only(const_ast)
        for term in terms:
            c = eval_switch_only(term.coeff_expr)
            s = 0 if term.offset_expr is None else eval_switch_only(term.offset_expr)
            total += c * get_val(term.scale_i, s)
        return total

    def to_mod_meta_auto_spec(self) -> MetaAutoSpec:
        """Project this k-meta-regular recurrence modulo m into a MetaAutoSpec over Z/mZ."""
        K = self.k ** self.t
        m = self.m
        init_mod = tuple(x % m for x in self.init_values)
        n1 = max(self.n0, self.M)

        def eval_prefix_fn(length: int) -> list[int]:
            return [x % m for x in self.eval_prefix(length)]

        def eval_from_window(j: int, gv: Callable[[int, int], int]) -> int:
            r = gv(0, 0) % m
            return self.eval_branch(j, r, gv) % m

        return MetaAutoSpec(
            q=self.k,
            t=self.t - 1,
            alphabet=tuple(range(m)),
            M=self.M,
            N=self.N,
            n1=n1,
            init_values=init_mod,
            eval_prefix_fn=eval_prefix_fn,
            eval_from_window=eval_from_window,
            name=f"{self.name}_mod{m}",
        )


def _is_switch_expr_only(node: ast.AST, seq_name: str, m: int) -> bool:
    """Return True iff every occurrence of seq_name in node is inside `a(n) % m`."""
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Mod):
        if (
            isinstance(node.left, ast.Call)
            and isinstance(node.left.func, ast.Name)
            and node.left.func.id == seq_name
            and len(node.left.args) == 1
            and isinstance(node.left.args[0], ast.Name)
            and node.left.args[0].id == "n"
        ):
            return _eval_const_ast(node.right) == m
    if isinstance(node, ast.Call):
        return False
    if isinstance(node, ast.Name) and node.id == "n":
        return False
    return all(_is_switch_expr_only(ch, seq_name, m) for ch in ast.iter_child_nodes(node))


def _switch_expr_bounds(node: ast.AST, seq_name: str, m: int) -> tuple[int, int]:
    """Compute exact min/max of a switch expression over r in {0, ..., m-1}."""
    vals = []
    # Build dummy evaluator
    spec_dummy = MetaRegularSpec(
        k=2, t=1, m=m, n0=1, init_values=(0,), M=0, N=0,
        branch_terms={0: ([], node)}, raw_branch_asts={}, seq_name=seq_name,
    )
    # Reuse _eval logic via eval_branch with empty terms
    for r in range(m):
        # Evaluate node as const_ast
        vals.append(spec_dummy.eval_branch(0, r, lambda i, s: 0))
    return min(vals), max(vals)


def _decompose_linear_rhs(
    node: ast.AST, seq_name: str, k: int, t: int, m: int
) -> tuple[list[LinearBranchTerm], ast.AST | None]:
    """
    Decompose a linear meta-regular RHS into sum of c_l(r)*a(k^i*n + d_l(r)) + e(r).
    Enforces strict contraction 0 <= i < t and k-power scaling.
    """
    raw_terms: list[tuple[int, ast.AST]] = []

    def walk_sum(cur: ast.AST, sign: int):
        if isinstance(cur, ast.BinOp) and isinstance(cur.op, ast.Add):
            walk_sum(cur.left, sign)
            walk_sum(cur.right, sign)
        elif isinstance(cur, ast.BinOp) and isinstance(cur.op, ast.Sub):
            walk_sum(cur.left, sign)
            walk_sum(cur.right, -sign)
        elif isinstance(cur, ast.UnaryOp) and isinstance(cur.op, ast.USub):
            walk_sum(cur.operand, -sign)
        elif isinstance(cur, ast.UnaryOp) and isinstance(cur.op, ast.UAdd):
            walk_sum(cur.operand, sign)
        else:
            raw_terms.append((sign, cur))

    walk_sum(node, 1)
    lin_terms: list[LinearBranchTerm] = []
    const_parts: list[ast.AST] = []

    def apply_sign(sign: int, expr: ast.AST) -> ast.AST:
        return expr if sign == 1 else ast.UnaryOp(op=ast.USub(), operand=expr)

    for sign, term in raw_terms:
        # Check if term is a(arg) or coeff * a(arg) or a(arg) * coeff
        if isinstance(term, ast.Call) and isinstance(term.func, ast.Name) and term.func.id == seq_name:
            coeff_ast: ast.AST = ast.Constant(value=sign)
            call_node = term
        elif isinstance(term, ast.BinOp) and isinstance(term.op, ast.Mult):
            l_call = isinstance(term.left, ast.Call) and isinstance(term.left.func, ast.Name) and term.left.func.id == seq_name
            r_call = isinstance(term.right, ast.Call) and isinstance(term.right.func, ast.Name) and term.right.func.id == seq_name
            if l_call and not r_call:
                call_node = term.left  # type: ignore[assignment]
                coeff_ast = apply_sign(sign, term.right)
            elif r_call and not l_call:
                call_node = term.right  # type: ignore[assignment]
                coeff_ast = apply_sign(sign, term.left)
            elif not l_call and not r_call and _is_switch_expr_only(term, seq_name, m):
                const_parts.append(apply_sign(sign, term))
                continue
            else:
                raise SpecParseError(f"Nonlinear term in meta-regular RHS: {ast.unparse(term)}")
        elif _is_switch_expr_only(term, seq_name, m):
            const_parts.append(apply_sign(sign, term))
            continue
        else:
            # Check if an unguarded call violates k-power scaling or strict contraction i < t!
            for sub in ast.walk(term):
                if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name) and sub.func.id == seq_name and len(sub.args) == 1:
                    mult_sub, _ = _extract_linear_n_expr(sub.args[0])
                    ok_p, exp_p = _is_power_of(mult_sub, k)
                    if not ok_p:
                        raise BoundaryViolationError(
                            "non_power_scaling",
                            f"Index multiplier {mult_sub} in '{ast.unparse(sub.args[0])}' is not a power of k={k}",
                        )
                    if exp_p >= t:
                        raise BoundaryViolationError(
                            "same_level_feedback",
                            f"Scale k^{exp_p} violates strict contraction i < {t} in '{ast.unparse(sub.args[0])}'",
                        )
            raise SpecParseError(f"Unsupported non-linear or unguarded term: {ast.unparse(term)}")

        if not _is_switch_expr_only(coeff_ast, seq_name, m):
            raise SpecParseError(f"Coefficient must depend only on a(n) % {m}: {ast.unparse(coeff_ast)}")
        if len(call_node.args) != 1:
            raise SpecParseError("Sequence call must take 1 argument")
        arg = call_node.args[0]
        mult_n, off_ast = _extract_linear_n_expr(arg)
        ok_pow, exp_i = _is_power_of(mult_n, k)
        if not ok_pow:
            raise BoundaryViolationError(
                "non_power_scaling",
                f"Index multiplier {mult_n} in '{ast.unparse(arg)}' is not a power of base k={k}",
            )
        if exp_i >= t:
            raise BoundaryViolationError(
                "same_level_feedback",
                f"Scale k^{exp_i} violates strict contraction i < {t} in '{ast.unparse(arg)}'",
            )
        if off_ast is not None and not _is_switch_expr_only(off_ast, seq_name, m):
            raise SpecParseError(
                f"Offset '{ast.unparse(off_ast)}' in meta-regular call must depend only on a(n) % {m}"
            )
        lin_terms.append(LinearBranchTerm(coeff_expr=coeff_ast, scale_i=exp_i, offset_expr=off_ast))

    if not const_parts:
        const_ast = None
    else:
        const_ast = const_parts[0]
        for p in const_parts[1:]:
            const_ast = ast.BinOp(left=const_ast, op=ast.Add(), right=p)
    return lin_terms, const_ast


def parse_meta_regular(spec_text: str) -> MetaRegularSpec:
    """
    Parse a declarative strictly contractive linear mod-m k-meta-regular recurrence.
    """
    headers, rules = _parse_header_and_rules(spec_text)
    if "base" not in headers or "modulus" not in headers or "init" not in headers:
        raise SpecParseError("Meta-regular spec requires 'base:', 'modulus:', and 'init:' headers")
    k = int(headers["base"])
    m = int(headers["modulus"])
    init_vals = tuple(_parse_int_list(headers["init"]))
    name = headers.get("name", "meta_regular")
    if m < 2:
        raise SpecParseError("Modulus m must be >= 2")
    if not rules:
        raise SpecParseError("No recurrence equations provided")

    parsed_lhs = [_parse_branch_lhs(lhs) for lhs, _ in rules]
    seq_names = {s for s, _, _ in parsed_lhs}
    if len(seq_names) != 1:
        raise SpecParseError(f"Expected single sequence symbol on LHS, got {seq_names}")
    seq_name = next(iter(seq_names))
    lh_mults = {mult for _, mult, _ in parsed_lhs}
    if len(lh_mults) != 1:
        raise SpecParseError(f"All LHS rules must share the same k^t multiplier, got {lh_mults}")
    K = next(iter(lh_mults))
    ok_k, t = _is_power_of(K, k)
    if not ok_k or t < 1:
        raise BoundaryViolationError("non_power_scaling", f"LHS multiplier {K} is not k^t (t >= 1) for k={k}")

    raw_asts: dict[int, ast.AST] = {}
    branch_terms: dict[int, tuple[list[LinearBranchTerm], ast.AST | None]] = {}
    for (_, _, j), (_, rhs) in zip(parsed_lhs, rules):
        if not (0 <= j < K):
            raise SpecParseError(f"Branch residue j={j} out of [0, {K})")
        if j in raw_asts:
            raise SpecParseError(f"Duplicate branch j={j}")
        rhs_ast = ast.parse(rhs, mode="eval").body
        raw_asts[j] = rhs_ast
        branch_terms[j] = _decompose_linear_rhs(rhs_ast, seq_name, k, t, m)
    if len(raw_asts) != K:
        missing = sorted(set(range(K)) - set(raw_asts))
        raise SpecParseError(f"Missing branches for residues {missing} modulo {K}")

    M, N = 0, 0
    for j in range(K):
        terms, _ = branch_terms[j]
        for term in terms:
            if term.offset_expr is not None:
                lo, hi = _switch_expr_bounds(term.offset_expr, seq_name, m)
                M = max(M, -lo)
                N = max(N, hi)

    n0 = int(headers["n0"]) if "n0" in headers else max(1, (len(init_vals) + K - 1) // K)
    if n0 < M:
        n0 = max(n0, M)
    if len(init_vals) < K * n0:
        raise SpecParseError(
            f"Initial values length {len(init_vals)} < K*n0={K*n0} required for well-definedness (M={M})"
        )

    return MetaRegularSpec(
        k=k,
        t=t,
        m=m,
        n0=n0,
        init_values=init_vals,
        M=M,
        N=N,
        branch_terms=branch_terms,
        raw_branch_asts=raw_asts,
        seq_name=seq_name,
        name=name,
    )
