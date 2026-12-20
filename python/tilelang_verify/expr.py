"""Parse the small Python-like specification expression language into the JSON
AST consumed by the Lean verifier.

Supported syntax: integer / float literals, names, tensor loads ``A[i, j]``,
arithmetic ``+ - * / // %``, comparisons, ``and``/``or``/``not``,
``max``/``min``/``abs``, ``ite(cond, a, b)`` and Python's conditional
expression ``a if cond else b``.
"""

from __future__ import annotations

import ast
from fractions import Fraction
from typing import Any


class SpecExpressionError(ValueError):
    pass


def rat_json(value: Any) -> dict[str, int]:
    """Encode a rational number as an exact ``{"n": num, "d": den}`` object."""
    if isinstance(value, Fraction):
        frac = value
    elif isinstance(value, bool):
        raise SpecExpressionError("boolean is not a rational literal")
    elif isinstance(value, int):
        frac = Fraction(value)
    elif isinstance(value, float):
        frac = Fraction(str(value))
    elif isinstance(value, str):
        frac = Fraction(value)
    else:
        raise SpecExpressionError(f"cannot convert {value!r} to a rational")
    return {"n": frac.numerator, "d": frac.denominator}


_BINOP = {
    ast.Add: "add",
    ast.Sub: "sub",
    ast.Mult: "mul",
    ast.Div: "div",
    ast.FloorDiv: "div",
    ast.Mod: "mod",
}

_CMPOP = {
    ast.Eq: "eq",
    ast.NotEq: "ne",
    ast.Lt: "lt",
    ast.LtE: "le",
    ast.Gt: "gt",
    ast.GtE: "ge",
}


def _loc(node: ast.AST) -> str:
    return f"line {getattr(node, 'lineno', '?')}"


def _convert(node: ast.AST) -> dict[str, Any]:
    if isinstance(node, ast.Constant):
        value = node.value
        if isinstance(value, bool):
            return {"op": "true" if value else "false"}
        if isinstance(value, int):
            return {"op": "int", "v": int(value)}
        if isinstance(value, float):
            return {"op": "rat", **rat_json(Fraction(str(value)))}
        raise SpecExpressionError(
            f"{_loc(node)}: unsupported literal {value!r} (only int/float/bool are allowed)"
        )

    if isinstance(node, ast.Name):
        return {"op": "var", "name": node.id}

    if isinstance(node, ast.Subscript):
        if not isinstance(node.value, ast.Name):
            raise SpecExpressionError(
                f"{_loc(node)}: tensor loads must use a plain tensor name"
            )
        index_node = node.slice
        if isinstance(index_node, ast.Tuple):
            index_nodes = list(index_node.elts)
        else:
            index_nodes = [index_node]
        return {
            "op": "load",
            "tensor": node.value.id,
            "indices": [_convert(ix) for ix in index_nodes],
        }

    if isinstance(node, ast.BinOp):
        op_name = _BINOP.get(type(node.op))
        if op_name is None:
            raise SpecExpressionError(
                f"{_loc(node)}: unsupported binary operator {type(node.op).__name__}"
            )
        return {"op": op_name, "args": [_convert(node.left), _convert(node.right)]}

    if isinstance(node, ast.UnaryOp):
        if isinstance(node.op, ast.USub):
            return {"op": "neg", "args": [_convert(node.operand)]}
        if isinstance(node.op, ast.UAdd):
            return _convert(node.operand)
        if isinstance(node.op, ast.Not):
            return {"op": "not", "args": [_convert(node.operand)]}
        raise SpecExpressionError(
            f"{_loc(node)}: unsupported unary operator {type(node.op).__name__}"
        )

    if isinstance(node, ast.Compare):
        left = node.left
        parts: list[dict[str, Any]] = []
        for op, right in zip(node.ops, node.comparators):
            op_name = _CMPOP.get(type(op))
            if op_name is None:
                raise SpecExpressionError(
                    f"{_loc(node)}: unsupported comparison {type(op).__name__}"
                )
            parts.append({"op": op_name, "args": [_convert(left), _convert(right)]})
            left = right
        if len(parts) == 1:
            return parts[0]
        return {"op": "and", "args": parts}

    if isinstance(node, ast.BoolOp):
        op_name = "and" if isinstance(node.op, ast.And) else "or"
        args = [_convert(v) for v in node.values]
        result = args[0]
        for arg in args[1:]:
            result = {"op": op_name, "args": [result, arg]}
        return result

    if isinstance(node, ast.IfExp):
        return {
            "op": "ite",
            "args": [_convert(node.test), _convert(node.body), _convert(node.orelse)],
        }

    if isinstance(node, ast.Call):
        if not isinstance(node.func, ast.Name):
            raise SpecExpressionError(f"{_loc(node)}: unsupported function call")
        fname = node.func.id
        if node.keywords:
            raise SpecExpressionError(f"{_loc(node)}: keyword arguments are not supported")
        args = [_convert(a) for a in node.args]
        if fname in ("max", "min"):
            if len(args) != 2:
                raise SpecExpressionError(f"{_loc(node)}: {fname} expects 2 arguments")
            return {"op": fname, "args": args}
        if fname == "abs":
            if len(args) != 1:
                raise SpecExpressionError(f"{_loc(node)}: abs expects 1 argument")
            return {"op": "abs", "args": args}
        if fname == "ite":
            if len(args) != 3:
                raise SpecExpressionError(f"{_loc(node)}: ite expects 3 arguments")
            return {"op": "ite", "args": args}
        raise SpecExpressionError(f"{_loc(node)}: unsupported function '{fname}'")

    raise SpecExpressionError(
        f"{_loc(node)}: unsupported expression syntax: {ast.dump(node)}"
    )


def parse_expr(source: str, *, what: str = "expression") -> dict[str, Any]:
    """Parse ``source`` into a JSON AST dictionary."""
    if not isinstance(source, str) or not source.strip():
        raise SpecExpressionError(f"{what}: expected a non-empty expression string")
    try:
        tree = ast.parse(source, mode="eval")
    except SyntaxError as exc:
        raise SpecExpressionError(f"{what}: syntax error in '{source}': {exc}") from exc
    try:
        return _convert(tree.body)
    except SpecExpressionError as exc:
        raise SpecExpressionError(f"{what}: {exc}") from exc


def expr_vars(node: Any) -> set[str]:
    """Collect variable names referenced by a JSON expression AST."""
    out: set[str] = set()
    if isinstance(node, dict):
        if node.get("op") == "var":
            out.add(str(node.get("name")))
        for key, value in node.items():
            if key == "op":
                continue
            if isinstance(value, list):
                for item in value:
                    out |= expr_vars(item)
            elif isinstance(value, dict):
                out |= expr_vars(value)
    elif isinstance(node, list):
        for item in node:
            out |= expr_vars(item)
    return out
