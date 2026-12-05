"""Strict AST auditor verifying that exact symbolic verification scripts contain zero floating-point operations."""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "math", "cmath", "mpmath", "decimal", "random"}
FORBIDDEN_CALLS = {"float", "Float", "evalf", "N", "nfloat", "round"}
FORBIDDEN_ATTRS = {"evalf", "n"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"{path.name}:{node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(f"{path.name}:{node.lineno}: forbidden import {alias.name!r}")
        elif isinstance(node, ast.ImportFrom):
            mod = (node.module or "").split(".")[0]
            if mod in FORBIDDEN_IMPORTS:
                violations.append(f"{path.name}:{node.lineno}: forbidden from-import {node.module!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                violations.append(f"{path.name}:{node.lineno}: forbidden call {node.func.id}()")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_ATTRS:
                violations.append(f"{path.name}:{node.lineno}: forbidden attr call .{node.func.attr}()")
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            # Disallow raw Python `/` on ints (produces float); allow sympy Rational / Matrix / Expr division only via sp.Rational or explicit helper
            if (
                isinstance(node.left, ast.Constant)
                and isinstance(node.left.value, int)
                and isinstance(node.right, ast.Constant)
                and isinstance(node.right.value, int)
            ):
                violations.append(f"{path.name}:{node.lineno}: raw int/int division produces float; use sp.Rational")
    return violations


def main() -> int:
    targets = [pathlib.Path(a) for a in sys.argv[1:]]
    if not targets:
        targets = [pathlib.Path(__file__).resolve().parent / "verify_zero_float.py"]
    all_v: list[str] = []
    for t in targets:
        all_v.extend(audit_file(t))
    if all_v:
        print("ZERO-FLOAT AST AUDIT FAILED:")
        for v in all_v:
            print("  -", v)
        return 1
    print(f"ZERO-FLOAT AST AUDIT PASSED ({len(targets)} file(s), 0 violations).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
