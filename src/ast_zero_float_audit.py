#!/usr/bin/env python3
"""AST-based zero-float audit for src/ and tests/.

Enforces strict exact-arithmetic hygiene across the entire verification codebase:
  - No floating-point literals (e.g. 0.5, 1e-6)
  - No calls to float(...) or complex(...)
  - No imports of floating-point numerical libraries (numpy, scipy, mpmath)
"""
from __future__ import annotations

import ast
import pathlib
import sys

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath"}
FORBIDDEN_CALLS = {"float", "complex"}


def audit_file(path: pathlib.Path) -> list[str]:
    source = path.read_text(encoding="utf-8")
    tree = ast.parse(source, filename=str(path))
    violations: list[str] = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            violations.append(
                f"{path}:{node.lineno}: forbidden float/complex literal {node.value!r}"
            )
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN_IMPORTS:
                    violations.append(
                        f"{path}:{node.lineno}: forbidden floating-point import {alias.name!r}"
                    )
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN_IMPORTS:
                violations.append(
                    f"{path}:{node.lineno}: forbidden floating-point import from {node.module!r}"
                )
        elif isinstance(node, ast.Call):
            func = node.func
            if isinstance(func, ast.Name) and func.id in FORBIDDEN_CALLS:
                violations.append(
                    f"{path}:{node.lineno}: forbidden call to {func.id}()"
                )
            elif isinstance(func, ast.Attribute) and func.attr in {"evalf", "N"}:
                violations.append(
                    f"{path}:{node.lineno}: forbidden floating evaluation .{func.attr}()"
                )
    return violations


def run_audit(root: pathlib.Path | None = None) -> list[str]:
    base = root or pathlib.Path(__file__).resolve().parent.parent
    violations: list[str] = []
    for subdir in ("src", "tests"):
        d = base / subdir
        if not d.is_dir():
            continue
        for py in sorted(d.rglob("*.py")):
            violations.extend(audit_file(py))
    return violations


def main() -> int:
    violations = run_audit()
    if violations:
        for v in violations:
            print(f"AUDIT FAILURE: {v}", file=sys.stderr)
        return 1
    print("AST ZERO-FLOAT AUDIT PASSED: 0 float literals, 0 float casts, 0 float libraries across src/ and tests/.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
