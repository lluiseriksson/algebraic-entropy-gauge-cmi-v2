# Verification Report — `ARR-2026-7R7V1N2Y1K877A8T` (Version 2)

## 1. Standalone Zero-Mathlib Lean 4.36.0 Formalization
- **Toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`, `lakefile.toml`)
- **Modules:** `lean/AlgebraicGaugeCMI.lean`, `lean/AuditAxioms.lean`
- **Build command:** `lean -DwarningAsError=true -o AlgebraicGaugeCMI.olean AlgebraicGaugeCMI.lean` and `lake build`
- **Audited headline theorems:** `45`
- **Errors / Warnings / `sorry` / `native_decide`:** `0 / 0 / 0 / 0`
- **Axiom footprint:** Strictly within `[propext, Classical.choice, Quot.sound]` (`7` theorems depend on zero axioms; zero occurrences of `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`).

## 2. AST Zero-Float Audit & Exact Symbolic Verification
- **AST audit (`src/ast_zero_float_audit.py`):** PASS (`0` float literals, `0` `float()`/`complex()` casts, `0` floating-point library imports across `src/` and `tests/`).
- **Exact symbolic verifier (`src/exact_verify.py`):** 6/6 suites PASS using `fractions.Fraction`, `int`, and `sympy.Rational`/`sympy.Matrix` (`data/exact_verification_summary.json`).
- **Pytest (`pytest -W error -v`):** 7/7 tests PASS with zero warnings.

## 3. Manuscript Hygiene & Presentation Gate
- **LaTeX build:** 0 warnings, 0 overfull hboxes, 18 pages A4 (`paper.pdf`).
- **Presentation check (`check_pdf_presentation.py`):** PASS (`AIRR.SCIENCE · ARR-2026-7R7V1N2Y1K877A8T v2 [Quantum Physics] 9 Dec 2026` left-margin vertical bold serif stamp; Page-1 affiliation `Independent Researcher, Östersund, Sweden`, contact `editor@airr.science`).
- **Legacy-string hygiene:** 0 forbidden archive strings in `paper.pdf`, `paper.txt`, `paper.tex`, `references.bib`, and repository files.
