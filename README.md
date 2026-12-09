# Algebraic Entropy, Center-Choice Dependence, and Conditional Mutual Information in Finite-Dimensional Lattice Gauge Subalgebras (v2)

Canonical AIRR.SCIENCE record: [`ARR-2026-7R7V1N2Y1K877A8T`](https://airr.science/papers/ARR-2026-7R7V1N2Y1K877A8T/) (Version 2)  
Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
License: MIT

## Overview

This repository contains the complete, self-contained Version 2 manuscript (`paper.tex`, `references.bib`, stamped `paper.pdf`, vector `figures/`), standalone zero-Mathlib **Lean 4.36.0** formalization (`lean/AlgebraicGaugeCMI.lean`, `lean/AuditAxioms.lean` — **45 audited headline theorems**, `0 sorry`, `0 warnings`, `0 native_decide`, axioms strictly within `[propext, Classical.choice, Quot.sound]`), and AST-audited **zero-float exact Python/SymPy verification suite** (`src/`, `tests/`, `pytest -W error`).

### Headline Verified Results

1. **Wedderburn--CHR Entropy Split & Purity Floor (Thm. 2.1):** Exact classical/distillable split and general $n$-sector Cauchy--Schwarz Rényi-2 purity floor $P(\rho, \mathcal{M}_R) \ge (\sum_\alpha r_\alpha)^{-1}$.
2. **Descriptor-Map Rectangularity & Sparse-Sector Counterexample (Thm. 2.2):** Exact unitarity iff injectivity + rectangularity ($|S_\alpha| = d_R^\alpha d_C^\alpha$), plus minimal $D=3$ sparse-sector counterexample ($P = 7/9 < 1$, $S_{\mathrm{dist}} = \ln 3 - \frac{2\sqrt{5}}{3}\ln\phi > 0$).
3. **Complete Analytical Resolution of v1's $L=4, \dim=8$ Benchmark (Thms. 3.1–3.2):** Explicit closed-form $(\alpha, k_R, k_C)$ maps, $(3,2,2)$ Hamming shell multiplicities, unconditional SSA via exact Holevo-deficit decomposition, exact Dirichlet--Page Haar expectations ($\mathbb{E}[I_{w=1}]=1/3, \mathbb{E}[I_{w=2}]=43/840, \mathbb{E}[I_{\mathrm{sum}}]=323/840$), and exact nondegenerate Rayleigh--Schrödinger asymptotics on $Q_3$ ($E_0 = 15/8 - 207/(512 t)$, $\mathrm{PR} = 8 - 405/(64 t^2) - 405/(128 t^3)$, $I_{w=1} = 9/(2048 t^2)$, $I_{w=2} = 729/(2^{23} t^4)$).
4. **Arbitrary-$L$ $\mathbb{Z}_N$ Plaquette Ladders, Negative-CMI Counterexample & Center-Choice Sandwich (Thms. 4.1–4.3 & Prop. 4.4):** Exact Gauss-law reduction ($\dim=N^L$), factorizing single-center commuting squares with unconditional algebraic SSA, exact negative algebraic CMI $I_{\mathrm{alg}} = -\ln N < 0$ on the 2-plaquette $\mathbb{Z}_N$ electric vacuum even when conditional expectations commute, universal sandwich $0 \le I^{(T)} - I^{(E,M)} \le 2\ln N$, GHZ Markov collapse & Petz recovery separation, and exact $2\ln N$ ceiling saturation.
5. **Kogut--Susskind Duality & Truncated $SU(2)_2$ Fibonacci Fusion Ladders (Thms. 5.1–5.2):** Exact Kramers--Wannier duality and uniform strong-coupling gap $\Delta_{\mathrm{KS}} = 2g^2 + O(g^{-2})$ for the $\mathbb{Z}_2$ ladder; universal Fibonacci--Cassini cut purity $P_2(L,k) = 1 - \frac{2 F_{k+1}F_k F_{L-k+1}F_{L-k}}{F_{L+2}^2} \to \frac{2+\sqrt{5}}{5} < 1$, exact $4\times 4$ interior-buffer determinant $\det G_B(w) = F_w F_{w-1}^2 F_{w-2}/F_{w+4}^4$, rank progression $(2,3,4,4,\dots)$, and exponential non-Markovian CMI decay $\Theta(\phi^{-4w})$.

## Exact Reproduction

```bash
# 1. Standalone Lean 4.36.0 build and axiom audit
cd lean
lean -DwarningAsError=true -o AlgebraicGaugeCMI.olean AlgebraicGaugeCMI.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. AST zero-float audit, exact SymPy verification, and pytest
python3 src/ast_zero_float_audit.py
python3 src/exact_verify.py
pytest -W error -v
```
