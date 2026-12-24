## Summary

Adds `studies/multicontrast-schur-networks/`: a self-contained Pure-`Init` Lean 4.36.0 formalisation (`import Init` only, zero Mathlib) and exact rational Python oracle establishing the exact worst-case vertex count and prescribed-pole universality criterion for multi-contrast signed $k$-terminal Schur-complement networks:

$$V(k, m) = k + (k - 1)(m - 2), \qquad \sum_p \min\bigl(c(p),\, k - 1\bigr) \ge (k - 1)(m - 2).$$

## What is proved in Lean 4 (`MultiContrastSchur.lean`, 40 public theorems)

- **Constructive upper bound (`Ports.interp`, `Ports.peel`, `Ports.synthesis`, `Ports.upper`, `Ports.cell`):** Grounding one terminal reduces $k$-terminal symmetric zero-row-sum responses to arbitrary symmetric $d \times d$ matrices ($d = k - 1$). Removing the affine chord through two contrasts $a \ne b$ leaves $q = m - 2$ symmetric matrix constraints solved by Cauchy interpolation and simultaneous rational rank-one elimination (`Ports.avoid`, `Ports.keep`, `Ports.pivot`) in $dq = (k - 1)(m - 2)$ Schur-complement cells, each realised with invertible interior conductance $-w(p - a)(p - b)(x - p) \ne 0$.
- **Coupled-interior harmonic-lift lower bound (`Ports.count`, `Ports.rows`, `Ports.lower`, `Ports.vertex_count_exact`):** Evaluating the grounded Kirchhoff pencil on the witness with $Y(s_i) = 0$ at $m - 1$ contrasts and $Y(b) = I_d$ produces $(m - 1)d$ linearly independent harmonic lifts across separated generalized eigenspaces, forcing $d + r \ge (m - 1)d$, hence $k + r \ge k + (k - 1)(m - 2)$ even with arbitrary interior coupling.
- **Prescribed diagonal pole classification (`Ports.cap_sufficiency`, `Ports.rank_cap_factor`, `Ports.cap_necessity`, `Ports.prescribed_pole_necessity`, `Ports.prescribed_pole_threshold_iff`):** Cyclic stride-$d$ slicing of capped pole multiplicities (`bankList`, `stride_grid`) yields $d$ pole-disjoint interpolation grids whenever $\sum_p \min(c(p), d) \ge dq$; conversely, capping each pole residue rank at $\min(c(p), d)$ plugs directly into `Ports.lower` to prove that smaller capacity cannot realise the witness.

## Scope

The results hold for signed affine rational conductances $g_e(x) = a_e + x b_e$ ($a_e, b_e \in \mathbb{Q}$). Physical nonnegative conductance realisability (Pick-Nevanlinna constraints), coupled-interior higher-order Jordan poles, and literature priority for the prescribed-pole criterion remain open.

## Verification

- **Lean 4.36.0** (`lean -DwarningAsError=true`): exit 0, zero warnings, zero forbidden keywords.
- **Kernel replay:** `leanchecker -v MultiContrastSchur` and `leanchecker --fresh MultiContrastSchur` both exit 0 on Lean 4.36.0.
- **Axiom audit (`CheckAxioms.lean`):** all 40 public theorems depend solely on a subset of `[propext, Classical.choice, Quot.sound]`.
- **Exact rational Python oracle (`verify_multicontrast_schur.py`):** byte-identical PASS (181 cases, 60 full-rank lifts, 10/10 negative controls rejected) across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`; 0 AST `Assert` nodes, 0 floats.
