# Pure Mathematics & Lean 4 Formalization Study: Arbitrary-Dimension Woodbury-Schur Duality & Lucas Return-Grid Classification

**Domain Scope:** Pure mathematics, algebraic combinatorics, linear programming duality, and Lean 4 formal verification (`--scope pure-lean`).
**Execution Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), no GPU commands, no `lake build` (author clean Lean 4 files for sequential verification later), no `git push`.

## Mathematical Problems to Solve & Formalize

Work under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_math_blitz/opus56/`. Choose the deeper of the two directions below (or unify both if a single algebraic mechanism governs both), and deliver a genuinely new, sharp, unconditional theorem backed by exact pure-integer / rational (`fractions.Fraction`) verification and a complete `0-sorry` Lean 4 proof targeting `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/`.

### Problem A — Arbitrary-Dimension Woodbury-Schur Determinant Product Rule & Quotient-LP Sharp Extremal Bounds
1. Inspect local primary files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` for `SchurEig`, `quotient-lp`, `incentre`, and `spherical` bounds, plus `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/crystals/coordinator_crystal.md`.
2. Prove a general arbitrary-dimension theorem unifying the Woodbury-Schur determinant factorization with Delsarte / Quotient-LP dual certificates on the unit sphere $S^{d-1}$ (or finite Gram matrices).
3. Extract a concrete new sharp universal bound, exact rigidity criterion, or exact extremal characterization in dimension $d \ge 3$ (clearly separating classical Delsarte/Schur facts from the new sharp extension, with explicit boundary/equality conditions).

### Problem B — Complete Unconditional Theory of Lucas Return Grids & Minimal-Denominator Thresholds
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/` (for the primary definitions of $U_n(m), V_n(m), g_n(m), \gamma_3, R_B$).
2. Prove **unconditionally for all integers $m \in \mathbb{Z}$ and all $n \ge 1$** the exact 4-branch closed-form classification of the return-grid greatest common divisor
   $$g_n(m) = \gcd\bigl(U_n(m),\, U_{n-1}(m) - 1\bigr),$$
   identifying every exceptional parity/divisibility case (e.g., $n = 2r$ odd/even, $3 \mid n$, $m = 0, \pm 1, \pm 2$) with zero gaps.
3. Establish an exact Diophantine / algebraic characterization of the threshold constant $\gamma_3 < 26/27$ (including proof of the exact minimal failing denominator $27$ and exact structural explanation of the preperiod / extremal bound).

## Deliverables (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_math_blitz/opus56/`)
1. `FRONTIER_THEOREM_OPUS56.md`: Complete, self-contained mathematical proof from first principles, explicit prior-art novelty accounting (`N0/N1/N2`), and exact structural analysis of why the theorem holds and where sharpness/obstructions occur.
2. `verify_theorem_oracle.py`: Independent zero-shared-code exact `int`/`fractions.Fraction` verification script testing every branch, edge case, and extremal witness across large parameter sweeps, passing all three Python modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) with zero bare `assert` statements.
3. `FrontierTheoremOpus56.lean`: Clean, idiomatic, `0-sorry` Lean 4 formalization matching the exact `lean-toolchain` and Mathlib version in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/` (do NOT run `lake build` yet).
4. `SHA256SUMS` and a concise `<=25L` receipt `OPUS56_MATH_RECEIPT.md`.
