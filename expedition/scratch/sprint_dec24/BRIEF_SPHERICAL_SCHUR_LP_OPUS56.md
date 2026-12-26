# Pure Geometry & Linear Algebra Study: Arbitrary-Dimension Woodbury-Schur Determinant Factorization and Quotient-LP Sharp Bounds on the Unit Sphere

**Domain Scope:** Pure Euclidean geometry, matrix analysis, linear programming duality, and Lean 4 formal verification (`--scope pure-lean`).
**Execution Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), no GPU commands, no `lake build` (author clean Lean 4 files for sequential verification later), no `git push`.

## Mathematical Goal

Work under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/spherical_schur_lp/opus56/`.
Investigate and prove a genuinely deep, sharp, unconditional theorem in pure geometry and matrix analysis, backed by exact pure-integer / rational (`fractions.Fraction`) verification and a complete `0-sorry` Lean 4 formalization targeting `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/`.

### Primary Research Question
1. Inspect local primary files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` related to `SchurEig` (the arbitrary-dimension Woodbury-Schur determinant product rule), `quotient-lp`, `incentre`, and spherical/equidistant point configurations on $S^{d-1}$.
2. **Master Duality Theorem:** Explain and prove mathematically *why* Quotient-LP sharp bounds and the arbitrary-dimension Woodbury-Schur determinant product rule recur identically across spherical packing, discrete geometry, Gram-matrix determinant extrema, and equidistant equilibrium problems. Formalize this exact bridge as a clean, general arbitrary-dimension theorem unifying low-rank/block Schur-complement determinant factorization with Delsarte / positive-definite zonal-polynomial LP dual certificates on $S^{d-1}$.
3. **New Sharp Geometric Corollary ($d \ge 3$):** Derive a concrete, genuinely sharp universal bound, exact rigidity criterion, or exact extremal characterization for finite spherical configurations / Gram matrices in arbitrary dimension $d \ge 3$ (clearly distinguishing classical Schur/Delsarte results from the new sharp extension, and explicitly exhibiting the exact tightness/equality configurations and minimal obstruction boundaries).

## Deliverables (under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/spherical_schur_lp/opus56/`)
1. `SPHERICAL_SCHUR_LP_THEOREM.md`: Complete, self-contained proof from first principles, explicit prior-art novelty accounting (`N0/N1/N2`), and structural analysis of why the theorem holds and where exact sharpness boundaries lie.
2. `verify_theorem_oracle.py`: Independent zero-shared-code exact `int`/`fractions.Fraction` verification script checking all determinant identities, dual LP inequalities, and extremal equality configurations across dimensions $d \ge 2$ in all three Python modes (`python3 -I -B`, `-I -O -B`, `-I -B -W error`) with zero bare `assert` statements.
3. `SphericalSchurLPTheorem.lean`: Clean, idiomatic, `0-sorry` Lean 4 formalization matching the exact `lean-toolchain` and Mathlib version in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/math0/` (inspect `lean-toolchain` and `lakefile` on disk; do NOT run `lake build` yet).
4. `SHA256SUMS` and a concise `<=25L` receipt `OPUS56_MATH_RECEIPT.md`.
