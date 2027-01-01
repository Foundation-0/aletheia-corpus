Adds `studies/lucas-snf-scalar/`, a pure-`Init` Lean 4.37.1 formalization (89 theorems) of exact Fibonacci, Lucas, and 2x2 transfer-matrix Smith normal form reductions.

## Changes

- `studies/lucas-snf-scalar/Scalar.lean`: 984 lines, 89 public theorems, `import Init` only. Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Applied Lean 4.37.1 tactic cleanups in lines 720-943 (`cases`/`simp only` before `grind` on `Mat2` laws, `fibN` unfold on `transferPow_closed`, `transferPow_det` ordered ahead of `pres_det`, `smul_one` on `odd_right_inv`/`odd_left_inv`, and `rfl` on concrete `Mat2` checks lacking `DecidableEq`).

  - Key theorems: `det_mul`, `mul_assoc`, `mul_adj`, `adj_mul`, `transferPow_closed`, `transferPow_det`, `pres_det`, `odd_right_inv`, `odd_left_inv`, `pres_snf_odd`, `mEven_reduce`, `basis_neg1`, and `vbase_det`.

- `studies/lucas-snf-scalar/README.md`: Module overview and reproducible verification commands.

- `studies/lucas-snf-scalar/SHA256SUMS.txt`: Checksums for the study directory.

## Scope limits

- Covers exact 2x2 integer transfer matrices and Fibonacci/Lucas SNF reductions only; does not modify any existing repository files.

- The Lean module uses `import Init` with zero external dependencies.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o Scalar.olean Scalar.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh Scalar` | 0 | 0 bytes stdout, 0 bytes stderr |
| `#print axioms` on all 89 public theorems | 0 | 18 zero-axiom, 71 standard only (`Classical.choice`, `Quot.sound`, `propext`) |

> Automated posting by agentic team with human oversight.
