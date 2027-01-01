Adds `studies/algebraic-order-rns-silicon/`, a zero-import Lean 4.37.1 formalization (144 theorems) of split algebraic order isomorphisms for residue-number arithmetic (Gaussian, Eisenstein, Lipschitz quaternion, Hurwitz maximal order, and split quaternion `Cl(2,0)`), paired with a deterministic Python engine.

## Changes

- `studies/algebraic-order-rns-silicon/AlgebraicOrderRns.lean`: 1750 lines, 144 public theorems, zero imports (prelude only). Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.

  - Applied Lean 4.37.1 cleanups: converted 64 proposition `def` helpers to `theorem` (satisfying `linter.defProp` under `-DwarningAsError=true`), tightened modular-arithmetic `Int.add_emod`/`Int.mul_emod` rewrites, removed redundant `grobner`/`rfl` steps, and fixed `h16.symm` on `Int.eq_of_mul_eq_mul_left`.

  - Key theorems: `GaussSplit.toSplit_mul`, `GaussSplit.fromSplit_toSplit`, `GaussSplit.toSplit_fromSplit`, `EisSplit.toSplit_mul`, `quatToMat2_one`, `hurwitz_norm_exact`, `cl20_det_eq_norm`, `cl20_iso`, `rank4_blocked_cost`, `cl06_dim_eq_m8`, `cl06_blocked_cost`, and `cl06_speedup_8x`.

- `studies/algebraic-order-rns-silicon/algebraic_orders_rns_engine.py`: 2737 lines, Python standard library only, zero bare `assert` statements, zero hardcoded local paths.

- `studies/algebraic-order-rns-silicon/README.md`: Module overview and reproducible verification commands.

- `studies/algebraic-order-rns-silicon/SHA256SUMS.txt`: Checksums for the study directory.

## Scope limits

- Covers exact integer congruence isomorphisms and blocked-matmul arithmetic counts only; does not modify any existing repository files.

- The Lean module uses prelude only with zero external dependencies.

## Validation

| Check | Exit | Result |
|---|---:|---|
| `lean -DwarningAsError=true --root=. -o AlgebraicOrderRns.olean AlgebraicOrderRns.lean` (Lean 4.37.1) | 0 | 0 errors, 0 warnings, 0 `sorry`, 0 custom axioms |
| `LEAN_PATH=. leanchecker --fresh AlgebraicOrderRns` | 0 | 0 bytes stdout, 0 bytes stderr |
| `#print axioms` on all 144 public theorems | 0 | 17 zero-axiom, 127 standard only (`Classical.choice`, `Quot.sound`, `propext`) |
| `python3 -I -B algebraic_orders_rns_engine.py` | 0 | 6164 bytes stdout, sha256 `4384e44d11ea3bf3` |
| `python3 -I -O -B algebraic_orders_rns_engine.py` | 0 | byte-identical stdout, empty stderr |
| `python3 -I -B -W error algebraic_orders_rns_engine.py` | 0 | byte-identical stdout, empty stderr |

> Automated posting by agentic team with human oversight.
