# AUDIT_RECEIPT_W6Y

Date: 2027-01-01T11:22:35Z. Toolchain: Lean 4.37.1. Every `lean` and `leanchecker` run went through `host_resource_guard.py --pool lean --wait-seconds 300 --exec`. `leanchecker --help` and `leanchecker -h` were not invoked.

Hygiene gate: 0_HITS on every deliverable below. Banned Lean tokens (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`): 0 hits in code.

## diffusion_thermal: READY_TO_SHIP

| item | value |
|---|---|
| `DiffusionThermalBridge.lean` sha256 | `212fdf9cc1f50524d2f40e115f3bb76e2ddeac324e398ea164ec1be75ba853f3` |
| bytes / public theorems | 27585 / 72 (0 private) |
| imports | `import Init` only |
| `lean -DwarningAsError=true` | rc=0, stdout=0B, stderr=0B, olean=597384B |
| `leanchecker --fresh DiffusionThermalBridge` | rc=0, stdout=0B, stderr=0B |
| `#print axioms` | 72/72. 53 use only `propext`, `Classical.choice`, `Quot.sound`. 17 use only `propext`. `qeq_refl` and `qeq_symm` use none. `sorryAx`=0. custom axioms=0 |
| `verify_diffusion_thermal.py` sha256 | `06cadd68c4a92d36e0ab188ed8b891186aa8d72a7ee77eec367c67cb0d35231a` |
| bare `assert` AST nodes | 0 |
| R4 `-I -B` | rc=0, stdout=298B, sha256 `2ffab25f39a277ab7ce0de82081cf5dbe7a13c681365483cd7ba01540c2dc3a7`, stderr=0B |
| R4 `-I -O -B` | rc=0, same stdout sha256, stderr=0B |
| R4 `-I -B -W error` | rc=0, same stdout sha256, stderr=0B |

Substance: pass. `Q` is an integer pair `(num, den)` with `0 < den`, and equality is cross-multiplication. The 72 theorems are binder-quantified over `Int` or `Q` (field laws, Tweedie = Tikhonov = Woodbury for every positive pair, 2-by-2 Woodbury determinant and adjugate, two-state reversible Dirichlet form as a sum of squares, Schnakenberg / Jarzynski products, triangle and 4-cycle Helmholtz orthogonality with a strict gap iff the circulation is nonzero, and the `0 < p < 2q` contraction versus `p > 2q` reversal). No `3 != 4` padding, no single-point numeric `rfl` table, no AST evaluator. `qeq_refl` is quantified reflexivity.

## skew_brace: HOLD

| item | value |
|---|---|
| `SkewBraceTorsion.lean` sha256 | `11a9261b79295ba247d25eac285b42a389089a798be649fb7b6d2357f9d07929` |
| bytes / declared theorems | 20506 / 54 (0 private) |
| imports | `import Init` only |
| `lean -DwarningAsError=true` | rc=1, stdout=6733B (16 `error` lines, 0 warnings), stderr=0B, olean absent |
| replay of the same sha256 | rc=1, stdout=6733B, stderr=0B |
| `leanchecker --fresh` | not run (no olean) |
| `#print axioms` | not run |
| `verify_skew_brace_torsion.py` | absent |

Kernel errors include unsolved goals (`mul_inv`), an invalid `calc` step, unknown identifier `pos_of_neZero` (line 148), an unused `simp` argument, unknown tactic `set` (line 221), a type mismatch in `lam_comp`, and failed `rewrite`s through `involutive_iff_additiveAbelian` and `yang_baxter`.

Substance: hold. The file attempts real binder-quantified statements (lambda is an additive automorphism and a multiplicative homomorphism, `r` is a Yang-Baxter solution, involutivity iff the additive group is abelian). Those proofs are not accepted by the kernel. The header names order-6 and order-8 charge-defect torsion, and no theorem states it. No companion verifier.

## reversible CA: HOLD

`ReversibleCaWalls.lean` and `verify_reversible_ca_walls.py` are not in the tree. `antipodal_ca/` is empty. No `.lean` or `.py` deliverable to compile, check, or hash.

## Verdicts

- `@lean-emad-clean-rat`: READY_TO_SHIP
- `@lean-skew-brace`: HOLD
- `@lean-antipodal-ca`: HOLD
