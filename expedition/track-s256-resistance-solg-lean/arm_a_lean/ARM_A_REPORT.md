# Arm A — Pure-`Init` Lean 4 Exact Series-Parallel Resistance (S256 / EXP-Q123)

**Verdict: PASS.** Lean 4.36.0, `Init` only (no Mathlib, no `Float`, no `sorry`/`admit`/`axiom`/`native_decide`). 31 theorems, all kernel-checked.

**Model.** `PosRat` = exact `Nat` num/den (both > 0), order by cross-multiplication, no division. AND = `series` (`a+b`), OR = `parallel` (`ab/(a+b)`). `RTree` = finite AND-OR trees; `effRes` evaluates them exactly.

## Theorems (`S256Resistance.lean`, 21,654 B)

| Group | Theorems |
|---|---|
| PosRat order | `le_refl`, `le_trans`, `lt_imp_le`, `eq_imp_le`, `eq_symm`, `eq_of_num_den_eq` |
| Algebra | `series_comm`, `parallel_comm`, `series_assoc`, `parallel_assoc` |
| Strict gain / dominance | `parallel_lt_left/right`, `parallel_le_left/right`, `series_gt_left/right` |
| Thomson–Rayleigh | `series_mono`, `parallel_mono`, `series_strict_mono_left/right`, `parallel_strict_mono_left/right`, **`effRes_mono`** (arbitrary `RTree`) |
| Back-pressure / Lyapunov | `effRes_strict_raise`, `backpressure_strict_and(_right)`, `backpressure_lyapunov_or(_right)` |
| Physarum erosion | `add_or_branch_strict_drop`, `physarum_erosion_strict_drop`, `leaf_erosion_drop` |

## Live `#print axioms` (`VerifyAxioms.lean`, rc 0, 31 lines)

6 theorems depend on no axioms (`PosRat.le_refl`, `lt_imp_le`, `eq_imp_le`, `eq_symm`, `eq_of_num_den_eq`, `leaf_erosion_drop`); the other 25 depend on exactly `[propext]`. Observed set `{propext}` ⊆ `{propext, Quot.sound, Classical.choice}`. No `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`.

## R5 negative control

`theorem bad (a b : PosRat) : PosRat.le (series a b) a` (the `parallel` ↔ `series` swap; false, since series strictly exceeds `a`) is **rejected** by live `lean` (rc ≠ 0, type mismatch) for two proof attempts. Positive control with `parallel` is accepted (rc 0).

## Other checks

- Oracle: 50 seeded (256) random AND-OR trees; `fractions.Fraction` (`a+b`, `1/(1/a+1/b)`) equals Lean `#eval (effRes t)` num/den on all 50.
- `3x -I`: `python3 -I -B`, `-I -O -B`, `-I -B -W error` — 3/3 pass (suite: 6 tests, no bare asserts).
- Olean built 3× byte-identical (`7f433266…baaec`).
- `aletheia audit-check --safety-scan`: PASS (0 findings).

## Law-4 `N0` attribution

Series/parallel laws, the Thomson (Kelvin 1848) minimum-dissipation principle and Rayleigh monotonicity (Rayleigh 1877; Doyle & Snell 1984, *Random Walks and Electric Networks*) are classical prior art (N0). Contribution here is only a pure-`Init`, exact-`Nat`, kernel-checked formalization.

## Scope limits

Series-parallel *trees* only (no shared-node DAGs/general graphs); monotonicity is leaf-wise on identical topology (edge shorting/cutting not separately formalized); "Lyapunov" descent is strict `effRes` descent under leaf raise/erosion and added OR channels, not the Dirichlet-potential relaxation dynamic of the PREREG.
