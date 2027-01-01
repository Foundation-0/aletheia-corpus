# Lean 4 formalization of Nikolski's sublinear Kreiss matrix theorem

Machine-checked, 100% unconditional Lean 4 (`leanprover/lean4:v4.38.0-rc2` + Mathlib) formalization of [NIKOLSKI.md](../../results/nikolski-sublinear-kreiss-and-continuous-constant/NIKOLSKI.md) (`5,232` lines across 9 modules in `Nikolski/`, `Nikolski.lean`, and `AxiomsCheck.lean`).

## Exported theorems (15 audited in `AxiomsCheck.lean`)

All 15 exported theorems compile with 0 errors, 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, and depend strictly on `[propext, Classical.choice, Quot.sound]`:

- **Main Euclidean / Hilbert theorem (`Nikolski.nikolski_theorem_1`):** for any finite-dimensional complex `InnerProductSpace C H` of dimension `N >= 1` and any `A : H ->L[C] H` with `FiniteK A` and `K A <= K_val`, `forall n : Nat, ||A ^ n|| <= 142 * K_val ^ 2 * N ^ (1 - 1 / (10000 * K_val ^ 2))`.
- **Uniformly convex Banach spaces & duals (`Nikolski.nikolski_theorem_2`, `Nikolski.nikolski_theorem_2_finrank`):** for any complex Banach space `X` where either `X` or `StrongDual C X` has modulus of convexity `sigma in (0, 1/27]` at separation `27 / (50 * K_val)`, and any operator annihilated by a nonzero polynomial of degree `<= m` (`1 <= m`), `forall n : Nat, ||A ^ n|| <= 142 * K_val ^ 2 * m ^ (1 - sigma / 317)`.
- **Algebraic operators, arbitrary/infinite dimension, and semigroups (`Nikolski.nikolski_corollary_3a`, `Nikolski.nikolski_corollary_3b`, `Nikolski.nikolski_corollary_3b_hilbert`, `Nikolski.nikolski_corollary_3c`, `Nikolski.nikolski_corollary_3c_hilbert`):** covers minimal polynomial degree on infinite-dimensional Hilbert spaces, power-index bound `223 * K^2 * (n + 1)^(1 - sigma/317)` in any dimension, and continuous-time semigroups `||exp(t B)|| <= 142 * K^2 * m^(1 - sigma/317)` under `HalfPlane B K`.
- **Classical `K = 1` case (`Nikolski.nikolski_k_eq_one`):** `K A <= 1` on a complex Hilbert space implies numerical radius `<= 1` and `forall n, ||A ^ n|| <= 2`.
- **Core structural lemmas:** `Nikolski.selection_lemma`, `Nikolski.separated_sum_bound`, `Nikolski.dual_separated_sum_bound`, `Nikolski.primal_separated_sum_bound`, `Nikolski.occupied_arc_variation_bound`, `Nikolski.critical_points_occ_le`.

## Reproducing the verification

```sh
lake exe cache get
lake build
lake env lean AxiomsCheck.lean
```
