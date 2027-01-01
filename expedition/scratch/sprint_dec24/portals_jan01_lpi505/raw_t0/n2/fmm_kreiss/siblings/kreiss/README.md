# Lean 4 formalization of the sharp Kreiss matrix theorem in every dimension

Machine-checked Lean 4 (`leanprover/lean4:v4.38.0-rc2` + Mathlib) formalization of [results/sharp-kreiss-matrix-theorem-all-dimensions](../../results/sharp-kreiss-matrix-theorem-all-dimensions/README.md) (`PROOF.md` and `IMPROVEMENTS.md`), comprising 38 modules (4,089 lines) all reachable from `Kreiss.lean`.

## Exported theorems (23 audited in `AxiomsCheck.lean`)

All 23 exported theorems compile with 0 `sorry`, 0 `admit`, 0 custom `axiom`, 0 `native_decide`, and only `[propext, Classical.choice, Quot.sound]`:

- **Main discrete-time Kreiss theorem:** `Kreiss.theorem_1a`, `Kreiss.theorem_1a_pointwise` (explicit `forall k` + `BddAbove`), `Kreiss.theorem_1a_algebra` (Banach-algebra polynomial-annihilated version), `Kreiss.theorem_1b` (optimality in every norm).
- **Exact attainment threshold:** `Kreiss.theorem_1c` (`K >= 4/e`), `Kreiss.theorem_1c_sharp` (sufficiency for `K >= K_0(n) = 4(n/(n+1))^(n+1)`), `Kreiss.crit_necessary` (necessity), `Kreiss.attained_iff` (exact iff characterization), `Kreiss.lemma_11`.
- **Strictness for smooth norms:** `Kreiss.theorem_1d`, `Kreiss.theorem_1d_pointwise`, `Kreiss.theorem_1d_hilbert` (Euclidean / inner-product norm).
- **Single-power isolation & scalar core:** `Kreiss.theorem_2`, `Kreiss.theorem_2_algebra`, `Kreiss.theorem_2_uniform` (norm-independent `delta_n = (6n-11)/(66n(2n-1))`), `Kreiss.proposition_4`, `Kreiss.lemma_5b_series`.
- **Sharp Spijker arc-length inequality:** `Kreiss.theorem_3`, `Kreiss.theorem_3_attained`.
- **Continuous-time matrix exponential:** `Kreiss.HalfPlane.euler_kreiss`, `Kreiss.exp_bound`, `Kreiss.exp_bound_strict` (`||exp(tA)|| <= e(n - 1/2 - 1/(16n)) * K_+(A)`), `Kreiss.exp_constant_lt` (`e(n - 1/2 - 1/(16n)) < C*(n)`).

## Reproducing the verification

```sh
lake exe cache get
lake build
lake env lean AxiomsCheck.lean
```
