import Ising.Shared.Pressure.Anisotropic.ClusterDegree
import Ising.Shared.HighField.LatticeGas.GasClusterBound

/-!
# A uniform bound on the coefficients of anisotropic cluster weights

Anisotropic twin of `GasClusterBound.lean` (module ANISO, stage B10). With
`κ = |K 0| + |K 1| + |K 2|`:

* `anisoBS_abs_cutEnergy_le`: `|Σ_{b ∈ ∂_Λ S} K_b| ≤ 6 κ |S|`, uniformly in `Λ`;
* `anisoBS_exp_cutEnergy_le`: the weight of `S` is at most `e^{12 κ |S|}`;
* `anisoBS_exists_abs_coeff_clusterWeight_le`: for fixed `K` and `n`, the coefficient of `zⁿ`
  of the cluster weight of `T` in `Λ` is bounded uniformly in `Λ` and `T`.

The power-series estimates `abs_coeff_pow_le` and `abs_coeff_log_subst_le` are reused from the
isotropic file.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- The cut energy of `S` is at most `6 (|K 0| + |K 1| + |K 2|) |S|` in absolute value: at most
`6 |S|` bonds of `Λ` are cut by `S`, each of weight at most `Σ_d |K d|`. -/
theorem anisoBS_abs_cutEnergy_le (Λ : Finset Site) (K : Fin 3 → ℝ) (S : Finset Site) :
    |anisoBS_cutEnergy Λ K S| ≤ 6 * (∑ d, |K d|) * S.card := by
  have hK : ∀ d : Fin 3, |K d| ≤ ∑ d, |K d| := fun d ↦
    Finset.single_le_sum (fun i _ ↦ abs_nonneg (K i)) (Finset.mem_univ d)
  have hκ : (0 : ℝ) ≤ ∑ d, |K d| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (K i)
  have hcard : (cutCount Λ S : ℝ) ≤ 6 * S.card := by
    exact_mod_cast cutCount_le_six_mul_card Λ S
  calc |anisoBS_cutEnergy Λ K S|
      ≤ ∑ b ∈ (bonds Λ).filter (fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)), |K b.2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _b ∈ (bonds Λ).filter (fun b ↦ ¬(b.1 ∈ S ↔ b.1 + unitVec b.2 ∈ S)), ∑ d, |K d| :=
        Finset.sum_le_sum fun b _ ↦ hK b.2
    _ = (cutCount Λ S : ℝ) * ∑ d, |K d| := by
        rw [Finset.sum_const, nsmul_eq_mul, cutCount]
    _ ≤ 6 * (∑ d, |K d|) * S.card := by nlinarith

/-- The weight `e^{-2 Σ_{b ∈ ∂S} K_b}` of `S` is at most `e^{12 (|K 0| + |K 1| + |K 2|) |S|}`. -/
theorem anisoBS_exp_cutEnergy_le (Λ : Finset Site) (K : Fin 3 → ℝ) (S : Finset Site) :
    Real.exp (-2 * anisoBS_cutEnergy Λ K S) ≤ Real.exp (12 * (∑ d, |K d|) * S.card) := by
  rw [Real.exp_le_exp]
  have h := (abs_le.1 (anisoBS_abs_cutEnergy_le Λ K S)).1
  linarith

/-- For `|T| ≤ n`, every coefficient of `anisoBS_subGasPoly Λ K T - 1` is at most
`2ⁿ e^{12 (|K 0| + |K 1| + |K 2|) n} + 1` in absolute value. -/
theorem anisoBS_abs_coeff_subGasPoly_sub_one_le (Λ : Finset Site) (K : Fin 3 → ℝ)
    (T : Finset Site) (n : ℕ) (hT : T.card ≤ n) (j : ℕ) :
    |PowerSeries.coeff j ((anisoBS_subGasPoly Λ K T : ℝ⟦X⟧) - 1)| ≤
      2 ^ n * Real.exp (12 * (∑ d, |K d|) * n) + 1 := by
  have hκ : (0 : ℝ) ≤ ∑ d, |K d| := Finset.sum_nonneg fun i _ ↦ abs_nonneg (K i)
  have hS : ∀ S ∈ T.powerset,
      |if S.card = j then Real.exp (-2 * anisoBS_cutEnergy Λ K S) else 0| ≤
        Real.exp (12 * (∑ d, |K d|) * n) := by
    intro S hS
    split_ifs
    · rw [abs_of_pos (Real.exp_pos _)]
      refine (anisoBS_exp_cutEnergy_le Λ K S).trans (Real.exp_le_exp.2 ?_)
      have h : (S.card : ℝ) ≤ n := by
        exact_mod_cast (Finset.card_le_card (Finset.mem_powerset.1 hS)).trans hT
      nlinarith
    · rw [abs_zero]
      exact (Real.exp_pos _).le
  rw [map_sub]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [anisoBS_coeff_subGasPoly]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hS)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hT) (Real.exp_pos _).le
  · rw [PowerSeries.coeff_one]
    split_ifs <;> simp

/-- For fixed `K` and `n`, the coefficient of `zⁿ` in the anisotropic cluster weight of `T` in
`Λ` is bounded uniformly in `Λ` and `T`. -/
theorem anisoBS_exists_abs_coeff_clusterWeight_le (K : Fin 3 → ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ Λ T : Finset Site,
      |PowerSeries.coeff n (anisoBS_clusterWeight Λ K T)| ≤ C := by
  set M : ℝ := 2 ^ n * Real.exp (12 * (∑ d, |K d|) * n) + 1 with hM
  set D : ℝ := ∑ k ∈ Finset.range (n + 1),
    |PowerSeries.coeff k (PowerSeries.log ℝ)| * ((n + 1) * M) ^ k with hD
  have hM0 : 0 ≤ M := by positivity
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun k _ ↦ by positivity
  refine ⟨2 ^ n * D, fun Λ T ↦ ?_⟩
  by_cases h : n < T.card
  · rw [anisoBS_coeff_clusterWeight_eq_zero_of_card Λ K T n h, abs_zero]
    positivity
  rw [not_lt] at h
  have hterm : ∀ T' ∈ T.powerset,
      |PowerSeries.coeff n ((-1 : ℚ) ^ (T \ T').card • anisoBS_subGasLog Λ K T')| ≤ D := by
    intro T' hT'
    have hcard : T'.card ≤ n := (Finset.card_le_card (Finset.mem_powerset.1 hT')).trans h
    rw [map_rat_smul, Rat.smul_def, abs_mul]
    push_cast
    rw [abs_neg_one_pow, one_mul, anisoBS_subGasLog]
    exact abs_coeff_log_subst_le _ (anisoBS_constantCoeff_subGasPoly_sub_one Λ K T') M hM0
      (anisoBS_abs_coeff_subGasPoly_sub_one_le Λ K T' n hcard) n
  rw [anisoBS_clusterWeight, map_sum]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_powerset]
  push_cast
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) hD0

end Ising3D
