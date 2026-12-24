/- Reading edition
Bounds tensor schemes built from combination systems over prime fields, giving uniform
estimates with a constant independent of the prime for interlacing weight configurations.
-/

module

public import P.Auxiliary.G.GluedFiberChartPropertiesPart2
public import P.Auxiliary.F.FourPointTripleNormInequality
import P.Auxiliary.G.GramEstimatesForPatchedCombinations

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels
open MetricCone

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
theorem schemeTensor_bound (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (l : ℝ≥0) (hη : 0 < η ∧ η < 1 / 4)
    (hl : ∀ x ∈ Λ, 0 < x ∧ PrimeCoordinates.upperWindow η x ≤ l) :
    PrimePowerCombinationLaws (schemeTensor 𝒥) (∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η)
      (∑ x ∈ Λ, PrimeCoordinates.lo η x * PrimeCoordinates.dyadicScale η) l :=
  ElementaryShear.scheme_tensor_admissible 𝒥 l hη hl
omit [Fact p.Prime] [NeZero p] in
theorem exists_shear_error_bound {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (hNonzero : α ≠ γ)
    (a : σ × Fin n → ℝ≥0)
    (ha : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)) (k : ℕ) : ∃ c : ℝ,
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : PrimeCoordinates.ResidueClosureModel p) (η : ℝ) (Λ : Finset ℝ)
      (𝒥 : PrimeCoordinates.CombinationSystem W n η Λ) (l : ℝ),
      𝒥.SatisfiesFiberIdentity → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ PrimeCoordinates.upperWindow η x ≤ l) →
      2 * k + 8 ≤ p →
      CoordinateUpdateGramBound (schemeTensor 𝒥) (∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η) α γ a k
        (η * (n * ∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η) +
          c * (Λ.card + 1) ^ 2 * l ^ 2 / p) := open ElementaryShear in by
  obtain ⟨b, c, hc, hb, hm, hs⟩ := exists_pair_decomposition_of_interlace hNonzero ha
  refine ⟨2 * n * k * (2 + 2 * n + n * (∑ q, a q : ℝ)), ?_⟩
  intro p _ _ W η Λ 𝒥 l hK hη hLambda hl hk E N β χ s hE hN hβ hChi
  have hLevelLe : ∀ x m, level2 (fun j => patchState η Λ a (α, x, j)) (m + 1) ≤
      level2 (fun j => patchState η Λ a (γ, x, j)) m := fun x m => by
    simp only [tail_sum_patch_weights]
    exact mul_le_mul_of_nonneg_right (ha m).2.2 (by positivity)
  have key v : 𝒥.comb (Function.update E α fun ω => E α ω + N v * E γ ω) (patchState η Λ a) =
      𝒥.comb (joinedRays E α γ (reduceModPrime (N v))) (patchState η Λ a) := by
    obtain ⟨χ', h'⟩ := exists_digit_decomp_one (N v)
    simpa using comb_update_eq_shear_of_shifted_tail_le hE hNonzero 𝒥 isUnit_one h' hLevelLe
  obtain ⟨χ', h'⟩ := nonempty_lift_int hChi
  set T := Finset.univ.map ⟨fun v => reduceModPrime (N v), hN⟩
  have hT : T.card = k := by simp [T]
  have hMainAux := decomposed_pair_estimate 𝒥 hE hNonzero hK hη hLambda hl
    (fun x m => by simp only [levelDifference, tail_sum_patch_weights, hb, sub_self]) hc (hs η Λ) (T := T) (hT ▸ hk) s
  simp only [hT] at hMainAux
  have := combined_error_le_geometric (n := n) (k := k) (p := p) (by positivity : (0 : ℝ) ≤ ∑ q, (a q : ℝ))
    (card_mul_bound_nonneg hη hLambda hl) ((norm_point_combine_le T _ s).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      norm_comb_patch_le 𝒥 (nondegenerate_shear hE hNonzero t) hη hLambda hl a).trans_eq (by rw [nsmul_eq_mul, hT])))
  have hSumLe : ∑ j, (c j : ℝ) ≤ n :=
    (Finset.sum_le_card_nsmul _ _ 1 fun j _ => by exact_mod_cast hc j).trans_eq (by simp)
  have := mul_le_mul_of_nonneg_right hSumLe (mul_nonneg hη.le
    (Finset.sum_nonneg (s := Λ) fun x _ =>
      mul_nonneg (sq_nonneg (PrimeCoordinates.lo η x)) (log_nonneg2 hη hLambda)))
  simp only [tensor_eq_comb_patch, key]
  refine le_of_le_of_eq ?_ (congrArg₂ MetricCone.pairing2 (combine_fin_eq_point_combine hN
    (fun t => 𝒥.comb (joinedRays E α γ t) (patchState η Λ a)) s) (comb_update_eq_shear_of_shifted_tail_le hE hNonzero 𝒥 hβ h' hLevelLe)).symm
  rw [norm_sq_comb_eq_triple_form 𝒥 hE, hm]
  linarith
end AuxiliaryTheory.GrowthScaleModels
