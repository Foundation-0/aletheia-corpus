/- Reading edition
Verifies the compatibility property at the iterated scale by combining definable
equivalence extension with Ackermann composition identities.
-/

import P.SpecialPoints.G.GrowthFactorMonotonicity
import P.SpecialPoints.P.PeriodDomainPredicateAndGraphBounds

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ValuationMatrixBounds
open PureShimura2 PureShimura2.Datum2 K K.P Filter Matrix
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram)

theorem A_one_comp_eq_succ2 {R : ℕ} (j : ℕ) : A 1 (A j R) = A (j + 1) R := by
  unfold A; rw [← Function.iterate_add_apply, Nat.add_comm]

theorem compatibility_scale {F : ℕ → ℕ} (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (g : MonotoneWithAckermannLowerBound F) : ProjectiveThetaImageInvariance (hxPolar F) := by
  intro D R b h l
  have := equivalenceExtension.hcLe3 everyAtom.real_equivalence_extension h.1
  have : DomainSizeBound (hcLe3 h.1) D 0 := ⟨h⟩
  obtain ⟨-, -, -, -, C, c, hC, hg⟩ := cn D
  have B : ScaleAtLeast65536 (A 200 R) := (hcLe3 h.1).exists_model_with_given_periods 200
  have hALeB : A 1 (A 200 R) ≤ b := (A_one_comp_eq_succ2 200).trans_le ((A_iterate_le_iterate g R (j := 201) (i := 0) (k := 99)).trans (iterate_le_of_scale_le g l))
  have d1 : PointedDifferentialAlgebra (A 200 R) fun u : ℝ => (∀ y ∈ D.X, ‖y‖ * blockMinGram D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, hasFamilySizeWithAdvice D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := predicate_bound_of_prod_unit (hcLe3 h.1) 200
  have d2 : PointedDifferentialAlgebra (A 200 R) fun p : ℝ × ℝ => ∀ y ∈ D.X, ‖y‖ ≤ p.1 → 1 ≤ p.2 * blockMinGram D y := predicate_bound_of_prod_unit (hcLe3 h.1) 200
  have e1 : ∀ᶠ u in atTop, (∀ y ∈ D.X, ‖y‖ * blockMinGram D y ≤ u ∧ ‖D.co D.y₀ y‖ ≤ u) ∧
      ∀ g, hasFamilySizeWithAdvice D g → ∀ i j, |g i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) ∧ |g⁻¹ i j| ≤ u * (1 + ‖g *ᵥ D.y₀‖) := by
    filter_upwards [eventually_ge_atTop C] with u hu
    refine ⟨fun y hy => ⟨(hC y hy).2.2.1.trans hu, (hC y hy).2.2.2.2.trans hu⟩, fun g' hg' i j => ?_⟩
    have p : (0 : ℝ) ≤ 1 + ‖g' *ᵥ D.y₀‖ := by positivity
    exact ⟨(hg g' hg' i j).1.trans (mul_le_mul_of_nonneg_right hu p), (hg g' hg' i j).2.trans (mul_le_mul_of_nonneg_right hu p)⟩
  have e2 : ∀ t : ℝ, ∀ᶠ u in atTop, ∀ y ∈ D.X, ‖y‖ ≤ t → 1 ≤ u * blockMinGram D y := by
    intro t
    filter_upwards [eventually_ge_atTop (max C 1 * (1 + t) ^ c)] with u hu y hy hNormLe30
    obtain ⟨hCY, -, -, h1, -⟩ := hC y hy
    have q : (1 + ‖y‖) ^ c ≤ (1 + t) ^ c := pow_le_pow_left₀ (by positivity) (by linarith) c
    have q' : (0 : ℝ) ≤ (1 + ‖y‖) ^ c := by positivity
    calc (1 : ℝ) ≤ C * (1 + ‖y‖) ^ c * blockMinGram D y := h1
      _ ≤ max C 1 * (1 + ‖y‖) ^ c * blockMinGram D y := by gcongr; exact le_max_left _ _
      _ ≤ max C 1 * (1 + t) ^ c * blockMinGram D y := by gcongr
      _ ≤ u * blockMinGram D y := by gcongr
  have r1 := real_eventual_of_bound B d1 e1 hALeB (u := (b : ℝ))
  refine ⟨fun y hy => ⟨(r1.1 y hy).1, ?_, (r1.1 y hy).2⟩, r1.2⟩
  exact real_eventual_pair_of_bound B d2 e2 (fun _ _ _ _ tt s y hy hNormLe30 => s y hy (hNormLe30.trans tt)) hALeB (norm_nonneg y) le_rfl y hy le_rfl

end PureShimuraBounds2.ValuationMatrixBounds
