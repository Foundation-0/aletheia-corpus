/- Reading edition
Write ρ for the normalized modulus of Δ at ξ. If ζ lies in the open ball of radius
cρ about ξ, then ρ > 0, so Δ(ξ) ≠ 0. The extra power of 1 + normSq2 ξ in the
denominator of ρ puts ζ inside the closed ball where hPolynomialLocalVariation
gives ‖Δ(ζ) − Δ(ξ)‖ ≤ ‖Δ(ξ)‖ / 2. Thus ‖Δ(ζ)‖ ≥ ‖Δ(ξ)‖ / 2 > 0.

The bound ‖ζ − ξ‖ ≤ 1 gives ρ(ξ) ≤ K ρ(ζ) together with the estimate for Δ above.
The section through σ ξ over ξ agrees with σ on the smaller ball. The ratio bound
transfers the uniform bound on ρ(ζ)^b ‖F i‖ to a bound with ρ(ξ)^b. Dividing by
cρ(ξ) in the holomorphic distance estimate raises the exponent to b + 1.
-/

import P.GeometricBounds.F.FiberSumsAndLocalSectionUniqueness
import P.GeometricBounds.N.NormalizedPolynomialDistanceBounds

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace ArithmeticCore.MilnorWood2.ChartCover2
open Hyperbolic2 (ComplexVec normSq2)

variable {n : ℕ}

theorem exists_nonvanishing_ball_ratio_bound (hPolynomialLocalVariation : PolynomialLocalVariationBound) (Δ : MvPolynomial (Fin n) ℂ) : ∃ c > (0 : ℝ), ∃ K > (0 : ℝ),
    ∀ ξ, ∀ ζ ∈ ball ξ (c * normalizedEvalNorm Δ ξ), MvPolynomial.eval ζ Δ ≠ 0 ∧ normalizedEvalNorm Δ ξ ≤ K * normalizedEvalNorm Δ ζ := by
  obtain ⟨c, hc, h⟩ := hPolynomialLocalVariation n Δ
  refine ⟨c, hc, 2 * (2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1), by positivity, fun ξ ζ hζ => ?_⟩
  obtain ⟨h₁, h₂⟩ := h ξ
  have hξ := one_add_sum_norm_sq_pos ξ
  have hζ' := one_add_sum_norm_sq_pos ζ
  have hpos : 0 < normalizedEvalNorm Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball hζ)
  have hΔ : 0 < ‖MvPolynomial.eval ξ Δ‖ := norm_pos_iff.2 ((distance_ratio_pos_iff Δ ξ).1 hpos)
  have hr : c * normalizedEvalNorm Δ ξ ≤ c * ‖MvPolynomial.eval ξ Δ‖ / (1 + normSq2 ξ) ^ Δ.totalDegree := by
    rw [mul_div_assoc, normalizedEvalNorm]
    gcongr
    · exact one_le_one_add_sum_norm_sq ξ
    · exact Nat.le_succ _
  have hDistLe : ‖ζ - ξ‖ ≤ 1 :=
    ((mem_ball_iff_norm.1 hζ).le.trans hr).trans ((div_le_one (by positivity)).2 h₁)
  have hEvalCompare : ‖MvPolynomial.eval ξ Δ‖ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ := by
    have h₃ := h₂ ζ (ball_subset_closedBall (ball_subset_ball hr hζ))
    have h₄ := norm_sub_norm_le (MvPolynomial.eval ξ Δ) (MvPolynomial.eval ζ Δ)
    rw [norm_sub_rev] at h₄
    linarith
  refine ⟨norm_pos_iff.1 (by linarith), ?_⟩
  have hw := pow_le_pow_left₀ hζ'.le (one_add_sum_norm_sq_le_of_dist_le_one hDistLe) (Δ.totalDegree + 1)
  rw [mul_pow] at hw
  rw [normalizedEvalNorm, normalizedEvalNorm, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc _ ≤ 2 * ‖MvPolynomial.eval ζ Δ‖ * ((2 * Fintype.card (Fin n) + 2) ^ (Δ.totalDegree + 1) *
        (1 + normSq2 ξ) ^ (Δ.totalDegree + 1)) := by gcongr
    _ = _ := by ring

theorem regular_section_weighted_lipschitz (sh : BranchedDomainBasicProperties) (hPolynomialLocalVariation : PolynomialLocalVariationBound) {X : Type} [TopologicalSpace X] {U : BranchedDomain X n}
    (hU : U.IsFiniteCover) {ι : Type*} [Finite ι] {F : ι → X → ℂ} (hF : ∀ i, U.IsRegularFunction (F i)) :
    ∃ a : ℕ, ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ ξ r σ, U.IsLocalSection (ball ξ r) σ → r ≤ c * normalizedEvalNorm U.Δ ξ →
      ∀ i, ∀ ζ ∈ ball ξ r, normalizedEvalNorm U.Δ ξ ^ a * ‖F i (σ ζ) - F i (σ ξ)‖ ≤ C * ‖ζ - ξ‖ := by
  obtain ⟨c, hc, K, hK, hKBound⟩ := exists_nonvanishing_ball_ratio_bound hPolynomialLocalVariation U.Δ
  obtain ⟨b, C, hC, hb⟩ := exists_uniform_regular_family_bound hF
  refine ⟨b + 1, c, hc, 2 * (K ^ b * C) / c, by positivity, fun ξ r σ hσ hr i ζ hζ => ?_⟩
  have hξ : ξ ∈ ball ξ r := mem_ball_self (pos_of_mem_ball hζ)
  have hs : ball ξ r ⊆ ball ξ (c * normalizedEvalNorm U.Δ ξ) := ball_subset_ball hr
  have hρ : 0 < normalizedEvalNorm U.Δ ξ := (mul_pos_iff_of_pos_left hc).1 (pos_of_mem_ball (hs hζ))
  obtain ⟨hSigmaFst, hSigmaSnd⟩ := hσ.2.2 ξ hξ
  obtain ⟨τ, hτ, e⟩ := exists_section_through_point_convex sh hU isOpen_ball (convex_ball ξ (c * normalizedEvalNorm U.Δ ξ))
    (fun z hz => (hKBound ξ z hz).1) hSigmaFst (hSigmaSnd.symm ▸ hs hξ)
  rw [hSigmaSnd] at e
  have heq : EqOn τ σ (ball ξ r) :=
    sections_eqOn_of_preconnected sh hU (isLocalSection_of_subset hτ isOpen_ball hs) hσ (convex_ball ξ r).isPreconnected hξ e
  have hBallBound : ∀ z ∈ ball ξ (c * normalizedEvalNorm U.Δ ξ), normalizedEvalNorm U.Δ ξ ^ b * ‖F i (τ z)‖ ≤ K ^ b * C := fun z hz => by
    have h₁ := hb i (τ z) (hτ.2.2 z hz).1
    rw [(hτ.2.2 z hz).2] at h₁
    calc _ ≤ (K * normalizedEvalNorm U.Δ z) ^ b * ‖F i (τ z)‖ := by gcongr; exact (hKBound ξ z hz).2
      _ = K ^ b * (normalizedEvalNorm U.Δ z ^ b * ‖F i (τ z)‖) := by ring
      _ ≤ _ := by gcongr
  have hmaps : MapsTo (F i ∘ τ) (ball ξ (c * normalizedEvalNorm U.Δ ξ))
      (closedBall ((F i ∘ τ) ξ) (2 * (K ^ b * C) / normalizedEvalNorm U.Δ ξ ^ b)) := fun z hz => by
    rw [mem_closedBall_iff_norm, le_div_iff₀' (by positivity)]
    calc _ ≤ normalizedEvalNorm U.Δ ξ ^ b * (‖F i (τ z)‖ + ‖F i (τ ξ)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith [hBallBound z hz, hBallBound ξ (hs hξ)]
  have key := Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF i).1 _ _ hτ) hmaps (hs hζ)
  simp only [Function.comp_apply, dist_eq_norm, heq hζ, e] at key
  calc _ ≤ normalizedEvalNorm U.Δ ξ ^ (b + 1) * (2 * (K ^ b * C) / normalizedEvalNorm U.Δ ξ ^ b / (c * normalizedEvalNorm U.Δ ξ) * ‖ζ - ξ‖) := by gcongr
    _ = _ := by rw [pow_succ]; field_simp

end ArithmeticCore.MilnorWood2.ChartCover2
