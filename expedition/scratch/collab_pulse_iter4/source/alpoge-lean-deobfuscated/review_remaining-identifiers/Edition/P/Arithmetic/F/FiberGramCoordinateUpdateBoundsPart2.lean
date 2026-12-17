/- Reading edition
Establishes a fiber identity Gram estimate and bounds the resulting numerical error
between zero and nλ² divided by 2t² for the coordinate update reduction.
-/

import P.Arithmetic.P.PrimeSelectionInPowerIntervalsPart3
import P.Auxiliary.G.GramEstimatesForPatchedCombinations

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.Setup2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels AuxiliaryTheory.GrowthScaleModels.ScaleAssembly MetricCone

theorem fiber_identity_gram_estimate : fiberIdentityGramEstimate := by
  intro n σ _ _ α γ hNonzero a ha k p _ _ W η Λ 𝒥 l hK hη hJSpec hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hbc, parts⟩ := ElementaryShear.exists_pair_decomposition_of_interlace hNonzero ha
  have dep : ∀ (l : Λ) m, level2 (fun j => ElementaryShear.patchState η Λ a (α, l, j)) (m + 1) ≤
      level2 (fun j => ElementaryShear.patchState η Λ a (γ, l, j)) m := fun l m => by
    rw [ElementaryShear.tail_sum_patch_weights, ElementaryShear.tail_sum_patch_weights]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, schemeTensor 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (ElementaryShear.joinedRays E α γ (reduceModPrime (N v))) (ElementaryShear.patchState η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := ElementaryShear.exists_digit_decomp_one (N v)
    simpa only [one_mul, ElementaryShear.tensor_eq_comb_patch] using ElementaryShear.comb_update_eq_shear_of_shifted_tail_le hE hNonzero 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := ElementaryShear.nonempty_lift_int hs
  simp only [label]
  rw [ElementaryShear.tensor_eq_comb_patch, ElementaryShear.tensor_eq_comb_patch, ElementaryShear.comb_update_eq_shear_of_shifted_tail_le hE hNonzero 𝒥 hβ hχ dep, ElementaryShear.norm_sq_comb_eq_triple_form 𝒥 hE, hbc,
    ElementaryShear.combine_fin_eq_point_combine hN fun t => 𝒥.comb (ElementaryShear.joinedRays E α γ t) (ElementaryShear.patchState η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := ElementaryShear.decomposed_pair_estimate 𝒥 hE hNonzero hK hη hJSpec hl (b := ElementaryShear.patchState η Λ b)
    (fun l m => by simp only [ElementaryShear.levelDifference, ElementaryShear.tail_sum_patch_weights, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (ElementaryShear.norm_point_combine_le (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    ElementaryShear.norm_comb_patch_le 𝒥 (ElementaryShear.nondegenerate_shear hE hNonzero t) hη hJSpec hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, PrimeCoordinates.lo η x ^ 2 * PrimeCoordinates.dyadicScale η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (ElementaryShear.log_nonneg2 hη hJSpec)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := ElementaryShear.combined_error_le_geometric (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (ElementaryShear.card_mul_bound_nonneg hη hJSpec hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

theorem coordinate_update_error_bounds (n k t J lam L ackermannBound2 card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (hIndexJ : 20 ≤ J)
    (hLogPowLe5 : t ^ 7 ≤ J) (hL : 0 ≤ L) (hLLeLam : L ≤ lam)
    (hApproxErr : |ackermannBound2 - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (hkReal : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * ackermannBound2) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * ackermannBound2) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have hJPos : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hInvTSqNonneg : 0 ≤ t⁻¹ ^ 2 := by positivity
  have hInvTSqBound : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL hLLeLam 2
  rw [abs_le] at hApproxErr
  have hInvTSqMulLSqBound : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right hInvTSqBound (sq_nonneg L)
  have hAckermannBoundNonneg : 0 ≤ ackermannBound2 := by nlinarith [sq_nonneg L]
  have hAckermannBoundLe : ackermannBound2 ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have hXNonneg : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have hCardAddOneBound : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hCardAddOneBound 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with hQDef
  have hQNonneg : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX hXNonneg (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have hLowerJPowSeven : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) hIndexJ 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have hTPowSevenMulBound : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right hLogPowLe5 (sq_nonneg J)
      nlinarith
    have hScaledJCubeLePowTen : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have hNLamSqNonneg : 0 ≤ n * lam ^ 2 := by positivity
  have hFactorQDivP : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [hQDef]; ring
  have hQDivPBound : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have hNLamSqMulRatioBound : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left hQDivPBound hNLamSqNonneg
  have T1 : t⁻¹ ^ 2 * (n * ackermannBound2) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hAckermannBoundLe hn) hInvTSqNonneg
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have hNLamSqMulRatioNonneg : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg hNLamSqNonneg (div_nonneg hQNonneg P0.le)
  rw [hFactorQDivP]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * ackermannBound2) := mul_nonneg hInvTSqNonneg (mul_nonneg hn hAckermannBoundNonneg)
    linarith
  · linarith

theorem updateGramBound_of_fiberEstimate : GramBoundsOfFiberIdentityEstimate := by
  intro baseParam A d n W
  have hB := W.special_linear
  have hT := W.hScheme2
  have hIndexJ : (0 : ℝ) ≤ W.J := by linarith [hB.powerBound3]
  have hη := eta_of_scale_bounds hT.hLogLarge
  obtain ⟨𝒥, hJSpec2, -⟩ := hT.spanningFamily
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ PrimeCoordinates.upperWindow (etaOfScale W.J) x ≤ ((ceilLogPow W.b W.J : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast log_pow_le_ceil)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k hNonzero ha hk
    obtain ⟨hc, h1, h2⟩ := primeInterval_mem_bounds hIndexJ hP
    obtain ⟨zeta, hζ⟩ := hJSpec2 P h1 h2
    have hTwoKMulAddLeP : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := baseParam hNonzero a ha k (P : ℕ) (A.res P) (etaOfScale W.J) W.Λ (𝒥 P h1 h2) ((ceilLogPow W.b W.J : ℕ) : ℝ) zeta hη.1 hη.2
      hl hTwoKMulAddLeP
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.powerBound3; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((ceilLogPow W.b W.J : ℕ) : ℝ) ^ 2 := by positivity
    have hWeightedProductBound : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((ceilLogPow W.b W.J : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((ceilLogPow W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.updateWeightBound k (∑ q, (a q : ℝ)) = etaOfScale W.J * (n * ackermannBound2 W.J W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((ceilLogPow W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl hWeightedProductBound) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ Real.log W.J := hB.t_lower_bound.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hTwentyLeLogJ : (20 : ℝ) ≤ Real.log W.J := by linarith
    have hLogPowLe5 : Real.log W.J ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.twenty_le_b; omega)) hB.t_pow_le_j
    have hL : 0 < Real.log W.J ^ W.b := by positivity
    have hsq := quadratic_scale_sum_approx (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * Real.log W.J ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := coordinate_update_error_bounds n k (Real.log W.J) W.J ((ceilLogPow W.b W.J : ℕ) : ℝ) (Real.log W.J ^ W.b) (ackermannBound2 W.J W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) hTwentyLeLogJ hB.powerBound3 hLogPowLe5 hL.le log_pow_le_ceil hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this

end ArithmeticCore.E.Setup2
