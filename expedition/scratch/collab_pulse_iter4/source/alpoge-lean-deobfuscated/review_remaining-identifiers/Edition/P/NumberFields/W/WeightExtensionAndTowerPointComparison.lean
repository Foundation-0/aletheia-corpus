/- Reading edition
Establishes supported weight extension using Gram identities and combines centering of
filtration sums with a square root estimate to derive the tower point comparison
reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistryCopy
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart2

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open Function

namespace AuxiliaryLemmas13

section Extend
variable {A : LocalExpansionData} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']

theorem sum_extend_zero_mul2 {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]

theorem block_min_gram_map_injective {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    blockMinGram σ' n κ (Prod.map f id p) (Prod.map f id q) = blockMinGram σ n κ p q := by
  simp only [blockMinGram, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]

theorem gram_pairing_extend_zero_left (S : IntervalDimensionModel A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0)
    (b : σ' × Fin n → ℝ) :
    blockMinGramForm S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, blockMinGram σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold blockMinGramForm
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact sum_extend_zero_mul2 hF w _

theorem weighted_dist_extend_zero_zero (S : IntervalDimensionModel A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    weightDist S (Function.extend (Prod.map f id) w 0) 0 = weightDist S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [weightDist, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [gram_pairing_extend_zero_left S hf]
  unfold blockMinGramForm
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := sum_extend_zero_mul2 hF w fun y => blockMinGram σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (blockMinGram σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [block_min_gram_map_injective hf]
  ring

end Extend

section OrderLift
variable {A : LocalExpansionData} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

theorem affine_height_eq_weighted_sum (K : ValueContext A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.affineHeight2 z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold ValueContext.affineHeight2 GrowthScaleModels.weightedLevelMass
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring

theorem mul_kappa_height_error_le {K : ValueContext A n} (hK : K.Admissible6) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q)
    (hZNonneg3 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.kappa_nonneg3
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.ackermannBound2.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.qpow_pos.le
  exact mul_le_mul h1 hz hZNonneg3 (mul_nonneg hK.qpow_pos.le (by positivity))

theorem stein_error_single {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.Admissible6)
    (R : LayeredChainIndexLaws K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : SignedDigitExpansion dep → ℝ≥0) (p : IsPlaneNorm dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * budget K dep (base_proof K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id p) y * (initialWeight2 K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.kappa_nonneg3
  have hIndexJ := hK.j_pos.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hIndexJ (hK.prime_pow_real_pos 12).le
  have hDivPowLe : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left hIndexJ (hK.prime_pow_real_pos 12) (hK.pow_mono2 (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left hIndexJ (hK.prime_pow_real_pos 13) (hK.pow_mono2 (by norm_num))
  have hEllNonneg : 0 ≤ ℓ := by linarith
  have hGramSumNonneg : 0 ≤ ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id p) y *
      (initialWeight2 K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (initialWeight2 K dep τ y).2
    unfold blockMinGram
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.SignedDigitExpansion.depth3 β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have hWtNonneg : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.n_le_Q
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * budget K dep (base_proof K dep τ (β, b)) ≤
      ℓ * ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id ((β, b), j)) y *
          (initialWeight2 K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ
            (Prod.map (base_proof K dep τ) id ((β, b), j)) y * (initialWeight2 K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left hc hWtNonneg
      _ = _ := by ring
  cases b with
  | true =>
    have hBudgetTrue : budget K dep (base_proof K dep τ (β, true)) = K.hXAux := rfl
    rw [hBudgetTrue]
    have hz : K.hXAux ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.xs2.2.2.1
      have := hK.xs2.2.1
      linarith
    have := mul_kappa_height_error_le hK hm0 hm (zero_le_one.trans hK.xs2.1) hz
    have := mul_nonneg hEllNonneg hGramSumNonneg
    linarith
  | false =>
    have hSlot := R.tagBounds (G.SignedDigitExpansion.slot β)
    have hBudgetFalse : budget K dep (base_proof K dep τ (β, false)) = K.offset26 + (scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℝ) * K.L :=
      R.hLevelStep3 β _ hSlot.2.1
    rw [hBudgetFalse]
    set r : ℝ := (scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hGramSumLower : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id ((β, false), j)) y *
            (initialWeight2 K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => blockMinGram (LayeredIndex K dep) n K.S.κ
        (Prod.map (base_proof K dep τ) id ((β, false), j)) y * (initialWeight2 K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (initialWeight2 K dep τ y).2
          unfold blockMinGram
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (base_proof K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.hTauSlot, blockMinGram, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, scaledCoordWeight, hj, hr]
      push_cast
      ring
    have hScaledLower : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id ((β, false), j)) y *
            (initialWeight2 K dep τ y : ℝ) :=
      mul_le_mul hℓ hGramSumLower (mul_nonneg (mul_nonneg hm0 hκ) hr0) hEllNonneg
    have hZNonneg3 : 0 ≤ K.offset26 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.xs2.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.xs2.2.2.2.2.2)
          (Nat.cast_nonneg _)
      have := hK.xs2.1
      have := mul_nonneg hr0 (div_nonneg hIndexJ (hK.prime_pow_real_pos 60).le)
      linarith
    have hz : K.offset26 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.xs2.2.2.2.2.1
      have hrLe : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (scaledCeiling K τ (G.SignedDigitExpansion.slot β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hSlot.2.1
        have := hK.one_le_lam_pow 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right hrLe (div_nonneg hIndexJ (hK.prime_pow_real_pos 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by
            rw [hK.Q_pow_mul_div_pow K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 :=
          hK.hundred_mul_div_pow_le hIndexJ (by norm_num)
      linarith
    have hc := mul_kappa_height_error_le hK hm0 hm hZNonneg3 hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.offset26 + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.offset26 + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end OrderLift

end AuxiliaryLemmas13

open AuxiliaryLemmas13 in
theorem supported_weight_extension_reduction : SupportedWeightExtensionReduction := by
  intro _ hAux hAuxBound A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := hAux K dep τ hK hS
  have hG := (hAuxBound K dep τ hK hS).weightBound11 N s t hst
  have hF : Injective (Prod.map (base_proof K dep τ) (id : Fin n → Fin n)) :=
      R.injective8.prodMap injective_id
  refine ⟨Function.extend (Prod.map (base_proof K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_,
      fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [weighted_dist_extend_zero_zero K.S R.injective8]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.qpow_pos hK.eventually_lam_pos
    nlinarith
  · rw [gram_pairing_extend_zero_left K.S R.injective8]
    have hκ := K.S.kappa_nonneg3
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.qpow_pos.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.j_pos.le (hK.prime_pow_real_pos 12).le))
    have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.affineHeight2 (budget K dep ∘ base_proof K dep τ) (G.wt dep s t) =
        ∑ p : IsPlaneNorm dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
            ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * budget K dep (base_proof K dep τ p.1))) := by
      rw [affine_height_eq_weighted_sum, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : IsPlaneNorm dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id p) y * (initialWeight2 K dep τ y : ℝ) =
        ∑ p : IsPlaneNorm dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id p) y * (initialWeight2 K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (stein_error_single hK R hℓ s t p) hNNonneg
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : IsPlaneNorm dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.invLogPow 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : IsPlaneNorm dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg hNNonneg hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.invLogPow 10 * K.lam * K.J) := by
            rw [hK.Q_pow_mul_div_pow K.J (a := 2) (i := 10) (j := 12) rfl, ValueContext.Admissible6.invLogPow_eq]
            ring
    rw [mul_sub, h1, h2]
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)

private theorem box_add_centered_eq_centered_box_add {L : Type*} [CompleteValuedLattice L] (u w : Filtration2 L) : u.centerByFirstMoment ⊞₂ w.centerByFirstMoment = (u ⊞₂ w).centerByFirstMoment := by
  rw [Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.centerByFirstMoment, Filtration2.box_translate_left, MetricCone.box_comm, Filtration2.box_translate_left,
    MetricCone.box_comm, Filtration2.translate2_translate2, Filtration2.firstMoment_box, neg_add_rev]

private theorem sqrt_two_mul_le_of_le {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have hbNonneg : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]

theorem tower_point_comparison_reduction : TowerPointComparisonReduction := by
  intro initialInput hInitialConsequence firstConsequence hStageReduction secondConsequence A n ι _ _ K dep τ hK hS R q m hg ω hω hClosed x hx
  have hR := initialInput K dep τ hK hS
  have hG := hInitialConsequence K dep τ hK hS
  have L := firstConsequence K hK R.F (K.indexedBlockRow (IsPlaneNorm dep))
  have hSBound : K.S.StructuralData R.F ((10 : ℕ) * K.π) :=
    ((hStageReduction K hK).2 R.F (budget K dep ∘ base_proof K dep τ) R.hFrameFixed2 hR.card.2.2).1
      (fun α => (hR.size (base_proof K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.WittRepresentable R.F (K.indexedBlockRow (IsPlaneNorm dep)) (exceptionRateNNReal K dep τ ω) (R.Θ ω) (K.invLogPow 60) 100 1 := R.hNetwork2 ω
  have hSmulQ := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have hQPowSumLe : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.hundred_mul_pow_le_pow_nat (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.one_le_Q_pow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.Q_lower_bound]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have hTwoPowLe : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.hundred_mul_pow_le_pow_nat (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.Q_lower_bound (Nat.le_self_pow (by norm_num) _))
  have hSecondTheta := secondConsequence K hK R.F _ _ _ _ _ _ _ 100 10 _ _ hSBound hΘ hSmulQ (by norm_num) (by norm_num) hQPowSumLe
  have hSecondX := secondConsequence K hK R.F _ _ _ _ _ _ _ 10 10 _ _ hSBound hx hx (by norm_num) (by norm_num) hTwoPowLe
  have hSecondThetaSelf := secondConsequence K hK R.F _ _ _ _ _ _ _ 100 100 _ _ hSBound hΘ hΘ (by norm_num) (by norm_num) q0
  have hWeightBounds : ∀ β : SignedDigitExpansion dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.SignedDigitExpansion.slot β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.SignedDigitExpansion.slot β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have hFirstEstimate := (hG.weightBound11 1 0 (fun β => ω (G.SignedDigitExpansion.slot β)) hWeightBounds).1
  simp only [Nat.cast_one, one_smul, one_mul] at hFirstEstimate
  have hGSpec := hG.hWeightLe23 ω hω
  have hExceptionRate := hG.hExceptionBound2 ω
  have hQ := hK.hundred_le_Q
  have hLamOneLe := hK.eventually_one_le_lam
  have hIndexJ := hK.j_pos
  have hScaleLPos := hK.L_pos
  have hInvLogPowSixty := (hK.errorBound_antitone (Nat.zero_le 60)).trans_eq ValueContext.Admissible6.invLogPow_zero
  have hInvLogPowFifty := (hK.errorBound_antitone (Nat.zero_le 50)).trans_eq ValueContext.Admissible6.invLogPow_zero
  have hInvLogPowThirtySeven := (hK.errorBound_antitone (Nat.zero_le 37)).trans_eq ValueContext.Admissible6.invLogPow_zero
  have hLamNonneg : 0 ≤ K.lam := hK.eventually_lam_pos.le
  have hLamQSq : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.hundred_mul_pow_le_pow (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg
  have hLamQFourteen : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.hundred_mul_pow_le_pow (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg
  have hLamQ : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ hLamNonneg
  have hQPowInvLog : ((K.Q ^ 13 : ℕ) : ℝ) * K.invLogPow 50 = K.invLogPow 37 := by
    rw [Nat.cast_pow]; exact hK.Q_pow_mul_invLogPow rfl
  have hnx : norm2 x.centerByFirstMoment ≤ K.Q * K.lam := by
    have := (abs_le.1 hSecondX.2.2.1).2
    linarith
  have hnt : norm2 (R.Θ ω).centerByFirstMoment ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 hSecondThetaSelf.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 hSecondTheta.1).2
    linarith
  have hdc : dist (R.Θ ω).centerByFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).centerByFirstMoment ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (Filtration2.dist_centerByFirstMoment_le (show AuxiliaryTheory.mass2 (A.M.Sub Unit) = 1 from A.mass2) _ _).trans hD
  have hCenteredSmul : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).centerByFirstMoment = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.centerByFirstMoment := Filtration2.centerByFirstMoment_smul _ _
  rw [hCenteredSmul] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have hLogQPos : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hMLogLe : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.xs2.1))
  have hLower := hg.lo
  have hLQLam : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.invLogPow 11 * K.J := by
    simp only [ValueContext.L, ValueContext.Admissible6.invLogPow_eq]; field_simp
  have hLQPow : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.Q_pow_thirteen_mul_L
  have hInvLogAnti : K.invLogPow 11 ≤ K.invLogPow 10 := hK.errorBound_antitone (by norm_num)
  have hErrorPosTen := hK.errorBound_pos 10
  have hErrorPosEleven := hK.errorBound_pos 11
  have hThetaNormBound : norm2 (R.Θ ω).centerByFirstMoment ≤ (K.Q : ℝ) ^ 13 * norm2 x.centerByFirstMoment + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : norm2 (R.Θ ω).centerByFirstMoment ≤ dist (R.Θ ω).centerByFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.centerByFirstMoment) +
        norm2 (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.centerByFirstMoment) := dist_triangle _ _ _
    rw [MetricCone.normOf_smul, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.towerSpan q m ω) (R.point2 q m) ≤ m * norm2 (R.Θ ω).centerByFirstMoment := by
      unfold ReductionData4.towerSpan ReductionData4.point2
      rw [MetricCone.smul_box]
      refine ((A.bracket2 q).centeredLift_bounds _ _).1.trans_eq ?_
      rw [← box_add_centered_eq_centered_box_add, dist_comm, MetricCone.dist_self_box, Filtration2.centerByFirstMoment_smul, MetricCone.normOf_smul,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd hLogQPos.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * norm2 (R.Θ ω).centerByFirstMoment ≤ K.L * norm2 (R.Θ ω).centerByFirstMoment :=
      mul_le_mul_of_nonneg_right hMLogLe (normOf_nonneg _)
    have h₃ := mul_le_mul_of_nonneg_left hThetaNormBound hScaleLPos.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * norm2 x.centerByFirstMoment + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * norm2 x.centerByFirstMoment + 8 / 10 * (K.invLogPow 11 * K.J) := by
      rw [← hLQLam, ← hLQPow]; ring
    have h₅ : K.invLogPow 11 * K.J ≤ K.invLogPow 10 * K.J := mul_le_mul_of_nonneg_right hInvLogAnti hIndexJ.le
    have h₆ : 0 ≤ K.invLogPow 11 * K.J := by positivity
    linarith
  ·
    unfold ReductionData4.towerSpan ReductionData4.point2
    rw [MetricCone.smul_box]
    have g1 := K.S.additionLawsExistIff.twist.upperRay q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [Filtration2.centerByFirstMoment_smul, MetricCone.inner_smul_right2, NNReal.coe_natCast] at g1
    have my : K.HasScaledBounds 1 R.y₀ := R.hInitial2.1
    have mΘ : K.HasScaledBounds 1 (R.Θ ω) := (R.hNetwork2 ω).1
    have g2 := K.S.additionLawsExistIff.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.Q_lower_bound]) _)
    rw [NNReal.coe_natCast] at g2
    have hCastPow : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.mapVector q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      hClosed.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.localPairingDefect q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * norm2 (R.Θ ω).centerByFirstMoment ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [hCastPow] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * norm2 (R.Θ ω).centerByFirstMoment ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * norm2 (R.Θ ω).centerByFirstMoment ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := sqrt_two_mul_le_of_le hK.qpow_pos hm1 (normOf_nonneg _) hcd
    have hLScaled : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [ValueContext.L]; field_simp
    have hLScale : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.invLogPow 11 * K.J) := by
      simp only [ValueContext.L, ValueContext.Admissible6.invLogPow_eq]; field_simp
    have hJDivLe : K.J / (K.Q : ℝ) ^ 43 ≤ K.invLogPow 11 * K.J := by
      have h₁ : K.invLogPow 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [ValueContext.Admissible6.invLogPow_eq]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right hLamOneLe (by positivity)
      have h₃ : K.invLogPow 43 * K.J ≤ K.invLogPow 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.errorBound_antitone (by norm_num)) hIndexJ.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12 := by
      have := normOf_nonneg (R.Θ ω).centerByFirstMoment
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.invLogPow 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right hMLogLe hS1
      have h₂ : norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ hScaleLPos.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have hCentered := normOf_nonneg v.centerByFirstMoment
    set cd := A.B.localPairingDefect q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with hcEq
    have hLogMulLe : Real.log (q : ℕ) * (norm2 v.centerByFirstMoment * √(2 * cd)) ≤
        norm2 v.centerByFirstMoment * (28 / 10 * (K.invLogPow 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg hLogQPos.le hCentered)
      have h₂ := mul_le_mul_of_nonneg_left hS2 hCentered
      calc Real.log (q : ℕ) * (norm2 v.centerByFirstMoment * √(2 * cd))
          = Real.log (q : ℕ) * norm2 v.centerByFirstMoment * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * norm2 v.centerByFirstMoment *
            (m * (2 / (K.Q : ℝ) ^ 30 + norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12)) := h₁
        _ = norm2 v.centerByFirstMoment * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + norm2 (R.Θ ω).centerByFirstMoment / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := MetricCone.inner_sub_le_norm_mul_dist v.centerByFirstMoment (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).centerByFirstMoment (R.Θ ω).centerByFirstMoment
    rw [hCenteredSmul, MetricCone.inner_smul_right2, cN] at hip
    have hDistLe : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.centerByFirstMoment) (R.Θ ω).centerByFirstMoment ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (norm2 v.centerByFirstMoment * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.centerByFirstMoment) (R.Θ ω).centerByFirstMoment) ≤
        norm2 v.centerByFirstMoment * (8 / 10 * (K.invLogPow 11 * K.J)) := by
      have h₁ := mul_le_mul hMLogLe (mul_le_mul_of_nonneg_left hDistLe hCentered) (mul_nonneg hCentered dist_nonneg)
        hScaleLPos.le
      calc _ ≤ K.L * (norm2 v.centerByFirstMoment * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = norm2 v.centerByFirstMoment * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [hLQLam]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← hLQPow]; exact mul_le_mul_of_nonneg_right hMLogLe (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right hLower (pow_pos hK.qpow_pos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [ValueContext.L]; field_simp
      linarith
    have hJDivPos : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos hIndexJ (pow_pos hK.qpow_pos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hInnerBound := MetricCone.abs_inner_le_norm_mul_norm v.centerByFirstMoment x.centerByFirstMoment
    have hNegBound : -(norm2 v.centerByFirstMoment * (K.invLogPow 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * pairing2 v.centerByFirstMoment x.centerByFirstMoment := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * pairing2 v.centerByFirstMoment x.centerByFirstMoment| ≤
          K.J / (K.Q : ℝ) ^ 47 * (norm2 v.centerByFirstMoment * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (hInnerBound.trans (mul_le_mul_of_nonneg_left hnx hCentered)) (abs_nonneg _)
          hJDivPos.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (norm2 v.centerByFirstMoment * (K.Q * K.lam)) =
          norm2 v.centerByFirstMoment * (K.invLogPow 46 * K.J) := by
        rw [ValueContext.Admissible6.invLogPow_eq]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * pairing2 v.centerByFirstMoment x.centerByFirstMoment)
      linarith
    have hE : K.invLogPow 46 * K.J + 36 / 10 * (K.invLogPow 11 * K.J) ≤ K.invLogPow 10 * K.J := by
      have h₁ : K.invLogPow 46 * K.J ≤ K.invLogPow 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.errorBound_antitone (by norm_num)) hIndexJ.le
      have h₂ : 100 * K.invLogPow 11 * K.J ≤ K.invLogPow 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.hundred_mul_invLogPow_le (by norm_num)) hIndexJ.le
      have h₃ : 0 ≤ K.invLogPow 11 * K.J := by positivity
      linarith
    have hMulE := mul_le_mul_of_nonneg_left hE hCentered
    have hMulG := mul_le_mul_of_nonneg_left g1 hLogQPos.le
    have hMulIp := mul_le_mul_of_nonneg_left hip hu0
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2

end

end
