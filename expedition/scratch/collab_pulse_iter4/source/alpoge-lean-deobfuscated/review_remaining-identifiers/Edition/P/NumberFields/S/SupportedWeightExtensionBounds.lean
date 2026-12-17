/- Reading edition
Shows that extension by zero along an injection preserves weighted distance from zero and
combines pointwise affine height estimates to establish the supported weight extension
reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open ArithmeticCore.E.InfiniteDepthScaling (scaledCoordWeight map_mem2)
open ArithmeticCore.E (IntegerObservable IsAdapted renameFamily2)
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone
open ArithmeticCore.G (SignedDigitExpansion IsPlaneNorm)
open Function

namespace SupportedWeightExtension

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

theorem gram_pairing_extend_zero_left (S : IntervalDimensionModel A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) (b : σ' × Fin n → ℝ) :
    blockMinGramForm S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, blockMinGram σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold blockMinGramForm
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact sum_extend_zero_mul2 hF w _

theorem weighted_dist_extend_zero_zero (S : IntervalDimensionModel A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    hRelation3 S (Function.extend (Prod.map f id) w 0) 0 = hRelation3 S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [hRelation3, Pi.zero_apply, NNReal.coe_zero, sub_zero]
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

theorem mul_kappa_height_error_le {K : ValueContext A n} (hK : K.Admissible6) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q) (hZNonneg3 : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.kappa_nonneg3
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.ackermannBound2.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.qpow_pos.le
  exact mul_le_mul h1 hz hZNonneg3 (mul_nonneg hK.qpow_pos.le (by positivity))

theorem stein_error_single {K : ValueContext A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.Admissible6) (R : LayeredChainIndexLaws K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : SignedDigitExpansion dep → ℝ≥0) (p : IsPlaneNorm dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * budget K dep (base_proof K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id p) y * (prodA K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.kappa_nonneg3
  have hJNonneg := hK.j_pos.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJNonneg (hK.prime_pow_real_pos 12).le
  have hDivPowLe : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left hJNonneg (hK.prime_pow_real_pos 12) (hK.pow_mono2 (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left hJNonneg (hK.prime_pow_real_pos 13) (hK.pow_mono2 (by norm_num))
  have hEllNonneg : 0 ≤ ℓ := by linarith
  have hSumNonneg : 0 ≤ ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id p) y * (prodA K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (prodA K dep τ y).2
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
      ℓ * ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id ((β, b), j)) y * (prodA K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ
            (Prod.map (base_proof K dep τ) id ((β, b), j)) y * (prodA K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := mul_le_mul_of_nonneg_left hc hWtNonneg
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
    have := mul_nonneg hEllNonneg hSumNonneg
    linarith
  | false =>
    have hSlot := R.hRowBounds (G.SignedDigitExpansion.slot β)
    have hBudgetFalse : budget K dep (base_proof K dep τ (β, false)) = K.kernelMap + (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℝ) * K.L :=
      R.valueAt β _ hSlot.2.1
    rw [hBudgetFalse]
    set r : ℝ := (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hSumLower : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id ((β, false), j)) y * (prodA K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => blockMinGram (LayeredIndex K dep) n K.S.κ
        (Prod.map (base_proof K dep τ) id ((β, false), j)) y * (prodA K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (prodA K dep τ y).2
          unfold blockMinGram
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (base_proof K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.hBaseEq7, blockMinGram, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, scaledCoordWeight, hj, hr]
      push_cast
      ring
    have hScaledLower : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id ((β, false), j)) y * (prodA K dep τ y : ℝ) :=
      mul_le_mul hℓ hSumLower (mul_nonneg (mul_nonneg hm0 hκ) hr0) hEllNonneg
    have hZNonneg3 : 0 ≤ K.kernelMap + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.xs2.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.xs2.2.2.2.2.2) (Nat.cast_nonneg _)
      have := hK.xs2.1
      have := mul_nonneg hr0 (div_nonneg hJNonneg (hK.prime_pow_real_pos 60).le)
      linarith
    have hz : K.kernelMap + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.xs2.2.2.2.2.1
      have hrLe : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (slotExponent K τ (G.SignedDigitExpansion.slot β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hSlot.2.1
        have := hK.one_le_lam_pow 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right hrLe (div_nonneg hJNonneg (hK.prime_pow_real_pos 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by rw [hK.Q_pow_mul_div_pow K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 := hK.hundred_mul_div_pow_le hJNonneg (by norm_num)
      linarith
    have hc := mul_kappa_height_error_le hK hm0 hm hZNonneg3 hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.kernelMap + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.kernelMap + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith

end OrderLift

end SupportedWeightExtension

open SupportedWeightExtension in
theorem supported_weight_extension_reduction : SupportedWeightExtensionReduction := by
  intro _ hAux hAuxBound A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := hAux K dep τ hK hS
  have hG := (hAuxBound K dep τ hK hS).weighted_bound_le N s t hst
  have hF : Injective (Prod.map (base_proof K dep τ) (id : Fin n → Fin n)) := R.injective9.prodMap injective_id
  refine ⟨Function.extend (Prod.map (base_proof K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_, fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [weighted_dist_extend_zero_zero K.S R.injective9]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.qpow_pos hK.eventually_lam_pos
    nlinarith
  · rw [gram_pairing_extend_zero_left K.S R.injective9]
    have hκ := K.S.kappa_nonneg3
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.qpow_pos.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.j_pos.le (hK.prime_pow_real_pos 12).le))
    have hNNonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.affineHeight2 (budget K dep ∘ base_proof K dep τ) (G.wt dep s t) =
        ∑ p : IsPlaneNorm dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * budget K dep (base_proof K dep τ p.1))) := by
      rw [affine_height_eq_weighted_sum, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : IsPlaneNorm dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id p) y * (prodA K dep τ y : ℝ) =
        ∑ p : IsPlaneNorm dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, blockMinGram (LayeredIndex K dep) n K.S.κ (Prod.map (base_proof K dep τ) id p) y * (prodA K dep τ y : ℝ))) := by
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
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) * (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg hNNonneg hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.invLogPow 10 * K.lam * K.J) := by
            rw [hK.Q_pow_mul_div_pow K.J (a := 2) (i := 10) (j := 12) rfl, ValueContext.Admissible6.invLogPow_eq]
            ring
    rw [mul_sub, h1, h2]
    linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
