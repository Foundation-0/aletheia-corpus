/- Reading edition
Counts carry mismatches over product moduli and proves that an action bound for families
on very fine moduli transfers to moderately fine moduli at cost twice the first low digit
sum times √|σ|.
-/

module

public import P.Zeta.D.DominatedValuationPredicate
public import P.Analytic.N.NineModulePublicReexport
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.A.ActionTransferLemmas
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.S.ShiftStabilityOfApproximants
public import P.Zeta.C.CoarseFineModulusSplitting
public import P.Zeta.S.StackedLiftsAsymptoticMonotone
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.FineModulusTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate

private theorem card_filter_eval_mul_card_eq2 {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → Type} [∀ i, Fintype (Z i)]
    [∀ i, DecidableEq (Z i)] (α : ι) (P : Z α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun b : (∀ i, Z i) => P (b α)).card * Fintype.card (Z α) =
      (Finset.univ.filter P).card * Fintype.card (∀ i, Z i) := by
  have hFilterCoordEq : (Finset.univ.filter fun b : (∀ i, Z i) => P (b α)) =
      Fintype.piFinset (Function.update (fun i => (Finset.univ : Finset (Z i))) α (Finset.univ.filter P)) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i = α
      · subst hi; simpa using h
      · simp [Function.update_of_ne hi]
    · intro h
      simpa using h α
  rw [hFilterCoordEq, Fintype.card_piFinset, Fintype.card_pi,
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ α),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ α) (fun i => Fintype.card (Z i))]
  simp only [Function.update_self]
  rw [Finset.prod_congr rfl (g := fun i => Fintype.card (Z i)) (fun i hi => by
    rw [Function.update_of_ne (by simpa using hi)]; rfl)]
  ring

private theorem card_filter_modulus_lt_val_add_le2 {Q m : ℕ} [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q < x.val + m).card ≤ m := by
  have hinj : Set.InjOn (fun x : ZMod Q => x.val + m - Q)
      (Finset.univ.filter fun x : ZMod Q => Q < x.val + m : Set (ZMod Q)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    apply ZMod.val_injective
    simp only at hxy
    omega
  calc _ ≤ (Finset.range m).card := Finset.card_le_card_of_injOn _ (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.mem_coe,
            Finset.mem_range] at hx ⊢
          have := ZMod.val_lt x
          omega) hinj
    _ = m := Finset.card_range m

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
  [∀ α, NeZero (q α)] {p : σ → ℕ → ℝ → ℝ≥0} {lo U δ : ℝ}

omit [Fintype σ] [DecidableEq σ] in
private theorem bijective_coordinate_translation5 {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun b : (∀ α, ZMod (Q α)) => liftAdd b d :=
  (Equiv.addRight fun α => (((d α).val : ℕ) : ZMod (Q α))).bijective

private theorem combined_error_le_low_digit_sum_mul_sqrt (hT : isAdmissible2 sc) {M S c : ℝ} (hM1 : M = 0 ∨ 1 ≤ M) (hM : M ≤ 2 * sc.T ^ (1 / 1000 : ℝ))
    (hS0 : 0 ≤ S) (hS : S ≤ M * sc.T ^ (1 / 1000 : ℝ)) (hc0 : 0 ≤ c) (hc : c ≤ 25 / sc.T) :
    2 * (M * c) + 8 * hKBound6 (M * sc.T ^ (-4 : ℝ)) S ≤ lowDigitSum sc 1 * √M := by
  have hOneLeTenPow : (1 : ℝ) ≤ (10 : ℝ) ^ 5000 := one_le_pow₀ (by norm_num)
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans hOneLeTenPow hT.1
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  rcases hM1 with h0 | h1
  · subst h0
    simp [hKBound6, Real.zero_rpow (by norm_num : ((3 : ℝ) / 4) ≠ 0)]
  have hMNonneg : (0 : ℝ) ≤ M := le_trans zero_le_one h1
  have hRootTLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hMLeT : M ≤ sc.T := by
    have := ZetaTheory.PrimePowerApproximation.ScaleConstantBounds.ten_pow_thousandth_le_T hT
    have := Real.rpow_nonneg hTPos4.le (1 / 1000 : ℝ)
    linarith
  set τ := M * sc.T ^ (-4 : ℝ) with hTauDef2
  have hTauNonneg : 0 ≤ τ := mul_nonneg hMNonneg (Real.rpow_nonneg hTPos4.le _)
  have hTauLeTNegCube : τ ≤ sc.T ^ (-3 : ℝ) := by
    have hTMulNegFourth : sc.T * sc.T ^ (-4 : ℝ) = sc.T ^ (-3 : ℝ) := by
      rw [show (-3 : ℝ) = 1 + -4 by norm_num, Real.rpow_add hTPos4, Real.rpow_one]
    rw [← hTMulNegFourth]
    exact mul_le_mul_of_nonneg_right hMLeT (Real.rpow_nonneg hTPos4.le _)
  have hTauRpowLeInvT : τ ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-1 : ℝ) := by
    have h := Real.rpow_le_rpow hTauNonneg hTauLeTNegCube (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul hTPos4.le] at h
    refine h.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num))
  have hTauSLeInvT : τ * S ≤ sc.T ^ (-1 : ℝ) := by
    have hS2 : S ≤ sc.T * sc.T := hS.trans (mul_le_mul hMLeT hRootTLeT (Real.rpow_nonneg hTPos4.le _) hTPos4.le)
    have e1 : sc.T ^ (-3 : ℝ) * (sc.T * sc.T) = sc.T ^ (-1 : ℝ) := by
      rw [show (-1 : ℝ) = -3 + 1 + 1 by norm_num, Real.rpow_add hTPos4, Real.rpow_add hTPos4, Real.rpow_one]
      ring
    rw [← e1]
    exact mul_le_mul hTauLeTNegCube hS2 hS0 (Real.rpow_nonneg hTPos4.le _)
  have hNegHalfSqEqInv : (sc.T ^ (-(1 / 2) : ℝ)) ^ 2 = sc.T ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]; norm_num
  have hk : hKBound6 τ S ≤ 2 * sc.T ^ (-(1 / 2) : ℝ) := by
    unfold hKBound6
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, hNegHalfSqEqInv]
    have h4 : (0 : ℝ) ≤ sc.T ^ (-1 : ℝ) := Real.rpow_nonneg hTPos4.le _
    nlinarith
  have hMCLe : M * c ≤ 50 * sc.T ^ (-(1 / 2) : ℝ) := by
    have hsq : sc.T ^ (1 / 1000 : ℝ) * sc.T⁻¹ ≤ sc.T ^ (-(1 / 2) : ℝ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hTPos4]
      exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    calc M * c ≤ (2 * sc.T ^ (1 / 1000 : ℝ)) * (25 / sc.T) :=
          mul_le_mul hM hc hc0 (mul_nonneg (by norm_num) (Real.rpow_nonneg hTPos4.le _))
      _ = 50 * (sc.T ^ (1 / 1000 : ℝ) * sc.T⁻¹) := by ring
      _ ≤ 50 * sc.T ^ (-(1 / 2) : ℝ) := by linarith
  have hThousandLeTSixth : (1000 : ℝ) ≤ sc.T ^ (1 / 6 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ (1000 : ℝ) ^ (6 : ℕ))
      (le_trans (by rw [show (1000 : ℝ) ^ (6 : ℕ) = 10 ^ 18 by norm_num]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1 : (1000 : ℝ) ^ (6 : ℕ) ≤ sc.T) (by norm_num : (0 : ℝ) ≤ 1 / 6)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h
    norm_num at h
    exact h
  have hsplit : sc.T ^ (-(1 / 2) : ℝ) = sc.T ^ (-(1 / 3) : ℝ) * (sc.T ^ (1 / 6 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hTPos4.le, ← Real.rpow_add hTPos4]; norm_num
  have hLowDigitSumOneEq : lowDigitSum sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by unfold lowDigitSum; norm_num
  have hsq : 1 ≤ √M := Real.one_le_sqrt.mpr h1
  have hTNegThirdNonneg : 0 ≤ sc.T ^ (-(1 / 3) : ℝ) := Real.rpow_nonneg hTPos4.le _
  have hinv : (sc.T ^ (1 / 6 : ℝ))⁻¹ ≤ 1 / 1000 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; norm_num; exact hThousandLeTSixth
  have hScaledNegHalfLeNegThird : 116 * sc.T ^ (-(1 / 2) : ℝ) ≤ sc.T ^ (-(1 / 3) : ℝ) := by
    rw [hsplit]
    have := mul_le_mul_of_nonneg_left hinv hTNegThirdNonneg
    nlinarith
  rw [hLowDigitSumOneEq]
  calc 2 * (M * c) + 8 * hKBound6 τ S ≤ 116 * sc.T ^ (-(1 / 2) : ℝ) := by
        have := Real.rpow_nonneg hTPos4.le (-(1 / 2) : ℝ); linarith
    _ ≤ sc.T ^ (-(1 / 3) : ℝ) := hScaledNegHalfLeNegThird
    _ ≤ sc.T ^ (-(1 / 3) : ℝ) * √M := le_mul_of_one_le_right hTNegThirdNonneg hsq

private theorem card_filter_action_failure_le_card_mul_rpow (hT : isAdmissible2 sc) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)] [∀ α, NeZero (Q α)]
    (hq : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α) :
    ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
        liftAdd (liftAdd p.1 p.2.1) p.2.2 ≠ liftAdd p.1 (liftAdd p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * sc.T ^ (-4 : ℝ)) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := by
  classical
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  set A : σ → Finset ((∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) := fun α =>
    Finset.univ ×ˢ ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α) ×ˢ Finset.univ)
    with hAEq5
  have hsub : (Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
      liftAdd (liftAdd p.1 p.2.1) p.2.2 ≠ liftAdd p.1 (liftAdd p.2.1 p.2.2)) ⊆ Finset.univ.biUnion A := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, hAEq5, Finset.mem_product, Finset.mem_filter]
    by_contra hcon
    have hValAddQLeBound : ∀ α, (p.2.1 α).val + q α ≤ Q α := fun α => not_lt.mp fun h => hcon ⟨α, by simp [h]⟩
    apply hp
    funext α
    have hlt : (p.2.1 α).val + (p.2.2 α).val < Q α := by
      have h1 := hValAddQLeBound α
      have h2 := ZMod.val_lt (p.2.2 α)
      omega
    have hd : (((p.2.2 α).val : ℕ) : ZMod (Q α)).val = (p.2.2 α).val := by
      rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
    have h1 : (p.2.1 α + (((p.2.2 α).val : ℕ) : ZMod (Q α))).val = (p.2.1 α).val + (p.2.2 α).val := by
      rw [ZMod.val_add_of_lt (by rw [hd]; exact hlt), hd]
    simp only [liftAdd]
    rw [h1]
    push_cast
    ring
  have hA : ∀ α, ((A α).card : ℝ) ≤ sc.T ^ (-4 : ℝ) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := by
    intro α
    have hc := card_filter_eval_mul_card_eq2 (Z := fun α => ZMod (Q α)) α (fun x : ZMod (Q α) => Q α < x.val + q α)
    have ht := card_filter_modulus_lt_val_add_le2 (Q := Q α) (m := q α)
    rw [ZMod.card] at hc
    have hc' : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) * Q α ≤
        q α * Fintype.card (∀ α, ZMod (Q α)) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hc
      simp only [Nat.cast_mul] at this
      rw [this]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (by positivity)
    have hQPos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hQLeScaledQ : (q α : ℝ) ≤ Q α * sc.T ^ (-4 : ℝ) := by
      rw [Real.rpow_neg hTPos4.le, show ((4 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [le_mul_inv_iff₀ (by positivity)]
      exact hq α
    have hfb : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) ≤
        sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α)) := by
      have h3 : ((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) * Q α ≤
          (sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α))) * Q α := by
        calc _ ≤ _ := hc'
          _ ≤ (Q α * sc.T ^ (-4 : ℝ)) * Fintype.card (∀ α, ZMod (Q α)) :=
            mul_le_mul_of_nonneg_right hQLeScaledQ (by positivity)
          _ = _ := by ring
      exact le_of_mul_le_mul_right h3 hQPos
    simp only [hAEq5, Finset.card_product, Finset.card_univ, Nat.cast_mul]
    have h0 : (0 : ℝ) ≤ Fintype.card (∀ α, ZMod (Q₀ α)) := by positivity
    have h4 : (0 : ℝ) ≤ Fintype.card (∀ α, ZMod (q α)) := by positivity
    calc (Fintype.card (∀ α, ZMod (Q₀ α)) : ℝ) *
          (((Finset.univ.filter fun b : (∀ α, ZMod (Q α)) => Q α < (b α).val + q α).card : ℝ) *
            Fintype.card (∀ α, ZMod (q α)))
        ≤ (Fintype.card (∀ α, ZMod (Q₀ α)) : ℝ) *
          ((sc.T ^ (-4 : ℝ) * Fintype.card (∀ α, ZMod (Q α))) * Fintype.card (∀ α, ZMod (q α))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfb h4) h0
      _ = _ := by ring
  calc _ ≤ ((Finset.univ.biUnion A).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ α, ((A α).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _α : σ, sc.T ^ (-4 : ℝ) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) := Finset.sum_le_sum fun α _ => hA α
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

theorem le_of_fine_moduli_family (hT : isAdmissible2 sc) (hσ : (Fintype.card σ : ℝ) ≤ 2 * sc.T ^ (1 / 1000 : ℝ)) (y : StructuralData w (∀ α, ZMod (q α))) {Q₀ Q : σ → ℕ} [∀ α, NeZero (Q₀ α)]
    [∀ α, NeZero (Q α)] (hLogQLe14 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ)) (J₀ : ∀ α, w.VanishingWeights sc (Q₀ α) (p α))
    (h₀ : Le liftAdd (StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData) y (δ * √(Fintype.card σ)))
    (hq : ∀ α, (q α : ℝ) * sc.T ^ 4 ≤ Q α) (hQ : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α)
    (J : ∀ α, w.VanishingWeights sc (Q α) (p α)) :
    Le liftAdd (StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) y ((δ + 2 * lowDigitSum sc 1) * √(Fintype.card σ)) := by
  classical
  have hj := ZetaTheory.CoarseFineSplitting.is_balanced_map_add_box (Q₀ := Q₀) (Q := Q)
  have hMod := StackAsympMonotone.asympMonotone_stack hT hσ hLogQLe14 J₀ (le_refl (∑ α, Real.log (Q₀ α)))
  have hn := ZetaTheory.CoarseFineSplitting.coarse_fine_reweight_approx hT hQ hLogQLe14 J₀ J
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hCardMulTPowNonneg : (0 : ℝ) ≤ Fintype.card σ * sc.T ^ (-4 : ℝ) := by positivity
  have hτ₁ : (Fintype.card σ : ℝ) * sc.T ^ (-4 : ℝ) ≤ 1 := by
    have hTPos : (0 : ℝ) < sc.T := by linarith
    have hTwoRootLe : 2 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      have := ScaleConstantBounds.ten_pow_thousandth_le_T hT
      have := Real.rpow_nonneg hTPos.le (1 / 1000 : ℝ)
      linarith
    calc (Fintype.card σ : ℝ) * sc.T ^ (-4 : ℝ) ≤ sc.T * sc.T ^ (-4 : ℝ) :=
          mul_le_mul_of_nonneg_right (hσ.trans hTwoRootLe) (by positivity)
      _ = sc.T ^ (1 + -4 : ℝ) := by rw [Real.rpow_add hTPos, Real.rpow_one]
      _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT5 (by norm_num)
  have hτ : ((Finset.univ.filter fun p : (∀ α, ZMod (Q₀ α)) × (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) =>
        liftAdd (liftAdd p.1 p.2.1) p.2.2 ≠ liftAdd p.1 (liftAdd p.2.1 p.2.2)).card : ℝ) ≤
      (Fintype.card σ * sc.T ^ (-4 : ℝ)) * (Fintype.card (∀ α, ZMod (Q₀ α)) *
        Fintype.card (∀ α, ZMod (Q α)) * Fintype.card (∀ α, ZMod (q α))) :=
    card_filter_action_failure_le_card_mul_rpow hT hq
  have key := TransferCertificate.transfer_le (carrier2 := ∀ α, ZMod (Q₀ α)) (Γ := ∀ α, ZMod (Q₀ α)) (Γ' := ∀ α, ZMod (Q α))
    (Δ := ∀ α, ZMod (q α)) (act := fun b d => liftAdd b d) (act' := fun b d => liftAdd b d)
    (j := fun a => liftAdd a.1 a.2) (ξ := StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData)
    (compositeMap := StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData) (y := y)
    (fun d => bijective_coordinate_translation5 d) hj 1 hn hMod hCardMulTPowNonneg hτ₁ (by convert hτ) h₀
  refine le_mono_error2 key ?_
  have hM1 : (Fintype.card σ : ℝ) = 0 ∨ 1 ≤ (Fintype.card σ : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h | h
    · left; simp [h]
    · right; exact_mod_cast h
  have hS0 : (0 : ℝ) ≤ ∑ α, Real.log (Q₀ α) := Finset.sum_nonneg fun α _ =>
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (Q₀ α)))
  have hS : ∑ α, Real.log (Q₀ α) ≤ (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
    calc ∑ α, Real.log (Q₀ α) ≤ ∑ _α : σ, sc.T ^ (1 / 1000 : ℝ) := Finset.sum_le_sum fun α _ => hLogQLe14 α
      _ = (Fintype.card σ : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  set v := sc.T⁻¹ with hWitness
  have hVPos : 0 < v := inv_pos.mpr hTPos4
  have hVMulTEqOne : v * sc.T = 1 := inv_mul_cancel₀ hTPos4.ne'
  have hv1 : v ≤ 1 / 100 := by
    rw [hWitness, one_div]; exact inv_anti₀ (by norm_num) sc.hundred_le_T
  have hInvTFourthEqVFourth : (sc.T ^ 4)⁻¹ = v ^ 4 := by rw [hWitness, inv_pow]
  have hTauLeVFourth : sc.τ ≤ v ^ 4 := by
    have h2 : sc.e / sc.T ≤ v := by
      rw [div_eq_mul_inv, ← hWitness]
      have := sc.power_bound
      calc sc.e * v ≤ 1 * v := mul_le_mul_of_nonneg_right (this.trans (by
            rw [one_div]; exact inv_le_one_of_one_le₀ hOneLeT5)) hVPos.le
        _ = v := one_mul v
    exact sc.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc.tPowInvPos.le hTPos4.le) h2 4)
  have hf : entropyScale (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T ≤ 3 * (2 * v) := by
    rw [hInvTFourthEqVFourth]
    have hx0 : 0 ≤ 2 * v ^ 4 + sc.τ := by have := sc.tauPos; positivity
    have hx3 : 2 * v ^ 4 + sc.τ ≤ 3 * v ^ 4 := by linarith
    have hVFourthUpper : v ^ 4 ≤ v ^ 2 * (1 / 100) ^ 2 := by
      rw [show v ^ 4 = v ^ 2 * v ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hVPos.le hv1 2) (by positivity)
    apply entropy_error_le hx0 (by positivity)
    · nlinarith
    · nlinarith
    · have hs : √(2 * v ^ 4 + sc.τ) * sc.T ≤ 1 := by
        have hle : 2 * v ^ 4 + sc.τ ≤ v ^ 2 := by nlinarith
        have h1 : √(2 * v ^ 4 + sc.τ) ≤ v := by
          calc √(2 * v ^ 4 + sc.τ) ≤ √(v ^ 2) := Real.sqrt_le_sqrt hle
            _ = v := Real.sqrt_sq hVPos.le
        calc √(2 * v ^ 4 + sc.τ) * sc.T ≤ v * sc.T := mul_le_mul_of_nonneg_right h1 hTPos4.le
          _ = 1 := hVMulTEqOne
      calc (2 * v ^ 4 + sc.τ) * sc.T = √(2 * v ^ 4 + sc.τ) * (√(2 * v ^ 4 + sc.τ) * sc.T) := by
            rw [← mul_assoc, Real.mul_self_sqrt hx0]
        _ ≤ √(2 * v ^ 4 + sc.τ) * 1 := mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
        _ = √(2 * v ^ 4 + sc.τ) := mul_one _
  have he : 50 * sc.e ≤ v := by
    have hTNegTwentyLeNegTwo : sc.T ^ (-20 : ℝ) ≤ sc.T ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)
    have h2 : sc.T ^ (-2 : ℝ) = v ^ 2 := by
      rw [Real.rpow_neg hTPos4.le, hWitness, inv_pow]; norm_cast
    have : v ^ 2 ≤ v * (1 / 100) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hv1 hVPos.le
    linarith [hT.2.2]
  have hc0 : (0 : ℝ) ≤ 50 * sc.e + 4 * entropyScale (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T := by
    have := sc.tPowInvPos; unfold entropyScale; positivity
  have hc : 50 * sc.e + 4 * entropyScale (2 * (sc.T ^ 4)⁻¹ + sc.τ) sc.T ≤ 25 / sc.T := by
    rw [div_eq_mul_inv, ← hWitness]; linarith
  have hb := combined_error_le_low_digit_sum_mul_sqrt hT hM1 hσ hS0 hS hc0 hc
  have hScaledErrorEq : (δ + 2 * lowDigitSum sc 1) * √(Fintype.card σ : ℝ) =
      δ * √(Fintype.card σ : ℝ) + lowDigitSum sc 1 * √(Fintype.card σ : ℝ) + lowDigitSum sc 1 * √(Fintype.card σ : ℝ) := by ring
  rw [hScaledErrorEq]
  linarith

end ZetaTheory.PrimePowerApproximation.FineModulusTransfer
