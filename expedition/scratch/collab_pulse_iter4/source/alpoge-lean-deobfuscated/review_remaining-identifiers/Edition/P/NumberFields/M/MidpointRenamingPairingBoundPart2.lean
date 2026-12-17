/- Reading edition
Bounds the loss in a filtration pairing when averaging with a renamed copy, then combines
midpoint and Gram estimates for successive averages.
-/

import P.NumberFields.B.BoundedSlopeProofDependencies
import P.NumberFields.A.AdmissibleValueContextInequalitiesPart3
import P.Auxiliary.F.FiltrationTruncationGeometry
import P.Auxiliary.F.FiltrationTruncationAndDefectBounds
import P.Auxiliary.M.MetricConeInnerProductsAndAddition

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone CompleteCATZeroSpace

namespace LocalPairingBoundOfApproxInvariance
variable {A : LocalExpansionData} {q : Nat.Primes}
theorem midpoint_pairing_lower_bound (midpoint : BusemannDistance) {c : ℝ} (slotDegree : LocalFiltrationValueLaws A c) {U T : A.M.F} {h : finiteRenamingGroup} {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.isFiniteBasic U) (component2 : LocalModels.IsIntegerStep U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * norm2 U.centerByFirstMoment ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2) (c₁ : A.B.mapVector q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.mapVector q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.bracket2 q).b T ((A.bracket2 q).centeredLift (μ • U)) - ε * B - 2 * θ * B * norm2 T.centerByFirstMoment ≤
      (A.bracket2 q).b T ((A.bracket2 q).centeredLift ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have hNPos : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * norm2 U.centerByFirstMoment := mul_nonneg μ.2 (normOf_nonneg _)
  have hBNonneg : 0 ≤ B := s0.trans hB
  have hNuEquivariant : ∀ y z : A.M.F, (A.bracket2 q).centeredLift (h • y) = h • (A.bracket2 q).centeredLift y ∧
      (A.bracket2 q).b (h • z) (h • (A.bracket2 q).centeredLift y) = (A.bracket2 q).b z ((A.bracket2 q).centeredLift y) := fun y z => A.placeData_actOn q h y z _
  have norm : norm2 (h • U).centerByFirstMoment = norm2 U.centerByFirstMoment := by
    rw [← (A.bracket2 q).dist_centeredLift_origin, ← (A.bracket2 q).dist_centeredLift_origin, (hNuEquivariant U U).1, ← _root_.dist_smul h ((A.bracket2 q).centeredLift U),
      (A.height_smul_origin_fixed q h IntegrableChain.o).2]
  have cross : ∀ w Θ : A.M.F, A.isFiniteBasic w → A.isFiniteBasic Θ → LocalModels.IsIntegerStep w R → LocalModels.IsIntegerStep Θ R → norm2 Θ.centerByFirstMoment = norm2 U.centerByFirstMoment →
      A.B.mapVector q ((N : ℝ≥0) • w) Θ ≤ η → A.B.localPairingDefect q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 := fun w Θ f f' l l' e hc => by
    refine (slotDegree.cross q w Θ R N μ f f' l l' hNPos).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.bracket2 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.modularAction h) component2 (FiltrationApproximation.isIntegerStep_actOn component2 h) norm c₁)
    (cross (h • U) U (fin.modularAction h) fin (FiltrationApproximation.isIntegerStep_actOn component2 h) component2 rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + norm2 (μ • U).centerByFirstMoment * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Filtration2.centerByFirstMoment_smul, normOf_smul]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2)) (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toEquivariantModel.actOn_smul h μ U).symm
  have hAbsBound := (abs_le.1 (((A.bracket2 q).centeredLift_bounds T (h • T)).2.2.2.2 ((A.bracket2 q).centeredLift (μ • h • U)) IntegrableChain.o
    ((A.bracket2 q).centeredLift_bounds _ T).2.1 (A.bracket2 q).height_origin)).1
  rw [(A.bracket2 q).busemann_origin, (A.bracket2 q).busemann_origin, (A.bracket2 q).dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, normOf_smul, norm] at hAbsBound
  have hBInvariant : (A.bracket2 q).b (h • T) ((A.bracket2 q).centeredLift (μ • h • U)) = (A.bracket2 q).b T ((A.bracket2 q).centeredLift (μ • U)) := by
    rw [swap, (hNuEquivariant (μ • U) T).1, (hNuEquivariant (μ • U) T).2]
  have prod := mul_le_mul ((Filtration2.dist_centerByFirstMoment_le (L := A.M.Sub Unit) A.mass2 T (h • T)).trans hT) hB s0 (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) hBNonneg
  have := mul_le_mul_of_nonneg_left err (normOf_nonneg T.centerByFirstMoment)
  rw [mul_smul, smul_box μ]
  linarith
end LocalPairingBoundOfApproxInvariance

theorem midpoint_averaging_reduction : frobeniusValueBoundReduction := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, hRSpec⟩ := R.replicate2
  have all := (gram K dep τ hN hS).all
  have hWeightNonneg : 0 ≤ hRelation3 K.S (prodA K dep τ) 0 := Real.sqrt_nonneg _
  generalize hRelation3 K.S (prodA K dep τ) 0 = g at hRSpec all hWeightNonneg
  have hNAux := hN.qpow_pos
  have hLamPos := hN.eventually_lam_pos
  have hErrorBound := hN.errorBound_pos 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.L_pos
    rw [← hN.Q_pow_thirteen_mul_L]
    ring
  have hHundredLeLam : 100 * K.invLogPow 60 ≤ K.lam := (hN.hundred_mul_invLogPow_le (by norm_num)).trans_eq ValueContext.Admissible6.invLogPow_zero
  have hLamLeQPow : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left hLamPos.le (hN.one_le_lam_pow 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * norm2 (R.U l).centerByFirstMoment ≤ m * (g / √2 ^ l + 2 * K.invLogPow 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (hRSpec l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have hThetaPos : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.invLogPow 29) ^ 2 := by
      rw [hB, hθ, ValueContext.Admissible6.invLogPow_eq]
      field_simp
    have h₃ : 100 ≤ K.invLogPow 29 := le_trans (by linarith [hN.one_le_invLogPow (i := 30) (by norm_num)])
      (hN.hundred_mul_invLogPow_le (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.eta_le_one K.S.inv_sq_pos.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.bracket2 q).b T (R.point2 q m) - l * (ε * B + 2 * θ * B * norm2 T.centerByFirstMoment) ≤
      (A.bracket2 q).b T ((A.bracket2 q).centeredLift ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, boundedProductExpansion.point2]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * norm2 (R.U l).centerByFirstMoment ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self hWeightNonneg (root l).1]
      have step := LocalPairingBoundOfApproxInvariance.midpoint_pairing_lower_bound midpoint K.S.additionLawsExistIff.twist (hRSpec l lt.le).1.1 (hRSpec l lt.le).1.2.1 hThetaPos
        (hθ ▸ (div_le_one (hN.prime_pow_real_pos 25)).2 (hN.one_le_lam_pow 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2 (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.bracket2 q).abs_busemann_le T ((A.bracket2 q).centeredLift ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.bracket2 q).dist_centeredLift_origin, Filtration2.centerByFirstMoment_smul, normOf_smul] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.invLogPow 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have hTSpec := normOf_nonneg T.centerByFirstMoment
  have hJ0LeQSq : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have hBNonneg : 0 ≤ B := hB ▸ by positivity
  have tot : (A.bracket2 q).b T (R.point2 q m) ≤ m * ((K.lam + 2 * K.invLogPow 2) * norm2 T.centerByFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) hTSpec
    have h₂ := mul_le_mul_of_nonneg_right hJ0LeQSq (show 0 ≤ ε * B + 2 * θ * B * norm2 T.centerByFirstMoment by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * norm2 T.centerByFirstMoment) =
        m * (2 * K.invLogPow 2 * norm2 T.centerByFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, ValueContext.Admissible6.invLogPow_eq]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have hMLogLeL : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.xs2.1]
  have hErrorBoundTwo := hN.errorBound_pos 2
  have fst : K.L * (K.lam + 2 * K.invLogPow 2) ≤ K.invLogPow 11 * K.J := by
    have h₁ : K.L * K.lam = K.invLogPow 13 * K.J := by rw [← ValueContext.Admissible6.invLogPow_zero, ValueContext.Admissible6.L_mul_invLogPow]
    have h₂ : K.L * K.invLogPow 2 = K.invLogPow 15 * K.J := ValueContext.Admissible6.L_mul_invLogPow 2
    have h₃ := mul_le_mul_of_nonneg_right (hN.hundred_mul_invLogPow_le (i := 11) (j := 13) (by norm_num)) hN.j_pos.le
    have h₄ := mul_le_mul_of_nonneg_right (hN.hundred_mul_invLogPow_le (i := 11) (j := 15) (by norm_num)) hN.j_pos.le
    have h₅ := mul_pos (hN.errorBound_pos 11) hN.j_pos
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.invLogPow 2) * norm2 T.centerByFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.invLogPow 2) * norm2 T.centerByFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right hMLogLeL (by positivity)
    _ = K.L * (K.lam + 2 * K.invLogPow 2) * norm2 T.centerByFirstMoment + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.Q_pow_thirteen_mul_L]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst hTSpec) le_rfl

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
