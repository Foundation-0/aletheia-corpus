/- Reading edition
Combines finiteness branch, unipotent product, exponential lifting and good reduction
inputs to construct the bounded quotient family of elements realizing coset
representatives in the level subgroup.
-/

import P.PureShimura.L.LieWeightFiltrationBlockConjugation
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
open L (harm)
section LatticeField
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K]
variable [CharZero K]
end LatticeField
section Basic3
variable {R : Type} [Ring R]
end Basic3
section Lemmas3
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end Lemmas3
section LatticeValuation
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] {v : Val K}
end LatticeValuation
section Estimates16
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end Estimates16
section Construction7
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K]
end Construction7
section Reduction9
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end Reduction9
section Main3
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end Main3
section Defs2
variable {R : Type} [Ring R]
end Defs2
section Setup4
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end Setup4
section Comparison4
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end Comparison4
section Final2
variable {n : ℕ} {L : LieLattice2 n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t : padicGL n l}
  (d : SameWeightHeightLe L l c a β B δ w t)
end Final2
theorem bounded_quotient_family_of_inputs [PureShimuraBounds2.T.Sc] (hBase53 : PureShimura2.PadicLevelBounds.T.factorization3) (hU : PureShimura2.PadicLevelBounds.T.UnipotentWordTranslation) (hE : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates) (hG : PureShimura2.PadicLevelBounds.T.GoodReductionBound2) : PureShimura2.PadicLevelBounds.T.boundedQuotientFamily := by
  intro c
  obtain ⟨constF, hCF⟩ := hBase53 c
  obtain ⟨routeSlots, hCU⟩ := hU c
  obtain ⟨constE, hCE⟩ := hE c
  obtain ⟨centeredStepBound, hCG⟩ := hG c
  refine ⟨2 * (constE + centeredStepBound + constF + routeSlots + 4), fun C hC => ⟨0, fun n L l _ a β B δ w t d => ?_⟩⟩
  have hF := hCF n L ℚ_[l] (padicVal l) _ d.ok.1
  have hU' := hCU n L ℚ_[l] (padicVal l) _ d.ok.1
  have hCEApp := hCE n L ℚ_[l] (padicVal l) _ d.ok.1
  have hg : BoundedWeightProjectors L l β centeredStepBound c := hCG n L ℚ_[l] (padicVal l) _ d.ok.1
  intro k hk
  have hlPos : (0 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).pos
  have hOneLtL : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have hb1 : (1 : ℝ) ≤ (l : ℝ) ^ β := one_le_prime_pow2 β
  have hLPowNonneg : (0 : ℝ) ≤ (l : ℝ) ^ β := by positivity
  have hLPowCPos : (0 : ℝ) < (l : ℝ) ^ (C * β) := pow_pos hlPos _
  obtain ⟨hkBound, hkAux, -, hKPos, hkRest⟩ := mem_P_properties d hk
  obtain ⟨hkLeG, hkSpec, hki⟩ := congruence_mem_props hkBound
  obtain ⟨hInvAbsLeOne, hSpecK⟩ := mem_width_bounds hkBound
  obtain ⟨⟨hkPowLeTwoH, hPowLe⟩, hCommK, hCommKInv⟩ := mem_G_preserves_and_centralizes hkLeG
  have hce := centralizer_commute hkAux
  have heCommKInv : d.e * k⁻¹.1 = k⁻¹.1 * d.e := hce.2 _ (by simp)
  have hWKComm : w.1 * k.1 = k.1 * w.1 := hce.1 _ (by simp)
  have hBridge : logT (padicVal l) ((l : ℝ) ^ β) d.h := d.rowSchedule.1 d.h (by simp)
  have hHMem : d.h ∈ LinearMap.range d.e.mulVecLin := (mem_range_iff_mulVec_fixed d).2 d.ty.1.mem.1
  have hz := d.ty.1.isBounded_iff2.1
  have hAbsInv : |((l : ℝ) ^ (C * β))⁻¹| = ((l : ℝ) ^ (C * β))⁻¹ := abs_of_pos (inv_pos.2 hLPowCPos)
  have hz2 : residualTerm2 L c (k⁻¹.1 *ᵥ d.h) := weightsBounded_aut_mulVec (g := k⁻¹) hPowLe hz
  have hKInvHMem : k⁻¹.1 *ᵥ d.h ∈ LinearMap.range d.e.mulVecLin := (mem_range_iff_mulVec_fixed d).2 (by
    rw [mulVec_mulVec, heCommKInv, ← mulVec_mulVec, d.ty.1.mem.1])
  have hKKInvH : k.1 *ᵥ (k⁻¹.1 *ᵥ d.h) = d.h := by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]
  have hDiffBound : logT (padicVal l) (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) (k⁻¹.1 *ᵥ d.h - d.h) := by
    have := hSpecK.mul_vec_eq_of_cm_fixed_torsion hBridge (abs_nonneg _) hLPowNonneg
    rw [hAbsInv, sub_mulVec, one_mulVec] at this; exact this
  have hr0 : (0 : ℝ) ≤ ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hrs : ((l : ℝ) ^ (a + C * β))⁻¹ ≤ ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β :=
    (inv_anti₀ hLPowCPos (pow_le_pow_right₀ one_le_prime_real (by omega))).trans (le_mul_of_one_le_right (by positivity) hb1)
  have hScaleLe : ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ (l : ℝ) ^ β :=
    mul_le_of_le_one_left hLPowNonneg (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_prime_real))
  have hPowLeC : ((l : ℝ) ^ β) ^ constF ≤ (l : ℝ) ^ (C * β) := by
    rw [← pow_mul]; exact pow_le_pow_right₀ one_le_prime_real (by rw [mul_comm C β]; exact Nat.mul_le_mul_left β (by omega))
  have hProdLtOne : ((l : ℝ) ^ β) ^ constF * ((l : ℝ) ^ (a + C * β))⁻¹ < 1 := by
    rw [mul_inv_lt_iff₀ (pow_pos hlPos _), one_mul]
    exact hPowLeC.trans_lt (pow_lt_pow_right₀ hOneLtL (by have := d.ok.2; omega))
  have hPerI : ∀ i, IsBoundedApproximation (padicVal l) ((l : ℝ) ^ (a + C * β))⁻¹
      (LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) (lo L d.h i) ∧
      Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L d.h i) ≤
        Module.finrank ℚ_[l] ↥(LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i) := fun i => by
    refine ⟨fun x hx s hs hxs => ?_, ?_⟩
    · have hkx : k.1 *ᵥ x ∈ lo L d.h i := by
        have := mulVec_mem_lo_of_aut hkPowLeTwoH (Submodule.mem_inf.1 hx).2; rwa [hKKInvH] at this
      obtain ⟨y, hy, hyAux, hySpec⟩ := flagApprox_mem_spec (inv_mem hKPos) i _ hkx s hs (by simpa using hkSpec.mul_vec_eq_of_cm_fixed_torsion hxs zero_le_one hs)
      refine ⟨y, hy, hyAux, ?_⟩
      rw [mulVec_mulVec, Units.inv_mul, one_mulVec, abs_of_nonneg hr0] at hySpec; exact hySpec
    · have hinj : Function.Injective k⁻¹.1.mulVecLin := fun u v huv => by
        have := congrArg k.1.mulVecLin huv
        simpa [mulVec_mulVec] using this
      have hle : (LinearMap.range d.e.mulVecLin ⊓ lo L d.h i).map k⁻¹.1.mulVecLin ≤
          LinearMap.range d.e.mulVecLin ⊓ lo L (k⁻¹.1 *ᵥ d.h) i := by
        rintro _ ⟨x, hx, rfl⟩
        obtain ⟨hx1, hx2⟩ := Submodule.mem_inf.1 hx
        refine Submodule.mem_inf.2 ⟨(mem_range_iff_mulVec_fixed d).2 ?_, mulVec_mem_lo_of_aut hPowLe hx2⟩
        simp only [Matrix.mulVecLin_apply]
        rw [mulVec_mulVec, heCommKInv, ← mulVec_mulVec, (mem_range_iff_mulVec_fixed d).1 hx1]
      rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)]
      exact Submodule.finrank_mono hle
  obtain ⟨u, u', hu, hu', hUSpec⟩ := (hF _ d.h (k⁻¹.1 *ᵥ d.h) _ _ hz hBridge (range_isLieSub d) hHMem hr0 hrs hScaleLe).1
    (range_centerless d) hz2 hKInvHMem hDiffBound hProdLtOne hPerI

  have hProdLe : ((l : ℝ) ^ β) ^ constF * ((l : ℝ) ^ (a + C * β))⁻¹ ≤ (l : ℝ) ^ β := hProdLtOne.le.trans hb1
  have hProdNonneg : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ constF * ((l : ℝ) ^ (a + C * β))⁻¹ := by positivity
  have hProdNonnegAlt : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ constF * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) := by positivity
  have hProdLeAlt : ((l : ℝ) ^ β) ^ constF * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ (l : ℝ) ^ β := by
    rw [← mul_assoc]; exact mul_le_of_le_one_left hLPowNonneg (by rw [mul_inv_le_iff₀ hLPowCPos, one_mul]; exact hPowLeC)
  have hNegBridge : logT (padicVal l) ((l : ℝ) ^ β) (-d.h) := fun i => by simpa using hBridge i
  have hUMem := (hU' _ d.h _ hz hBridge (range_isLieSub d) hHMem hProdNonneg hProdLe).2 u hu
  have hUPrimeMem := (hU' _ (-d.h) _ (weightsBounded_neg2 hz) hNegBridge (range_isLieSub d) (neg_mem hHMem) hProdNonnegAlt hProdLeAlt).2 u' hu'
  have hUInvMem := (hU' _ d.h _ hz hBridge (range_isLieSub d) hHMem hProdNonneg hProdLe).2 u⁻¹ hUMem.2.2.1
  have hUPrimeInvMem := (hU' _ (-d.h) _ (weightsBounded_neg2 hz) hNegBridge (range_isLieSub d) (neg_mem hHMem) hProdNonnegAlt hProdLeAlt).2 u'⁻¹ hUPrimeMem.2.2.1
  have huG : u ∈ G L ℚ_[l] := hCEApp.1 hUMem.1
  have hUPrimeG : u' ∈ G L ℚ_[l] := hCEApp.1 hUPrimeMem.1
  have hKUUG : k * u * u' ∈ G L ℚ_[l] := mul_mem (mul_mem hkLeG huG) hUPrimeG
  have hgh : (k * u * u').1 *ᵥ d.h = d.h := by
    rw [mul_assoc, Units.val_mul, ← mulVec_mulVec, ← hUSpec, hKKInvH]
  have hwk : w * k = k * w := Units.ext (by simpa using hWKComm)
  have e1 : w * (k * u * u') = k * (w * u) * u' := by
    rw [show w * (k * u * u') = (w * k) * u * u' by group, hwk]; group
  have e2 : k * (w * u) * u' = k * u * (w * u') := by rw [commute_w_of_unipotentProduct d hCEApp.2.1 hu]; group
  have hCommW : k * u * (w * u') = k * u * u' * w := by rw [commute_w_of_unipotentProduct d hCEApp.2.1 hu']; group
  have hWComm : w * (k * u * u') = (k * u * u') * w := e1.trans (e2.trans hCommW)
  have hLeNormThree : ((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β ≤ ‖(3 : ℚ_[l])‖ := by
    have := pow_ratio_le_norm_three d (routeSlots + constF + 2) C (by omega)
    rw [div_eq_mul_inv] at this
    exact le_trans (le_of_eq (by ring)) this
  have hε0 : (0 : ℝ) ≤ ((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by positivity
  have hScaleLeOne : ((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹ ≤ 1 :=
    (le_mul_of_one_le_right hε0 hb1).trans (hLeNormThree.trans (norm_three_bounds (l := l)).2)
  have hPowProdLe : ((l : ℝ) ^ β) ^ routeSlots * (((l : ℝ) ^ β) ^ constF * ((l : ℝ) ^ (a + C * β))⁻¹) ≤
      ((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    calc _ ≤ ((l : ℝ) ^ β) ^ routeSlots * (((l : ℝ) ^ β) ^ constF * ((l : ℝ) ^ (C * β))⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (inv_anti₀ hLPowCPos (pow_le_pow_right₀ one_le_prime_real (by omega))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [show ((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹ =
            ((l : ℝ) ^ β) ^ routeSlots * (((l : ℝ) ^ β) ^ constF * ((l : ℝ) ^ (C * β))⁻¹) * (l : ℝ) ^ β by ring]
          exact le_mul_of_one_le_right (by positivity) hb1
  have hε2 : ((l : ℝ) ^ β) ^ routeSlots * (((l : ℝ) ^ β) ^ constF * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β)) =
      ((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
  have hAbsInvLe : |((l : ℝ) ^ (C * β))⁻¹| ≤ ((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by
    rw [hAbsInv]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hb1)
  have hu1 := matBound_mono hUMem.2.1 hPowProdLe
  have hUPrimePeriod : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'.1 - 1) := by
    have := hUPrimeMem.2.1; rw [hε2] at this; exact this
  have hInvPeriod := matBound_mono hInvAbsLeOne hAbsInvLe
  have hku : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u).1 - 1) := by
    rw [Units.val_mul]; simpa using matBound_mul_sub_one hkSpec hu1 hInvPeriod hε0 hε0
  have hg1 : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u').1 - 1) := by
    rw [Units.val_mul (k * u) u']; simpa using matBound_mul_sub_one (matBound_one_of_sub_one hku hScaleLeOne) hUPrimePeriod hku hε0 hε0
  have hv1 : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹) (u'⁻¹.1 - 1) := by
    have := hUPrimeInvMem.2.1; rw [hε2] at this; exact this
  have hUPeriod := matBound_mono hUInvMem.2.1 hPowProdLe
  have hKSpecPeriod := matBound_mono hSpecK hAbsInvLe
  have hvu : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((u'⁻¹ * u⁻¹).1 - 1) := by
    rw [Units.val_mul]; simpa using matBound_mul_sub_one (matBound_one_of_sub_one hv1 hScaleLeOne) hUPeriod hv1 hε0 hε0
  have hInvProdPeriod : RationalPeriodMap (padicVal l) (((l : ℝ) ^ β) ^ (routeSlots + constF + 1) * ((l : ℝ) ^ (C * β))⁻¹) ((k * u * u')⁻¹.1 - 1) := by
    rw [show (k * u * u')⁻¹ = (u'⁻¹ * u⁻¹) * k⁻¹ by group, Units.val_mul]
    simpa using matBound_mul_sub_one (matBound_one_of_sub_one hvu hScaleLeOne) hKSpecPeriod hvu hε0 hε0
  obtain ⟨m₁, hm₁, hM1Spec⟩ := exists_m1_of_small_centralizer d hKUUG hgh hWComm hε0 hg1 hInvProdPeriod hLeNormThree
  have hProdLeHalf : ((l : ℝ) ^ β) ^ constF * (((l : ℝ) ^ (C * β))⁻¹ * (l : ℝ) ^ β) ≤ ((l : ℝ) ^ (C / 2 * β))⁻¹ := by
    have hh : C / 2 + (constF + 1) ≤ C := by omega
    have key : (l : ℝ) ^ (C / 2 * β) * ((l : ℝ) ^ β) ^ (constF + 1) ≤ (l : ℝ) ^ (C * β) := by
      rw [← pow_mul, ← pow_add]
      exact pow_le_pow_right₀ one_le_prime_real (by
        calc C / 2 * β + β * (constF + 1) = (C / 2 + (constF + 1)) * β := by ring
          _ ≤ C * β := Nat.mul_le_mul_right β hh)
    calc _ = ((l : ℝ) ^ β) ^ (constF + 1) * ((l : ℝ) ^ (C * β))⁻¹ := by ring
      _ ≤ _ := by rw [mul_inv_le_iff₀ hLPowCPos, le_inv_mul_iff₀ (pow_pos hlPos _)]; exact key
  have hUPrimeInv := unipotentProduct_mono2 hUPrimeMem.2.2.1 hProdLeHalf

  obtain ⟨hCut, -⟩ := t_mem_G_fixes_hPrime d
  have hCommProd := (mem_G_preserves_and_centralizes hKUUG).2.1
  have hCutCommK : (1 - d.e₁) * k.1 = k.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, hCommK _ d.cut.1]
  have hCutCommKInv : (1 - d.e₁) * k⁻¹.1 = k⁻¹.1 * (1 - d.e₁) := by rw [sub_mul, mul_sub, one_mul, mul_one, hCommKInv _ d.cut.1]
  have hUCut := (unipotentProduct_fixes_compl_e1 d hu).2
  have hUPrimeCut := unipotentProduct_fixes_compl_e1 d hu'
  have hCutProdEq : (1 - d.e₁) * (k * u * u').1 = (1 - d.e₁) * k.1 := by
    rw [Units.val_mul, Units.val_mul, ← mul_assoc, ← mul_assoc, hCutCommK, mul_assoc k.1, hUCut, mul_assoc, hUPrimeCut.2]
  obtain ⟨k₂, hK2Val, hK2InvVal⟩ : ∃ k₂ : padicGL n l, k₂.1 = d.e₁ + (1 - d.e₁) * k.1 ∧ k₂⁻¹.1 = d.e₁ + (1 - d.e₁) * k⁻¹.1 :=
    ⟨⟨_, _, block_unit_left_mul_inv (Units.mul_inv k) (hCommK _ d.cut.1) d.cut.2.1, block_unit_left_mul_inv (Units.inv_mul k) (hCommKInv _ d.cut.1) d.cut.2.1⟩,
      rfl, rfl⟩
  have hM1InvEq : m₁⁻¹ * (k * u * u') = k₂ := Units.ext (by
    rw [Units.val_mul, hM1Spec, hK2Val]; exact block_inv_mul_eq (Units.inv_mul _) (hCommProd _ d.cut.1) hCutProdEq)
  have hK2Comm : k₂ * u' = u' * k₂ := Units.ext (by
    rw [Units.val_mul, Units.val_mul, hK2Val]
    exact block_commute_unipotent ((mem_G_preserves_and_centralizes hUPrimeG).2.1 _ d.cut.1) hCutCommK hUPrimeCut.2 hUPrimeCut.1)
  have hX : (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = (t⁻¹ * k₂ * t) * (t⁻¹ * u⁻¹ * t) := by
    have h1 : k = (k * u * u') * u'⁻¹ * u⁻¹ := by group
    calc (m₁ * u'⁻¹ * t)⁻¹ * (k * t) = t⁻¹ * (u' * (m₁⁻¹ * (k * u * u')) * u'⁻¹) * u⁻¹ * t := by
          conv_lhs => rw [h1]
          group
      _ = t⁻¹ * k₂ * u⁻¹ * t := by rw [hM1InvEq, ← hK2Comm, mul_inv_cancel_right]
      _ = _ := by group
  have ht : t.1 = d.t₀.1 * (d.t₀⁻¹ * t).1 := by rw [← Units.val_mul, mul_inv_cancel_left]
  have hti : t⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 := by rw [← Units.val_mul]; congr 1; group
  have hCutX := (torus_commute_of_commute_ad d (d.cut.1 d.x)).1
  have hT0Spec := (torus_fixes_complement_e1 d).1
  have hCutT0 : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := ((Commute.one_left _).sub_left hCutX.symm).eq.trans hT0Spec
  have hConjFix : ∀ κ : SquareMatrix n ℚ_[l], (1 - d.e₁) * κ = κ * (1 - d.e₁) →
      (d.t₀⁻¹ * t)⁻¹.1 * d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀.1 * (d.t₀⁻¹ * t).1) =
        (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * (d.t₀⁻¹ * t).1 := fun κ hKappaComm => by
    have l1 : d.t₀.1 * (d.e₁ + (1 - d.e₁) * κ) = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [mul_add, ← mul_assoc, hCutX.eq, hT0Spec]
    have hMulT0 : (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ * d.t₀.1 + (1 - d.e₁) * κ := by
      rw [add_mul, hKappaComm, mul_assoc, hCutT0]
    have hConjT0 : d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1 = d.e₁ + (1 - d.e₁) * κ := by
      rw [mul_assoc, hMulT0, ← l1, ← mul_assoc, Units.inv_mul, one_mul]
    calc _ = (d.t₀⁻¹ * t)⁻¹.1 * (d.t₀⁻¹.1 * (d.e₁ + (1 - d.e₁) * κ) * d.t₀.1) * (d.t₀⁻¹ * t).1 := by
          simp only [mul_assoc]
      _ = _ := by rw [hConjT0]
  have hConjK2 : (t⁻¹ * k₂ * t).1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k.1) * (d.t₀⁻¹ * t).1 := by
    rw [Units.val_mul, Units.val_mul, ht, hti, hK2Val]; exact hConjFix _ hCutCommK
  have hConjK2Inv : (t⁻¹ * k₂ * t)⁻¹.1 = (d.t₀⁻¹ * t)⁻¹.1 * (d.e₁ + (1 - d.e₁) * k⁻¹.1) * (d.t₀⁻¹ * t).1 := by
    rw [show (t⁻¹ * k₂ * t)⁻¹ = t⁻¹ * k₂⁻¹ * t by group, Units.val_mul, Units.val_mul, ht, hti, hK2InvVal]
    exact hConjFix _ hCutCommKInv
  have A1 := conj_block_bounds d (C := C) (by omega) hkRest hInvAbsLeOne hConjK2
  have A2 := conj_block_bounds d (C := C) (by omega) (κ := k⁻¹) (inv_mem hkRest) hSpecK hConjK2Inv
  have hM1G : m₁ ∈ G L ℚ_[l] := (congruence_mem_props (Subgroup.mem_inf.1 hm₁).1).1
  have hK2G : k₂ ∈ G L ℚ_[l] := hM1InvEq ▸ mul_mem (inv_mem hM1G) hKUUG
  have hA : t⁻¹ * k₂ * t ∈ d.K' := Subgroup.mem_inf.2
    ⟨show _ ∈ congruenceSubgroup3 L (padicVal l) ‖(3 : ℚ_[l])‖ from
      mem_width_of_bounds (mul_mem (mul_mem (inv_mem hCut) hK2G) hCut) A1.1 A2.1 (by rw [abs_of_nonneg (norm_nonneg _)] at A1 ⊢; exact A1.2.1)
        (by rw [abs_of_nonneg (norm_nonneg _)] at A2 ⊢; exact A2.2.1),
     mem_filtrationGroup_of_bounds A1.1 A2.1 A1.2.2 A2.2.2⟩
  have hB : t⁻¹ * u⁻¹ * t ∈ d.K' := by
    obtain ⟨s, -, hs, hsSpec⟩ := hUMem.2.2.1
    rw [hs, conj_list_prod]
    refine d.K'.list_prod_mem fun x hx => ?_
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
    obtain ⟨y, hy, hyr, hex⟩ := hsSpec q hq
    exact conj_exp_mem_K_prime d (by omega) hg hCEApp.1 hCEApp.2.1 hCEApp.2.2 (Submodule.mem_inf.1 hy).1 (Submodule.mem_inf.1 hy).2 hyr hex
  refine ⟨m₁, hm₁, u'⁻¹, hUPrimeInv, ?_⟩
  rw [hX]; exact mul_mem hA hB
end PureShimura2.PadicLevelBounds
