/- Reading edition
Combines good reduction, exponential lifting, unipotent product and modular realization
inputs to establish the finiteness branch comparing filtrations of nearby semisimple
elements.
-/

import P.PureShimura.S.SingleWeightProjectorsAndFinitenessBranch
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K] [CharZero K] (v : Val K)
end
theorem finiteness_branch_of_inputs [PureShimuraBounds2.T.Sc] (hG : PureShimura2.PadicLevelBounds.T.GoodReductionBound2) (hE : PureShimura2.PadicLevelBounds.T.NilpotentExpEstimates) (hU : PureShimura2.PadicLevelBounds.T.UnipotentWordTranslation) (hF : PureShimura2.PadicLevelBounds.T.hasModularRealizations) : PureShimura2.PadicLevelBounds.T.factorization3 := by
  intro c
  obtain ⟨gBound, hGBound⟩ := hG c
  obtain ⟨eBound, hCE⟩ := hE c
  obtain ⟨routeSlots, hRoute⟩ := hU c
  obtain ⟨complexFn, hCF⟩ := hF c
  refine ⟨(routeSlots + complexFn + 2) * (routeSlots + 1) + gBound, ?_⟩
  intro n L K _ _ v b hValid V h h' r s hz hh hV hRegularH h0 hrs hLast
  have hb := one_le_of_within_bounds L v hValid
  have hp : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ hb
  have hp0 : ∀ k : ℕ, 0 ≤ b ^ k := fun k => by linarith [hp k]
  have hPowMulLe : ∀ k ≤ (routeSlots + complexFn + 2) * (routeSlots + 1) + gBound, b ^ k * r ≤ b ^ ((routeSlots + complexFn + 2) * (routeSlots + 1) + gBound) * r :=
    fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) h0
  obtain ⟨hCE2, -, -⟩ := hCE n L K v b hValid
  have hz' := spectrum_bound_neg L hz
  have hNegMem : -h ∈ V := V.neg_mem hRegularH
  have hs0 : 0 ≤ s := h0.trans hrs
  have hGLMem : ∀ g : GL (Fin n) K, g ∈ generatedGroup L K → PureShimura2.L.harm L g.1 := fun g hg =>
    ((Submonoid.mem_units_iff _ _).1 (hCE2 hg).1).1
  constructor
  · intro hcf hz2 hRelThird hs hFifth hAux
    have hCFBounds := hCF n L K v b hValid V h r (fun i => V ⊓ lo L h' i) Set.univ hz hh hV hRegularH h0
      (lt_of_le_of_lt (hPowMulLe complexFn (by nlinarith)) hFifth) trivial
      (fun i _ => ⟨inf_le_left, fun x hx y hy => ⟨hV x hx.1 y hy.1, by simpa using ad_mem_lo_add L hx.2 hy.2⟩,
        (hAux i).1, (hAux i).2⟩)
    obtain ⟨u, hu, huSpec⟩ := hCFBounds
    have hr1 : b ^ complexFn * r < 1 := lt_of_le_of_lt (hPowMulLe complexFn (by nlinarith)) hFifth
    have hB := (hRoute n L K v b hValid V h (b ^ complexFn * r) hz hh hV hRegularH (mul_nonneg (hp0 _) h0) (by linarith)).2
    obtain ⟨huG, -, hInvMem22, -, -, -⟩ := hB u hu
    obtain ⟨-, hInvProp, -, -, -, -⟩ := hB u⁻¹ hInvMem22
    have hδ : b ^ routeSlots * (b ^ complexFn * r) = b ^ (routeSlots + complexFn) * r := by ring
    have hδ1 : b ^ routeSlots * (b ^ complexFn * r) ≤ 1 := by
      rw [hδ]; linarith [hPowMulLe (routeSlots + complexFn) (by nlinarith)]
    have hInvUUnitBound : RationalPeriodMap v 1 (u⁻¹).1 := matBound_one_of_near_one v hInvProp hδ1
    have hInvPreservesL : PureShimura2.L.harm L (u⁻¹).1 := hGLMem _ ((generatedGroup L K).inv_mem huG)
    have hMapsLo : ∀ i y, y ∈ V ⊓ lo L h i → u.1 *ᵥ y ∈ V ⊓ lo L h' i := fun i y hy => by
      rw [← huSpec i trivial]; exact Submodule.mem_map_of_mem hy
    have hInvMapsLo : ∀ i w, w ∈ V ⊓ lo L h' i → (u⁻¹).1 *ᵥ w ∈ V ⊓ lo L h i := fun i w hw => by
      rw [← huSpec i trivial] at hw
      obtain ⟨z, hzMem, rfl⟩ := hw
      simpa [mulVec_mulVec] using hzMem
    obtain ⟨h2, hPullbackEq⟩ : ∃ h2, h2 = (u⁻¹).1 *ᵥ h' := ⟨_, rfl⟩
    have hPrimeMemLoZero : h' ∈ V ⊓ lo L h' 0 :=
      ⟨hRelThird, wt_le_lo L h' 0 ((mem_wt_iff4 L).2 (by rw [PureShimura2.L.ad_mulVec_self]; simp))⟩
    have hPullbackMemV : h2 ∈ V := by rw [hPullbackEq]; exact (hInvMapsLo 0 h' hPrimeMemLoZero).1
    have hDiffMemV : h2 - h ∈ V := V.sub_mem hPullbackMemV hRegularH
    have hAdDiffLowersWeight : ∀ j y, y ∈ V → y ∈ wt L h j → ad L K (h2 - h) *ᵥ y ∈ lo L h (j - 1) := by
      intro j y hy hyw
      have huy := hMapsLo j y ⟨hy, wt_le_lo L h j hyw⟩
      have hw : ad L K h' *ᵥ (u.1 *ᵥ y) - (j : K) • (u.1 *ᵥ y) ∈ V ⊓ lo L h' (j - 1) :=
        ⟨V.sub_mem (hV h' hRelThird _ huy.1) (V.smul_mem _ huy.1), ad_sub_smul_mem_lo_pred L huy.2⟩
      have := (hInvMapsLo (j - 1) _ hw).2
      have e1 : (u⁻¹).1 *ᵥ (ad L K h' *ᵥ (u.1 *ᵥ y)) = ad L K h2 *ᵥ y := by
        rw [mulVec_mulVec, hInvPreservesL h', ← mulVec_mulVec, mulVec_mulVec y (u⁻¹).1 u.1, hPullbackEq]; simp
      have e2 : (u⁻¹).1 *ᵥ ((j : K) • (u.1 *ᵥ y)) = (j : K) • y := by
        rw [mulVec_smul, mulVec_mulVec]; simp
      rw [mulVec_sub, e1, e2] at this
      rw [PureShimura2.L.ad_sub, sub_mulVec, (mem_wt_iff4 L).1 hyw]
      exact this
    have hWeightProjExists := hGBound n L K v b hValid h hz hh
    choose projector3 hPiVanish hFactor24 hPiCont using fun k : ℤ => hWeightProjExists {k}
    have hAdPreservesV : ∀ x ∈ V, ad L K h *ᵥ x ∈ V := fun x hx => hV h hRegularH x hx
    have hAdNonnegProjZero : ∀ k : ℤ, 0 ≤ k → ∀ y ∈ V, ad L K (projector3 k *ᵥ (h2 - h)) *ᵥ y = 0 := by
      intro k hk y hy
      rw [← sum_singleProj_eq L hPiCont hz y, mulVec_finset_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hProjMemV : projector3 j *ᵥ y ∈ V := adjoin_mulVec_mem hAdPreservesV (hPiVanish j) hy
      have hProjMemWt : projector3 j *ᵥ y ∈ wt L h j := singleProj_mem_wt L (hPiCont j) hz y
      rw [← proj_ad_mulVec_eq L (hPiCont k) (hPiCont (j + k)) hz hProjMemWt]
      exact singleProj_lo_lower_eq_zero L (hPiCont (j + k)) (by omega : j - 1 < j + k) (hAdDiffLowersWeight j _ hProjMemV hProjMemWt)
    have hNonnegProjZero : ∀ k : ℤ, 0 ≤ k → projector3 k *ᵥ (h2 - h) = 0 := fun k hk =>
      hcf _ (adjoin_mulVec_mem hAdPreservesV (hPiVanish k) hDiffMemV) (hAdNonnegProjZero k hk)
    have hDiffMemLoNegOne : h2 - h ∈ lo L h (-1) := by
      rw [← sum_singleProj_eq L hPiCont hz (h2 - h)]
      refine Submodule.sum_mem _ fun k _ => ?_
      by_cases hk : 0 ≤ k
      · rw [hNonnegProjZero k hk]; exact Submodule.zero_mem _
      · exact lo_mono L h (by omega) (wt_le_lo L h k (singleProj_mem_wt L (hPiCont k) hz _))
    set scaledRadius := b ^ (routeSlots + complexFn + 1) * s with hrm
    have hScaledRadiusNonneg2 : 0 ≤ scaledRadius := mul_nonneg (hp0 _) hs0
    have hdb : logT v scaledRadius (h2 - h) := by
      have e : h2 - h = (u⁻¹).1 *ᵥ (h' - h) + ((u⁻¹).1 - 1) *ᵥ h := by
        rw [hPullbackEq, mulVec_sub, sub_mulVec, one_mulVec]; abel
      rw [e]
      refine logT.add (vec_bound_mono v (hInvUUnitBound.mul_vec_eq_of_cm_fixed_torsion hs zero_le_one hs0) ?_)
        (vec_bound_mono v (hInvProp.mul_vec_eq_of_cm_fixed_torsion hh (mul_nonneg (hp0 _) (mul_nonneg (hp0 _) h0)) (by linarith)) ?_)
      · rw [hrm, one_mul]; nlinarith [hp (routeSlots + complexFn + 1)]
      · rw [hδ, hrm]
        calc b ^ (routeSlots + complexFn) * r * b ≤ b ^ (routeSlots + complexFn) * s * b :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrs (hp0 _)) (by linarith)
          _ = b ^ (routeSlots + complexFn + 1) * s := by ring
    set b' := b ^ (routeSlots + complexFn + 2) with hb'
    have hbb' : b ≤ b' := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b' := pow_le_pow_right₀ hb (by omega)
    have hValidLargerBound : withinBounds L v c b' := ⟨hValid.1, le_trans hValid.2 (mul_le_mul_of_nonneg_right hbb' (v.ν.nonneg _))⟩
    have hScaledRadiusLe : scaledRadius ≤ b' := by
      rw [hrm, hb']
      calc b ^ (routeSlots + complexFn + 1) * s ≤ b ^ (routeSlots + complexFn + 1) * b := mul_le_mul_of_nonneg_left hLast (hp0 _)
        _ = b ^ (routeSlots + complexFn + 2) := by ring
    have hmem : -(h2 - h) ∈ V ⊓ lo L (-(-h)) (-1) := by
      rw [neg_neg]; exact ⟨V.neg_mem hDiffMemV, (lo L h (-1)).neg_mem hDiffMemLoNegOne⟩
    obtain ⟨u', hu', huPrimeSpec⟩ := (hRoute n L K v b' hValidLargerBound V (-h) scaledRadius hz' (vec_bound_mono v (vec_bound_neg v hh) hbb') hV hNegMem
      hScaledRadiusNonneg2 hScaledRadiusLe).1 _ hmem (vec_bound_neg v hdb)
    refine ⟨u, u', unipotentProduct_mono L v hu (hPowMulLe complexFn (by nlinarith)), unipotentProduct_mono L v hu' ?_, ?_⟩
    · rw [hb', hrm, ← mul_assoc, ← pow_mul, ← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by nlinarith)) hs0
    · have e : u'.1 *ᵥ h = h2 := by
        have := congrArg Neg.neg huPrimeSpec
        rw [Matrix.mulVec_neg, neg_neg] at this
        rw [this]; abel
      rw [Units.val_mul, ← mulVec_mulVec, e, hPullbackEq, mulVec_mulVec]; simp
  · intro u u' hu hu' hh' i
    by_cases hOneLe42 : 1 ≤ b ^ ((routeSlots + complexFn + 2) * (routeSlots + 1) + gBound) * r
    · have triv : ∀ P Q : Submodule K (Vec2 n K), IsBoundedApproximation v (b ^ ((routeSlots + complexFn + 2) * (routeSlots + 1) + gBound) * r) P Q :=
        fun P Q x _ t t0 ht => ⟨0, Q.zero_mem, fun k => by simpa using t0, fun k => by
          simpa using (ht k).trans (by nlinarith)⟩
      exact ⟨triv _ _, triv _ _⟩
    push_neg at hOneLe42
    have hLocalBounds := (hRoute n L K v b hValid V h r hz hh hV hRegularH h0 (hrs.trans hLast)).2
    have hBs := (hRoute n L K v b hValid V (-h) s hz' (vec_bound_neg v hh) hV hNegMem hs0 hLast).2
    obtain ⟨huG, hUBound, hInvMem22, -, -, -⟩ := hLocalBounds u hu
    obtain ⟨-, hInvProp, -, -, -, -⟩ := hLocalBounds u⁻¹ hInvMem22
    obtain ⟨hUPrimeMemG, -, hUPrimeInvMem, -, hCoordFixed, -⟩ := hBs u' hu'
    obtain ⟨-, -, -, -, hInvCoordFixed, -⟩ := hBs u'⁻¹ hUPrimeInvMem
    simp only [neg_neg] at hCoordFixed hInvCoordFixed
    have hcu : b ^ routeSlots * r ≤ b ^ ((routeSlots + complexFn + 2) * (routeSlots + 1) + gBound) * r := hPowMulLe routeSlots (by nlinarith)
    have hScaledRNonneg : 0 ≤ b ^ routeSlots * r := mul_nonneg (hp0 _) h0
    have hu1 : RationalPeriodMap v 1 u.1 := matBound_one_of_near_one v hUBound (by linarith)
    have hInvBoundOne : RationalPeriodMap v 1 (u⁻¹).1 := matBound_one_of_near_one v hInvProp (by linarith)
    have hg : PureShimura2.L.harm L (u * u').1 := hGLMem _ ((generatedGroup L K).mul_mem huG hUPrimeMemG)
    have hlo : lo L h' i = (lo L h i).map (u * u').1.mulVecLin := by rw [hh']; exact lo_aut_eq_map L hg h i
    have keep : ∀ (w : GL (Fin n) K), (∀ i, ∀ y ∈ lo L h i, w.1 *ᵥ y - y ∈ lo L h (i - 1)) →
        ∀ y ∈ lo L h i, w.1 *ᵥ y ∈ lo L h i := fun w hw y hy => by
      have := (lo L h i).add_mem hy (lo_mono L h (by omega) (hw i y hy))
      simpa using this
    refine ⟨fun x hx t t0 ht => ?_, fun x hx t t0 ht => ?_⟩
    · rw [hlo] at hx
      obtain ⟨z', hz', rfl⟩ := hx
      refine ⟨u'.1 *ᵥ z', keep u' hCoordFixed z' hz', ?_, ?_⟩
      · have := hInvBoundOne.mul_vec_eq_of_cm_fixed_torsion ht zero_le_one t0
        simpa [mulVec_mulVec] using this
      · have hzt : logT v t (u'.1 *ᵥ z') := by
          have := hInvBoundOne.mul_vec_eq_of_cm_fixed_torsion ht zero_le_one t0
          simpa [mulVec_mulVec] using this
        have e : (u * u').1.mulVecLin z' - u'.1 *ᵥ z' = (u.1 - 1) *ᵥ (u'.1 *ᵥ z') := by
          rw [Matrix.mulVecLin_apply, Units.val_mul, sub_mulVec, one_mulVec, mulVec_mulVec]
        rw [e]
        exact vec_bound_mono v (hUBound.mul_vec_eq_of_cm_fixed_torsion hzt hScaledRNonneg t0) (mul_le_mul_of_nonneg_right hcu t0)
    · have hy : u.1 *ᵥ x ∈ lo L h' i := by
        rw [hlo]
        refine Submodule.mem_map.2 ⟨(u'⁻¹).1 *ᵥ x, keep u'⁻¹ hInvCoordFixed x hx, ?_⟩
        simp [mulVec_mulVec]
      refine ⟨u.1 *ᵥ x, hy, by simpa using hu1.mul_vec_eq_of_cm_fixed_torsion ht zero_le_one t0, ?_⟩
      have e : x - u.1 *ᵥ x = -((u.1 - 1) *ᵥ x) := by rw [sub_mulVec, one_mulVec]; abel
      rw [e]
      exact vec_bound_neg v (vec_bound_mono v (hUBound.mul_vec_eq_of_cm_fixed_torsion ht hScaledRNonneg t0) (mul_le_mul_of_nonneg_right hcu t0))
end PureShimura2.PadicLevelBounds
