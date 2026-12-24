/- Reading edition
Studies enlarging a rational Lie subalgebra by a centralizing element, proving bracket
closure, regular elements and kernel properties, then combines polynomial denominator
bounds to derive the prime-to-p generation statement.
-/

import Mathlib
import P.PureShimura.L.LAdicRepresentationStatementLibrary
import P.PureShimura.M.MinimalIdealProjectorsOfKillingForm
import P.PureShimura.L.LevelThreeRigidityAndCommutants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix

section Gen
open PureShimura2.L PureShimura2.LT PureShimura2.E.Estimates31 PureShimura2.GeometricPointStabilizers.R
variable {D : Datum2}

theorem mem_centralizer_iff6 {W : RationalSubspace D.n} {w : Vec2 D.n ℚ} : w ∈ D.lieCenter W ↔ ∀ x ∈ W, ad D.L ℚ x *ᵥ w = 0 := by
  simp only [Datum2.lieCenter, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem mem_extension_iff {U : RationalSubspace D.n} {t : Vec2 D.n ℤ} {w : Vec2 D.n ℚ} :
    w ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t ↔ w ∈ D.lieCenter U ∧ ad D.L ℚ (matrixCentralizer t) *ᵥ w = 0 := by
  simp only [PureShimura2.GeometricPointStabilizers.hScaledBound, Submodule.mem_inf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem eq_zero_of_rat_duals_vanish2 {v : Vec2 D.n ℝ} (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, ⇑φ ∘ v = 0) : v = 0 := by
  funext i; exact (Module.forall_dual_apply_eq_zero_iff ℚ (v i)).1 fun φ => congrFun (h φ) i

theorem cast_vec_add (a b : Vec2 D.n ℚ) : countable_algebraicClosure_rat (a + b) = countable_algebraicClosure_rat a + countable_algebraicClosure_rat b := by funext i; simp [countable_algebraicClosure_rat]

theorem sup_bracket_mem_of_subalgebra {U : RationalSubspace D.n} {t : Vec2 D.n ℤ}
    (hsub : ∀ a ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U, ∀ b ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U, ad D.L ℚ a *ᵥ b ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U)
    (hc : ∀ s ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U, ∀ w ∈ D.lieCenter U, ad D.L ℚ s *ᵥ w = 0)
    (hab : ∀ w ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ∀ w' ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ad D.L ℚ w *ᵥ w' = 0) :
    ∀ a ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ∀ b ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t,
      ad D.L ℚ a *ᵥ b ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U := by
  intro a ha b hb
  obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨s', hs', w', hw', rfl⟩ := Submodule.mem_sup.1 hb
  have e1 : ad D.L ℚ s *ᵥ w' = 0 := hc s hs w' (mem_extension_iff.1 hw').1
  have e2 : ad D.L ℚ w *ᵥ s' = 0 := by rw [ad_mul_vec_antisymm, hc s' hs' w (mem_extension_iff.1 hw).1, neg_zero]
  rw [ad_add, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, e1, e2, hab w hw w' hw', add_zero, add_zero, add_zero]
  exact hsub s hs s' hs'

theorem adjoint_mul_pm_eq_neg_I {y : Vec2 D.n ℝ} (hy : y ∈ periodPoints2 D.L) : D.complexAdjoint y * D.pm y = -Complex.I • D.pm y := by
  have a3 : D.complexAdjoint y ^ 3 = -D.complexAdjoint y := ad_complex_cube hy
  simp only [Datum2.pm]
  calc D.complexAdjoint y * ((2 : ℂ)⁻¹ • (Complex.I • D.complexAdjoint y - D.complexAdjoint y ^ 2))
        = (2 : ℂ)⁻¹ • (Complex.I • (D.complexAdjoint y * D.complexAdjoint y) - D.complexAdjoint y * D.complexAdjoint y ^ 2) := by
          rw [Matrix.mul_smul, mul_sub, Matrix.mul_smul]
    _ = (2 : ℂ)⁻¹ • (Complex.I • D.complexAdjoint y ^ 2 + D.complexAdjoint y) := by rw [← pow_two, ← pow_succ', a3, sub_neg_eq_add]
    _ = -Complex.I • ((2 : ℂ)⁻¹ • (Complex.I • D.complexAdjoint y - D.complexAdjoint y ^ 2)) := by
          rw [smul_comm, smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add,
            add_comm]

theorem framework_extension_properties (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (y : Vec2 D.n ℝ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (B : ℕ)
    (h : PureShimura2.GeometricPointStabilizers.FrameworkConditions D y U t B) :
    (D.IsAdmissibleExtension (PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t) y ∧ matrixCentralizer t ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t ∧
      (∀ a ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ad D.L ℚ (matrixCentralizer t) *ᵥ a = 0) ∧
      (∀ a ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, (∀ a' ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ad D.L ℚ a *ᵥ a' = 0) →
        ∀ b, ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0)) ∧
    D.shiftDerivation (PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t) = PureShimura2.GeometricPointStabilizers.toFamily2 D U ∧
    ∀ x, D.IsAdmissibleExtension (PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t) x → x ∈ D.subspaceSlice (PureShimura2.GeometricPointStabilizers.toFamily2 D U) y := by
  have hT : D.IsMinimalLie U y := h.map9.1.1
  have hN : D.TorsionMatrixCompatibility U y := hT.1
  have hFamilyY : D.TorsionMatrixCompatibility (PureShimura2.GeometricPointStabilizers.toFamily2 D U) y := (PureShimura2.GeometricPointStabilizers.R.commutantSpan_preserves_flat hT).1
  have hCenterEq2 : D.lieCenter (PureShimura2.GeometricPointStabilizers.toFamily2 D U) = D.lieCenter U := (main_statement_of_component_inputs D U y hT).2.1
  have ht : matrixCentralizer t ∈ D.lieCenter U := h.fix_advice.1.1
  have hc : ∀ s ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U, ∀ w ∈ D.lieCenter U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    mem_centralizer_iff6.1 (hCenterEq2 ▸ hw) s hs
  have hab : ∀ w ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ∀ w' ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.fix_advice.2.2 w hw w' (mem_extension_iff.1 hw').2
  have hy0 : ∀ w ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat w = 0 := fun w hw =>
    h.fix_advice.1.2 w (mem_extension_iff.1 hw).1 (by rw [ad_mul_vec_antisymm, (mem_extension_iff.1 hw).2, neg_zero])
  have hsub : ∀ a ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U, ∀ b ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U, ad D.L ℚ a *ᵥ b ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U := hFamilyY.2.1
  have hSubAux := sup_bracket_mem_of_subalgebra hsub hc hab
  have hSub : D.Sub (PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t) := fun a ha b hb =>
    Submodule.mem_sup_left (hSubAux a ha b hb)
  have hCentMem : matrixCentralizer t ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t := mem_extension_iff.2 ⟨ht, ad_mulVec_self _⟩
  have hyV : y ∈ project2 (PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t) := by
    obtain ⟨a, ha, hz⟩ := (overflow_le_bucket_capacity D U y hN).2.2.1
    have hat : ad D.L ℝ a *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 := eq_zero_of_rat_duals_vanish2 fun φ => by
      rw [functional_comp_ad_mulVec]; exact (mem_centralizer_iff6.1 ht) _ (mem_real_span_iff_rho_add_central.1 ha φ)
    have hAdZero7 : ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 := h.fix_advice.1.2 _ ht (ad_mulVec_self _)
    have hz' : y - a ∈ project2 (PureShimura2.GeometricPointStabilizers.hScaledBound D U t) := mem_real_span_iff_rho_add_central.2 fun φ => mem_extension_iff.2 ⟨mem_real_span_iff_rho_add_central.1 hz φ, by
      rw [ad_mul_vec_antisymm, ← functional_comp_ad_mulVec, ad_sub, Matrix.sub_mulVec, hAdZero7, hat, sub_zero]; funext i; simp⟩
    have : y = a + (y - a) := by abel
    rw [this]
    exact add_mem (realSpan_le_realSpan_iff.2 (PureShimura2.GeometricPointStabilizers.R.le_commutantSpan.trans le_sup_left) ha) (realSpan_le_realSpan_iff.2 le_sup_right hz')
  have hCenterTrivial : ∀ s ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U, (∀ a ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U, ad D.L ℚ s *ᵥ a = 0) → s = 0 := by
    intro s hs hk
    refine PureShimura2.PrimeFiltrationFamily.trace_form_nondegenerate hFamilyY hs fun a ha => ?_
    have hd : D.shiftDerivation (PureShimura2.GeometricPointStabilizers.toFamily2 D U) = PureShimura2.GeometricPointStabilizers.toFamily2 D U := ((minLie D (PureShimura2.GeometricPointStabilizers.toFamily2 D U) y).2 (PureShimura2.GeometricPointStabilizers.R.commutantSpan_preserves_flat hT)).2.1
    rw [← hd] at ha
    refine Submodule.span_induction (p := fun a _ => s ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ a = 0) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      have := killing_ad_mulVec_left (L := D.L) x s x'
      rw [ad_mul_vec_antisymm, hk x hx, neg_zero, zero_dotProduct] at this
      exact neg_eq_zero.1 this.symm
    · simp
    · intro a b _ _ ha hb; rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    · intro c a _ ha; rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  refine ⟨⟨⟨hN.1, hSub, hyV⟩, Submodule.mem_sup_right hCentMem, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    rw [Matrix.mulVec_add, ad_mul_vec_antisymm, hc s hs _ ht, neg_zero, (mem_extension_iff.1 hw).2, add_zero]
  · intro a ha hk b hb
    obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
    have hs0 : s = 0 := hCenterTrivial s hs fun a' ha' => by
      have := hk a' (Submodule.mem_sup_left ha')
      rw [ad_add, Matrix.add_mulVec, ad_mul_vec_antisymm w, hc a' ha' w (mem_extension_iff.1 hw).1, neg_zero, add_zero] at this
      exact this
    rw [hs0, zero_add]
    exact h.fix_advice.2.2 w hw b hb
  · apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact hSubAux a ha b hb
    · have hd : D.shiftDerivation (PureShimura2.GeometricPointStabilizers.toFamily2 D U) = PureShimura2.GeometricPointStabilizers.toFamily2 D U := ((minLie D (PureShimura2.GeometricPointStabilizers.toFamily2 D U) y).2 (PureShimura2.GeometricPointStabilizers.R.commutantSpan_preserves_flat hT)).2.1
      calc PureShimura2.GeometricPointStabilizers.toFamily2 D U = D.shiftDerivation (PureShimura2.GeometricPointStabilizers.toFamily2 D U) := hd.symm
        _ ≤ _ := Submodule.span_mono (by
          rintro z ⟨a, ha, b, hb, e⟩; exact ⟨a, Submodule.mem_sup_left ha, b, Submodule.mem_sup_left hb, e⟩)
  · intro x hx
    have hSupY : D.TorsionMatrixCompatibility (PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t) y := ⟨hN.1, hSub, fun v hWitness => by
      obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 hWitness
      rw [cast_vec_add, Matrix.mulVec_add, hy0 w hw, add_zero]
      exact realSpan_le_realSpan_iff.2 le_sup_left (hFamilyY.2.2 s hs)⟩
    have hCapX := (overflow_le_bucket_capacity D _ y hSupY).2.2.2.2.2.1
    have hCapY := (overflow_le_bucket_capacity D _ y hFamilyY).2.2.2.2.2.1
    have hxV : x ∈ D.subspaceSlice (PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t) y := ⟨hx.1, sub_mem hx.2.2 hyV⟩
    have hac : ∀ a, D.complexAdjoint y *ᵥ hLowBound3 D.n a = permutationTags (ad D.L ℝ y *ᵥ countable_algebraicClosure_rat a) := fun a => by
      rw [Datum2.complexAdjoint, ratToComplex_eq_ofReal, ad_complexify, ← complexify_mulVec2]
    have hSliceLe : D.slice (PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t) y ≤ D.slice (PureShimura2.GeometricPointStabilizers.toFamily2 D U) y := by
      intro z hz
      obtain ⟨hzV, v, hWitness⟩ := Submodule.mem_inf.1 hz
      have hle : degreeBlock (PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t) ≤ degreeBlock (PureShimura2.GeometricPointStabilizers.toFamily2 D U) ⊔ degreeBlock (PureShimura2.GeometricPointStabilizers.hScaledBound D U t) :=
        PureShimura2.GeometricPointStabilizers.R.span_le_of_real_mem.2 fun a ha => by
          obtain ⟨s, hs, w, hw, rfl⟩ := Submodule.mem_sup.1 ha
          rw [map_add]
          exact add_mem (Submodule.mem_sup_left (PureShimura2.GeometricPointStabilizers.R.mem_degreeBlock2 hs)) (Submodule.mem_sup_right (PureShimura2.GeometricPointStabilizers.R.mem_degreeBlock2 hw))
      obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.1 (hle hzV)
      have hw0 : D.complexAdjoint y *ᵥ w = 0 := by
        have := PureShimura2.GeometricPointStabilizers.R.conj_mem_degreeBlock (V := ⊥) (A := D.complexAdjoint y) (fun a ha => by
          rw [hac, hy0 a ha, Submodule.mem_bot]; funext i; simp [permutationTags]) w hw
        exact (Submodule.mem_bot ℂ).1 this
      have hu1 : D.complexAdjoint y *ᵥ u ∈ degreeBlock (PureShimura2.GeometricPointStabilizers.toFamily2 D U) :=
        PureShimura2.GeometricPointStabilizers.R.conj_mem_degreeBlock (A := D.complexAdjoint y) (fun a ha => by rw [hac]; exact PureShimura2.GeometricPointStabilizers.R.complexify_mem_iff_mem_real (hFamilyY.2.2 a ha)) u hu
      have hJEigen : D.complexAdjoint y *ᵥ z = -Complex.I • z := by
        rw [← hWitness, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, adjoint_mul_pm_eq_neg_I (PureShimura2.PrimeFiltrationFamily.mem_period_points_of_mem_domain hN.1), Matrix.smul_mulVec]
      rw [← huw, Matrix.mulVec_add, hw0, add_zero] at hJEigen
      have hw1 : w = Complex.I • (D.complexAdjoint y *ᵥ u + Complex.I • u) := by
        rw [hJEigen, smul_add, smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, neg_smul, one_smul]; abel
      refine Submodule.mem_inf.2 ⟨?_, v, hWitness⟩
      rw [← huw, hw1]
      exact add_mem hu (Submodule.smul_mem _ _ (add_mem hu1 (Submodule.smul_mem _ _ hu)))
    exact (hCapY x hx.1).2 (hSliceLe ((hCapX x hx.1).1 hxV))
theorem exists_generic_combination_kernel {n : ℕ} (A T : SquareMatrix n ℚ) (hc : A * T = T * A) (hss : ∀ v, T *ᵥ (T *ᵥ v) = 0 → T *ᵥ v = 0) :
    ∃ m : ℕ, ∀ b, (A + (m : ℚ) • T) *ᵥ b = 0 → A *ᵥ b = 0 ∧ T *ᵥ b = 0 := by
  let tLin := T.mulVecLin
  let R := LinearMap.range tLin
  have hTR : ∀ x ∈ R, tLin x ∈ R := fun x _ => LinearMap.mem_range_self tLin x
  have hARangeInv : ∀ x ∈ R, A.mulVecLin x ∈ R := by
    rintro _ ⟨u, rfl⟩
    exact ⟨A *ᵥ u, by simp only [tLin, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hc]⟩
  have hTInj : ∀ x ∈ R, T *ᵥ x = 0 → x = 0 := by
    rintro _ ⟨u, rfl⟩ h0; exact hss u h0
  let tRestrict : R →ₗ[ℚ] R := tLin.restrict hTR
  let aRestrict : R →ₗ[ℚ] R := A.mulVecLin.restrict hARangeInv
  have inj : Function.Injective tRestrict := by
    intro x y hxy
    have : T *ᵥ ((x : Vec2 n ℚ) - y) = 0 := by
      rw [Matrix.mulVec_sub]; exact sub_eq_zero.2 (congrArg Subtype.val hxy)
    exact Subtype.ext (sub_eq_zero.1 (hTInj _ (sub_mem x.2 y.2) this))
  let e := LinearEquiv.ofInjectiveEndo tRestrict inj
  let C : Module.End ℚ R := e.symm.toLinearMap ∘ₗ aRestrict
  have hp : minpoly ℚ C ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral C)
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := (Set.infinite_range_of_injective (f := fun m : ℕ => -(m : ℚ))
    (fun a b h => by simpa using h)).exists_notMem_finset (minpoly ℚ C).roots.toFinset
  refine ⟨m, fun b hb => ?_⟩
  obtain ⟨r, hr⟩ := e.surjective ⟨T *ᵥ b, ⟨b, rfl⟩⟩
  have hr' : T *ᵥ (r : Vec2 n ℚ) = T *ᵥ b := congrArg Subtype.val hr
  have hb' : A *ᵥ b + (m : ℚ) • (T *ᵥ b) = 0 := by rw [← hb, Matrix.add_mulVec, Matrix.smul_mulVec]
  have hx : A *ᵥ (b - r) = -(A *ᵥ (r : Vec2 n ℚ) + (m : ℚ) • (T *ᵥ (r : Vec2 n ℚ))) := by
    rw [Matrix.mulVec_sub, hr']; linear_combination (norm := module) hb'
  have hxR : A *ᵥ (b - r) ∈ R := by
    rw [hx]; exact neg_mem (add_mem (hARangeInv _ r.2) (Submodule.smul_mem _ _ (hTR _ r.2)))
  have hTAZero : T *ᵥ (A *ᵥ (b - r)) = 0 := by
    rw [Matrix.mulVec_mulVec, ← hc, ← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hr', sub_self, Matrix.mulVec_zero]
  have hx0 := hTInj _ hxR hTAZero
  have hEigenEq : A *ᵥ (r : Vec2 n ℚ) + (m : ℚ) • (T *ᵥ (r : Vec2 n ℚ)) = 0 := by
    rw [hx0] at hx; exact neg_eq_zero.1 hx.symm
  have hr0 : r = 0 := by
    by_contra hNonzero
    have hCEigen : C r = (-(m : ℚ)) • r := by
      have h1 : aRestrict r = e ((-(m : ℚ)) • r) := by
        apply Subtype.ext
        show A *ᵥ (r : Vec2 n ℚ) = T *ᵥ ((-(m : ℚ)) • (r : Vec2 n ℚ))
        rw [Matrix.mulVec_smul, neg_smul, ← sub_eq_zero, sub_neg_eq_add, hEigenEq]
      show e.symm (aRestrict r) = _
      rw [h1, LinearEquiv.symm_apply_apply]
    have hHasEigen : C.HasEigenvalue (-(m : ℚ)) :=
      Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 hCEigen, hNonzero⟩
    exact hm (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hp).2 (Module.End.hasEigenvalue_iff_isRoot.1 hHasEigen)))
  have hRZero : (r : Vec2 n ℚ) = 0 := by rw [hr0]; rfl
  rw [hRZero, Matrix.mulVec_zero] at hr'
  refine ⟨?_, hr'.symm⟩
  rw [hRZero, sub_zero] at hx0; exact hx0

theorem ad_semisimple_of_period_kernel {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (t : Vec2 D.n ℚ) (hAdZero7 : ad D.L ℝ y *ᵥ countable_algebraicClosure_rat t = 0) :
    ∀ v, ad D.L ℚ t *ᵥ (ad D.L ℚ t *ᵥ v) = 0 → ad D.L ℚ t *ᵥ v = 0 := by
  intro v hWitness
  have hAdCast : ∀ u : Vec2 D.n ℚ, countable_algebraicClosure_rat (ad D.L ℚ t *ᵥ u) = ad D.L ℝ (countable_algebraicClosure_rat t) *ᵥ countable_algebraicClosure_rat u := fun u => by rw [PureShimura2.PrimeFiltrationFamily.ad_rat_cast_real, PureShimura2.PrimeFiltrationFamily.rat_cast_mulVec_real]
  have hw : ad D.L ℝ (countable_algebraicClosure_rat t) *ᵥ countable_algebraicClosure_rat (ad D.L ℚ t *ᵥ v) = 0 := by rw [← hAdCast, hWitness]; funext i; simp [countable_algebraicClosure_rat]
  have hcomm : Commute (ad D.L ℝ y) (ad D.L ℝ (countable_algebraicClosure_rat t)) := by
    have := ad_bracket_eq_commutator (L := D.L) y (countable_algebraicClosure_rat t); rw [hAdZero7, ad_zero] at this; exact (sub_eq_zero.1 this.symm)
  have htc : Commute (twistMatrix D.L y) (ad D.L ℝ (countable_algebraicClosure_rat t)) :=
    show Commute (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) _ from (Commute.one_left _).add_left ((hcomm.pow_left 2).smul_left _)
  have key : countable_algebraicClosure_rat (ad D.L ℚ t *ᵥ v) ⬝ᵥ killingMatrix2 D.L ℝ *ᵥ twistMatrix D.L y *ᵥ (ad D.L ℝ (countable_algebraicClosure_rat t) *ᵥ countable_algebraicClosure_rat v) = 0 := by
    rw [Matrix.mulVec_mulVec (countable_algebraicClosure_rat v) (twistMatrix D.L y), htc.eq, ← Matrix.mulVec_mulVec]
    have := killing_ad_mulVec_left (L := D.L) (countable_algebraicClosure_rat t) (countable_algebraicClosure_rat (ad D.L ℚ t *ᵥ v)) (twistMatrix D.L y *ᵥ countable_algebraicClosure_rat v)
    rw [hw, zero_dotProduct] at this
    exact neg_eq_zero.1 this.symm
  have h0 : countable_algebraicClosure_rat (ad D.L ℚ t *ᵥ v) ⬝ᵥ D.twistedKillingForm y *ᵥ countable_algebraicClosure_rat (ad D.L ℚ t *ᵥ v) = 0 := by
    rw [PureShimura2.PrimeFiltrationFamily.twisted_killing_pairing_eq, show twistMatrix D.L y *ᵥ countable_algebraicClosure_rat (ad D.L ℚ t *ᵥ v) = twistMatrix D.L y *ᵥ (ad D.L ℝ (countable_algebraicClosure_rat t) *ᵥ countable_algebraicClosure_rat v) by rw [hAdCast],
      key, neg_zero]
  by_contra hNonzero
  have hne' : countable_algebraicClosure_rat (ad D.L ℚ t *ᵥ v) ≠ 0 := fun hCastZero => hNonzero (funext fun i => by
    have := congrFun hCastZero i; simpa [countable_algebraicClosure_rat] using this)
  have := (PureShimura2.PrimeFiltrationFamily.twisted_killing_posDef hy).dotProduct_mulVec_pos hne'
  rw [star_trivial, h0] at this
  exact lt_irrefl _ this

theorem exists_regular_element_in_sup (main_statement_of_component_inputs : BoundedDiagonalTorsion) (y : Vec2 D.n ℝ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (B : ℕ) (h : PureShimura2.GeometricPointStabilizers.FrameworkConditions D y U t B)
    (hFamily27 : PureShimura2.E.IsConjugateAtLevel D (PureShimura2.GeometricPointStabilizers.toFamily2 D U)) :
    ∃ a ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ∀ b, ad D.L ℚ a *ᵥ b = 0 → b ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t := by
  have hT : D.IsMinimalLie U y := h.map9.1.1
  have hN : D.TorsionMatrixCompatibility U y := hT.1
  have hCenterEq2 : D.lieCenter (PureShimura2.GeometricPointStabilizers.toFamily2 D U) = D.lieCenter U := (main_statement_of_component_inputs D U y hT).2.1
  have ht : matrixCentralizer t ∈ D.lieCenter U := h.fix_advice.1.1
  have ht' : matrixCentralizer t ∈ D.lieCenter (PureShimura2.GeometricPointStabilizers.toFamily2 D U) := hCenterEq2.symm ▸ ht
  obtain ⟨a₀, ha₀, hreg⟩ := hFamily27
  have hat : ad D.L ℚ a₀ *ᵥ matrixCentralizer t = 0 := mem_centralizer_iff6.1 ht' a₀ ha₀
  have hcomm : ad D.L ℚ a₀ * ad D.L ℚ (matrixCentralizer t) = ad D.L ℚ (matrixCentralizer t) * ad D.L ℚ a₀ := by
    have := ad_bracket_eq_commutator (L := D.L) a₀ (matrixCentralizer t); rw [hat, ad_zero] at this; exact sub_eq_zero.1 this.symm
  have hAdZero7 : ad D.L ℝ y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 := h.fix_advice.1.2 _ ht (ad_mulVec_self _)
  obtain ⟨m, hm⟩ := exists_generic_combination_kernel _ _ hcomm (ad_semisimple_of_period_kernel hN.1 (matrixCentralizer t) hAdZero7)
  refine ⟨a₀ + (m : ℚ) • matrixCentralizer t, add_mem (Submodule.mem_sup_left ha₀)
    (Submodule.smul_mem _ _ (Submodule.mem_sup_right (mem_extension_iff.2 ⟨ht, ad_mulVec_self _⟩))), fun b hb => ?_⟩
  rw [ad_add, ad_smul] at hb
  obtain ⟨hA, hbSpec⟩ := hm b hb
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (hreg b hA)
  have hAdS : ad D.L ℚ (matrixCentralizer t) *ᵥ s = 0 := by rw [ad_mul_vec_antisymm, mem_centralizer_iff6.1 ht' s hs, neg_zero]
  refine Submodule.mem_sup.2 ⟨s, hs, c, mem_extension_iff.2 ⟨hCenterEq2 ▸ hc, ?_⟩, rfl⟩
  rw [Matrix.mulVec_add, hAdS, zero_add] at hbSpec; exact hbSpec
theorem denominator_bound_sup_orthogonal {P Q : RationalSubspace D.n} {N₁ N₂ : ℕ} (hPQ : ∀ p ∈ P, ∀ q ∈ Q, p ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ q = 0)
    (d1 : D.PrimePowerOrbitLocalSpec P N₁) (d2 : D.PrimePowerOrbitLocalSpec Q N₂) : D.PrimePowerOrbitLocalSpec (P ⊔ Q) (N₁ * N₂) := by
  refine ⟨Nat.mul_pos d1.1 d2.1, fun a => ?_⟩
  obtain ⟨b₁, hb₁, o₁⟩ := d1.2 a
  obtain ⟨b₂, hb₂, o₂⟩ := d2.2 a
  have hcz : matrixCentralizer ((N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂) = (N₂ : ℚ) • matrixCentralizer b₁ + (N₁ : ℚ) • matrixCentralizer b₂ := by
    funext i; simp [matrixCentralizer]
  refine ⟨(N₂ : ℤ) • b₁ + (N₁ : ℤ) • b₂, ?_, fun x hx => ?_⟩
  · rw [hcz]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ hb₁)) (Submodule.mem_sup_right (Submodule.smul_mem _ _ hb₂))
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
  have hsym : ∀ u v : Vec2 D.n ℚ, u ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ v = v ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ u := fun u v => killing_symm (L := D.L) u v
  have e1 := o₁ p hp
  have e2 := o₂ q hq
  have hOrthP : matrixCentralizer b₂ ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ p = 0 := by rw [hsym]; exact hPQ p hp _ hb₂
  have hOrthQ : matrixCentralizer b₁ ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ q = 0 := hPQ _ hb₁ q hq
  rw [hcz, Matrix.mulVec_add, dotProduct_add]
  simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at e1 e2 ⊢
  push_cast
  linear_combination (N₂ : ℚ) * e1 - (N₁ : ℚ) * hOrthP + (N₁ : ℚ) * e2 - (N₂ : ℚ) * hOrthQ

theorem denominator_bound_of_framework (minLie : F.MinimalLieDomainProperties) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (c : ℕ)
    (hc : ∀ (U : RationalSubspace D.n) (X : ℕ), PureShimura2.LinearGroup.SpannedByBounded U X → (∀ y, D.TorsionMatrixCompatibility U y → ∃ N ≤ (X + 2) ^ c, D.PrimePowerOrbitLocalSpec U N) ∧
      ∀ V, PureShimura2.LinearGroup.SpannedByBounded V X → PureShimura2.LinearGroup.SpannedByBounded (U ⊓ V) ((X + 2) ^ c) ∧ PureShimura2.LinearGroup.SpannedByBounded (PureShimura2.LinearGroup.commutatorPreimage D U V) ((X + 2) ^ c))
    (y : Vec2 D.n ℝ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (B : ℕ) (h : PureShimura2.GeometricPointStabilizers.FrameworkConditions D y U t B) :
    ∃ N ≤ (B + 2) ^ (((c + 1) * c + 1) * c + 1), D.PrimePowerOrbitLocalSpec (PureShimura2.GeometricPointStabilizers.toFamily2 D U ⊔ PureShimura2.GeometricPointStabilizers.hScaledBound D U t) N := by
  have hT : D.IsMinimalLie U y := h.map9.1.1
  have hN : D.TorsionMatrixCompatibility U y := hT.1
  have hCenterEq2 : D.lieCenter (PureShimura2.GeometricPointStabilizers.toFamily2 D U) = D.lieCenter U := (main_statement_of_component_inputs D U y hT).2.1
  have ht : matrixCentralizer t ∈ D.lieCenter U := h.fix_advice.1.1
  have hcs : ∀ s ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U, ∀ w ∈ D.lieCenter U, ad D.L ℚ s *ᵥ w = 0 := fun s hs w hw =>
    mem_centralizer_iff6.1 (hCenterEq2 ▸ hw) s hs
  have hab : ∀ w ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ∀ w' ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ad D.L ℚ w *ᵥ w' = 0 := fun w hw w' hw' =>
    h.fix_advice.2.2 w hw w' (mem_extension_iff.1 hw').2
  have hy0 : ∀ w ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat w = 0 := fun w hw =>
    h.fix_advice.1.2 w (mem_extension_iff.1 hw).1 (by rw [ad_mul_vec_antisymm, (mem_extension_iff.1 hw).2, neg_zero])
  set Z := PureShimura2.LinearGroup.commutatorPreimage D (Submodule.span ℚ {matrixCentralizer t}) ⊥ with hDataZ
  have hMemZIff : ∀ b, b ∈ Z ↔ ad D.L ℚ (matrixCentralizer t) *ᵥ b = 0 := by
    intro b
    simp only [hDataZ, PureShimura2.LinearGroup.commutatorPreimage, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb; exact hb _ (Submodule.mem_span_singleton_self _)
    · intro hb x hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      rw [ad_smul, Matrix.smul_mulVec, hb, smul_zero]
  have hSmallEq : PureShimura2.GeometricPointStabilizers.hScaledBound D U t = PureShimura2.LinearGroup.commutatorPreimage D Z ⊥ := by
    ext b
    simp only [PureShimura2.LinearGroup.commutatorPreimage, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply, Submodule.mem_bot]
    constructor
    · intro hb x hx
      rw [ad_mul_vec_antisymm, h.fix_advice.2.2 b hb x ((hMemZIff x).1 hx), neg_zero]
    · intro hb
      refine mem_extension_iff.2 ⟨mem_centralizer_iff6.2 fun u hu => hb u ((hMemZIff u).2 ?_), hb _ ((hMemZIff _).2 (ad_mulVec_self _))⟩
      rw [ad_mul_vec_antisymm, mem_centralizer_iff6.1 ht u hu, neg_zero]
  obtain ⟨N₁, hN1Spec, hN1Spec2⟩ := h.map9.2
  have hRowSpan2 : PureShimura2.LinearGroup.SpannedByBounded (Submodule.span ℚ {matrixCentralizer t}) B := Submodule.span_le.2 (Set.singleton_subset_iff.2
    (Submodule.subset_span ⟨Submodule.mem_span_singleton_self _, t, rfl, h.fix_advice.2.1⟩))
  have hBotLe : ∀ X, PureShimura2.LinearGroup.SpannedByBounded (⊥ : RationalSubspace D.n) X := fun X => bot_le
  have sZ := ((hc _ B hRowSpan2).2 ⊥ (hBotLe B)).2
  have hBotSpec := ((hc Z _ sZ).2 ⊥ (hBotLe _)).2
  rw [← hSmallEq] at hBotSpec
  have hBallSpec : D.TorsionMatrixCompatibility (PureShimura2.GeometricPointStabilizers.hScaledBound D U t) y := ⟨hN.1, fun a ha b hb => by rw [hab a ha b hb]; exact zero_mem _,
    fun x hx => by rw [hy0 x hx]; exact zero_mem _⟩
  obtain ⟨N₂, hN₂, hN2Spec⟩ := (hc _ _ hBotSpec).1 y hBallSpec
  have hPQ : ∀ p ∈ PureShimura2.GeometricPointStabilizers.toFamily2 D U, ∀ q ∈ PureShimura2.GeometricPointStabilizers.hScaledBound D U t, p ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ q = 0 := by
    intro p hp q hq
    have hd : D.shiftDerivation (PureShimura2.GeometricPointStabilizers.toFamily2 D U) = PureShimura2.GeometricPointStabilizers.toFamily2 D U := ((minLie D (PureShimura2.GeometricPointStabilizers.toFamily2 D U) y).2 (PureShimura2.GeometricPointStabilizers.R.commutantSpan_preserves_flat hT)).2.1
    rw [← hd] at hp
    refine Submodule.span_induction (p := fun p _ => p ⬝ᵥ killingMatrix2 D.L ℚ *ᵥ q = 0) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨x, hx, x', hx', rfl⟩
      rw [killing_ad_mulVec_left, hcs x (hd ▸ hx) q (mem_extension_iff.1 hq).1, Matrix.mulVec_zero, dotProduct_zero, neg_zero]
    · simp
    · intro a b _ _ ha hb; rw [add_dotProduct, ha, hb, add_zero]
    · intro r a _ ha; rw [smul_dotProduct, ha, smul_zero]
  refine ⟨N₁ * N₂, ?_, denominator_bound_sup_orthogonal hPQ hN1Spec2 hN2Spec⟩
  have hq3 : 3 ≤ B + 2 := by have := hN1Spec2.1; omega
  have aux : ∀ k X : ℕ, X ≤ (B + 2) ^ k → X + 2 ≤ (B + 2) ^ (k + 1) := by
    intro k X hX
    have h1 : 1 ≤ (B + 2) ^ k := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]; nlinarith
  have s1 := aux c ((B + 2) ^ c) le_rfl
  have s2 : ((B + 2) ^ c + 2) ^ c ≤ (B + 2) ^ ((c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left s1 c
  have hAux := aux _ _ s2
  have hPowNestLe : (((B + 2) ^ c + 2) ^ c + 2) ^ c ≤ (B + 2) ^ (((c + 1) * c + 1) * c) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left hAux c
  calc N₁ * N₂ ≤ (B + 2) * (B + 2) ^ (((c + 1) * c + 1) * c) :=
        Nat.mul_le_mul (by omega) (hN₂.trans hPowNestLe)
    _ = (B + 2) ^ (((c + 1) * c + 1) * c + 1) := by rw [pow_succ, mul_comm]
end Gen

theorem GenerationFromBlock (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (scaleChain : PureShimura2.LinearGroup.BlockStatementFamily) : PrimeToPTorsionGeneration := by
  intro D
  obtain ⟨c, hc⟩ := scaleChain D
  refine ⟨((c + 1) * c + 1) * c + 1, fun y U t B h hFamily27 => ?_⟩
  have r := framework_extension_properties overflow_le_bucket_capacity minLie main_statement_of_component_inputs y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, exists_regular_element_in_sup main_statement_of_component_inputs y U t B h hFamily27⟩, denominator_bound_of_framework minLie main_statement_of_component_inputs c hc y U t B h, r.2.1, r.2.2⟩

theorem prime_to_p_generation_holds (overflow_le_bucket_capacity : F.SpecialLieStructure) (minLie : F.MinimalLieDomainProperties) (scaleChain : PureShimura2.LinearGroup.BlockStatementFamily) : PrimeToPTorsionGeneration := GenerationFromBlock overflow_le_bucket_capacity minLie (DiagonalTorsionFromInverse minLie) scaleChain

end PureShimura2.EffectiveLieBound
