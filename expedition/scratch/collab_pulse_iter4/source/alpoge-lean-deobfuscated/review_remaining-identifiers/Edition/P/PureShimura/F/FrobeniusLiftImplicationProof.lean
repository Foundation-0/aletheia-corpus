/- Reading edition
Combines the bundled stabilizer, torsion, separability and theta comparison inputs to
prove that arithmetic forward steps yield rational Frobenius lifts for every scheme.
-/

import P.PureShimura.P.PadicCongruenceAndEigenweightAssembly
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformPowerFixingNumberField
import P.PureShimura.A.ArithmeticReductionStepStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Polynomial Datum2
open Transfer4 (RulePiece queryKey Eqv logT coordWeight)
open Top.RealRootApproximation
open Top (TriBits)
open LatticeModel (isAdmissibleTorusPoint isFixedTorusConjugate)
theorem frobenius_lift_implication_holds : frobeniusLiftImplication := by
  classical
  intro _ hOrthogonal hAux sep hTranslation fin good hPolyExists S ord D hData
  obtain ⟨k, instK, hOrderSpec⟩ := ord D hData
  haveI := instK
  obtain ⟨iteratedBound, hIteratedBoundPos, hIteratedBound⟩ := exists_uniform_power_fixing_field k
  refine ⟨iteratedBound * D.n.factorial, (S.C D).ζ 3, mul_pos hIteratedBoundPos (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf hPoint hAuxBound => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨pointIndex, hIn, hkx⟩ := (good D (S.C D)).2 x (isSpecialPoint_of_admissible D hPoint)
  haveI : FiniteDimensional ℚ pointIndex := hIn.2.1
  have hWellFormed := (S.C D).wf _ x x u hAuxBound
  rcases Nat.eq_zero_or_pos f with rfl | hAtZero3
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).GaloisCompatibleData (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x hPoint.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [act2], fun N _ i j => by simp⟩
    have hReflRelation : (S.C D).GaloisCompatibleData (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at hAuxBound; exact hAuxBound
    obtain ⟨hf1, -⟩ := fin D (S.C D) pointIndex x hIn M hM.1
    have cg := hf1 _ _ _ m1 hReflRelation
    obtain ⟨j, A, e⟩ := congr_cast_sub (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show queryKey (1 : SquareMatrix D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, hSepAux, sepPoly, hPc⟩ := sep D 𝔱 x hPoint
  obtain ⟨N, hOrderBound, hN⟩ := hOrderSpec 𝔱 x δ₀ hPoint hsep
  obtain ⟨-, -, hTranslateDelta, -⟩ := hTranslation D x hPoint.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (realMap_fixes_of_fixes_torus D hPoint.1.2.2 hsep.1.2.2)
  haveI : Finite (minpolyRootSet δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (minpolyRootSet δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : TriBits := k ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀) ⊔ pointIndex
  have hTauFixZeta : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer IsIntegralAutomorph ((S.C D).ζ 3)) hζ f
  have hTauRestrict : Invariant2 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : iteratedBound ∣ iteratedBound * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ iteratedBound * D.n.factorial).trans cf
    have h1 : Invariant2 k τ := by
      show Invariant2 k (v.σ ^ f); rw [hs, pow_mul]; exact (fixingSubgroup k).pow_mem (hIteratedBound v.σ) s
    have h2 : Invariant2 (IntermediateField.adjoin ℚ (minpolyRootSet δ₀)) τ := by
      show Invariant2 _ (v.σ ^ f); rw [hs', pow_mul]; exact (fixingSubgroup _).pow_mem (factorial_pow_fixes_root_field δ₀ v.σ) s'
    exact fixedBy_iff_le_fixedField.2 (sup_le (sup_le (fixedBy_iff_le_fixedField.1 h1) (fixedBy_iff_le_fixedField.1 h2)) (fixedBy_iff_le_fixedField.1 (hkx τ u hTauFixZeta hAuxBound)))
  let mk : IsIntegralAutomorph → ℕ → SquareMatrix D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).GaloisCompatibleData σ x x w then h.choose else 1
  have hMkRelation : ∀ σ, Invariant2 k' σ → (S.C D).GaloisCompatibleData σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact hAuxBound
    · have ex := (hOrthogonal D (S.C D) pointIndex x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have hMkRelationOrOne : ∀ σ, (S.C D).GaloisCompatibleData σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact hAuxBound
    · by_cases ex : ∃ w, (S.C D).GaloisCompatibleData σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have hMkTau : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => signOfUnit (Complex.I * eval b sepPoly)
  obtain ⟨P, hPb, hPe⟩ := hPolyExists D.n N δ₀ wt k' mk hOrderBound hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (minpolyRootSet δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀))
        (IntermediateField.subset_adjoin ℚ (minpolyRootSet δ₀) hb)), hTranslateDelta b hb, abs_signOfUnit_le_one _, by
      obtain ⟨z, hz, hzb⟩ := exists_eigenvector_of_root δ₀ hb
      show signOfUnit (Complex.I * eval b⁻¹ sepPoly) = -signOfUnit (Complex.I * eval b sepPoly)
      rw [inv_eq_conj_of_norm_one (hTranslateDelta b hb)]; exact (ad_eigen_weight_of_polynomial D hPoint.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, hFiniteAux, hE⟩ := fin D (S.C D) pointIndex x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (hMkRelation _ ((fixingSubgroup k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (hMkRelation σ' hσ') (hMkRelation σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (hMkRelation σ hσ)).2.2.2.1 M' M hM hd, E, hFiniteAux, fun σ hσ => ?_⟩
      rcases hMkRelationOrOne σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : Invariant2 k' w.σ := hw.perm_apply_eq_of_fixes_torsion
      obtain ⟨ψ, hψ, hPsiAux, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (hMkRelation _ hfw)
      obtain ⟨P', hP'⟩ := hSepAux ψ hψ
      obtain ⟨-, -, hTranslatePsi, -⟩ := hTranslation D x hPoint.1.1 ψ hψ.1.1 hψ.2.1 (realMap_fixes_of_fixes_torus D hPoint.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ hPsiAux M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := exists_eigenvector_of_root δ₀ hb
      obtain ⟨e1, e2⟩ := aeval_eigen_and_root hP' hz hzb
      exact ⟨hTranslatePsi _ e2, hψs z _ _ hz (ad_eigen_weight_of_polynomial D hPoint.1.1 hPc hz hzb).1 e1⟩)
    p f v τ hTauRestrict (isFrobeniusLike_pow v hAtZero3)
  rw [hMkTau] at hPe
  have hom := ad_equivariance_of_congruences hp D.L hPe fun M M0 a => (hWellFormed.2.2.2.2 M M0 a).1
  have det := det_aeval_ne_zero δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', hScale, a', ha'⟩ := exists_integral_multiple7 a
    have mt : matrixCentralizer a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := fixes_int_vector_of_congruences hp hPe a' fun M i M0 => hAux D (S.C D) τ x u hAuxBound a' (ad_kills_torus D hPoint mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hScale.ne') this
  obtain ⟨iso, -⟩ := hTranslation D x hPoint.1.1 _ hom det (realMap_fixes_of_fixes_torus D hPoint.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine isIntegral_aeval_of_roots δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp
end PureShimura2.hasTranslationInvariantSize
