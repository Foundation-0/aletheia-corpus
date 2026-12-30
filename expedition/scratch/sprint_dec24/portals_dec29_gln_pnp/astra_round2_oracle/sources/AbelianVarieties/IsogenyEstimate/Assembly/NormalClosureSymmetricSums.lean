import Mathlib
import AbelianVarieties.IsogenyEstimate.Assembly.AuxiliaryStatements
import AbelianVarieties.IsogenyEstimate.LegendreCurve.Frame
import AbelianVarieties.IsogenyEstimate.LegendreCurve.FieldMapOnPoints
import AbelianVarieties.IsogenyEstimate.Assembly.TorsionGaloisInvarianceOfAdditivity

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.F.DescentSymmetricSums

open IsogenyEstimate IsogenyEstimate.F Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K}

local notation "Kb" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem algClosure_isAlgebraic_rat : @Algebra.IsAlgebraic ℚ Kb _ _ DivisionRing.toRatAlgebra := by
  have h := Algebra.IsAlgebraic.trans ℚ K Kb
  convert h

theorem algClosure_isAlgClosure_rat : @IsAlgClosure ℚ Kb _ _ DivisionRing.toRatAlgebra _ := ⟨inferInstance, algClosure_isAlgebraic_rat⟩

theorem closure_normal (X : IntermediateField ℚ Kb) :
    Normal ℚ (IntermediateField.normalClosure ℚ X Kb) := by
  have := algClosure_isAlgClosure_rat (K := K)
  have hN : @Normal ℚ Kb _ _ DivisionRing.toRatAlgebra := IsAlgClosure.normal _ _
  exact normalClosure.normal ℚ X Kb

theorem closure_galois (X : IntermediateField ℚ Kb) :
    IsGalois ℚ (IntermediateField.normalClosure ℚ X Kb) := by
  have := algClosure_isAlgClosure_rat (K := K)
  have hS : @Algebra.IsSeparable ℚ Kb _ _ DivisionRing.toRatAlgebra := IsAlgClosure.separable _ _
  have := Algebra.isSeparable_tower_bot_of_isSeparable ℚ (IntermediateField.normalClosure ℚ X Kb) Kb
  have := closure_normal X
  exact IsGalois.mk

theorem adjoin_fd (S S' : Set Kb) (hS : S.Finite) (hS' : S'.Finite) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K Kb) ∪ S ∪ S')) := by
  have := algClosure_isAlgebraic_rat (K := K)
  have : Finite S := hS
  have : Finite S' := hS'
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_union]
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h1' : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S') :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K Kb))) := by
    have e : IntermediateField.adjoin ℚ (Set.range (algebraMap K Kb)) =
        (algebraMap K Kb).toRatAlgHom.fieldRange := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro _ ⟨a, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    rw [e]
    exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField _).toLinearEquiv
  infer_instance

theorem gen_mem (fr : Frame W) (T : Pt W) {x : Kb}
    (hx : x ∈ Set.range (algebraMap K Kb) ∪ Set.range fr.e ∪ {fr.s, fr.swapZeroOneFrame.s, fr.swapOneTwoFrame.s,
      xc (fr.pt T), yc (fr.pt T), xc (fr.swapZeroOneFrame.pt T), yc (fr.swapZeroOneFrame.pt T), xc (fr.swapOneTwoFrame.pt T),
      yc (fr.swapOneTwoFrame.pt T)}) : x ∈ FrameNormalClosure fr T :=
  IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin _ _ hx)

theorem torsionField_finiteDimensional (fr : Frame W) (T : Pt W) : FiniteDimensional ℚ (FrameNormalClosure fr T) := by
  have := adjoin_fd (Set.range fr.e) ({fr.s, fr.swapZeroOneFrame.s, fr.swapOneTwoFrame.s, xc (fr.pt T), yc (fr.pt T),
    xc (fr.swapZeroOneFrame.pt T), yc (fr.swapZeroOneFrame.pt T), xc (fr.swapOneTwoFrame.pt T), yc (fr.swapOneTwoFrame.pt T)} : Set Kb)
    (Set.finite_range _) (Set.toFinite _)
  unfold FrameNormalClosure
  infer_instance

theorem torsionField_numberField (fr : Frame W) (T : Pt W) : NumberField (FrameNormalClosure fr T) :=
  { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (FrameNormalClosure fr T)).injective
    to_finiteDimensional := torsionField_finiteDimensional fr T }

theorem torsionField_isGalois (fr : Frame W) (T : Pt W) : IsGalois ℚ (FrameNormalClosure fr T) := by
  unfold FrameNormalClosure
  exact closure_galois _

theorem root_mem (fr : Frame W) (y : Kb)
    (hy : y ∈ W.twoTorsionPolynomial.toPoly.rootSet Kb) : ∃ i, y = fr.e i := by
  have h := ((mem_rootSet).1 hy).2
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at h
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have hb4 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have hb6 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  obtain ⟨v2, v4, v6⟩ := IsogenyEstimate.C.LegendreFrameCoordinates.fr_coef fr
  rw [hb2, hb4, hb6, v2, v4, v6] at h
  have h3 : 4 * ((y - fr.e 0) * ((y - fr.e 1) * (y - fr.e 2))) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · norm_num at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact ⟨0, sub_eq_zero.1 h5⟩
  rcases mul_eq_zero.1 h5 with h6 | h6
  · exact ⟨1, sub_eq_zero.1 h6⟩
  · exact ⟨2, sub_eq_zero.1 h6⟩

theorem twoTorsionField_le_frameNormalClosure (fr : Frame W) (T : Pt W) (x : Kb) (hx : x ∈ TwoTorsionField W) : x ∈ FrameNormalClosure fr T := by
  let X := IntermediateField.adjoin ℚ (Set.range (algebraMap K Kb) ∪ Set.range fr.e ∪
    {fr.s, fr.swapZeroOneFrame.s, fr.swapOneTwoFrame.s, xc (fr.pt T), yc (fr.pt T), xc (fr.swapZeroOneFrame.pt T), yc (fr.swapZeroOneFrame.pt T),
      xc (fr.swapOneTwoFrame.pt T), yc (fr.swapOneTwoFrame.pt T)})
  let X' : IntermediateField K Kb := X.toSubfield.toIntermediateField
    (fun r => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨r, rfl⟩)))
  have h1 : ∀ y, y ∈ X → y ∈ X' := fun y h => h
  have h2 : ∀ y, y ∈ X' → y ∈ X := fun y h => h
  have hle : TwoTorsionField W ≤ X' := by
    unfold TwoTorsionField
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨i, rfl⟩ := root_mem fr y hy
    exact h1 _ (IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  exact IntermediateField.le_normalClosure X (h2 _ (hle hx))

theorem desc_pt [W.IsElliptic] (E : IntermediateField ℚ Kb) (fr' : Frame W) (T : Pt W)
    (hl : fr'.lam ∈ E) (hx : xc (fr'.pt T) ∈ E) (hy : yc (fr'.pt T) ∈ E) :
    ∃ TL : (Leg (⟨fr'.lam, hl⟩ : E)).toAffine.Point, addOrderOf TL = addOrderOf T ∧
      ((xc TL : E) : Kb) = xc (fr'.pt T) ∧ ((yc TL : E) : Kb) = yc (fr'.pt T) := by
  classical
  obtain ⟨_, hadd, hbij⟩ := IsogenyEstimate.C.frameMapsToLegendre_holds K W fr'
  have hord : addOrderOf (fr'.pt T) = addOrderOf T :=
    addOrderOf_injective (AddMonoidHom.mk' fr'.pt hadd) hbij.1 T
  obtain ⟨m, hm, hms⟩ := IsogenyEstimate.C.legendre_fieldMap_injective_addHom E Kb (algebraMap E Kb) ⟨fr'.lam, hl⟩
  rw [← hord]
  generalize fr'.pt T = P at hx hy ⊢
  cases P with
  | zero =>
    refine ⟨0, ?_, rfl, rfl⟩
    show addOrderOf (0 : (Leg (⟨fr'.lam, hl⟩ : E)).toAffine.Point) = addOrderOf (0 : (Leg fr'.lam).toAffine.Point)
    simp
  | some x y h =>
    have hW : (Leg (⟨fr'.lam, hl⟩ : E)).toAffine.map (algebraMap E Kb) = (Leg fr'.lam).toAffine := by
      ext <;> simp [Leg, a2]
    have h' : (Leg (⟨fr'.lam, hl⟩ : E)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
      refine ((Leg (⟨fr'.lam, hl⟩ : E)).toAffine.map_nonsingular (algebraMap E Kb).injective
        ⟨x, hx⟩ ⟨y, hy⟩).1 ?_
      rw [hW]
      exact h
    refine ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ h', ?_, rfl, rfl⟩
    obtain ⟨_, he⟩ := hms ⟨x, hx⟩ ⟨y, hy⟩ h'
    rw [← addOrderOf_injective m hm, he]
    rfl

end

end IsogenyEstimate.F.DescentSymmetricSums

namespace IsogenyEstimate.F

open IsogenyEstimate.F.DescentSymmetricSums

theorem torsionFieldDescent_holds : TorsionFieldDescent := by
  intro K _ _ W _ N T hS fr
  refine ⟨torsionField_numberField fr T, torsionField_isGalois fr T, fun x hx => twoTorsionField_le_frameNormalClosure fr T x hx, ?_⟩
  intro fr' hfr'
  have he : ∀ j, fr.e j ∈ FrameNormalClosure fr T := fun j => gen_mem fr T (Or.inl (Or.inr ⟨j, rfl⟩))
  have key : ∀ fr' : Frame W, (∀ j, fr'.e j ∈ FrameNormalClosure fr T) → xc (fr'.pt T) ∈ FrameNormalClosure fr T →
      yc (fr'.pt T) ∈ FrameNormalClosure fr T →
      ∃ (hl : fr'.lam ∈ FrameNormalClosure fr T) (TL : (Leg (⟨fr'.lam, hl⟩ : FrameNormalClosure fr T)).toAffine.Point),
        addOrderOf TL = N ∧ ((xc TL : FrameNormalClosure fr T) : AlgebraicClosure K) = xc (fr'.pt T) ∧
          ((yc TL : FrameNormalClosure fr T) : AlgebraicClosure K) = yc (fr'.pt T) := by
    intro fr' he' hx hy
    have hl : fr'.lam ∈ FrameNormalClosure fr T := div_mem (sub_mem (he' 2) (he' 0)) (sub_mem (he' 1) (he' 0))
    obtain ⟨TL, h1, h2, h3⟩ := desc_pt (FrameNormalClosure fr T) fr' T hl hx hy
    exact ⟨hl, TL, h1.trans hS.2.1, h2, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hfr'
  rcases hfr' with rfl | rfl | rfl
  · exact key _ he (gen_mem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (gen_mem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact key _ (fun j => he _) (gen_mem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (gen_mem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact key _ (fun j => he _)
      (gen_mem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      (gen_mem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))

theorem symmetricSumMemTwoTorsionField_holds : SymmetricSumMemTwoTorsionField := by
  intro K _ _ W _ N T hS fr n hn g hg
  have hadd : IsogenyEstimate.F.DivisionPolyDescent.PtAdd := fun K _ _ W _ fr => (IsogenyEstimate.C.frameMapsToLegendre_holds K W fr).2.1
  rw [← InfiniteGalois.fixedField_fixingSubgroup (TwoTorsionField W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have he : ∀ j, σ (fr.e j) = fr.e j := fun j => hσ _ (fr.e_mem j)
  have hgσ : g.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = g := by
    ext i
    rw [Polynomial.coeff_map]
    exact hσ _ (hg i)
  have key : ∀ a, σ (g.eval a) = g.eval (σ a) := fun a => by
    conv_rhs => rw [← hgσ]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := g) (σ : AlgebraicClosure K →+* AlgebraicClosure K) a).symm
  have e1 := AddEquiv.map_finsum_mem σ.toRingEquiv.toAddEquiv (fun Q => g.eval (xc Q))
    (IsogenyEstimate.F.DivisionPolyDescent.cstar_cn_finite hadd hS fr hn)
  change σ.toRingEquiv.toAddEquiv (∑ᶠ S ∈ Cstar fr.lam (fr.CyclicSubgroupTorsion N T n), g.eval (xc S)) = _
  rw [e1]
  apply finsum_mem_eq_of_bijOn (IsogenyEstimate.F.DivisionPolyDescent.conj σ (IsogenyEstimate.F.DivisionPolyDescent.fix_lam fr σ he))
    (IsogenyEstimate.F.DivisionPolyDescent.conj_bijOn_cstar hadd hS fr n σ he)
  intro Q _
  rw [IsogenyEstimate.F.DivisionPolyDescent.xc_conj_eq_map]
  exact key _

end IsogenyEstimate.F
