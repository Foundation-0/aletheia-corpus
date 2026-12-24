/- Reading edition
Combines dimension preservation and torsion injections under field equivalence to apply a
uniform torsion bound to number fields with bounded degree and geometric dimension.
-/

import P.Periods.R.RationalTorsionAndGaloisDescent

namespace PeriodLatticeRealization

open CategoryTheory AlgebraicGeometry AbelianVarietyGalois Limits

private theorem dim_le_of_krullDim_le {F : Type} [Field F] (A : AbelianVariety3 F) {g : ℕ} (hg : topologicalKrullDim A.X.left ≤ g) : dim A ≤ g := by
  unfold dim
  generalize topologicalKrullDim A.X.left = k at hg
  induction k using WithBot.recBotCoe with
  | bot => simp
  | coe k =>
    have : k ≤ (g : ℕ∞) := by exact_mod_cast hg
    simpa using ENat.toNat_le_of_le_natCast this

private theorem dim_baseChange_ringEquiv {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : AbelianVariety3 F) :
    dim (baseChange8 φ.toRingHom A) = dim A := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  have e : topologicalKrullDim (pullback A.X.hom (specMap2 φ.toRingHom) : Scheme) = topologicalKrullDim A.X.left :=
    IsHomeomorph.topologicalKrullDim_eq _
      (Scheme.homeoOfIso (asIso (pullback.fst A.X.hom (specMap2 φ.toRingHom)))).isHomeomorph
  exact congrArg (fun k : WithBot ℕ∞ => (k.unbotD 0).toNat) e

private theorem torsion_encard_le_of_injective {G H : Type} [AddCommGroup G] [AddCommGroup H] (f : G →+ H) (inj : Function.Injective f) :
    {P : G | IsOfFinAddOrder P}.encard ≤ {P : H | IsOfFinAddOrder P}.encard := by
  rw [← inj.encard_image]
  refine Set.encard_le_encard ?_
  rintro _ ⟨P, hP, rfl⟩
  exact AddMonoidHom.isOfFinAddOrder _ hP

private theorem torsion_encard_le_baseChange_of_epi {F K : Type} [Field F] [Field K] (j : F →+* K) [Epi (specMap2 j)] (A : AbelianVariety3 F) :
    {P : CoordinateFamily A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : CoordinateFamily (baseChange8 j A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  obtain ⟨u, -⟩ := exists_points_baseChange_equiv j A (RingHom.id K)
  refine le_trans (torsion_encard_le_of_injective
    (CoordinateFamily.map A (i := RingHom.id F) (i' := (RingHom.id K).comp j) j (RingHom.ext fun _ => rfl))
    fun P Q e => CoordinateFamily.ext ?_) (torsion_encard_le_of_injective u.toAddMonoidHom u.injective)
  have k : specMap2 j ≫ P.schemeHom = specMap2 j ≫ Q.schemeHom := congrArg CoordinateFamily.schemeHom e
  exact (cancel_epi _).1 k

private theorem torsion_encard_le_baseChange_ringEquiv {F K : Type} [Field F] [Field K] (φ : F ≃+* K) (A : AbelianVariety3 F) :
    {P : CoordinateFamily A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤
      {P : CoordinateFamily (baseChange8 φ.toRingHom A) (RingHom.id K) | IsOfFinAddOrder P}.encard := by
  have : IsIso (CommRingCat.ofHom φ.toRingHom) := φ.toCommRingCatIso.isIso_hom
  exact torsion_encard_le_baseChange_of_epi φ.toRingHom A

theorem TorsionCardinalityBound.torsion_encard_le2 {g d t : ℕ} (h : TorsionCardinalityBound g d t) (F : Type) [Field F] [NumberField F] (A : AbelianVariety3 F)
    (hd : Module.finrank ℚ F ≤ d) (hg : topologicalKrullDim A.X.left ≤ g) :
    {P : CoordinateFamily A (RingHom.id F) | IsOfFinAddOrder P}.encard ≤ t := by
  have := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨K, ⟨φ⟩⟩ : ∃ K : ComplexSubfield, Nonempty (F ≃ₐ[ℚ] K) :=
    ⟨(IsAlgClosed.lift : F →ₐ[ℚ] AlgNumbers).fieldRange, ⟨AlgEquiv.ofInjectiveField (IsAlgClosed.lift : F →ₐ[ℚ] AlgNumbers)⟩⟩
  have fin : FiniteDimensional ℚ K := φ.toLinearEquiv.finiteDimensional
  have : NumberField K := {}
  have hK : Module.finrank ℚ K ≤ d := φ.toLinearEquiv.finrank_eq.symm.trans_le hd
  exact (torsion_encard_le_baseChange_ringEquiv φ.toRingEquiv A).trans
    (h K _ hK ((dim_baseChange_ringEquiv φ.toRingEquiv A).trans_le (dim_le_of_krullDim_le A hg))).1

end PeriodLatticeRealization
