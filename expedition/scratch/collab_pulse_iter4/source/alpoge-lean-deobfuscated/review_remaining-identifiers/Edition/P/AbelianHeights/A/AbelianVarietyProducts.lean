/- Reading edition
Constructs fiber products of abelian varieties, identifies their functor of points as
direct products, proves dimension additivity via torsion counts, verifies zero dimension
for the trivial variety, and preserves good reduction.
-/

import P.AbelianHeights.G.GoodReductionAbelianVarietyStatements
import P.AbelianHeights.T.TrivialNeronModelExample
import P.AdditionalResults.T.TorsionDescentBySpecialization
import P.AdditionalResults.A.AbelianVarietyTorsionTheorem

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Dual.AbelianVarietyProducts

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory NumberField MonObj

variable {K : Type} [Field K]

theorem geometricallyIntegral_tensor (A B : Over (Spec (.of K))) [IsProper A.hom] [GeometricallyIntegral A.hom]
    [IsProper B.hom] [GeometricallyIntegral B.hom] : GeometricallyIntegral (A ⊗ B).hom := by
  change GeometricallyIntegral (pullback.fst A.hom B.hom ≫ A.hom)
  refine ⟨fun L _ x Z p q h => ?_⟩
  have : IsIntegral (pullback A.hom x) := GeometricallyIntegral.geometrically_isIntegral (f := A.hom) x
    (pullback.fst A.hom x) (pullback.snd A.hom x) (IsPullback.of_hasPullback _ _)
  have : IsLocallyNoetherian (pullback A.hom x) := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd A.hom x)
  exact IsIntegral.of_isIso ((pullbackRightPullbackFstIso A.hom x (pullback.fst A.hom B.hom)).hom ≫ h.isoPullback.inv)

abbrev abelianProd (A B : AbelianVariety2 K) : AbelianVariety2 K where
  toOver := A.toOver ⊗ B.toOver
  grp := inferInstance
  proper := inferInstanceAs (IsProper (pullback.fst A.toOver.hom B.toOver.hom ≫ A.toOver.hom))
  integral := geometricallyIntegral_tensor _ _

def prodPointsEquiv (A B : AbelianVariety2 K) {R : Type} [CommRing R] (i : K →+* R) :
    (abelianProd A B).points2 i ≃+ A.points2 i × B.points2 i where
  toFun P := (Additive.ofMul (Additive.toMul P ≫ fst _ _), Additive.ofMul (Additive.toMul P ≫ snd _ _))
  invFun P := Additive.ofMul (lift (Additive.toMul P.1) (Additive.toMul P.2))
  left_inv P := congrArg Additive.ofMul (lift_comp_fst_snd (Additive.toMul P))
  right_inv P := Prod.ext (congrArg Additive.ofMul (lift_fst _ _)) (congrArg Additive.ofMul (lift_snd _ _))
  map_add' P Q := Prod.ext
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (fst _ _)))
    (congrArg Additive.ofMul (MonObj.mul_comp (Additive.toMul P) (Additive.toMul Q) (snd _ _)))

private theorem card_torsion_prod {G H₁ H₂ : Type} [AddCommGroup G] [AddCommGroup H₁] [AddCommGroup H₂]
    (e : G ≃+ H₁ × H₂) (n : ℕ) : Nat.card (nsmulAddMonoidHom (α := G) n).ker =
      Nat.card (nsmulAddMonoidHom (α := H₁) n).ker * Nat.card (nsmulAddMonoidHom (α := H₂) n).ker := by
  have mem : ∀ {H : Type} [AddCommGroup H] (y : H), y ∈ (nsmulAddMonoidHom (α := H) n).ker ↔ n • y = 0 :=
    fun y => by rw [AddMonoidHom.mem_ker, nsmulAddMonoidHom_apply]
  have key (x : G) : n • x = 0 ↔ n • e x = 0 := by rw [← map_nsmul, AddEquivClass.map_eq_zero_iff]
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun x => (⟨(e x).1, (mem _).2 (congrArg Prod.fst ((key x).1 ((mem _).1 x.2)))⟩,
        ⟨(e x).2, (mem _).2 (congrArg Prod.snd ((key x).1 ((mem _).1 x.2)))⟩)
      invFun := fun y => ⟨e.symm (y.1.1, y.2.1), (mem _).2 ((key _).2 (by
        rw [AddEquiv.apply_symm_apply]
        exact Prod.ext ((mem _).1 y.1.2) ((mem _).1 y.2.2)))⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => by ext <;> simp }

private def toBundledAbelian (A : AbelianVariety2 K) : AbelianVarietyArithmetic.AbelianVariety3 K := ⟨A.toOver, A.grp, A.proper, A.integral⟩

theorem dim_abelianProd {K : AbelianVarietyGalois.ComplexSubfield} (A B : AbelianVariety2 K) : (abelianProd A B).dim = A.dim + B.dim := by
  have T := Hypotheses.torsion_card_of_geometric_torsion Torsion5.geometric_divisibility_and_torsion
  let i := algebraMap K (AlgebraicClosure ℚ)
  have hA : Nat.card (nsmulAddMonoidHom (α := A.points2 i) 2).ker = 2 ^ (2 * A.dim) :=
    T K (toBundledAbelian A) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hB : Nat.card (nsmulAddMonoidHom (α := B.points2 i) 2).ker = 2 ^ (2 * B.dim) :=
    T K (toBundledAbelian B) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have hC : Nat.card (nsmulAddMonoidHom (α := (abelianProd A B).points2 i) 2).ker = 2 ^ (2 * (abelianProd A B).dim) :=
    T K (toBundledAbelian (abelianProd A B)) (AlgebraicClosure ℚ) i 2 two_ne_zero
  have e : 2 ^ (2 * (abelianProd A B).dim) = 2 ^ (2 * (A.dim + B.dim)) := by
    rw [← hC, card_torsion_prod (prodPointsEquiv A B i), hA, hB, ← pow_add, mul_add]
  have := Nat.pow_right_injective (le_refl 2) e
  omega

theorem good_reduction_abelianProd [NumberField K] {A B : AbelianVariety2 K} (hA : HasGoodReductionModel A)
    (hB : HasGoodReductionModel B) : HasGoodReductionModel (abelianProd A B) := by
  obtain ⟨modelA, hModelA⟩ := hA
  obtain ⟨modelB, pB⟩ := hB
  have := modelA.smooth
  have := modelB.smooth
  have := modelA.separated
  have := modelB.separated
  have := modelA.homQuasiCompact
  have := modelB.homQuasiCompact
  have hSquareA : A.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = modelA.generic2 ≫ modelA.hom :=
    modelA.isPullback.w.symm
  have hSquareB : B.toOver.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)) = modelB.generic2 ≫ modelB.hom :=
    modelB.isPullback.w.symm
  have s : IsPullback (pullback.snd A.toOver.hom B.toOver.hom ≫ modelB.generic2) (pullback.fst A.toOver.hom B.toOver.hom)
      modelB.hom (modelA.generic2 ≫ modelA.hom) := by
    have := (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom).flip.paste_horiz modelB.isPullback
    rwa [hSquareA] at this
  have top : IsPullback (pullback.map _ _ _ _ modelA.generic2 modelB.generic2 _ hSquareA hSquareB)
      (pullback.fst A.toOver.hom B.toOver.hom) (pullback.fst modelA.hom modelB.hom) modelA.generic2 :=
    IsPullback.of_right (by
      rw [show pullback.map _ _ _ _ modelA.generic2 modelB.generic2 _ hSquareA hSquareB ≫ pullback.snd modelA.hom modelB.hom =
        pullback.snd A.toOver.hom B.toOver.hom ≫ modelB.generic2 from pullback.lift_snd _ _ _]
      exact s) (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback modelA.hom modelB.hom).flip
  exact ⟨{ left := pullback modelA.hom modelB.hom
           hom := pullback.fst modelA.hom modelB.hom ≫ modelA.hom
           smooth := inferInstance
           separated := inferInstance
           homQuasiCompact := inferInstance
           generic2 := pullback.map _ _ _ _ modelA.generic2 modelB.generic2 _ hSquareA hSquareB
           isPullback := top.paste_vert modelA.isPullback }, inferInstanceAs (IsProper (pullback.fst modelA.hom modelB.hom ≫ modelA.hom))⟩

theorem dim_trivial_abelian : (Neron2.pointAbelianVariety K).dim = 0 := by
  change ((topologicalKrullDim (PrimeSpectrum K)).unbotD 0).toNat = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
  rfl

end AbelianVarietyProducts

open CategoryTheory AlgebraicGeometry NumberField in
theorem abelian_variety_products : AbelianVarietyProducts := fun K _ =>
  ⟨⟨Neron2.pointAbelianVariety K, AbelianVarietyProducts.dim_trivial_abelian, Neron2.pointSmoothModel K (𝓞 K),
    inferInstanceAs (IsProper (𝟙 (Spec (.of (𝓞 K)))))⟩,
    fun A B hA hB => ⟨AbelianVarietyProducts.abelianProd A B, AbelianVarietyProducts.dim_abelianProd A B, AbelianVarietyProducts.good_reduction_abelianProd hA hB⟩⟩

end ArithmeticCore.AbelianHeights2.Dual
