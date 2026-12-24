/- Reading edition
Studies Galois twisting on base-changed abelian varieties, showing conjugates of algebraic
point maps stay algebraic and that each is equivariant for Galois elements fixing a finite
set.
-/

import P.AdditionalResults.L.LargeLibraryUmbrellaBundle
import P.AdditionalResults.C.ComplexMatrixRealizability
import P.AdditionalResults.P.PeriodMapDoubleCommutant
import P.AdditionalResults.S.SpectrumCompositionAndPointStructure

namespace Hypotheses.GaloisDescent2

open AbelianVarietyArithmetic CategoryTheory AlgebraicGeometry Limits
open scoped TensorProduct
variable {K : ComplexSubfield} {A B : AbelianVariety3 K}

theorem galoisSpec_comp_structure (g : absoluteGaloisGroup K) :
    specMap2 (g.1 : AlgNumbers →+* AlgNumbers) ≫ specMap2 (algebraMap K AlgNumbers) = specMap2 (algebraMap K AlgNumbers) := by
  rw [PointMorphisms.specMap_comp, galois_comp_algebra_map]

noncomputable def hat (A : AbelianVariety3 K) (g : absoluteGaloisGroup K) :
    pullback A.X.hom (specMap2 (algebraMap K AlgNumbers)) ⟶ pullback A.X.hom (specMap2 (algebraMap K AlgNumbers)) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ specMap2 (g.1 : AlgNumbers →+* AlgNumbers)) (by
    rw [Category.assoc, galoisSpec_comp_structure, pullback.condition])

noncomputable def pointToPullback (P : GeometricPoint2 A) :
    Spec (.of AlgNumbers) ⟶ pullback A.X.hom (specMap2 (algebraMap K AlgNumbers)) :=
  pullback.lift P.schemeHom (𝟙 _) ((PointMorphisms.point_comp_structure_map P).trans (Category.id_comp _).symm)

theorem basePoint_smul_comp_hat (g : absoluteGaloisGroup K) (P : GeometricPoint2 A) :
    pointToPullback (g • P) ≫ hat A g = specMap2 (g.1 : AlgNumbers →+* AlgNumbers) ≫ pointToPullback P := by
  apply pullback.hom_ext
  · simp only [hat, pointToPullback, Category.assoc, pullback.lift_fst]
    rfl
  · simp only [hat, pointToPullback, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc,
      Category.id_comp, Category.comp_id]

theorem isAlgebraic_galois_conjugate {φ : GeometricPoint2 A →+ GeometricPoint2 B} (h : IsAlgebraicPointMap φ) (g : absoluteGaloisGroup K) :
    IsAlgebraicPointMap ((DistribSMul.toAddMonoidHom (GeometricPoint2 B) g).comp
      (φ.comp (DistribSMul.toAddMonoidHom (GeometricPoint2 A) g⁻¹))) := by
  obtain ⟨f, hf, h⟩ := h
  refine ⟨hat A g ≫ f, ?_, fun P s h₁ h₂ => ?_⟩
  · rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, galoisSpec_comp_structure]
  · obtain rfl : s = pointToPullback (g • g⁻¹ • P) := pullback.hom_ext
      (by rw [h₁, smul_inv_smul, pointToPullback, pullback.lift_fst]) (by rw [h₂, pointToPullback, pullback.lift_snd])
    rw [← Category.assoc, basePoint_smul_comp_hat, Category.assoc,
      ← h _ (pointToPullback (g⁻¹ • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)]
    rfl

theorem exists_affine_chart_finiteType {Ω : Type} [Field Ω] (B : AbelianVariety3 K) (m : Spec (.of Ω) ⟶ B.X.left) :
    ∃ (R : CommRingCat) (j : Spec R ⟶ B.X.left) (_ : IsOpenImmersion j) (a : R ⟶ .of Ω)
      (b : CommRingCat.of K ⟶ R), Spec.map a ≫ j = m ∧ Spec.map b = j ≫ B.X.hom ∧
        b.hom.FiniteType := by
  obtain ⟨x⟩ : Nonempty (Spec (.of Ω)) := inferInstance
  obtain ⟨R, j, _, hj, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (TopologicalSpace.Opens.mem_top (m x))
  have hr : Set.range m ⊆ Set.range j := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y x]
  obtain ⟨a, ha⟩ := Spec.map_surjective (IsOpenImmersion.lift j m hr)
  obtain ⟨b, hb⟩ := Spec.map_surjective (j ≫ B.X.hom)
  refine ⟨R, j, inferInstance, a, b, by rw [ha, IsOpenImmersion.lift_fac], hb, ?_⟩
  rw [← HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType), hb]
  infer_instance

theorem exists_finset_fixing_tensor_element {R : Type} [CommRing R] [Algebra K R] (c : R ⊗[K] AlgNumbers) : ∃ S : Finset AlgNumbers,
    ∀ σ : R ⊗[K] AlgNumbers →+* R ⊗[K] AlgNumbers, (∀ r : R, σ (r ⊗ₜ 1) = r ⊗ₜ 1) →
      (∀ z ∈ S, σ (1 ⊗ₜ z) = 1 ⊗ₜ z) → σ c = c := by
  classical
  induction c using TensorProduct.induction_on with
  | zero => exact ⟨∅, fun σ _ _ => map_zero σ⟩
  | tmul r z =>
    refine ⟨{z}, fun σ h h' => ?_⟩
    have : r ⊗ₜ[K] z = (r ⊗ₜ 1) * (1 ⊗ₜ z) := by simp
    rw [this, map_mul, h, h' z (by simp)]
  | add c d hc hd =>
    obtain ⟨S, hS⟩ := hc
    obtain ⟨T, hT⟩ := hd
    exact ⟨S ∪ T, fun σ h h' => by
      rw [map_add, hS σ h fun z hz => h' z (by simp [hz]), hT σ h fun z hz => h' z (by simp [hz])]⟩

theorem isIntegral_baseChange (A : AbelianVariety3 K) :
    IsIntegral (pullback A.X.hom (specMap2 (algebraMap K AlgNumbers))) :=
  have : IsLocallyNoetherian (pullback A.X.hom (specMap2 (algebraMap K AlgNumbers))) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.snd _ _)
  GeometricallyIntegral.isIntegral_of_subsingleton (pullback.snd _ _)

theorem exists_galois_equivariant_generic_point (A : AbelianVariety3 K) : ∃ (Ω : Type) (_ : Field Ω)
    (η : Spec (.of Ω) ⟶ pullback A.X.hom (specMap2 (algebraMap K AlgNumbers))) (_ : IsDominant η)
    (σ : absoluteGaloisGroup K → Ω →+* Ω), (∀ g, specMap2 (σ g) ≫ η = η ≫ hat A g) ∧
      ∀ x : Ω, ∃ S : Finset AlgNumbers, ∀ g : absoluteGaloisGroup K, (∀ z ∈ S, g.1 z = z) → σ g x = x := by
  classical
  obtain ⟨R, j, _, a, b, -, hb, -⟩ := exists_affine_chart_finiteType A (0 : GeometricPoint2 A).schemeHom
  let _ : Algebra K R := b.hom.toAlgebra
  have := isIntegral_baseChange A
  have : Nontrivial (R ⊗[K] AlgNumbers) := by
    have : Nontrivial R := a.hom.domain_nontrivial
    exact Algebra.TensorProduct.nontrivial_of_algebraMap_injective_of_flat_left K R AlgNumbers
      (algebraMap K AlgNumbers).injective
  let k : Spec (.of (R ⊗[K] AlgNumbers)) ⟶ pullback A.X.hom (specMap2 (algebraMap K AlgNumbers)) :=
    (pullbackSpecIso K R AlgNumbers).inv ≫ pullback.map _ _ _ _ j (𝟙 _) (𝟙 _)
      ((Category.comp_id _).trans hb) (by simp)
  have k1_2 : k ≫ pullback.fst _ _ = specMap2 Algebra.TensorProduct.includeLeftRingHom ≫ j := by
    rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullbackSpecIso_inv_fst]
  have k2 : k ≫ pullback.snd _ _ =
      specMap2 (Algebra.TensorProduct.includeRight (R := K) (A := R) (B := AlgNumbers)).toRingHom := by
    rw [Category.assoc, pullback.lift_snd, Category.comp_id, pullbackSpecIso_inv_snd]
    rfl
  have : IsOpenImmersion k := inferInstance
  have : IsDomain (R ⊗[K] AlgNumbers) :=
    (affine_isIntegral_iff (.of (R ⊗[K] AlgNumbers))).1 (isIntegral_of_isOpenImmersion k)
  have : IsDominant k := ⟨k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have inj := IsFractionRing.injective (R ⊗[K] AlgNumbers) (FractionRing (R ⊗[K] AlgNumbers))
  have : IsDominant (specMap2 (algebraMap (R ⊗[K] AlgNumbers) (FractionRing (R ⊗[K] AlgNumbers)))) :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).2
      (((RingHom.injective_iff_ker_eq_bot _).1 inj).trans_le bot_le)⟩
  let t : absoluteGaloisGroup K → R ⊗[K] AlgNumbers ≃+* R ⊗[K] AlgNumbers := fun g => (Algebra.TensorProduct.congr
    (AlgEquiv.refl (R := K) (A₁ := R))
      ({ g.1 with commutes' := fun z => g.2 z z.2 } : AlgNumbers ≃ₐ[K] AlgNumbers)).toRingEquiv
  have ht : ∀ g (r : R) (z : AlgNumbers), t g (r ⊗ₜ z) = r ⊗ₜ g.1 z := fun _ _ _ => rfl
  let σ : absoluteGaloisGroup K → FractionRing (R ⊗[K] AlgNumbers) →+* FractionRing (R ⊗[K] AlgNumbers) := fun g =>
    (IsFractionRing.ringEquivOfRingEquiv (t g) : FractionRing (R ⊗[K] AlgNumbers) ≃+* _).toRingHom
  have hσ : ∀ g c, σ g (algebraMap (R ⊗[K] AlgNumbers) _ c) = algebraMap (R ⊗[K] AlgNumbers) _ (t g c) :=
    fun g c => IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
  refine ⟨FractionRing (R ⊗[K] AlgNumbers), inferInstance, specMap2 (algebraMap _ _) ≫ k, inferInstance, σ,
    fun g => pullback.hom_ext ?_ ?_, fun x => ?_⟩
  · simp only [Category.assoc, hat, pullback.lift_fst, k1_2]
    simp only [← Category.assoc, PointMorphisms.specMap_comp]
    congr 2
    exact RingHom.ext fun r => (hσ g (r ⊗ₜ 1)).trans (by rw [ht, map_one]; rfl)
  · simp only [Category.assoc, hat, pullback.lift_snd, k2, reassoc_of% k2, PointMorphisms.specMap_comp]
    congr 1
    exact RingHom.ext fun z => hσ g (1 ⊗ₜ z)
  · obtain ⟨c, d, -, rfl⟩ := IsFractionRing.div_surjective (A := R ⊗[K] AlgNumbers) x
    obtain ⟨S, hS⟩ := exists_finset_fixing_tensor_element c
    obtain ⟨T, hT⟩ := exists_finset_fixing_tensor_element d
    refine ⟨S ∪ T, fun g hg => ?_⟩
    have e1 : ∀ r : R, t g (r ⊗ₜ 1) = r ⊗ₜ 1 := fun r => by rw [ht, map_one]
    have e2 : ∀ z ∈ S ∪ T, t g (1 ⊗ₜ z) = 1 ⊗ₜ z := fun z hz => by rw [ht, hg z hz]
    rw [map_div₀, hσ, hσ]
    exact congrArg₂ (fun u v => algebraMap _ _ u / algebraMap _ _ v)
      (hS (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))
      (hT (t g).toRingHom e1 fun z hz => e2 z (by simp [hz]))

theorem exists_finset_galois_equivariant {φ : GeometricPoint2 A →+ GeometricPoint2 B} (h : IsAlgebraicPointMap φ) : ∃ S : Finset AlgNumbers, ∀ g : absoluteGaloisGroup K,
    (∀ z ∈ S, g.1 z = z) → ∀ P, φ (g • P) = g • φ P := by
  classical
  obtain ⟨f, hf, h⟩ := h
  obtain ⟨Ω, _, η, _, σ, h1, h2⟩ := exists_galois_equivariant_generic_point A
  obtain ⟨R, j, _, a, b, ha, hb, hft⟩ := exists_affine_chart_finiteType B (η ≫ f)
  let _ : Algebra K R := b.hom.toAlgebra
  obtain ⟨T, hT⟩ := Algebra.FiniteType.out (R := K) (A := R) (self := hft)
  choose S hS using h2
  refine ⟨T.biUnion fun r => S (a r), fun g hg P => CoordinateFamily.ext ?_⟩
  have valuation_condition_algebraic_iff : (hat A g ≫ f) ≫ B.X.hom = f ≫ B.X.hom := by
    rw [Category.assoc, hf, hat, pullback.lift_snd_assoc, Category.assoc, galoisSpec_comp_structure]
  have e0 : b ≫ a ≫ CommRingCat.ofHom (σ g) = b ≫ a := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Category.assoc, hb, reassoc_of% ha]
    rw [reassoc_of% h1 g, ← Category.assoc (hat A g), valuation_condition_algebraic_iff]
  have e1 : a ≫ CommRingCat.ofHom (σ g) = a := by
    ext z
    have hz : z ∈ Algebra.adjoin K (T : Set R) := hT ▸ trivial
    show σ g (a z) = a z
    induction hz using Algebra.adjoin_induction with
    | mem y hy => exact hS _ g fun w hw => hg w (Finset.mem_biUnion.2 ⟨y, hy, hw⟩)
    | algebraMap y => exact congrArg (fun f : CommRingCat.of K ⟶ .of Ω => f y) e0
    | add y y' _ _ h h' => rw [map_add, map_add, h, h']
    | mul y y' _ _ h h' => rw [map_mul, map_mul, h, h']
  have := isIntegral_baseChange A
  have e2 : hat A g ≫ f = f := ext_of_isDominant_of_isSeparated B.X.hom valuation_condition_algebraic_iff η (by
    rw [← reassoc_of% h1 g, ← ha, ← Category.assoc, ← Spec.map_comp, e1])
  show _ = specMap2 (g.1 : AlgNumbers →+* AlgNumbers) ≫ (φ P).schemeHom
  rw [h P (pointToPullback P) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _),
    h _ (pointToPullback (g • P)) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _), ← Category.assoc,
    ← basePoint_smul_comp_hat, Category.assoc, e2]

end Hypotheses.GaloisDescent2
