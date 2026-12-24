/- Reading edition
Develops scheme-theoretic facts about complex points, injectivity and epimorphy of
spectrum maps, Galois descent of points, gluing over covers, and builds invertible
translation morphisms by points on base changes.
-/

import P.AdditionalResults.N.NineteenModuleImportBundle
import P.AdditionalResults.A.AlgebraicPointMapPredicates
import P.AdditionalResults.C.CombinationTensorBaseChange
import P.AdditionalResults.C.CountableFieldEmbeddingLemmas
import P.AdditionalResults.C.CountableAlgClosedAmalgamation
import P.AdditionalResults.E.ExponentialTransferStatement
import P.AdditionalResults.E.ExponentialTransferProof
import P.AdditionalResults.B.BaseChangeMorphismTransport
import P.AdditionalResults.B.BaseChangeAndAlgebraicMatrices
import P.AdditionalResults.C.CountableCoverOfGaloisStabilizers
import P.AdditionalResults.P.PointBaseChangeAndTorsionLifting
import P.AdditionalResults.C.ComplexAndTorsionUniformizationData
import P.AdditionalResults.F.FiniteFieldDataForGeometricPoints
import P.AdditionalResults.C.ComplexEmbeddingsAndFixedElements

open AbelianVarietyArithmetic Hypotheses ThetaArithmetic.T Transcendence.K Torsion5 Jacobian2 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace diagonalEqualizer.stepFiber

variable {K F M M' : ComplexSubfield} {A : AbelianVariety3 K} {B : AbelianVariety3 F} {e : AlgNumbers →+* ℂ} {ε : ℚ → AlgNumbers} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ KernelTestBounds A e}
  {j' : V (Fin g') →+ KernelTestBounds B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : RatCharSpace (Fin g) →+ Hypotheses.GeometricPoint2 A} {π' : RatCharSpace (Fin g') →+ Hypotheses.GeometricPoint2 B}
section
open Limits GeometricBaseChange MonObj

theorem exists_ringHom_of_mem_open_range {Z : Scheme.{0}} (y : Spec (.of ℂ) ⟶ Z) {R : CommRingCat.{0}} (θ : Spec R ⟶ Z)
    [IsOpenImmersion θ] (h : y (IsLocalRing.closedPoint ℂ) ∈ Set.range θ) :
    ∃ w : R →+* ℂ, y = specMap2 w ≫ θ := by
  obtain ⟨w, hw⟩ := Spec.map_surjective (IsOpenImmersion.lift θ y (by
    rintro _ ⟨x, rfl⟩
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]))
  exact ⟨w.hom, by rw [specMap2, CommRingCat.ofHom_hom, hw]; exact (IsOpenImmersion.lift_fac _ _ _).symm⟩

theorem specMap_injective3 {R S : Type} [CommRing R] [CommRing S] {a b : R →+* S} (h : specMap2 a = specMap2 b) :
    a = b := congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem specMap_epi_of_field {L : Type} [Field L] (i : L →+* ℂ) : Epi (specMap2 i) := by
  have : Flat (specMap2 i) := by
    rw [HasRingHomProperty.Spec_iff (P := @Flat)]
    let _ := i.toAlgebra
    exact (inferInstance : Module.Flat L ℂ)
  have : Surjective (specMap2 i) := ⟨fun x => ⟨IsLocalRing.closedPoint ℂ, Subsingleton.elim _ _⟩⟩
  exact Flat.epi_of_flat_of_surjective _

theorem exists_descent_of_aut_invariant {Z : Scheme.{0}} {L : Type} [Field L] (i : L →+* ℂ) (y : Spec (.of ℂ) ⟶ Z)
    (h : ∀ σ : RingAut ℂ, (∀ z, σ (i z) = i z) → specMap2 (σ : ℂ →+* ℂ) ≫ y = y) :
    ∃ y₀ : Spec (.of L) ⟶ Z, specMap2 i ≫ y₀ = y := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := y (IsLocalRing.closedPoint ℂ)) trivial
  obtain ⟨w, rfl⟩ := exists_ringHom_of_mem_open_range y θ hy
  have m : ∀ r, w r ∈ i.fieldRange := fun r => by
    simpa using mem_base_of_galois_fixed 1 i.fieldRange (x := w r) fun σ hσ => by
      have := h σ fun z => hσ _ ⟨z, rfl⟩
      rw [← Category.assoc, cancel_mono, PointMorphisms.specMap_comp] at this
      exact RingHom.congr_fun (specMap_injective3 this) r
  refine ⟨specMap2 ((i.rangeRestrictFieldEquiv.symm : _ →+* L).comp (w.codRestrict _ m)) ≫ θ, ?_⟩
  rw [← Category.assoc, PointMorphisms.specMap_comp]
  exact congrArg (specMap2 · ≫ θ) (RingHom.ext fun r =>
    congrArg Subtype.val (i.rangeRestrictFieldEquiv.apply_symm_apply ⟨_, m r⟩))

theorem exists_generic_complex_point {W : Scheme.{0}} [IsIntegral W] (t : W ⟶ Spec (.of AlgNumbers)) [LocallyOfFiniteType t]
    (e : AlgNumbers →+* ℂ) : ∃ i : W.functionField →+* ℂ,
      (specMap2 i ≫ W.fromSpecStalk _) ≫ t = specMap2 e ∧ IsDominant (specMap2 i ≫ W.fromSpecStalk _) ∧
      ∀ ξ : Spec (.of ℂ) ⟶ W, IsDominant ξ →
        ∃ σ : RingAut ℂ, specMap2 (σ : ℂ →+* ℂ) ≫ specMap2 i ≫ W.fromSpecStalk _ = ξ := by
  have := countable_algebraic_numbers
  have : Countable W.functionField := by
    obtain ⟨_, ⟨U, hU, rfl⟩, x, -⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (genericPoint W)) isOpen_univ
    have : Nonempty U := ⟨⟨_, x⟩⟩
    have := functionField_isFractionRing_of_isAffineOpen W U hU
    have k := t.finiteType_appLE (U := ⊤) (isAffineOpen_top _) hU le_top
    have : Countable Γ(Spec (.of AlgNumbers), ⊤) :=
      (Scheme.ΓSpecIso (.of AlgNumbers)).commRingCatIsoToRingEquiv.injective.countable
    let _ := (t.appLE ⊤ U le_top).hom.toAlgebra
    obtain ⟨n, p, hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 k
    have : Countable (MvPolynomial (Fin n) Γ(Spec (.of AlgNumbers), ⊤)) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp [Cardinal.natCast_lt_aleph0.le]))
    have := hp.countable
    exact Function.Surjective.countable (f := fun q : Γ(W, U) × Γ(W, U) =>
      algebraMap _ W.functionField q.1 / algebraMap _ _ q.2) fun z =>
        let ⟨a, b, _, c⟩ := IsFractionRing.div_surjective (A := Γ(W, U)) z; ⟨(a, b), c⟩
  obtain ⟨a, ha⟩ := Spec.map_surjective (W.fromSpecStalk (genericPoint W) ≫ t)
  obtain ⟨L, _, _, e', f, r, h1, h2, h3⟩ := exists_countable_algClosed_intermediate e
    ((algebraMap W.functionField (AlgebraicClosure W.functionField)).comp a.hom)
    (Set.countable_range (algebraMap W.functionField (AlgebraicClosure W.functionField)))
  let i₀ : W.functionField →+* L := (f.rangeRestrictFieldEquiv.symm : f.fieldRange →+* L).comp
    ((algebraMap _ _).codRestrict _ fun z => h3 ⟨z, rfl⟩)
  have hfApply2 : ∀ z, f (i₀ z) = algebraMap _ _ z := fun z =>
    congrArg Subtype.val (f.rangeRestrictFieldEquiv.apply_symm_apply _)
  clear_value i₀
  refine ⟨r.comp i₀, ?_, ⟨?_⟩, fun ξ hξ => ?_⟩
  · have : (r.comp i₀).comp a.hom = e := h2 ▸ RingHom.ext fun z =>
      congrArg r (f.injective ((hfApply2 _).trans (RingHom.congr_fun h1 z).symm))
    rw [Category.assoc, ← ha, ← this]
    exact PointMorphisms.specMap_comp (r.comp i₀) a.hom
  · refine Dense.mono (s₁ := {genericPoint W}) ?_ (dense_iff_closure_eq.2 (genericPoint_closure W))
    rintro _ rfl
    refine ⟨IsLocalRing.closedPoint ℂ, ?_⟩
    exact (Scheme.Hom.comp_apply _ _ _).trans ((congrArg _ (Subsingleton.elim
      (α := PrimeSpectrum W.functionField) _ _)).trans Scheme.fromSpecStalk_closedPoint)
  · have q : ξ (IsLocalRing.closedPoint ℂ) = genericPoint W := IsGenericPoint.eq
      ((hξ.denseRange.mono (by
        rintro _ ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        rfl)).closure_eq) (genericPoint_spec W)
    obtain ⟨b, hb⟩ : ∃ b : W.presheaf.stalk (genericPoint W) ⟶ .of ℂ,
        Spec.map b ≫ W.fromSpecStalk _ = ξ :=
      q ▸ ⟨_, Scheme.Spec_stalkClosedPointTo_fromSpecStalk ξ⟩
    obtain ⟨σ, hσ⟩ := exists_complex_aut_of_embeddings (L := W.functionField) (r.comp i₀) b.hom
    refine ⟨σ, ?_⟩
    rw [← Category.assoc, PointMorphisms.specMap_comp, ← hb]
    exact congrArg (specMap2 · ≫ _) (RingHom.ext (g := b.hom) hσ)

theorem exists_glued_morphism_of_dominant {W Z S T : Scheme.{0}} [AlgebraicGeometry.IsReduced W] (C : W.OpenCover)
    (ρ : ∀ i, C.X i ⟶ Z) {p : Z ⟶ S} [AlgebraicGeometry.IsSeparated p] {q : W ⟶ S}
    (w : ∀ i, ρ i ≫ p = C.f i ≫ q) {ξ : T ⟶ W} [IsDominant ξ] {y : T ⟶ Z} (ζ : ∀ i, T ⟶ C.X i)
    (hzMem14 : ∀ i, ζ i ≫ C.f i = ξ) (hMulVec8 : ∀ i, ζ i ≫ ρ i = y) :
    ∃ G : W ⟶ Z, G ≫ p = q ∧ ∀ i, C.f i ≫ G = ρ i := by
  have hGlueIota := C.ι_glueMorphisms ρ fun P P' => by
    have := isReduced_of_isOpenImmersion (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    have e := (hzMem14 P).trans (hzMem14 P').symm
    have : IsDominant (pullback.lift _ _ e ≫ pullback.fst (C.f P) (C.f P') ≫ C.f P) := by
      rwa [pullback.lift_fst_assoc, hzMem14]
    have := IsDominant.of_comp_of_isOpenImmersion (pullback.lift _ _ e)
      (pullback.fst (C.f P) (C.f P') ≫ C.f P)
    refine ext_of_isDominant_of_isSeparated p ?_ (pullback.lift _ _ e) ?_
    · rw [Category.assoc, Category.assoc, w, w, pullback.condition_assoc]
    · rw [pullback.lift_fst_assoc, pullback.lift_snd_assoc, hMulVec8, hMulVec8]
  exact ⟨_, C.hom_ext _ _ fun P => by rw [reassoc_of% hGlueIota P, w], hGlueIota⟩

def constantLift {T : Scheme.{0}} (t : T ⟶ Spec (.of AlgNumbers)) (P : Hypotheses.GeometricPoint2 A) :
    Over.mk (t ≫ specMap2 (algebraMap K AlgNumbers)) ⟶ A.X :=
  (Over.homMk t rfl : _ ⟶ spec (algebraMap K AlgNumbers)) ≫ P.hom

theorem comp_mul_constantLift_eq_add {T : Scheme.{0}} {t : T ⟶ Spec (.of AlgNumbers)} {R : Type} [CommRing R] {c : AlgNumbers →+* R}
    {s : Spec (.of R) ⟶ T} (hs : s ≫ t = specMap2 c) {a} (ha : c.comp (algebraMap K AlgNumbers) = a)
    (x : Over.mk (t ≫ specMap2 (algebraMap K AlgNumbers)) ⟶ A.X) {Q : CoordinateFamily A a} (h : s ≫ x.left = Q.schemeHom)
    (P : Hypotheses.GeometricPoint2 A) : s ≫ (x * constantLift t P).left = (Q + CoordinateFamily.map A c ha P).schemeHom := by
  have := MonObj.comp_mul (overHomOfComp t ha s hs) x (constantLift t P)
  rw [show overHomOfComp t ha s hs ≫ x = Q.hom from Over.OverMorphism.ext h,
    show overHomOfComp t ha s hs ≫ constantLift t P = (CoordinateFamily.map A c ha P).hom from Over.OverMorphism.ext
      ((Category.assoc s t P.schemeHom).symm.trans (congrArg (· ≫ P.schemeHom) hs))] at this
  exact congrArg CommaMorphism.left this

theorem map_id_eq_self (P : Hypotheses.GeometricPoint2 A) : CoordinateFamily.map A (RingHom.id AlgNumbers) (id_comp_algebra_map K) P = P :=
  CoordinateFamily.ext ((congrArg (· ≫ P.schemeHom) (specMap_id2 AlgNumbers)).trans (Category.id_comp _))

def translationMap (P : Hypotheses.GeometricPoint2 A) : baseChangedScheme A ⟶ baseChangedScheme A :=
  pullback.lift ((Over.homMk (pullback.fst _ _) pullback.condition * constantLift (pullback.snd _ _) P :
    Over.mk (_ ≫ _) ⟶ A.X).left) (pullback.snd _ _) (Over.w _)

@[reassoc] theorem translationMap_snd (P : Hypotheses.GeometricPoint2 A) : translationMap P ≫ pullback.snd _ _ = pullback.snd _ _ :=
  pullback.lift_snd _ _ _

@[reassoc] theorem filteredWindow_translationMap {R : Type} [CommRing R] {c : AlgNumbers →+* R} {a}
    (ha : c.comp (algebraMap K AlgNumbers) = a) (Q : CoordinateFamily A a) (P : Hypotheses.GeometricPoint2 A) :
    pointToPullback c ha Q ≫ translationMap P = pointToPullback c ha (Q + CoordinateFamily.map A c ha P) := pullback.hom_ext
  (by rw [Category.assoc, translationMap, pullback.lift_fst, point_lift_fst]
      exact comp_mul_constantLift_eq_add (point_lift_snd _ _ _) ha _ (point_lift_fst _ _ _) P)
  (by rw [Category.assoc, translationMap_snd, point_lift_snd, point_lift_snd])

theorem translationMap_comp_of_add_eq_zero {P Q : Hypotheses.GeometricPoint2 A} (h : P + Q = 0) : translationMap P ≫ translationMap Q = 𝟙 _ := pullback.hom_ext
  (ext_of_points (by simp only [Category.assoc, pullback.condition, translationMap_snd_assoc, Category.id_comp])
    fun R => by
      rw [Category.assoc, filteredWindow_translationMap_assoc, filteredWindow_translationMap_assoc, add_assoc, ← map_add, h, map_zero, add_zero,
        Category.id_comp])
  (by rw [Category.assoc, translationMap_snd, translationMap_snd, Category.id_comp])

instance (P : Hypotheses.GeometricPoint2 A) : IsIso (translationMap P) :=
  ⟨translationMap (-P), translationMap_comp_of_add_eq_zero (add_neg_cancel P), translationMap_comp_of_add_eq_zero (neg_add_cancel P)⟩

theorem exists_point_of_section {R : Type} [CommRing R] {c : AlgNumbers →+* R} {a} (ha : c.comp (algebraMap K AlgNumbers) = a)
    {s : Spec (.of R) ⟶ baseChangedScheme A} (hs : s ≫ pullback.snd _ _ = specMap2 c) : ∃ Q, s = pointToPullback c ha Q :=
  ⟨pointOfSpecMap (s ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, reassoc_of% hs, PointMorphisms.specMap_comp, ha]),
    pullback.hom_ext (by rw [point_lift_fst]; rfl) (by rw [point_lift_snd, hs])⟩

theorem exists_hom_of_galois_equivariant (f : KernelTestBounds A e →+ KernelTestBounds B e) (h : ∀ (σ : RingAut ℂ) (k : ∀ z, σ (e z) = e z) Q,
    f (conjugateMap A (fun z _ => k z) Q) = conjugateMap B (fun z _ => k z) (f Q)) :
    ∃ φ : Hypotheses.GeometricPoint2 A →+ Hypotheses.GeometricPoint2 B, IsAlgebraicPointMap φ ∧ ∀ P, CoordinateFamily.map B e rfl (φ P) = f (CoordinateFamily.map A e rfl P) := by
  have := specMap_epi_of_field e
  choose φ hφ using fun P : Hypotheses.GeometricPoint2 A => show ∃ R, CoordinateFamily.map B e rfl R = f (CoordinateFamily.map A e rfl P) by
    obtain ⟨y, hy⟩ := exists_descent_of_aut_invariant e (f (CoordinateFamily.map A e rfl P)).schemeHom fun σ k => congrArg CoordinateFamily.schemeHom
      ((h σ k _).symm.trans (congrArg f (FixingAutomorphisms.map_map_of_comp_eq2 (RingHom.ext k) _ _ rfl P)))
    exact ⟨pointOfSpecMap y (by rw [← cancel_epi (specMap2 e), reassoc_of% hy, PointMorphisms.point_comp_structure_map, PointMorphisms.specMap_comp]),
      CoordinateFamily.ext hy⟩
  let φ' := AddMonoidHom.mk' φ fun P Q => map_injective_of_field B e rfl (by simp only [hφ, map_add])
  refine ⟨φ', ?_, hφ⟩
  obtain ⟨i, hfApply2, hGenericPoint, hPointLift⟩ := exists_generic_complex_point (pullback.snd _ _ : baseChangedScheme A ⟶ _) e
  obtain ⟨Q, hQ⟩ := exists_point_of_section rfl hfApply2
  have mv : ∀ (σ : RingAut ℂ) R, specMap2 (σ : ℂ →+* ℂ) ≫ pointToPullback e rfl Q = pointToPullback e rfl R →
      specMap2 (σ : ℂ →+* ℂ) ≫ (f Q).schemeHom = (f R).schemeHom := fun σ R c => by
    have k := congrArg (· ≫ pullback.snd _ _) c
    have k' := congrArg (· ≫ pullback.fst _ _) c
    simp only [Category.assoc, point_lift_snd, point_lift_fst, PointMorphisms.specMap_comp] at k k'
    exact congrArg CoordinateFamily.schemeHom ((h σ (RingHom.congr_fun (specMap_injective3 k)) Q).symm.trans (congrArg f (CoordinateFamily.ext k')))
  obtain ⟨y, hy⟩ := exists_descent_of_aut_invariant i (f Q).schemeHom fun σ k => mv σ Q (by
    rw [← hQ, ← Category.assoc, PointMorphisms.specMap_comp, RingHom.ext (f := RingHom.comp _ i) k])
  have := specMap_epi_of_field i
  obtain ⟨U, hU, ρ, r1, r2⟩ := spread_out_of_isGermInjective'
    ((pullback.snd _ _ : baseChangedScheme A ⟶ _) ≫ specMap2 (algebraMap F AlgNumbers)) B.X.hom (x := genericPoint _) y
    ((cancel_epi (specMap2 i)).1 ((Category.assoc _ _ _).symm.trans (by
      rw [hy, PointMorphisms.point_comp_structure_map, ← PointMorphisms.specMap_comp, ← hfApply2, Category.assoc, Category.assoc])))
  obtain ⟨ξ, n1, hXiSpec⟩ : ∃ ξ : Spec (.of ℂ) ⟶ U, ξ ≫ U.ι = pointToPullback e rfl Q ∧ ξ ≫ ρ = (f Q).schemeHom :=
    ⟨specMap2 i ≫ U.fromSpecStalkOfMem _ hU, by
      rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]; exact hQ, by
      rw [Category.assoc, ← r1]; exact hy⟩
  rw [hQ] at hGenericPoint hPointLift
  let t := U.ι ≫ (pullback.snd _ _ : baseChangedScheme A ⟶ _)
  let r : Over.mk (t ≫ specMap2 (algebraMap F AlgNumbers)) ⟶ B.X :=
    Over.homMk ρ (r2.trans (Category.assoc _ _ _).symm)
  have : JacobsonSpace U := LocallyOfFiniteType.jacobsonSpace t
  have : JacobsonSpace (baseChangedScheme A) := LocallyOfFiniteType.jacobsonSpace (pullback.snd _ _ : baseChangedScheme A ⟶ _)
  obtain ⟨x₀, -, c₀⟩ := nonempty_inter_closedPoints (X := U) (Z := Set.univ) ⟨⟨_, hU⟩, trivial⟩
    isClosed_univ.isLocallyClosed
  obtain ⟨s, hs⟩ : ∃ s, s ≫ t = specMap2 (RingHom.id AlgNumbers) :=
    ⟨_, (pointOfClosedPoint_comp t x₀ c₀).trans (specMap_id2 AlgNumbers).symm⟩
  obtain ⟨P₀, h₀⟩ := exists_point_of_section (id_comp_algebra_map K) ((Category.assoc _ _ _).trans hs)
  have st : ∀ P, s ≫ U.ι ≫ translationMap (P - P₀) = pointToPullback _ (id_comp_algebra_map K) P := fun P => by
    rw [reassoc_of% h₀, filteredWindow_translationMap, map_id_eq_self, add_sub_cancel]
  let R₀ : Hypotheses.GeometricPoint2 B := pointOfHom (overHomOfComp t (id_comp_algebra_map F) s hs ≫ r)
  let C : (baseChangedScheme A).OpenCover := Scheme.Cover.mkOfCovers (Hypotheses.GeometricPoint2 A) (fun _ => U)
    (fun P => U.ι ≫ translationMap (P - P₀)) (fun x => by
      by_contra c
      obtain ⟨z, hzMem14, hMulVec8⟩ := nonempty_inter_closedPoints
        (Z := (⋃ P, Set.range (U.ι ≫ translationMap (P - P₀)))ᶜ) ⟨x, by simpa using c⟩
        (isOpen_iUnion fun P => IsOpenImmersion.isOpen_range _).isClosed_compl.isLocallyClosed
      obtain ⟨P, hP⟩ := exists_point_of_section (id_comp_algebra_map K)
        ((pointOfClosedPoint_comp (pullback.snd _ _ : baseChangedScheme A ⟶ _) z hMulVec8).trans (specMap_id2 AlgNumbers).symm)
      refine hzMem14 (Set.mem_iUnion.2 ⟨P, s (IsLocalRing.closedPoint AlgNumbers), ?_⟩)
      refine (Scheme.Hom.comp_apply _ _ _).symm.trans ?_
      rw [st, ← hP]
      exact pointOfClosedPoint_apply ..) fun _ => inferInstance
  choose ζ hzMem14 hMulVec8 using fun P : Hypotheses.GeometricPoint2 A => show ∃ ζ : Spec (.of ℂ) ⟶ U,
      ζ ≫ U.ι ≫ translationMap (P - P₀) = pointToPullback e rfl Q ∧ ζ ≫ (r * constantLift t (φ P - R₀)).left =
        (f Q + f (CoordinateFamily.map A e rfl P₀) - CoordinateFamily.map B e rfl R₀).schemeHom by
    obtain ⟨σ, hσ⟩ := hPointLift (pointToPullback e rfl Q ≫ translationMap (P₀ - P)) inferInstance
    refine ⟨specMap2 (σ : ℂ →+* ℂ) ≫ ξ, by
      rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, translationMap_comp_of_add_eq_zero (by abel), Category.comp_id], ?_⟩
    rw [filteredWindow_translationMap] at hσ
    refine (comp_mul_constantLift_eq_add (c := e) (by rw [Category.assoc, reassoc_of% n1, reassoc_of% hσ, point_lift_snd]) rfl r
      ((Category.assoc _ _ _).trans ((congrArg _ hXiSpec).trans (mv σ _ hσ))) _).trans (congrArg _ ?_)
    simp only [map_add, map_sub, hφ]
    abel
  obtain ⟨G, g1, g2⟩ := exists_glued_morphism_of_dominant C (fun P => (r * constantLift t (φ P - R₀)).left) (p := B.X.hom)
    (q := pullback.snd _ _ ≫ specMap2 (algebraMap F AlgNumbers)) (fun P => (Over.w _).trans (by
      change (U.ι ≫ _) ≫ _ = (U.ι ≫ translationMap _) ≫ _
      rw [Category.assoc, Category.assoc, translationMap_snd_assoc])) ζ hzMem14 hMulVec8
  refine ⟨G, g1, fun P q hQFst hQSnd => ?_⟩
  obtain rfl : q = s ≫ U.ι ≫ translationMap (P - P₀) := (pullback.hom_ext (by rw [hQFst, point_lift_fst])
    (by rw [hQSnd, point_lift_snd, specMap_id2])).trans (st P).symm
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (s ≫ ·) (g2 P))).symm
  refine Eq.trans ?_ (comp_mul_constantLift_eq_add hs (id_comp_algebra_map F) r (Q := R₀) rfl _).symm
  rw [map_id_eq_self, add_sub_cancel]
  rfl

end

end diagonalEqualizer.stepFiber

end
