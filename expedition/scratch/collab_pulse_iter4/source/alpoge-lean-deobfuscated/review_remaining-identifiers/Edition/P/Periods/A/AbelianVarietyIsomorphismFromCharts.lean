/- Reading edition
Constructs morphisms from compatible chart coordinates and uses rigidity to prove that
matching coordinate images and origins determine isomorphic abelian varieties.
-/

import P.Periods.B.BoundedProjectiveModelsOfAbelianVarieties
import P.Periods.C.ComputableGoodReductionFiniteness
import P.AdditionalResults.R.ReducedSchemeMorphismGluing

namespace PeriodLatticeRealization

open AbelianVarietyGalois AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

private theorem comp_section_eq_of_affine {Y Z : Scheme.{0}} [IsIntegral Y] (y : Y ⟶ Spec (.of AlgNumbers)) [UniversallyClosed y]
    {W : Z.Opens} (hW : IsAffineOpen W) {g : Y ⟶ Z} (hg : Set.range g ⊆ W) {s s' : Spec (.of AlgNumbers) ⟶ Y}
    (hs : s ≫ y = 𝟙 _) (hs' : s' ≫ y = 𝟙 _) : s ≫ g = s' ≫ g := by
  have : IsAffine W := hW
  have hBijective := (IsAlgClosed.ringHom_bijective_of_isIntegral _ (RingHom.IsIntegral.trans _ _
    (RingHom.isIntegral_of_surjective _ (Scheme.ΓSpecIso (.of AlgNumbers)).symm.commRingCatIsoToRingEquiv.surjective)
    (isIntegral_appTop_of_universallyClosed y))).2
  have : Epi y.appTop := ConcreteCategory.epi_of_surjective _ (Function.Surjective.of_comp hBijective)
  rw [← IsOpenImmersion.lift_fac W.ι g (by rwa [W.range_ι]), ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ W.ι) (ext_of_isAffine ?_)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, (cancel_epi y.appTop).1 (show _ ≫ s.appTop = _ ≫ s'.appTop by
    rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hs, hs'])]

variable {K : ComplexSubfield} {A B : AbelianVariety3 K}

theorem eq_one_of_left_and_diagonal_eq_one {δ : A.X ⊗ A.X ⟶ B.X} (left : η ▷ A.X ≫ δ = 1) (right : lift (𝟙 _) 1 ≫ δ = 1) : δ = 1 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  have : IsIntegral (A.X ⊗ A.X).left := inferInstanceAs (IsIntegral (pullback A.X.hom A.X.hom))
  have : LocallyOfFiniteType (A.X ⊗ A.X).hom :=
    inferInstanceAs (LocallyOfFiniteType (pullback.fst A.X.hom A.X.hom ≫ A.X.hom))
  have : UniversallyClosed (fst A.X A.X).left := inferInstanceAs (UniversallyClosed (pullback.fst A.X.hom A.X.hom))
  let o : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨_, ⟨W, hW, rfl⟩, mem, -⟩ := B.X.left.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ (η[B.X].left o)) isOpen_univ
  let V : A.X.left.Opens := ⟨_, ((fst A.X A.X).left.isClosedMap _ (δ.left ⁻¹ᵁ W).isOpen.isClosed_compl).isOpen_compl⟩
  have origin : η[A.X].left o ∈ V := by
    rintro ⟨z, hz, e⟩
    obtain ⟨z, rfl⟩ : z ∈ Set.range (η[A.X] ▷ A.X).left := by
      rw [Over.whiskerRight_left, Scheme.Pullback.range_map]
      exact ⟨⟨o, e.symm⟩, _, rfl⟩
    refine hz (show (η ▷ A.X ≫ δ).left z ∈ W from ?_)
    rw [left]
    exact Set.mem_of_eq_of_mem (congrArg η[B.X].left
      (Subsingleton.elim (α := Spec (.of K)) ((toUnit (𝟙_ _ ⊗ A.X)).left z) o)) mem
  have : IsDominant ((fst A.X A.X).left ⁻¹ᵁ V).ι := ⟨by
    rw [DenseRange, Scheme.Opens.range_ι]
    exact (TopologicalSpace.Opens.isOpen _).dense ⟨(lift η[A.X] η[A.X]).left o,
      show (lift η[A.X] η[A.X] ≫ fst _ _).left o ∈ V by rwa [lift_fst]⟩⟩
  have base := (Over.w δ).trans (Over.w (1 : _ ⟶ B.X)).symm
  refine Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated B.X.hom base ((fst A.X A.X).left ⁻¹ᵁ V).ι
    (Torsion5.EndoMap.ext' (Torsion5.alg_closed_points_very_dense (algebraMap K AlgNumbers) (A.X ⊗ A.X)) (Scheme.Opens.ι _) B.X.hom
      (by rw [Category.assoc, Category.assoc, base]) fun q ⟨Q, hQ⟩ => ?_))
  replace hQ : Q.left = q ≫ _ := hQ
  rw [← Category.assoc, ← Category.assoc, ← hQ]
  have : IsIntegral (spec (algebraMap K AlgNumbers) ⊗ A.X).left :=
    inferInstanceAs (IsIntegral (pullback (X := Spec (.of AlgNumbers)) (specMap2 (algebraMap K AlgNumbers)) A.X.hom))
  have : UniversallyClosed (fst (spec (algebraMap K AlgNumbers)) A.X).left :=
    inferInstanceAs (UniversallyClosed (pullback.fst _ A.X.hom))
  have := comp_section_eq_of_affine (fst (spec (algebraMap K AlgNumbers)) A.X).left hW
    (g := ((Q ≫ fst _ _) ▷ A.X ≫ δ).left) (by
      rintro _ ⟨z, rfl⟩
      refine by_contra fun hz => (q ((fst _ A.X).left z)).2 ⟨((Q ≫ fst _ _) ▷ A.X).left z, hz, ?_⟩
      exact (congrArg (·.left z) (whiskerRight_fst (Q ≫ fst A.X A.X) A.X)).trans
        (congrArg (fun f : Spec (.of AlgNumbers) ⟶ _ =>
          (fst A.X A.X).left (f ((fst (spec (algebraMap K AlgNumbers)) A.X).left z))) hQ))
    (congrArg Over.Hom.left (lift_fst (𝟙 _) (Q ≫ snd A.X A.X))) (congrArg Over.Hom.left (lift_fst (𝟙 _) (1 : _ ⟶ A.X)))
  rw [← Over.comp_left, ← Over.comp_left, lift_whiskerRight_assoc, lift_whiskerRight_assoc, Category.id_comp,
    lift_comp_fst_snd, show lift (Q ≫ fst _ _) 1 = (Q ≫ fst _ _) ≫ lift (𝟙 A.X) 1 by simp, Category.assoc, right,
    comp_one] at this
  exact this.trans (congrArg Over.Hom.left (comp_one (M := B.X) Q).symm)

variable {I : Type}

private theorem exists_morphism_matching_evaluations (c : importedCharts A.X I) (c' : importedCharts B.X I)
    (h : ∀ (y : I → AlgNumbers) (P : GeometricPoint2 A), c.IsChartCoordinates P.schemeHom y → ∃ Q : GeometricPoint2 B, c'.IsChartCoordinates Q.schemeHom y) :
    ∃ f : A.X ⟶ B.X, ∀ (y : I → AlgNumbers) (P : GeometricPoint2 A) (Q : GeometricPoint2 B), c.IsChartCoordinates P.schemeHom y → c'.IsChartCoordinates Q.schemeHom y →
      P.hom ≫ f = Q.hom := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  let d : Torsion5.ProjectiveCoordCover A.X I := ⟨c.1, c.2, c.3, c.4, c.5, c.6, c.7, c.8⟩
  let d' : Torsion5.ProjectiveCoordCover B.X I := ⟨c'.1, c'.2, c'.3, c'.4, c'.5, c'.6, c'.7, c'.8⟩
  choose x hx using fun P : GeometricPoint2 A => d.exists_coords_of_local_ring P.schemeHom
  choose φ hφ using fun P => h _ P (hx P)
  have key {P : GeometricPoint2 A} {y} (k : d.FieldInequalityAt P.schemeHom y) : d'.FieldInequalityAt (φ P).schemeHom y :=
    (Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul d' (hφ P)).2 ((Torsion5.ProjectiveCoordCover.FieldInequalityAt.smul d (hx P)).1 k)
  obtain ⟨f, hf⟩ := Torsion5.exists_hom_of_points (S := Set.univ) d' (Set.image_univ ▸ Torsion5.alg_closed_points_very_dense (algebraMap K AlgNumbers) A.X)
    (fun P => (φ P.1).hom) fun P => (hx P.1).elim fun j k => ⟨_, c.ratio j, k.1, fun Q m => key (P := Q.1) (by
      have one : ev Q.1.left _ (c.ratio j j) = (1 : AlgNumbers) := by
        rw [c.ratio_self2]
        exact (Torsion5.EndoMap.ev_eq_eval_hom m _).trans (map_one _)
      exact ⟨j, m, .of_mul_eq_one 1 ((_root_.mul_one _).trans one), fun i =>
        ((congrArg (· * _) one).trans (_root_.one_mul _)).symm⟩)⟩
  exact ⟨f, fun y P Q k k' => (hf ⟨P.hom, trivial⟩).trans (Torsion5.ProjectiveCoordCover.FieldInequalityAt.ext d' (key k) k')⟩

theorem isomorphic_of_same_chart_points (c : importedCharts A.X I) (c' : importedCharts B.X I)
    (h : ∀ y : I → AlgNumbers, (∃ P : GeometricPoint2 A, c.IsChartCoordinates P.schemeHom y) ↔ ∃ Q : GeometricPoint2 B, c'.IsChartCoordinates Q.schemeHom y) {o : I → AlgNumbers}
    (zero : c.IsChartCoordinates (0 : GeometricPoint2 A).schemeHom o) (zero' : c'.IsChartCoordinates (0 : GeometricPoint2 B).schemeHom o) : Isomorphic2 A B := by
  obtain ⟨f, hf⟩ := exists_morphism_matching_evaluations c c' fun y P k => (h y).1 ⟨P, k⟩
  obtain ⟨g, hg⟩ := exists_morphism_matching_evaluations c' c fun y P k => (h y).2 ⟨P, k⟩
  have ext {T : Over (Spec (.of K))} [IsReduced T.left] [LocallyOfFiniteType T.hom] {C : AbelianVariety3 K} {u v : T ⟶ C.X}
      (k : ∀ P : spec (algebraMap K AlgNumbers) ⟶ T, P ≫ u = P ≫ v) : u = v :=
    Torsion5.ext4 (S := Set.univ) (Set.image_univ ▸ Torsion5.alg_closed_points_very_dense (algebraMap K AlgNumbers) T) fun P _ => k P
  have point {C : AbelianVariety3 K} (d : importedCharts C.X I) (P : GeometricPoint2 C) : ∃ y, d.IsChartCoordinates P.schemeHom y :=
    Torsion5.ProjectiveCoordCover.exists_coords_of_local_ring ⟨d.1, d.2, d.3, d.4, d.5, d.6, d.7, d.8⟩ P.schemeHom
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  have one : (1 : A.X ⟶ A.X) ≫ f = 1 := ext fun P => by
    rw [← Category.assoc, comp_one, comp_one]
    exact hf o 0 0 zero zero'
  have unit : η[A.X] ≫ f = 1 := by rw [← comp_one η[A.X], ← one, ← Category.assoc, comp_one, one_eq_one]
  have mul := eq_one_of_left_and_diagonal_eq_one (δ := (μ ≫ f) / (fst _ _ ≫ f * snd _ _ ≫ f))
    (by simp [GrpObj.comp_div, comp_mul, unit, leftUnitor_hom])
    (by simp [GrpObj.comp_div, comp_mul, one, ← Hom.mul_def, ← Category.assoc])
  refine ⟨⟨f, g, ext fun P => ?_, ext fun Q => ?_⟩, .mk' (fun P => Additive.ofMul (P.hom ≫ f)) fun P Q => ?_,
    fun _ => rfl⟩
  · obtain ⟨y, k⟩ := point c P
    obtain ⟨Q, k'⟩ := (h y).1 ⟨P, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hf y P Q k k')).trans (hg y Q P k' k))
  · obtain ⟨y, k⟩ := point c' Q
    obtain ⟨P, k'⟩ := (h y).2 ⟨Q, k⟩
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (hg y Q P k k')).trans (hf y P Q k' k))
  change (P.hom * Q.hom) ≫ f = P.hom ≫ f * Q.hom ≫ f
  rw [Hom.mul_def, Category.assoc, div_eq_one.1 mul, comp_mul, lift_fst_assoc, lift_snd_assoc]

end PeriodLatticeRealization
