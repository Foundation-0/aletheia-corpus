/- Reading edition
Uses unique extension from the generic fiber of smooth schemes to construct a compatible
group law on a smooth model and prove its uniqueness.
-/

import P.AbelianHeights.T.TorsionFinitenessReductions

noncomputable section

namespace ArithmeticCore.AbelianHeights2.Semiabelian2

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField Neron2

namespace UniqueCompatibleGroupLaw

section

open CartesianMonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety2 k}

abbrev gen (R k : Type) [Field k] [CommRing R] [Algebra R k] : Spec (.of k) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R k))

abbrev modelOver (𝒩 : ImportedSmoothModel A R) : Over (Spec (.of R)) := Over.mk 𝒩.hom

abbrev baseChangeToField (k : Type) [Field k] [Algebra R k] (X : Over (Spec (.of R))) : Over (Spec (.of k)) :=
  Over.mk (pullback.snd X.hom (gen R k))

def genericFiberProjection (X : Over (Spec (.of R))) : Over.mk ((baseChangeToField k X).hom ≫ gen R k) ⟶ X :=
  Over.homMk (pullback.fst _ _) pullback.condition

variable (𝒩 : ImportedSmoothModel A R)

def point2 {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P : Over.mk y ⟶ A.toOver) :
    Over.mk (y ≫ gen R k) ⟶ modelOver 𝒩 :=
  Over.homMk (P.left ≫ 𝒩.generic2) (by
    have h := Over.w P
    simp only [Over.mk_hom] at h ⊢
    rw [Category.assoc, 𝒩.isPullback.w, ← Category.assoc, h])

lemma generic_point_ext {T : Over (Spec (.of k))} {u v : T ⟶ A.toOver}
    (h : u.left ≫ 𝒩.generic2 = v.left ≫ 𝒩.generic2) : u = v :=
  Over.OverMorphism.ext (𝒩.isPullback.hom_ext h (by rw [Over.w u, Over.w v]))

lemma point_to_model_injective {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {P Q : Over.mk y ⟶ A.toOver}
    (h : point2 𝒩 P = point2 𝒩 Q) : P = Q :=
  generic_point_ext 𝒩 (congrArg CommaMorphism.left h)

def restrictToGenericFiber {X : Over (Spec (.of R))} (h : X ⟶ modelOver 𝒩) : baseChangeToField k X ⟶ A.toOver :=
  Over.homMk (𝒩.isPullback.lift (pullback.fst _ _ ≫ h.left) (pullback.snd _ _) (by
    have e := Over.w h
    simp only [Over.mk_hom] at e
    rw [Category.assoc, e]; exact pullback.condition)) (𝒩.isPullback.lift_snd _ _ _)

@[simp] lemma restrict_to_generic_fiber_left {X : Over (Spec (.of R))} (h : X ⟶ modelOver 𝒩) :
    (restrictToGenericFiber 𝒩 h).left ≫ 𝒩.generic2 = pullback.fst _ _ ≫ h.left := by
  simp [restrictToGenericFiber]

lemma point_to_model_restrict {X : Over (Spec (.of R))} (h : X ⟶ modelOver 𝒩) : point2 𝒩 (restrictToGenericFiber 𝒩 h) = genericFiberProjection X ≫ h := by
  ext; simp [point2, genericFiberProjection]

variable {𝒩}

lemma model_hom_ext_of_projection (hN : 𝒩.IsNeron2) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ modelOver 𝒩}
    (h : genericFiberProjection (k := k) X ≫ f = genericFiberProjection X ≫ g) : f = g := by
  have h' : pullback.fst X.hom (gen R k) ≫ f.left = pullback.fst _ _ ≫ g.left :=
    congrArg CommaMorphism.left h
  obtain ⟨F, -, hF⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) (restrictToGenericFiber 𝒩 f).left (Over.w (restrictToGenericFiber 𝒩 f))
  apply Over.OverMorphism.ext
  rw [hF f.left ⟨Over.w f, (restrict_to_generic_fiber_left 𝒩 f).symm⟩,
    hF g.left ⟨Over.w g, h'.symm.trans (restrict_to_generic_fiber_left 𝒩 f).symm⟩]

lemma model_hom_ext_of_restrict (hN : 𝒩.IsNeron2) {X : Over (Spec (.of R))} [Smooth X.hom] {f g : X ⟶ modelOver 𝒩}
    (h : restrictToGenericFiber 𝒩 f = restrictToGenericFiber 𝒩 g) : f = g :=
  model_hom_ext_of_projection hN (by rw [← point_to_model_restrict, ← point_to_model_restrict, h])

lemma exists_extension_of_generic_map (hN : 𝒩.IsNeron2) {X : Over (Spec (.of R))} [Smooth X.hom]
    (u : baseChangeToField k X ⟶ A.toOver) : ∃ f : X ⟶ modelOver 𝒩, restrictToGenericFiber 𝒩 f = u := by
  obtain ⟨F, ⟨h1, h2⟩, -⟩ := hN X.left _ X.hom (pullback.snd X.hom (gen R k)) (pullback.fst _ _)
    inferInstance (IsPullback.of_hasPullback _ _) u.left (Over.w u)
  exact ⟨Over.homMk F h1, generic_point_ext 𝒩 (by rw [restrict_to_generic_fiber_left]; exact h2)⟩

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety2 k}

instance instSmoothTensorOver {S : Scheme.{0}} (X Y : Over S) [Smooth X.hom] [Smooth Y.hom] :
    Smooth (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]; infer_instance

instance instSmoothTensorUnitOver {S : Scheme.{0}} : Smooth (𝟙_ (Over S)).hom := by
  rw [Over.tensorUnit_hom]
  have : IsOpenImmersion (𝟙 S) := inferInstance
  infer_instance

instance instSmoothModelOver (𝒩 : ImportedSmoothModel A R) : Smooth (modelOver 𝒩).hom := 𝒩.smooth

variable {𝒩 : ImportedSmoothModel A R}

lemma point_to_model_mul_and_one (hB : BaseChangePointsEquiv) [law : GrpObj (modelOver 𝒩)] (hL : IsLaw2 𝒩 law)
    {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} (P Q : Over.mk y ⟶ A.toOver) :
    point2 𝒩 (P * Q) = point2 𝒩 P * point2 𝒩 Q ∧ point2 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  obtain ⟨φ, hφ⟩ := hL
  obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (Over.mk 𝒩.hom)) Y y (y ≫ gen R k) rfl
  have key : ∀ P : Over.mk y ⟶ A.toOver, B (P ≫ φ.hom.hom) = point2 𝒩 P := fun P => by
    apply Over.OverMorphism.ext
    rw [hB]
    exact (Category.assoc _ _ _).trans (congrArg (Over.Hom.left P ≫ ·) hφ)
  refine ⟨?_, ?_⟩
  · rw [← key, ← key, ← key, MonObj.mul_comp, map_mul]
  · rw [← key, MonObj.one_comp, map_one]

lemma generic_projection_comp_mul (hB : BaseChangePointsEquiv) [law : GrpObj (modelOver 𝒩)] (hL : IsLaw2 𝒩 law) :
    genericFiberProjection (k := k) (modelOver 𝒩 ⊗ modelOver 𝒩) ≫ μ = point2 𝒩 (restrictToGenericFiber 𝒩 (fst _ _) * restrictToGenericFiber 𝒩 (snd _ _)) := by
  rw [(point_to_model_mul_and_one hB hL _ _).1, point_to_model_restrict, point_to_model_restrict, CategoryTheory.Hom.mul_def, ← comp_lift,
    lift_fst_snd, Category.comp_id]

lemma compatible_group_law_unique (hN : 𝒩.IsNeron2) (hB : BaseChangePointsEquiv) (l₁ l₂ : GrpObj (modelOver 𝒩))
    (h₁ : IsLaw2 𝒩 l₁) (h₂ : IsLaw2 𝒩 l₂) : l₁ = l₂ := by
  apply GrpObj.ext
  apply MonObj.ext
  apply model_hom_ext_of_projection (k := k) hN
  rw [generic_projection_comp_mul (law := l₁) hB h₁, generic_projection_comp_mul (law := l₂) hB h₂]

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety2 k}
  {𝒩 : ImportedSmoothModel A R}

def genericFiberMap {X Z : Over (Spec (.of R))} (h : X ⟶ Z) : baseChangeToField k X ⟶ baseChangeToField k Z :=
  Over.homMk (pullback.lift (pullback.fst X.hom (gen R k) ≫ h.left) (pullback.snd _ _)
    (by rw [Category.assoc, Over.w h]; exact pullback.condition)) (pullback.lift_snd _ _ _)

lemma restrict_to_generic_fiber_comp {X Z : Over (Spec (.of R))} (h : X ⟶ Z) (f : Z ⟶ modelOver 𝒩) :
    restrictToGenericFiber 𝒩 (h ≫ f) = genericFiberMap h ≫ restrictToGenericFiber 𝒩 f :=
  generic_point_ext 𝒩 (by
    simp only [genericFiberMap, Over.comp_left, Over.homMk_left, Category.assoc, restrict_to_generic_fiber_left]
    rw [pullback.lift_fst_assoc, Category.assoc])

def ext' (hN : 𝒩.IsNeron2) (X : Over (Spec (.of R))) [Smooth X.hom] (u : baseChangeToField k X ⟶ A.toOver) :
    X ⟶ modelOver 𝒩 :=
  (exists_extension_of_generic_map hN u).choose

lemma restrict_extension (hN : 𝒩.IsNeron2) (X : Over (Spec (.of R))) [Smooth X.hom]
    (u : baseChangeToField k X ⟶ A.toOver) : restrictToGenericFiber 𝒩 (ext' hN X u) = u :=
  (exists_extension_of_generic_map hN u).choose_spec

def extendedOne (hN : 𝒩.IsNeron2) : 𝟙_ _ ⟶ modelOver 𝒩 := ext' hN _ 1

def extendedMul (hN : 𝒩.IsNeron2) : modelOver 𝒩 ⊗ modelOver 𝒩 ⟶ modelOver 𝒩 :=
  ext' hN _ (restrictToGenericFiber 𝒩 (fst _ _) * restrictToGenericFiber 𝒩 (snd _ _))

def extendedInv (hN : 𝒩.IsNeron2) : modelOver 𝒩 ⟶ modelOver 𝒩 := ext' hN _ (restrictToGenericFiber 𝒩 (𝟙 _))⁻¹

lemma restrict_comp_extended_one (hN : 𝒩.IsNeron2) {X : Over (Spec (.of R))} (h : X ⟶ 𝟙_ _) :
    restrictToGenericFiber 𝒩 (h ≫ extendedOne hN) = 1 := by
  rw [restrict_to_generic_fiber_comp, extendedOne, restrict_extension, MonObj.comp_one]

lemma restrict_comp_extended_mul (hN : 𝒩.IsNeron2) {X : Over (Spec (.of R))} (h : X ⟶ modelOver 𝒩 ⊗ modelOver 𝒩) :
    restrictToGenericFiber 𝒩 (h ≫ extendedMul hN) = restrictToGenericFiber 𝒩 (h ≫ fst _ _) * restrictToGenericFiber 𝒩 (h ≫ snd _ _) := by
  rw [restrict_to_generic_fiber_comp, extendedMul, restrict_extension, MonObj.comp_mul, ← restrict_to_generic_fiber_comp, ← restrict_to_generic_fiber_comp]

lemma restrict_comp_extended_inv (hN : 𝒩.IsNeron2) {X : Over (Spec (.of R))} (h : X ⟶ modelOver 𝒩) :
    restrictToGenericFiber 𝒩 (h ≫ extendedInv hN) = (restrictToGenericFiber 𝒩 h)⁻¹ := by
  rw [restrict_to_generic_fiber_comp, extendedInv, restrict_extension, GrpObj.comp_inv, ← restrict_to_generic_fiber_comp, Category.comp_id]

abbrev extendedGroupLaw (hN : 𝒩.IsNeron2) : GrpObj (modelOver 𝒩) where
  one := extendedOne hN
  mul := extendedMul hN
  inv := extendedInv hN
  one_mul := model_hom_ext_of_restrict hN (by
    rw [restrict_comp_extended_mul, whiskerRight_fst, whiskerRight_snd, restrict_comp_extended_one, _root_.one_mul, leftUnitor_hom])
  mul_one := model_hom_ext_of_restrict hN (by
    rw [restrict_comp_extended_mul, whiskerLeft_fst, whiskerLeft_snd, restrict_comp_extended_one, _root_.mul_one, rightUnitor_hom])
  mul_assoc := model_hom_ext_of_restrict hN (by
    rw [restrict_comp_extended_mul, whiskerRight_fst, whiskerRight_snd, restrict_comp_extended_mul, ← Category.assoc, restrict_comp_extended_mul,
      Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_snd, ← Category.assoc,
      restrict_comp_extended_mul, associator_hom_fst, Category.assoc, associator_hom_snd_fst, Category.assoc,
      associator_hom_snd_snd, _root_.mul_assoc])
  left_inv := model_hom_ext_of_restrict hN (by
    rw [restrict_comp_extended_mul, lift_fst, lift_snd, restrict_comp_extended_one, ← Category.id_comp (extendedInv hN), restrict_comp_extended_inv,
      inv_mul_cancel])
  right_inv := model_hom_ext_of_restrict hN (by
    rw [restrict_comp_extended_mul, lift_fst, lift_snd, restrict_comp_extended_one, ← Category.id_comp (extendedInv hN), restrict_comp_extended_inv,
      mul_inv_cancel])

end

section

open CartesianMonoidalCategory MonoidalCategory

variable {k R : Type} [Field k] [CommRing R] [Algebra R k] {A : AbelianVariety2 k}
  {𝒩 : ImportedSmoothModel A R}

def liftToGenericFiber {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) : Over.mk y ⟶ baseChangeToField k Z :=
  Over.homMk (pullback.lift L.left y (Over.w L)) (pullback.lift_snd _ _ _)

lemma point_to_model_lift_comp_restrict {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} {Z : Over (Spec (.of R))}
    (L : Over.mk (y ≫ gen R k) ⟶ Z) (f : Z ⟶ modelOver 𝒩) : point2 𝒩 (liftToGenericFiber L ≫ restrictToGenericFiber 𝒩 f) = L ≫ f := by
  ext
  simp only [point2, liftToGenericFiber, Over.comp_left, Over.homMk_left, Category.assoc, restrict_to_generic_fiber_left]
  rw [pullback.lift_fst_assoc]

lemma extended_law_point_mul (hN : 𝒩.IsNeron2) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)}
    (P Q : Over.mk y ⟶ A.toOver) : letI := extendedGroupLaw hN; point2 𝒩 (P * Q) = point2 𝒩 P * point2 𝒩 Q := by
  let := extendedGroupLaw hN
  have hP : liftToGenericFiber (lift (point2 𝒩 P) (point2 𝒩 Q)) ≫ restrictToGenericFiber 𝒩 (fst _ _) = P :=
    point_to_model_injective 𝒩 (by rw [point_to_model_lift_comp_restrict, lift_fst])
  have hQ : liftToGenericFiber (lift (point2 𝒩 P) (point2 𝒩 Q)) ≫ restrictToGenericFiber 𝒩 (snd _ _) = Q :=
    point_to_model_injective 𝒩 (by rw [point_to_model_lift_comp_restrict, lift_snd])
  have e : point2 𝒩 P * point2 𝒩 Q = point2 𝒩 (liftToGenericFiber (lift (point2 𝒩 P) (point2 𝒩 Q)) ≫ restrictToGenericFiber 𝒩 (extendedMul hN)) :=
    (point_to_model_lift_comp_restrict _ (extendedMul hN)).symm
  rw [e, extendedMul, restrict_extension, MonObj.comp_mul, hP, hQ]

lemma extended_law_point_one (hN : 𝒩.IsNeron2) {Y : Scheme.{0}} {y : Y ⟶ Spec (.of k)} :
    letI := extendedGroupLaw hN; point2 𝒩 (1 : Over.mk y ⟶ A.toOver) = 1 := by
  let := extendedGroupLaw hN
  have e : (1 : Over.mk (y ≫ gen R k) ⟶ modelOver 𝒩) = point2 𝒩 (liftToGenericFiber (toUnit _) ≫ restrictToGenericFiber 𝒩 (extendedOne hN)) :=
    (point_to_model_lift_comp_restrict _ (extendedOne hN)).symm
  rw [e, extendedOne, restrict_extension, MonObj.comp_one]

variable (𝒩) in
def genericFiberComparison [GrpObj (modelOver 𝒩)] : A.toOver ⟶ (baseChange2 (algebraMap R k) (Grp.mk (modelOver 𝒩))).X :=
  Over.homMk 𝒩.isPullback.isoPullback.hom 𝒩.isPullback.isoPullback_hom_snd

lemma extended_group_law_compatible (hB : BaseChangePointsEquiv) (hN : 𝒩.IsNeron2) : IsLaw2 𝒩 (extendedGroupLaw hN) := by
  let := extendedGroupLaw hN
  have key : ∀ T : Over (Spec (.of k)),
      ∃ B : (T ⟶ (baseChange2 (algebraMap R k) (Grp.mk (modelOver 𝒩))).X) ≃*
        (Over.mk (T.hom ≫ gen R k) ⟶ modelOver 𝒩),
        ∀ u : T ⟶ A.toOver, B (u ≫ genericFiberComparison 𝒩) = point2 𝒩 (y := T.hom) u := by
    intro T
    obtain ⟨B, hB⟩ := hB R k (algebraMap R k) (Grp.mk (modelOver 𝒩)) T.left T.hom (T.hom ≫ gen R k) rfl
    refine ⟨B, fun u => Over.OverMorphism.ext ?_⟩
    rw [hB]
    simp only [genericFiberComparison, point2, Over.homMk_left]
    exact congrArg (u.left ≫ ·) 𝒩.isPullback.isoPullback_hom_fst
  have one_f_eq_one : η ≫ genericFiberComparison 𝒩 = η[(baseChange2 (algebraMap R k) (Grp.mk (modelOver 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (𝟙_ (Over (Spec (.of k))))
    apply B.injective
    rw [hB', MonObj.one_eq_one (M := A.toOver)]
    refine (extended_law_point_one hN).trans ?_
    rw [MonObj.one_eq_one, map_one]
  have mul_f_eq_tensor : μ ≫ genericFiberComparison 𝒩 =
      (genericFiberComparison 𝒩 ⊗ₘ genericFiberComparison 𝒩) ≫ μ[(baseChange2 (algebraMap R k) (Grp.mk (modelOver 𝒩))).X] := by
    obtain ⟨B, hB'⟩ := key (A.toOver ⊗ A.toOver)
    apply B.injective
    have e1 : (μ : A.toOver ⊗ A.toOver ⟶ A.toOver) = fst _ _ * snd _ _ := by
      rw [CategoryTheory.Hom.mul_def, lift_fst_snd, Category.id_comp]
    rw [← lift_fst_comp_snd_comp, ← CategoryTheory.Hom.mul_def, map_mul, hB', hB', hB', e1]
    exact extended_law_point_mul hN _ _
  exact ⟨Grp.homMk'' (A := Grp.mk A.toOver) (B := baseChange2 (algebraMap R k) (Grp.mk (modelOver 𝒩)))
    (genericFiberComparison 𝒩) one_f_eq_one mul_f_eq_tensor, 𝒩.isPullback.isoPullback_hom_fst⟩

end

end UniqueCompatibleGroupLaw

theorem unique_group_law_of_base_change : UniqueGroupLawReduction := by
  intro hB k R _ _ _ A 𝒩 hN
  exact ⟨UniqueCompatibleGroupLaw.extendedGroupLaw hN, UniqueCompatibleGroupLaw.extended_group_law_compatible hB hN,
    fun l hl => UniqueCompatibleGroupLaw.compatible_group_law_unique hN hB l _ hl (UniqueCompatibleGroupLaw.extended_group_law_compatible hB hN)⟩

end ArithmeticCore.AbelianHeights2.Semiabelian2
