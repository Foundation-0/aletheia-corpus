/- Reading edition
Establishes invariance of order loci, ideal transforms, smooth centers and boundary
compatibility under scheme isomorphisms by transporting Jacobian charts.
-/

import Mathlib
import R.AdditionalResults.B.BlowupUniversalPropertyBasics
import R.AdditionalResults.B.BlowupExistenceByAffineGluing
import R.AdditionalResults.S.StrictTransformsAndExceptionalFactors
import R.AdditionalResults.E.EtaleCoordinatesForNormalCrossings
import R.AdditionalResults.I.IdealSheafStalkOrdersAndLoci
import R.AdditionalResults.I.IdealOrderUnderSmoothPullback
import R.AdditionalResults.C.ConcatenationOfBlowupSequences
import R.AdditionalResults.F.FunctorialResolutionByBlowupTowers

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace SchemeGeometry

private theorem exists_subscheme_iso_of_eq_ker {A X : Scheme.{u}} (g : A ⟶ X)
    [IsClosedImmersion g] (I : X.IdealSheafData) (hI : I = g.ker) :
    ∃ φ : I.subscheme ⟶ A, IsIso φ ∧ I.subschemeι = φ ≫ g := by
  subst hI
  have : Mono g := inferInstance
  have : Mono (Scheme.Hom.ker g).subschemeι := inferInstance
  have h1 : Scheme.Hom.ker g ≤ Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι :=
    le_of_eq (Scheme.IdealSheafData.ker_subschemeι _).symm
  have h2 : Scheme.Hom.ker (Scheme.Hom.ker g).subschemeι ≤ Scheme.Hom.ker g :=
    le_of_eq (Scheme.IdealSheafData.ker_subschemeι _)
  have hφ : IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1 ≫ g
      = (Scheme.Hom.ker g).subschemeι := by simp
  have hψ : IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2
      ≫ (Scheme.Hom.ker g).subschemeι = g := by simp
  refine ⟨IsClosedImmersion.lift g (Scheme.Hom.ker g).subschemeι h1,
    ⟨⟨IsClosedImmersion.lift (Scheme.Hom.ker g).subschemeι g h2, ?_, ?_⟩⟩, hφ.symm⟩
  · rw [← cancel_mono (Scheme.Hom.ker g).subschemeι, Category.assoc, hψ, hφ, Category.id_comp]
  · rw [← cancel_mono g, Category.assoc, hφ, hψ, Category.id_comp]

private theorem iso_inv_hom_base_apply {X Y : Scheme.{u}} (e : X ≅ Y) (x : X) :
    e.inv.base (e.hom.base x) = x := by
  simp

private theorem iso_hom_inv_base_apply {X Y : Scheme.{u}} (e : X ≅ Y) (y : Y) :
    e.hom.base (e.inv.base y) = y := by
  simp

private theorem isIso_resLE_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (U : Y.Opens) :
    IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  have h1 : U ≤ (Opens.map e.inv.base).obj ((Opens.map e.hom.base).obj U) := by
    intro y hy
    show e.hom.base (e.inv.base y) ∈ U
    rw [iso_hom_inv_base_apply e y]
    exact hy
  refine ⟨e.inv.resLE ((Opens.map e.hom.base).obj U) U h1, ?_, ?_⟩
  · rw [← cancel_mono (Scheme.Opens.ι ((Opens.map e.hom.base).obj U)), Category.assoc,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      e.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← cancel_mono (Scheme.Opens.ι U), Category.assoc,
      Scheme.Hom.resLE_comp_ι, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
      e.inv_hom_id, Category.comp_id, Category.id_comp]

theorem orderLocus_comap_iso {X Y : Scheme.{u}} (e : X ≅ Y) (J : Y.IdealSheafData) (n : ℕ) :
    orderLocus (J.comap e.hom) n = ⇑e.hom.base ⁻¹' orderLocus J n := by
  have hComapIso : (J.comap e.hom).comap e.inv = J := by
    rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  ext x
  have h1 := order_at_le_order_at_comap e.hom J x
  have h2 := order_at_le_order_at_comap e.inv (J.comap e.hom) (e.hom.base x)
  rw [iso_inv_hom_base_apply e x, hComapIso] at h2
  simp only [Set.mem_preimage, mem_order_locus_iff]
  exact ⟨fun hm => le_trans hm h2, fun hm => le_trans hm h1⟩

theorem strictTransform_comp_iso {X X₁ Y : Scheme.{u}} (π : X₁ ⟶ X) (e : X ≅ Y)
    (Z D : Y.IdealSheafData) :
    strictTransformIdeal (π ≫ e.hom) Z D = strictTransformIdeal π (Z.comap e.hom) (D.comap e.hom) := by
  have hComapComp : Z.comap (π ≫ e.hom) = (Z.comap e.hom).comap π := by
    rw [Scheme.IdealSheafData.comap_comp]
  have hD : D.comap (π ≫ e.hom) = (D.comap e.hom).comap π := by
    rw [Scheme.IdealSheafData.comap_comp]
  rw [strict_transform_ideal_eq_ker, strict_transform_ideal_eq_ker, strict_transform_inclusion_eq,
    strict_transform_inclusion_eq, strict_transform_open_eq, strict_transform_open_eq, hComapComp, hD]

theorem smooth_subscheme_comap_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (h : AlgebraicGeometry.Smooth (Z.subschemeι ≫ q)) :
    AlgebraicGeometry.Smooth ((Z.comap e.hom).subschemeι ≫ e.hom ≫ q) := by
  have hsq : Limits.pullback.fst e.hom Z.subschemeι =
      Limits.pullback.snd e.hom Z.subschemeι ≫ Z.subschemeι ≫ e.inv := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc, e.hom_inv_id,
      Category.comp_id]
  have hsnd : IsIso (Limits.pullback.snd e.hom Z.subschemeι) := inferInstance
  have hci : IsClosedImmersion (Limits.pullback.fst e.hom Z.subschemeι) := by
    rw [hsq]; infer_instance
  obtain ⟨φ, hφ, hcomm⟩ :=
    exists_subscheme_iso_of_eq_ker (Limits.pullback.fst e.hom Z.subschemeι)
      (Z.comap e.hom) rfl
  have := hφ
  have hSubschemeComm : (Z.comap e.hom).subschemeι ≫ e.hom =
      (φ ≫ Limits.pullback.snd e.hom Z.subschemeι) ≫ Z.subschemeι := by
    rw [hcomm, Category.assoc, Category.assoc, Limits.pullback.condition]
  rw [← Category.assoc, hSubschemeComm, Category.assoc]
  have : IsIso (φ ≫ Limits.pullback.snd e.hom Z.subschemeι) := inferInstance
  have : AlgebraicGeometry.Smooth (Z.subschemeι ≫ q) := h
  infer_instance

theorem restrictIdeal_comap {X Y : Scheme.{u}} (f : X ⟶ Y) (J : Y.IdealSheafData) (U : Y.Opens) :
    restrictIdeal2 (J.comap f) ((Opens.map f.base).obj U) =
      (restrictIdeal2 J U).comap (f.resLE U ((Opens.map f.base).obj U) le_rfl) := by
  rw [restrict_ideal_eq_comap, restrict_ideal_eq_comap, ← Scheme.IdealSheafData.comap_comp,
    ← Scheme.IdealSheafData.comap_comp, Scheme.Hom.resLE_comp_ι]

private theorem transported_chart_map_comp {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : EtaleCoordinateChart q U m) :
    (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) ≫ affineSpaceProjection2 k m =
      Scheme.Opens.ι ((Opens.map e.hom.base).obj U) ≫ (e.hom ≫ q) := by
  rw [Category.assoc, c.map_comp2, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]

private theorem etale_transported_chart_map {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : EtaleCoordinateChart q U m) :
    AlgebraicGeometry.Etale
      (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) := by
  have : IsIso (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := isIso_resLE_of_iso e U
  have : AlgebraicGeometry.Etale (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) :=
    inferInstance
  have : AlgebraicGeometry.Etale c.map := c.etale2
  infer_instance

def EtaleCoordinateChart.transport {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : EtaleCoordinateChart q U m) : EtaleCoordinateChart (e.hom ≫ q) ((Opens.map e.hom.base).obj U) m where
  map := e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map
  map_comp2 := transported_chart_map_comp q e c
  etale2 := etale_transported_chart_map q e c

theorem EtaleCoordinateChart.transported_chart_coordIdeal {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) {U : Y.Opens} {m : ℕ}
    (c : EtaleCoordinateChart q U m) (S : Finset (Fin m)) :
    (EtaleCoordinateChart.transport q e c).coordinateIdeal S =
      (c.coordinateIdeal S).comap (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl) := by
  rw [EtaleCoordinateChart.coordinate_ideal_eq_comap, EtaleCoordinateChart.coordinate_ideal_eq_comap]
  show (coordinateSubspaceIdeal k m S).comap
      (e.hom.resLE U ((Opens.map e.hom.base).obj U) le_rfl ≫ c.map) = _
  rw [Scheme.IdealSheafData.comap_comp]

theorem boundaryCompatibility_comap_iso {k : Type u} [Field k] {X Y : Scheme.{u}}
    (q : Y ⟶ Spec (CommRingCat.of k)) (e : X ≅ Y) (Z : Y.IdealSheafData)
    (F : List Y.IdealSheafData) (h : CenterHasNormalCrossings q Z F) :
    CenterHasNormalCrossings (e.hom ≫ q) (Z.comap e.hom) (F.map (fun D => D.comap e.hom)) := by
  unfold CenterHasNormalCrossings at h ⊢
  intro x hx
  have hx1 : x ∈ orderLocus (Z.comap e.hom) 1 := (mem_order_locus_one_iff _ _).2 hx
  rw [orderLocus_comap_iso e Z 1] at hx1
  have hx' : e.hom.base x ∈ Z.support := (mem_order_locus_one_iff _ _).1 hx1
  obtain ⟨U, hU, m, c, a, S, h1, h2, h3, h4⟩ := h (e.hom.base x) hx'
  refine ⟨(Opens.map e.hom.base).obj U, hU, m, EtaleCoordinateChart.transport q e c, a, S, ?_, ?_, ?_, ?_⟩
  · simpa using h1
  · intro i hi hai
    have hi' : i < F.length := by simpa using hi
    have hStepEq13 : (List.map (fun D => D.comap e.hom) F)[i] = (F[i]'hi').comap e.hom := by
      simp
    rw [hStepEq13, restrictIdeal_comap, h2 i hi' hai]
    exact Scheme.IdealSheafData.comap_top _
  · intro i hi t hai
    have hi' : i < F.length := by simpa using hi
    have hStepEq13 : (List.map (fun D => D.comap e.hom) F)[i] = (F[i]'hi').comap e.hom := by
      simp
    rw [hStepEq13, restrictIdeal_comap, h3 i hi' t hai, EtaleCoordinateChart.transported_chart_coordIdeal]
  · rw [restrictIdeal_comap, h4, EtaleCoordinateChart.transported_chart_coordIdeal]

theorem resolutionData_iso_invariant : IsoTransportAxioms.{u} where
  order_locus_comap_smooth := fun e J n => orderLocus_comap_iso e J n
  center_normal_crossings_smooth_comap := fun q e Z F h => boundaryCompatibility_comap_iso q e Z F h
  isoInvariant := fun q e Z h => smooth_subscheme_comap_iso q e Z h
  pullbackIsoCompat := fun π e Z D => strictTransform_comp_iso π e Z D

end SchemeGeometry

end
