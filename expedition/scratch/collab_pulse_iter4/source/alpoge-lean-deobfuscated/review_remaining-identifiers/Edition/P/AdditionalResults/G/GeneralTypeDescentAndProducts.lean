/- Reading edition
Studies algebraicity under ring maps, embedding families with full transcendence degree,
generic base change transcendence bases, and descends general-type subfields of
base-changed fields to subfields over the original field.
-/

import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.T.TensorLiftsOfFieldEmbeddings

set_option autoImplicit false
noncomputable section
namespace UniformBounds2.GeneralTypeDescentAndProducts
open IntermediateField GT Set
open Coordinates4 (Qbar)
section
variable {q k F K K' L L' : Type} [Field q] [Field k] [Field F] [Field K] [Field K'] [Field L] [Field L']

theorem map_mem_of_mem_adjoin4 [Algebra F L] (α : L →+* L') (E : Subfield L') {S : Set L} (hF : ∀ c, α (algebraMap F L c) ∈ E) (hS : ∀ a ∈ S, α a ∈ E) {a : L} (h : a ∈ adjoin F S) : α a ∈ E :=
  (adjoin_le_iff.2 hS : adjoin F S ≤ (E.comap α).toIntermediateField hF) h
theorem isAlgebraic_map_of_mem_adjoin [Algebra F L] [Algebra K L'] (α : L →+* L') {S : Set L} (hF : ∀ c, IsAlgebraic K (α (algebraMap F L c))) (hS : ∀ a ∈ S, IsAlgebraic K (α a)) {a : L}
    (h : a ∈ adjoin F S) : IsAlgebraic K (α a) :=
  mem_algebraicClosure_iff.1 (map_mem_of_mem_adjoin4 α (algebraicClosure K L').toSubfield (fun c => mem_algebraicClosure_iff.2 (hF c)) (fun a m => mem_algebraicClosure_iff.2 (hS a m)) h)
theorem isAlgebraic_map_of_isAlgebraic [Algebra K L] [Algebra K' L'] (α : L →+* L') (hK : ∀ c, IsAlgebraic K' (α (algebraMap K L c))) {a : L} (h : IsAlgebraic K a) : IsAlgebraic K' (α a) :=
  let φ : K →+* algebraicClosure K' L' := (α.comp (algebraMap K L)).codRestrict _ fun c => mem_algebraicClosure_iff.2 (hK c)
  (h.ringHom_of_comp_eq φ α φ.injective rfl).restrictScalars K'
theorem isAlgebraic_of_mem_intermediateField [Algebra F L] {E : IntermediateField F L} {a : L} (h : a ∈ E) : IsAlgebraic E a := isAlgebraic_algebraMap (⟨a, h⟩ : E)
theorem adjoin_eq_top_of_le [Algebra F L] (E : IntermediateField F L) (T : Set E) (h : E ≤ adjoin F (Subtype.val '' T)) : adjoin F T = ⊤ :=
  top_unique fun a _ => (mem_lift a).1 ((lift_adjoin F E T).ge (h a.2))
theorem exists_lift_of_range_subset3 (f : K →+* L) (g : F →+* L) (h : ∀ a, f a ∈ g.range) : ∃ φ : K →+* F, ∀ a, g (φ a) = f a := by
  choose φ e using h
  have i := g.injective
  exact ⟨⟨⟨⟨φ, i (by simp [e])⟩, fun a b => i (by simp [e])⟩, i (by simp [e]), fun a b => i (by simp [e])⟩, e⟩
theorem adjoin_ranges_eq_top_of_full_family [Algebra k K] [Algebra k L] {I : Type} [Fintype I] {ι : I → K →ₐ[k] L} (p : IsIndependentCompositum ι) : adjoin k (⋃ i, range (ι i)) = ⊤ :=
  top_unique (p.1.ge.trans (iSup_le fun i _ m => subset_adjoin _ _ (mem_iUnion.2 ⟨i, m⟩)))

theorem full_family_of_indep_products [Algebra k K] [Algebra k L] {I κ : Type} [Fintype I] (ι : I → K →ₐ[k] L) {y : κ → K} (hy : IsTranscendenceBasis k y)
    (algebraic_independent_generators : AlgebraicIndependent k fun p : I × κ => ι p.1 (y p.2)) (top : adjoin k (⋃ i, range (ι i)) = ⊤) : IsIndependentCompositum ι := by
  have tb : IsTranscendenceBasis k fun p : I × κ => ι p.1 (y p.2) := algebraic_independent_generators.isTranscendenceBasis_iff_isAlgebraic.2 (FieldTensorLift.isAlgebraic_of_adjoin_eq_top2 _ top fun x m => by
    obtain ⟨i, a, rfl⟩ := mem_iUnion.1 m
    have (c : adjoin k (range y)) : ι i c ∈ adjoin k (range fun p : I × κ => ι p.1 (y p.2)) := map_mem_of_mem_adjoin4 (ι i : K →+* L) (adjoin k (range fun p : I × κ => ι p.1 (y p.2))).toSubfield
      (fun c => ((ι i).commutes c).symm ▸ IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun l => subset_adjoin k _ ⟨(i, l), rfl⟩) c.2
    exact isAlgebraic_adjoin_iff.1 (isAlgebraic_map_of_isAlgebraic (K := adjoin k (range y)) (ι i : K →+* L) (fun c => isAlgebraic_of_mem_intermediateField (this c)) (hy.isAlgebraic_field.isAlgebraic a)))
  refine ⟨top_unique (top.ge.trans (adjoin_le_iff.2 (iUnion_subset fun i => le_iSup (fun i => (ι i).fieldRange) i))), ?_⟩
  rw [← tb.cardinalMk_eq_trdeg, ← hy.cardinalMk_eq_trdeg]
  simp
theorem exists_free_compositum [Algebra k K] [Algebra k L] {I κ : Type} [Fintype I] (ι : I → K →ₐ[k] L) {y : κ → K} (hy : IsTranscendenceBasis k y)
    (algebraic_independent_generators : AlgebraicIndependent k fun p : I × κ => ι p.1 (y p.2)) :
    ∃ (E : Type) (_ : Field E) (_ : Algebra k E) (v : E →ₐ[k] L) (ι' : I → K →ₐ[k] E), IsIndependentCompositum ι' ∧ ∀ i a, v (ι' i a) = ι i a := by
  let E := adjoin k (⋃ i, range (ι i))
  let ι' : I → K →ₐ[k] E := fun i => ⟨(ι i : K →+* L).codRestrict E fun a => subset_adjoin _ _ (mem_iUnion.2 ⟨i, a, rfl⟩), fun c => Subtype.ext ((ι i).commutes c)⟩
  exact ⟨E, inferInstance, inferInstance, E.val, ι', full_family_of_indep_products ι' hy (AlgebraicIndependent.of_comp E.val algebraic_independent_generators)
    (adjoin_eq_top_of_le E _ (adjoin.mono _ _ _ (iUnion_subset fun i => range_subset_iff.2 fun a => ⟨ι' i a, mem_iUnion.2 ⟨i, a, rfl⟩, rfl⟩))), fun _ _ => rfl⟩

variable [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [Algebra k K]
theorem fg_of_adjoin_range_eq_top3 (j : K →ₐ[k] L) (f : FinitelyGeneratedExtension k K) (h : adjoin F (range j) = ⊤) : FinitelyGeneratedExtension F L := by
  classical
  obtain ⟨S, hS⟩ := f
  refine ⟨S.image j, top_unique (h.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a => map_mem_of_mem_adjoin4 (j : K →+* L) (adjoin F (S.image j : Set L)).toSubfield (fun c => ?_)
    (fun a m => subset_adjoin _ _ (Finset.mem_coe.2 (Finset.mem_image_of_mem j m))) (hS.ge mem_top))))⟩
  exact ((j.commutes c).trans (IsScalarTower.algebraMap_apply k F L c)).symm ▸ IntermediateField.algebraMap_mem _ _
theorem generic_frame_of_algebraic_base [Algebra.IsAlgebraic k F] (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) : GridBoundary F j := ⟨h, by
  obtain ⟨σ, z, hz⟩ := exists_isTranscendenceBasis' k K
  exact (((hz.1.map' j.toRingHom.injective).extendScalars F).isTranscendenceBasis_iff_isAlgebraic.2 (FieldTensorLift.curve_valuation_ratio_cases j hz h)).cardinalMk_eq_trdeg.symm.trans hz.cardinalMk_eq_trdeg⟩
theorem transcendence_basis_map_of_generic {σ : Type} [Finite σ] {j : K →ₐ[k] L} (h : GridBoundary F j) {z : σ → K} (hz : IsTranscendenceBasis k z) : IsTranscendenceBasis F (j ∘ z) :=
  (FieldTensorLift.algebraicIndependent_comp_of_trdeg_eq j hz h.1 h.2).isTranscendenceBasis_iff_isAlgebraic.2 (FieldTensorLift.curve_valuation_ratio_cases j hz h.1)
variable [CharZero k]
theorem rightEmbeddedSubgroup (sub : GeneralTypeStableUnderBaseChange) (j : K →ₐ[k] L) (g : GeneralType2 k K) (h : adjoin F (range j) = ⊤) : GeneralType2 F L :=
  sub k F L K j g (fg_of_adjoin_range_eq_top3 j g.1 h) ⟨fun _ => isAlgebraic_of_mem_intermediateField (h.ge mem_top)⟩
theorem valuation_det_le_pow_finrank (sub : GeneralTypeStableUnderBaseChange) (j : K →ₐ[k] L) (g : GeneralType2 k K) : GeneralType2 F (adjoin F (range j)) :=
  let j' : K →ₐ[k] adjoin F (range j) := ⟨(j : K →+* L).codRestrict _ fun a => subset_adjoin F _ ⟨a, rfl⟩, fun c => Subtype.ext (j.commutes c)⟩
  rightEmbeddedSubgroup sub j' g (adjoin_eq_top_of_le _ _ (adjoin.mono _ _ _ (range_subset_iff.2 fun a => ⟨j' a, ⟨a, rfl⟩, rfl⟩)))

theorem exists_general_type_descent_aux (down : GeneralTypeDescends) (is_galois_of_algebraic_alg_closed : GeneralTypeSubfieldsBoundedByDescent) [IsAlgClosed F] [Algebra.IsAlgebraic k F] (k₀ : Type) [Field k₀] [Algebra k k₀] [Algebra k₀ K] [IsScalarTower k k₀ K] [Algebra.IsAlgebraic k k₀]
    (interp : FinitenessOverClosure k₀ K) (f : FinitelyGeneratedExtension k K) (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) (W : IntermediateField F L) (g : GeneralType2 F W) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →ₐ[k] K), GeneralType2 k C ∧ W ≤ adjoin F (range fun a => j (c a)) := by
  obtain ⟨φ, hφ⟩ := exists_lift_of_range_subset3 ((j : K →+* L).comp (algebraMap k₀ K)) (algebraMap F L) fun a => minpoly.mem_range_of_degree_eq_one F _ (IsAlgClosed.degree_eq_one_of_irreducible F
    (minpoly.irreducible ((((Algebra.IsAlgebraic.isAlgebraic (R := k) a).algebraMap (A := K)).algHom j).tower_top F).isIntegral))
  let _ : Algebra k₀ F := φ.toAlgebra
  let _ : Algebra k₀ L := ((j : K →+* L).comp (algebraMap k₀ K)).toAlgebra
  have : IsScalarTower k₀ F L := .of_algebraMap_eq fun c => (hφ c).symm
  have : IsScalarTower k k₀ F := .of_algebraMap_eq fun c => (algebraMap F L).injective ((IsScalarTower.algebraMap_apply k F L c).symm.trans
    (((j.commutes c).symm.trans (congrArg j (IsScalarTower.algebraMap_apply k k₀ K c))).trans (hφ _).symm))
  have : Algebra.IsAlgebraic k₀ F := Algebra.IsAlgebraic.tower_top (K := k) k₀
  have := charZero_of_algebra k k₀
  let j' : K →ₐ[k₀] L := ⟨j, fun _ => rfl⟩
  obtain ⟨C, hCMem9, le⟩ := is_galois_of_algebraic_alg_closed k₀ F L K j' ‹_› (f.top k₀) interp (generic_frame_of_algebraic_base j' h) W g
  obtain ⟨S, hS⟩ := hCMem9.1
  let C₀ := adjoin k (S : Set C)
  refine ⟨C₀, inferInstance, inferInstance, (C.val.restrictScalars k).comp C₀.val, down k k₀ C C₀ C₀.val (fg_top_iff.2 (essFiniteType_iff.2 ⟨S, rfl⟩))
    (generic_frame_of_algebraic_base _ (top_unique (hS.ge.trans (adjoin.mono _ _ _ fun a m => ⟨⟨a, subset_adjoin k _ m⟩, rfl⟩)))) hCMem9, le.trans (adjoin_le_iff.2 ?_)⟩
  rintro _ ⟨a, m, rfl⟩
  exact map_mem_of_mem_adjoin4 ((j : K →+* L).comp (algebraMap C K)) (adjoin F (range fun a => j (((C.val.restrictScalars k).comp C₀.val) a))).toSubfield
    (fun c => hφ c ▸ IntermediateField.algebraMap_mem _ (φ c)) (fun b n => subset_adjoin _ _ ⟨⟨b, subset_adjoin k _ n⟩, rfl⟩) (hS.ge mem_top : (⟨a, m⟩ : C) ∈ _)
theorem exists_general_type_descent (down : GeneralTypeDescends) (is_galois_of_algebraic_alg_closed : GeneralTypeSubfieldsBoundedByDescent) [IsAlgClosed F] [Algebra.IsAlgebraic k F] (f : FinitelyGeneratedExtension k K) (j : K →ₐ[k] L) (h : adjoin F (range j) = ⊤) (W : IntermediateField F L) (g : GeneralType2 F W) :
    ∃ (C : Type) (_ : Field C) (_ : Algebra k C) (c : C →ₐ[k] K), GeneralType2 k C ∧ W ≤ adjoin F (range fun a => j (c a)) :=
  exists_general_type_descent_aux down is_galois_of_algebraic_alg_closed (algebraicClosure k K) (fun a al => mem_bot.2 ⟨⟨a, mem_algebraicClosure_iff.2 (al.restrictScalars k)⟩, rfl⟩) f j h W g
end

variable (left_supplement_of_base : DualDerivationsAndJacobianChange) (sub : GeneralTypeStableUnderBaseChange) (down : GeneralTypeDescends) (toTensor2 : BaseChangeProperties2) (pow : GenericCompositumExists) (is_galois_of_algebraic_alg_closed : GeneralTypeSubfieldsBoundedByDescent) (hCompat59 : FiberPowerGeneralTypeSubfield) {q Ω R : Type} [Field q] [Field Ω] [Field R] [CharZero q] [Algebra q Qbar] [Algebra.IsAlgebraic q Qbar]
include left_supplement_of_base sub down toTensor2 pow is_galois_of_algebraic_alg_closed hCompat59
theorem base_proof [Algebra q Ω] [Algebra Ω R] (f : FinitelyGeneratedExtension q Ω) (interp : FinitenessOverClosure Ω R) (g : GeneralType2 Ω R) : ∃ n > 0, ∃ (L : Type) (_ : Field L) (_ : Algebra Ω L) (ι : Fin n → R →ₐ[Ω] L), IsIndependentCompositum ι ∧
    ∃ (C : Type) (_ : Field C) (_ : Algebra q C) (c : C →+* L), (∀ x, c (algebraMap q C x) = algebraMap Ω L (algebraMap q Ω x)) ∧ GeneralType2 q C ∧ ∀ a : L, IsAlgebraic (adjoin Ω (range c)) a := by
  classical
  have := charZero_of_algebra q Ω
  obtain ⟨Ω', _, _, _, _, j₀, f₀⟩ := toTensor2.2 q Ω f Qbar
  let _ : Algebra Ω Ω' := j₀.toRingHom.toAlgebra
  have := charZero_of_algebra q Ω'
  obtain ⟨R', _, _, _, _, j₁, f₁⟩ := toTensor2.2 Ω R g.1 Ω'
  let _ : Algebra Qbar R' := ((algebraMap Ω' R').comp (algebraMap Qbar Ω')).toAlgebra
  have : IsScalarTower Qbar Ω' R' := .of_algebraMap_eq fun _ => rfl
  have hFgExt : FinitelyGeneratedExtension Qbar Ω' := fg_of_adjoin_range_eq_top3 j₀ f f₀.1
  have hFgExtR : FinitelyGeneratedExtension Ω' R' := fg_of_adjoin_range_eq_top3 j₁ g.1 f₁.1
  have hExtSpec := (toTensor2.1 Ω Ω' R' R j₁ g.1 interp f₁).1
  obtain ⟨τ, _, t, ht⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg hFgExt
  obtain ⟨κ, _, y, hy⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg g.1
  have := Fintype.ofFinite τ
  have := Fintype.ofFinite κ
  have hy' := transcendence_basis_map_of_generic f₁ hy
  obtain ⟨D, hD, -⟩ := (left_supplement_of_base Ω' R' hFgExtR κ _ hy').1
  obtain ⟨n, n0, hn⟩ := hCompat59 Ω' R' τ κ t _ D hFgExt ht hD hExtSpec (rightEmbeddedSubgroup sub j₁ g f₁.1)
  obtain ⟨L', _, _, ι', p'⟩ := pow.1 Ω' R' hFgExtR (Fin n)
  let _ : Algebra Qbar L' := ((algebraMap Ω' L').comp (algebraMap Qbar Ω')).toAlgebra
  have : IsScalarTower Qbar Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra Ω L' := ((algebraMap Ω' L').comp (algebraMap Ω Ω')).toAlgebra
  have : IsScalarTower Ω Ω' L' := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L' := ((algebraMap Ω' L').comp (algebraMap q Ω')).toAlgebra
  have : IsScalarTower q Qbar L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (IsScalarTower.algebraMap_apply q Qbar Ω' c)
  have : IsScalarTower q Ω L' := .of_algebraMap_eq fun c => congrArg (algebraMap Ω' L') (j₀.commutes c).symm
  obtain ⟨W, hWSpec, hWProp⟩ := hn L' ι' p'
  obtain ⟨L, _, _, v, ι, p, e⟩ := exists_free_compositum (fun i => ((ι' i).restrictScalars Ω).comp j₁) hy
    (((pow.2 Ω' R' hFgExtR hExtSpec L' _ ι' p').2.2.2.1 κ _ hy').1.restrictScalars (algebraMap Ω Ω').injective)
  let _ : Algebra q L := ((algebraMap Ω L).comp (algebraMap q Ω)).toAlgebra
  have : IsScalarTower q Ω L := .of_algebraMap_eq fun _ => rfl
  have top : adjoin Qbar (range (v.restrictScalars q)) = ⊤ := by
    have m1 (x : Ω') : algebraMap Ω' L' x ∈ adjoin Qbar (range (v.restrictScalars q)) := map_mem_of_mem_adjoin4 (algebraMap Ω' L') (adjoin Qbar (range (v.restrictScalars q))).toSubfield
      (fun c => IntermediateField.algebraMap_mem _ c) (forall_mem_range.2 fun x => subset_adjoin _ _ ⟨algebraMap Ω L x, v.commutes x⟩) (f₀.1.ge mem_top)
    refine top_unique fun a _ => map_mem_of_mem_adjoin4 (RingHom.id _) (adjoin Qbar (range (v.restrictScalars q))).toSubfield m1 (fun b m => ?_) ((adjoin_ranges_eq_top_of_full_family p').ge mem_top)
    obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
    exact map_mem_of_mem_adjoin4 (ι' i : R' →+* L') (adjoin Qbar (range (v.restrictScalars q))).toSubfield (fun x => ((ι' i).commutes x).symm ▸ m1 x)
      (forall_mem_range.2 fun r => subset_adjoin Qbar (range (v.restrictScalars q)) ⟨ι i r, e i r⟩) (f₁.1.ge mem_top)
  obtain ⟨C, _, _, c, hCMem9, le⟩ := exists_general_type_descent down is_galois_of_algebraic_alg_closed (f.trans (pow.2 Ω R g.1 interp L _ ι p).1) (v.restrictScalars q) top W hWSpec
  refine ⟨n, n0, L, _, _, ι, p, C, _, _, c, c.commutes, hCMem9, fun a => ?_⟩
  let _ : Algebra L L' := v.toRingHom.toAlgebra
  have m (b : L) (h : b ∈ adjoin Ω (range (c : C →+* L))) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (v b) := (isAlgebraic_of_mem_intermediateField h).algebraMap
  have hAlgebraic (x : Ω) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap Ω L' x) := v.commutes x ▸ m _ (IntermediateField.algebraMap_mem _ x)
  have hq (x : Qbar) : IsAlgebraic (adjoin Ω (range (c : C →+* L))) (algebraMap Qbar L' x) := isAlgebraic_map_of_isAlgebraic (algebraMap Qbar L') (fun x => by
    rw [← IsScalarTower.algebraMap_apply q Qbar L', IsScalarTower.algebraMap_apply q Ω L']
    exact hAlgebraic _) (Algebra.IsAlgebraic.isAlgebraic (R := q) x)
  exact (isAlgebraic_algebraMap_iff (algebraMap L L').injective).1 (isAlgebraic_map_of_isAlgebraic (RingHom.id L') (fun d => isAlgebraic_map_of_mem_adjoin (RingHom.id _)
    (fun x => isAlgebraic_map_of_mem_adjoin (algebraMap Ω' L') hq (forall_mem_range.2 hAlgebraic) (f₀.1.ge mem_top))
    (fun w n => isAlgebraic_map_of_mem_adjoin (RingHom.id _) hq (forall_mem_range.2 fun b => m _ (subset_adjoin _ _ ⟨b, rfl⟩)) (le n)) d.2) (hWProp.isAlgebraic _))

theorem fin (cmp : HolomorphicCoordinateHeightComparison) {k Ω₀ R₀ : Type} [Field k] [Field Ω₀] [Field R₀] [Algebra q k] [Algebra q Ω₀] [Algebra Ω₀ Ω] [Algebra k Ω] [Algebra Ω R] [Algebra Ω₀ R] [IsScalarTower Ω₀ Ω R] [Algebra Ω₀ R₀]
    (hq : ∀ x : q, algebraMap Ω₀ Ω (algebraMap q Ω₀ x) = algebraMap k Ω (algebraMap q k x)) (j : R₀ →ₐ[Ω₀] R) (fr : GridBoundary Ω j) (f : FinitelyGeneratedExtension q Ω₀) (f₀ : FinitelyGeneratedExtension Ω₀ R₀) (hDescent4 : FinitenessOverClosure Ω₀ R₀)
    (interp : FinitenessOverClosure Ω R) (g : GeneralType2 Ω R) : ∃ n₀, ∀ n ≥ n₀, ForAllIndependentEmbeddings k Ω R (Fin n) fun L _ _ _ _ _ =>
      ∃ W : IntermediateField k L, GeneralType2 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L := by
  have := charZero_of_algebra q k
  have := charZero_of_algebra q Ω₀
  have := charZero_of_algebra k Ω
  obtain ⟨n, n0, L₀, _, _, ι₀, p₀, C, _, _, c, hc, hCMem9, al⟩ := base_proof left_supplement_of_base sub down toTensor2 pow is_galois_of_algebraic_alg_closed hCompat59 f hDescent4 (down Ω₀ Ω R R₀ j f₀ fr g)
  refine ⟨n, fun n' le L _ _ _ _ ι p => ?_⟩
  let _ : Algebra Ω₀ L := ((algebraMap Ω L).comp (algebraMap Ω₀ Ω)).toAlgebra
  have : IsScalarTower Ω₀ Ω L := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra q L := ((algebraMap k L).comp (algebraMap q k)).toAlgebra
  have : IsScalarTower q k L := .of_algebraMap_eq fun _ => rfl
  obtain ⟨κ, _, y, hy⟩ := FieldTensorLift.exists_finite_transcendenceBasis_of_fg f₀
  obtain ⟨E, _, _, v, ι₁, p₁, e₁⟩ := exists_free_compositum (fun i => ((ι i).restrictScalars Ω₀).comp j) hy
    (((pow.2 Ω R g.1 interp L _ ι p).2.2.2.1 κ _ (transcendence_basis_map_of_generic fr hy)).1.restrictScalars (algebraMap Ω₀ Ω).injective)
  choose α hα using fun e : Fin n ↪ Fin n' => (pow.2 Ω₀ R₀ f₀ hDescent4 L₀ _ ι₀ p₀).2.2.2.2.2.2 E _ ι₁ e p₁
  let β : (Fin n ↪ Fin n') → C →ₐ[q] L := fun e => ⟨((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L).comp c, fun x => ((congrArg (v.comp (α e)) (hc x)).trans ((v.comp (α e)).commutes _)).trans
    ((congrArg (algebraMap Ω L) (hq x)).trans (IsScalarTower.algebraMap_apply k Ω L _).symm)⟩
  have h1 (x : Ω) : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (algebraMap Ω L x) := isAlgebraic_of_mem_intermediateField (IntermediateField.algebraMap_mem _ x)
  refine ⟨⨆ e, adjoin k (range (β e)), cmp k L _ _ fun e => valuation_det_le_pow_finrank sub (β e) hCMem9, ⟨fun a => isAlgebraic_map_of_mem_adjoin (RingHom.id L) h1 (fun b m => ?_) ((adjoin_ranges_eq_top_of_full_family p).ge mem_top)⟩⟩
  obtain ⟨i, r, rfl⟩ := mem_iUnion.1 m
  refine isAlgebraic_map_of_mem_adjoin (ι i : R →+* L) (fun x => ((ι i).commutes x).symm ▸ h1 x) (forall_mem_range.2 fun r => ?_) (fr.1.ge mem_top)
  obtain ⟨e, rfl⟩ : ∃ e : Fin n ↪ Fin n', e ⟨0, n0⟩ = i := ⟨(Fin.castLEEmb le).trans (Equiv.swap (Fin.castLE le ⟨0, n0⟩) i).toEmbedding, Equiv.swap_apply_left (Fin.castLE le ⟨0, n0⟩) i⟩
  have h2 : IsAlgebraic (adjoin Ω ((⨆ e, adjoin k (range (β e)) :) : Set L)) (v (α e (ι₀ ⟨0, n0⟩ r))) :=
    isAlgebraic_map_of_isAlgebraic ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun d => isAlgebraic_map_of_mem_adjoin (S := range c) ((v.comp (α e) : L₀ →ₐ[Ω₀] L) : L₀ →+* L) (fun x => ((v.comp (α e)).commutes x).symm ▸ h1 (algebraMap Ω₀ Ω x))
      (forall_mem_range.2 fun b => isAlgebraic_of_mem_intermediateField (subset_adjoin Ω _ (le_iSup (fun e => adjoin k (range (β e))) e (subset_adjoin k (range (β e)) ⟨b, rfl⟩)))) d.2) (al _)
  rw [hα, e₁] at h2
  exact h2
end UniformBounds2.GeneralTypeDescentAndProducts
