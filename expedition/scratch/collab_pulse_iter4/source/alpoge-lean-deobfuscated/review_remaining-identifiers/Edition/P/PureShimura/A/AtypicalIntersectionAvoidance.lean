/- Reading edition
Given compatible arithmetic data, constructs a closed subset excluding an irreducible set
that contains all its large-dimensional intersections with weakly special translates, and
derives the related arithmetic statement.
-/

import P.PureShimura.B.BoxSubvarietyPartnerDimension
import P.PureShimura.G.GraphSpecialPointFiniteness

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace
open Siegel4.FiniteIndexZilberPink (subset_of_closed3)
variable {D D' E : Datum2} {Γ : Subgroup (IntGL D.n)} {𝓕 : Set (Vec2 D.n ℝ → ℂ)} (v : Environment)
include v

theorem ArithmeticFamilyModel.height_arithmeticAction_le (h : ArithmeticFamilyModel D Γ 𝓕) {γ p} (g : γ ∈ Γ) (u : p ∈ D.X) : D.sd (act2 γ p) ≤ D.sd p :=
  have k := h.finite_orbit_dim_eq _ p (L.compatible_of_admissible (L.admissible_minimal_subspace u))
  (h.height_le_dim_of_special v (h.exists_local_minimal_denominator v u).1.1 (h.inv2 k.1.1 g (h.exists_local_minimal_denominator v u).1.2)).trans k.2.le
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : Vec2 D.n ℝ} (h : IsProductDatum e) (u : x ∈ D.X)
include h u
theorem height_append_le_add_dim {K y z} (k : D'.TorsionMatrixCompatibility K y) (m : z ∈ D'.subspaceSlice K y) : E.sd (hJT e x z) ≤ E.sd (hJT e x y) + D'.hFinMod K y := by
  have r : project2 (K.map ((concatLinear ℚ e).comp (LinearMap.inr ℚ _ _))) = (project2 K).map ((concatLinear ℝ e).comp (LinearMap.inr ℝ _ _)) := by
    simp only [project2, Submodule.map_span, Submodule.map_coe, image_image]
    exact congrArg _ (image_congr fun a _ => (cast_concat 0 a).trans (congrArg (hJT e · _) (funext fun _ => Rat.cast_zero)))
  have n : E.TorsionMatrixCompatibility (K.map ((concatLinear ℚ e).comp (LinearMap.inr ℚ _ _))) (hJT e x y) := ⟨(concat_mem_domain_iff h x y).2 ⟨u, k.1⟩, by
    rintro _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩
    exact ⟨_, k.2.1 a i b j, ((ad_concat_mulVec h 0 0 a b).trans (congrArg (hJT e · _) (mulVec_zero _))).symm⟩, fun a i => by
    obtain ⟨b, j, o⟩ := r.le (L.cast_mem_realSpan i)
    exact r.ge ⟨_, L.ad_mulVec_mem_of_generators k.2.2 b j, o ▸ ((ad_concat_mulVec h x 0 y b).trans (congrArg (hJT e · _) (mulVec_zero _))).symm⟩⟩
  obtain ⟨a, b⟩ := (v.hBlock5 E _ _).2 n
  have w : hJT e x z ∈ E.subspaceSlice _ (hJT e x y) := ⟨(concat_mem_domain_iff h x z).2 ⟨u, m.1⟩, L.realSpan_le_realSpan_iff.2 (le_sup_left (b := E.partner (hJT e x y)))
    (r.ge ⟨_, m.2, ((concat_sub _ _ _ _).trans (congrArg (hJT e · _) (sub_self x))).symm⟩)⟩
  have c := (periodCoordinate_mono (partner_le_of_admissible (((v.hBlock5 E _ _).1 a).1 _ w))).trans ((v.energyBounds E _ _ (L.compatible_of_admissible a)).1 _ w).2.le
  have d : E.hFinMod (K.map ((concatLinear ℚ e).comp (LinearMap.inr ℚ _ _))) (hJT e x y) ≤ D'.hFinMod K y := by
    refine Nat.div_le_div_right (le_trans (Submodule.finrank_mono fun t s => ?_)
      (Submodule.finrank_map_le ((concatLinear ℝ e).comp (LinearMap.inr ℝ _ _)) (project2 K ⊓ D'.pp y)))
    obtain ⟨p, i, rfl⟩ := r.le s.1
    exact ⟨p, ⟨i, ((append_mem_pp_iff h (a := 0)).1 s.2).2⟩, rfl⟩
  change E.sd _ ≤ _ at c
  omega
theorem exists_projective_relation (zp : ZilberPink2) {Γ' Δ 𝓕' 𝓖} (g : IsProductSubgroup e Γ Γ' Δ) (a : ArithmeticFamilyModel D Γ 𝓕) (a' : ArithmeticFamilyModel D' Γ' 𝓕') (b : ArithmeticFamilyModel E Δ 𝓖) {V S}
    (w : Siegel2.F.Subvariety2 D'.X 𝓕' V) (l : ∀ U y, D'.TorsionMatrixCompatibility U y → V ⊆ orbitSet Γ' (D'.subspaceSlice U y) → S ⊆ orbitSet Γ' (D'.subspaceSlice U y)) :
    ∃ W, Siegel2.F.Closed2 D'.X 𝓕' W ∧ ¬ V ⊆ W ∧ ∀ T, (∃ U y, D'.TorsionMatrixCompatibility U y ∧ T = orbitSet Γ' (D'.subspaceSlice U y)) →
      (T ∩ graphSpecialPoints D'.L D.L x).Nonempty → Siegel2.F.dim D'.X 𝓕' V + Siegel2.F.dim D'.X 𝓕' T < Siegel2.F.dim D'.X 𝓕' S → V ∩ T ⊆ W := by
  obtain ⟨s, s1, s2⟩ := box_weakly_special_dim_le v h g a a' b u w
  obtain ⟨Z, hZProp, hZApprox, hZRatio⟩ := b.exists_closed_defect_bound v zp s
  refine ⟨_, closed_fiber_slice h v g a' b hZProp u, fun l => hZApprox (s2 Z hZProp l), ?_⟩
  rintro _ ⟨K, y, k, rfl⟩ ⟨_, ⟨β, i, p, j, rfl⟩, f⟩ d _ ⟨y2, γ, i', q, j', rfl⟩
  by_contra hCubeAux
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, hJT e x y ∈ productSet3 e (orbitSet Γ {x}) V := fun y m => append_mem_productSet_iff.2 ⟨subset_arithmetic_saturation _ _ rfl, m⟩
  have hRatioAt := hZRatio _ (o _ y2) hCubeAux
  rw [defect_eq_of_isLeast v.n1 b.n t] at hRatioAt
  obtain ⟨G, m, rfl, c⟩ := change_support_weight_bound h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.finite_orbit_dim_eq _ _ (L.compatible_of_admissible m)).2, weight_product_eq_add h m] at hRatioAt
  rw [(a'.finite_orbit_dim_eq _ _ k).2] at d
  have hSdLe : D.sd x ≤ _ := periodCoordinate_mono (partner_le_of_admissible (admissible_firstProj h m))
  have hChainLe := (dim_mono9 v.n1 a'.n (l _ _ (secondSlice_fiber_eq h m).1 c)).trans (a'.finite_orbit_dim_eq _ _ (secondSlice_fiber_eq h m).1).2.le
  have mv : ∀ γ ∈ Γ', ∀ y ∈ D'.X, E.sd (hJT e x (act2 γ y)) ≤ E.sd (hJT e x y) := fun γ i y j => by
    have := b.height_arithmeticAction_le v ((g _).2 ⟨1, one_mem _, γ, i, rfl⟩) ((concat_mem_domain_iff h x y).2 ⟨u, j⟩)
    rwa [action_pair_concat, arithmeticAction_one_apply] at this
  have hMvMem := mv γ i' q j'.1
  have hInvMem := mv _ (inv_mem i) _ (arithmeticAction_mem_of_terms v.lv (a'.g1 i) j.1)
  have hTermBound := sd_product_le_of_partner h u (arithmeticAction_mem_of_terms v.lv (a'.g1 i) j.1) f
  obtain ⟨n, hStepEq⟩ := (v.energyBounds D' K y k).1 p j
  have hSdIn := height_append_le_add_dim v h u n (z := q) ⟨j'.1, by simpa using sub_mem j'.2 j.2⟩
  rw [arithmetic_action_inv_apply2] at hInvMem
  omega
omit h u in
theorem statement_of_arithmetic_data (zp : ZilberPink2) (h : ArithmeticFamilyModel D Γ 𝓕) : GraphAtypicalCovering D.L D.y₀ Γ := fun m L' P p V S w s => by
  obtain ⟨E, e, hDecomp⟩ := posDef_succ_smul_sub_of_form_le ⟨m, L', P, p⟩ D
  have a := isArithmeticSubgroup_of_bounds v.lv ((v.finiteIndex ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := exists_product_arithmetic_subgroup hDecomp v a h.ar
  unfold Subvariety2 at w
  unfold IsWeaklySpecial at s ⊢
  unfold dim chains2 Subvariety2
  rw [h.e] at w ⊢
  rw [specialSets_eq_orbitSet] at s ⊢
  exact exists_projective_relation v hDecomp (base_proof _) zp g (grading_rep v a) h (grading_rep v b) w fun U y k l => s.2 ⟨⟨U, y, k, rfl⟩, l⟩

end PureShimura2.FiniteCoords
