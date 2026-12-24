/- Reading edition
Compares weakly special box subvarieties with partner varieties, bounds their dimension,
relates restricted and full partner sets, bounds degrees on product points, and derives
specialisation density.
-/

import P.PureShimura.P.ProductDecompositionOfPeriodData
import P.PureShimura.A.AtypicalIntersectionMainConclusions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace
open Siegel4.FiniteIndexZilberPink (closed_iff2 subset_of_closed3)
variable {D D' E : Datum2} {Γ : Subgroup (IntGL D.n)} {𝓕 : Set (Vec2 D.n ℝ → ℂ)} (v : Environment) (zp : ZilberPink2)
include v

include zp in
theorem properties_of_model (h : ArithmeticFamilyModel D Γ 𝓕) : AtypicalIntersectionsContained D.L D.y₀ Γ ∧ AtypicalCurveFiniteness D.L D.y₀ Γ := by
  have k : ∀ V S, Siegel2.F.Subvariety2 D.X 𝓕 V → IsLeast {S | IsSpecialSet D.L D.y₀ Γ S ∧ V ⊆ S} S → ∃ W, Siegel2.F.Closed2 D.X 𝓕 W ∧
      ¬ V ⊆ W ∧ ∀ T, IsSpecialSet D.L D.y₀ Γ T → Siegel2.F.dim D.X 𝓕 V + Siegel2.F.dim D.X 𝓕 T < Siegel2.F.dim D.X 𝓕 S → V ∩ T ⊆ W :=
    fun V S w s => (h.exists_closed_defect_bound v zp w).imp fun W a => ⟨a.1, a.2.1, fun T t d p u => by_contra fun z => by
      have b := a.2.2 p u.1 z
      have := h.height_le_dim_of_special v t u.2
      rw [defect_eq_of_isLeast v.n1 h.n s] at b
      omega⟩
  have c : ∀ V S, Siegel2.F.Subvariety2 D.X 𝓕 V → Siegel2.F.dim D.X 𝓕 V = 1 → IsLeast {S | IsSpecialSet D.L D.y₀ Γ S ∧ V ⊆ S} S →
      ∃ F : Set (Vec2 D.n ℝ), F.Finite ∧ ∀ T, IsSpecialSet D.L D.y₀ Γ T → T ⊆ S → Siegel2.F.dim D.X 𝓕 T + 2 ≤ Siegel2.F.dim D.X 𝓕 S →
        ∀ J ∈ V ∩ T, ∃ γ ∈ Γ, act2 γ J ∈ F := fun V S w d s => by
    obtain ⟨W, a, b, c⟩ := k V S w s
    obtain ⟨i, cp, -, -, st⟩ := v.n1 _ _ _ h.n
    obtain ⟨f, u⟩ := cp _ (i V W w.1 a)
    refine ⟨_, f.image fun Y => Classical.epsilon (· ∈ Y), fun T t _ l J j => ?_⟩
    obtain ⟨Y, y, m⟩ := u.le ⟨j.1, c T t (by omega) j⟩
    have := (st Y y.1.1).2 V w ⟨y.1.2.trans inter_subset_left, fun z => b (z.trans (y.1.2.trans inter_subset_right))⟩
    obtain ⟨γ, g, _, rfl, z⟩ := (eq_of_subset_of_dim_le v.n1 h.n (h.point2 (subset_of_closed3 w.1 j.1)).1 y.1.1
      (h.orbitSet_subset_of_closed y.1.1.1 (singleton_subset_iff.2 m)) (by omega)).ge (Classical.epsilon_spec (p := (· ∈ Y)) y.1.1.2.1)
    exact ⟨γ, g, Y, y, z⟩
  unfold AtypicalIntersectionsContained AtypicalCurveFiniteness dim chains2 Subvariety2
  rw [h.e]
  exact ⟨fun V S w s => (k V S w s).imp fun _ a => ⟨a.1, a.2.1, fun T t _ => a.2.2 T t⟩, c⟩

section
variable {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : Vec2 D.n ℝ} (h : IsProductDatum e) {Γ' : Subgroup (IntGL D'.n)} {Δ : Subgroup (IntGL E.n)}
  {𝓕' : Set (Vec2 D'.n ℝ → ℂ)} {𝓖 : Set (Vec2 E.n ℝ → ℂ)} (g : IsProductSubgroup e Γ Γ' Δ) (a : ArithmeticFamilyModel D Γ 𝓕) (a' : ArithmeticFamilyModel D' Γ' 𝓕') (b : ArithmeticFamilyModel E Δ 𝓖)
  {V : Set (Vec2 D'.n ℝ)} (u : x ∈ D.X) (w : Siegel2.F.Subvariety2 D'.X 𝓕' V)
include h g a a' b u w
theorem box_weakly_special_dim_le : Siegel2.F.Subvariety2 E.X 𝓖 (productSet3 e (orbitSet Γ {x}) V) ∧ Siegel2.F.dim E.X 𝓖 (productSet3 e (orbitSet Γ {x}) V) ≤ Siegel2.F.dim D'.X 𝓕' V ∧
    ∀ W, Siegel2.F.Closed2 E.X 𝓖 W → V ⊆ certificateBoxes e x W → productSet3 e (orbitSet Γ {x}) V ⊆ W := by
  have mv : ∀ W, Siegel2.F.Closed2 E.X 𝓖 W → ∀ γ ∈ Γ, ∀ s t, hJT e s t ∈ W → hJT e (act2 γ s) t ∈ W := fun W c γ m s t k => by
    have := b.inv2 c ((g _).2 ⟨γ, m, 1, one_mem _, rfl⟩) k
    rwa [action_pair_concat, arithmeticAction_one_apply] at this
  have le : ∀ Y W, Siegel2.F.Closed2 E.X 𝓖 W → Y ⊆ certificateBoxes e x W → productSet3 e (orbitSet Γ {x}) Y ⊆ W := by
    rintro Y W c l _ ⟨_, ⟨γ, m, _, rfl, rfl⟩, y, t, rfl⟩
    exact mv W c γ m _ y (l t)
  have ge : ∀ W, Siegel2.F.Closed2 E.X 𝓖 W → W ⊆ productSet3 e (orbitSet Γ {x}) V → W ⊆ productSet3 e (orbitSet Γ {x}) (certificateBoxes e x W) := fun W c l z t => by
    obtain ⟨_, ⟨γ, m, s, rfl, rfl⟩, y, -, rfl⟩ := l t
    have := mv W c _ (inv_mem m) _ y t
    rw [arithmetic_action_inv_apply2] at this
    exact append_mem_productSet_iff.2 ⟨⟨γ, m, _, rfl, rfl⟩, this⟩
  have o : x ∈ orbitSet Γ {x} := subset_arithmetic_saturation _ _ rfl
  have cl := fun Y => closed_product_set h v g a a' b (V := Y) (a.point2 u).1.1
  have s : Siegel2.F.Subvariety2 E.X 𝓖 (productSet3 e (orbitSet Γ {x}) V) := ⟨cl V w.1, w.2.1.elim fun y t => ⟨_, append_mem_productSet_iff.2 ⟨o, t⟩⟩,
    fun A B p q l => (w.2.2 _ _ (closed_fiber_slice h v g a' b p u) (closed_fiber_slice h v g a' b q u) fun y t => l (append_mem_productSet_iff.2 ⟨o, t⟩)).imp
      (le V A p) (le V B q)⟩
  obtain ⟨c, c1, c2⟩ := ((v.n1 _ _ _ b.n).2.2.2.2 _ s).1.1
  refine ⟨s, ((v.n1 _ _ _ a'.n).2.2.2.2 _ w).1.2 ⟨fun i => certificateBoxes e x (c i), fun i j l => lt_of_le_not_ge (fun _ t => (c1 l).le t)
    fun t => (c1 l).not_ge ((ge _ (c2 j).1.1 (c2 j).2).trans (le _ _ (c2 i).1.1 t)), fun i => ⟨⟨closed_fiber_slice h v g a' b (c2 i).1.1 u,
      (c2 i).1.2.1.elim fun _ t => let ⟨_, _, y, t, _⟩ := ge _ (c2 i).1.1 (c2 i).2 t; ⟨y, t⟩, fun A B p q l => ?_⟩,
      fun y t => (append_mem_productSet_iff.1 ((c2 i).2 t)).2⟩⟩, le V⟩
  exact ((c2 i).1.2.2 _ _ (cl A p) (cl B q) fun z t => let ⟨s, m, y, t, k⟩ := ge _ (c2 i).1.1 (c2 i).2 t
    (l t).imp (fun t => ⟨s, m, y, t, k⟩) fun t => ⟨s, m, y, t, k⟩).imp (fun l y t => (append_mem_productSet_iff.1 (l t)).2) fun l y t => (append_mem_productSet_iff.1 (l t)).2
include zp
theorem exists_partner_of_degree_closure (d : ∀ W, Siegel2.F.Closed2 D'.X 𝓕' W → {y | E.sd (hJT e x y) ≤ D.sd x} ∩ V ⊆ W → V ⊆ W) :
    ∃ U y, D'.TorsionMatrixCompatibility U y ∧ V = orbitSet Γ' (D'.subspaceSlice U y) := by
  obtain ⟨s, s1, s2⟩ := box_weakly_special_dim_le v h g a a' b u w
  obtain ⟨Z, hZMem, hNotSubset, hZRest⟩ := b.exists_closed_defect_bound v zp s
  obtain ⟨y, ⟨hSdLe, y2⟩, hYNotMem⟩ := not_subset.1 fun l => hNotSubset (s2 Z hZMem (d _ (closed_fiber_slice h v g a' b hZMem u) l))
  obtain ⟨T, t⟩ := (b.snd v).2 _ s
  have o : ∀ y ∈ V, hJT e x y ∈ productSet3 e (orbitSet Γ {x}) V := fun y m => append_mem_productSet_iff.2 ⟨subset_arithmetic_saturation _ _ rfl, m⟩
  have k := hZRest _ (o y y2) hYNotMem
  rw [defect_eq_of_isLeast v.n1 b.n t] at k
  obtain ⟨G, m, rfl, l⟩ := change_support_weight_bound h v g a' b t.1.1 w (fun y m => t.1.2 (o y m)) y2
  rw [(b.finite_orbit_dim_eq _ _ (L.compatible_of_admissible m)).2, weight_product_eq_add h m] at k
  have : D.sd x ≤ _ := periodCoordinate_mono (partner_le_of_admissible (admissible_firstProj h m))
  have hSdLe : E.sd (hJT e x y) ≤ D.sd x := hSdLe
  obtain ⟨f1, f2⟩ := a'.finite_orbit_dim_eq _ _ (secondSlice_fiber_eq h m).1
  exact ⟨_, y, (secondSlice_fiber_eq h m).1, eq_of_subset_of_dim_le v.n1 a'.n w f1 l (by omega)⟩
end

omit v in
theorem restricted_partner_subset_partner {n m : ℕ} (L : LieLattice2 n) (L' : LieLattice2 m) (P) : imagePointsOfMorphisms L L' P ⊆ graphSpecialPoints L L' P := by
  rintro _ ⟨U, φ, ⟨a, b⟩, c, rfl⟩
  refine ⟨U.map (LinearMap.id.prod φ.mulVecLin), ?_, ?_, fun t ⟨s, _, k⟩ => ?_⟩
  · rintro _ ⟨s, u, rfl⟩ _ ⟨t, w, rfl⟩
    exact ⟨_, a s u t w, Prod.ext rfl (c s u t w)⟩
  · refine (PureShimura2.L.realSpan_le_iff (W := (Submodule.span ℝ _).comap (LinearMap.id.prod (realMatrix φ).mulVecLin))).2
      (fun s u => Submodule.subset_span ?_) b
    exact ⟨_, ⟨s, u, rfl⟩, Prod.ext rfl (PureShimura2.L.realMatrix_mulVec_cast φ s)⟩
  · obtain rfl : s = 0 := congrArg Prod.fst k
    obtain rfl : t = 0 := (congrArg Prod.snd k).symm.trans (mulVec_zero φ)
    exact (congrArg _ (funext fun _ => Rat.cast_zero)).trans (mulVec_zero _)
omit v in
theorem sd_product_le_of_partner {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : IsProductDatum e) {x y} (u : x ∈ D.X) (w : y ∈ D'.X) (a : y ∈ graphSpecialPoints D'.L D.L x) :
    E.sd (hJT e x y) ≤ D.sd x := by
  obtain ⟨G, a, b, c⟩ := a
  refine (specialDim_product_le h (G := G.map (concatLinear ℚ e)) ⟨(concat_mem_domain_iff h x y).2 ⟨u, w⟩, ?_, (Submodule.span_le (p := (project2 _).comap (concatLinear ℝ e))).2 ?_ b⟩).trans
    (add_le_of_nonpos_right ((periodCoordinate_mono inf_le_left).trans ?_))
  · rintro _ ⟨p, s, rfl⟩ _ ⟨q, t, rfl⟩
    exact ⟨_, a p s q t, (ad_concat_mulVec h _ _ _ _).symm⟩
  · rintro _ ⟨p, s, rfl⟩
    exact (congrArg (· ∈ project2 _) (cast_concat p.1 p.2)).mp (L.cast_mem_realSpan ⟨p, s, rfl⟩)
  · suffices k : project2 (tensor2 e (G.map (concatLinear ℚ e))) ⊓ D'.pp y = ⊥ from le_of_eq (by rw [Datum2.hFinMod, k, finrank_bot]; rfl)
    refine eq_bot_iff.2 fun t s => ?_
    have : ad D'.L ℝ y *ᵥ t = 0 := L.ad_mulVec_mem_of_generators (W := ⊥) (U := tensor2 e (G.map (concatLinear ℚ e))) (fun r ⟨p, i, j⟩ => c r (by
      obtain ⟨hFstZero, hSndEq⟩ : p.1 = 0 ∧ p.2 = r := (concat_inj_iff _ _ _ _).1 j
      rw [← hFstZero, ← hSndEq]
      exact i)) t s.1
    exact neg_eq_zero.1 ((L.ad_sq_on_pp_eq_neg w s.2).symm.trans (by rw [this, mulVec_zero]))
include zp in
theorem specialisation_dense_of_log (h : ArithmeticFamilyModel D Γ 𝓕) : DensityImpliesSpecial D.L D.y₀ Γ := fun m L' P p V w => by
  suffices k : IsZariskiDenseIn D.L D.y₀ Γ (graphSpecialPoints D.L L' P) V → IsWeaklySpecial D.L D.y₀ Γ V from
    ⟨fun d => k fun W c l => d W c ((inter_subset_inter_left _ (restricted_partner_subset_partner _ _ P)).trans l), k⟩
  obtain ⟨E, e, hDecomp⟩ := posDef_succ_smul_sub_of_form_le ⟨m, L', P, p⟩ D
  have a := isArithmeticSubgroup_of_bounds v.lv ((v.finiteIndex ⟨m, L', P, p⟩).1 3 three_pos)
  obtain ⟨Δ, g, b⟩ := exists_product_arithmetic_subgroup hDecomp v a h.ar
  unfold Subvariety2 at w
  unfold IsZariskiDenseIn IsWeaklySpecial
  rw [h.e] at w ⊢
  rw [specialSets_eq_orbitSet]
  exact fun d => exists_partner_of_degree_closure v zp hDecomp g (grading_rep v a) h (grading_rep v b) (base_proof _) w fun W c l => d W c fun y t =>
    l ⟨sd_product_le_of_partner hDecomp (base_proof _) (subset_of_closed3 w.1 t.2) t.1, t.2⟩

end PureShimura2.FiniteCoords
