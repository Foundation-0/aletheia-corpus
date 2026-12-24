/- Reading edition
Decomposes subspaces, admissible data, weights, arithmetic subgroups and closed sets for a
product domain into first-factor projections and second-factor slices, proving closedness
and additivity of weights.
-/

import P.PureShimura.A.AtypicalSetsAndArithmeticStructure
import P.PureShimura.P.ProductModularFormSlices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteCoords
open Matrix Set PureShimura2.HasLocalProductExpansion PureShimura2.LinearGroup PureShimura2.LinearGroup.isChartPlace Module
open Siegel4.FiniteIndexZilberPink (closed_iff2 subset_of_closed3)
variable {D D' E : Datum2} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : Vec2 D.n ℝ} {y : Vec2 D'.n ℝ} {G : RationalSubspace E.n}

variable (e) in
def firstProjectionSubspace (G : RationalSubspace E.n) : RationalSubspace D.n := (G.comap (concatLinear ℚ e)).map (LinearMap.fst ℚ _ _)
variable (e) in
def tensor2 (G : RationalSubspace E.n) : RationalSubspace D'.n := (G.comap (concatLinear ℚ e)).comap (LinearMap.inr ℚ _ _)
theorem mem_firstProjection_iff {a} : a ∈ firstProjectionSubspace e G ↔ ∃ b, hJT e a b ∈ G := ⟨fun ⟨p, u, k⟩ => ⟨p.2, k ▸ u⟩, fun ⟨b, u⟩ => ⟨(a, b), u, rfl⟩⟩
theorem mem_secondSlice_iff {b} : b ∈ tensor2 e G ↔ hJT e 0 b ∈ G := Iff.rfl
theorem linearMap_comp_append (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ hJT e x y = hJT e (φ ∘ x) (φ ∘ y) := map_concat_comp x y φ
theorem mem_realSpan_secondSlice_iff : y ∈ project2 (tensor2 e G) ↔ hJT e 0 y ∈ project2 G := by
  simp only [L.mem_real_span_iff_rho_add_central, linearMap_comp_append, mem_secondSlice_iff]
  exact forall_congr' fun φ => by rw [show φ ∘ (0 : Vec2 D.n ℝ) = 0 from funext fun _ => φ.map_zero]
theorem mem_realSpan_firstProj_iff : x ∈ project2 (firstProjectionSubspace e G) ↔ ∃ y, hJT e x y ∈ project2 G := by
  refine ⟨fun u => ?_, fun ⟨y, u⟩ => L.mem_real_span_iff_rho_add_central.2 fun φ => mem_firstProjection_iff.2 ⟨_, linearMap_comp_append φ ▸ L.mem_real_span_iff_rho_add_central.1 u φ⟩⟩
  obtain ⟨p, a, b⟩ := (L.realSpan_le_iff (W := ((project2 G).comap (concatLinear ℝ e)).map (LinearMap.fst ℝ _ _))).2 (fun a u =>
    let ⟨b, u⟩ := mem_firstProjection_iff.1 u; ⟨(countable_algebraicClosure_rat a, countable_algebraicClosure_rat b), (congrArg (· ∈ project2 G) (cast_concat a b)).mp (L.cast_mem_realSpan u), rfl⟩) u
  exact ⟨p.2, b ▸ a⟩
variable (e) in
def certificateBoxes (x : Vec2 D.n ℝ) (W : Set (Vec2 E.n ℝ)) : Set (Vec2 D'.n ℝ) := {y | hJT e x y ∈ W}
variable (e) in
def productSet3 (Z : Set (Vec2 D.n ℝ)) (V : Set (Vec2 D'.n ℝ)) : Set (Vec2 E.n ℝ) := {z | ∃ x ∈ Z, ∃ y ∈ V, z = hJT e x y}
theorem append_mem_productSet_iff {Z V} : hJT e x y ∈ productSet3 e Z V ↔ x ∈ Z ∧ y ∈ V :=
  ⟨fun ⟨_, a, _, b, k⟩ => let ⟨c, d⟩ := (concat_inj_iff _ _ _ _).1 k; ⟨c ▸ a, d ▸ b⟩, fun u => ⟨_, u.1, _, u.2, rfl⟩⟩
variable (e) in
def productGLHom : IntGL D.n × IntGL D'.n →* IntGL E.n :=
  MonoidHom.mk' (fun p => pair2 e p.1 p.2) fun p q => Units.ext (map_mul (scaledBoxBudget ℤ e) (p.1.1, p.2.1) (q.1.1, q.2.1))
variable (e) in
def IsProductSubgroup (Γ : Subgroup (IntGL D.n)) (Γ' : Subgroup (IntGL D'.n)) (Δ : Subgroup (IntGL E.n)) : Prop :=
  ∀ γ, γ ∈ Δ ↔ ∃ α ∈ Γ, ∃ β ∈ Γ', γ = pair2 e α β

variable (h : IsProductDatum e)
include h
theorem admissible_firstProj (a : E.IsAdmissibleExtension G (hJT e x y)) : D.IsAdmissibleExtension (firstProjectionSubspace e G) x :=
  ⟨((concat_mem_domain_iff h x y).1 a.1).1, fun _ u _ v => let ⟨_, u⟩ := mem_firstProjection_iff.1 u; let ⟨_, v⟩ := mem_firstProjection_iff.1 v
    mem_firstProjection_iff.2 ⟨_, (congrArg (· ∈ G) (ad_concat_mulVec h _ _ _ _)).mp (a.2.1 _ u _ v)⟩, mem_realSpan_firstProj_iff.2 ⟨y, a.2.2⟩⟩
theorem secondSlice_fiber_eq (a : E.IsAdmissibleExtension G (hJT e x y)) : D'.TorsionMatrixCompatibility (tensor2 e G) y ∧ certificateBoxes e x (E.subspaceSlice G (hJT e x y)) = D'.subspaceSlice (tensor2 e G) y := by
  obtain ⟨b, c⟩ := (concat_mem_domain_iff h x y).1 a.1
  refine ⟨⟨c, fun s u t v => ?_, fun s u => mem_realSpan_secondSlice_iff.2 ?_⟩, Set.ext fun t => and_congr ((concat_mem_domain_iff h x t).trans (and_iff_right b)) ?_⟩
  · have := a.2.1 _ (mem_secondSlice_iff.1 u) _ (mem_secondSlice_iff.1 v)
    rwa [ad_concat_mulVec h, mulVec_zero] at this
  · have : ad E.L ℝ _ *ᵥ _ ∈ _ := L.realSpan_isSub a.2.1 _ a.2.2 _ (mem_realSpan_secondSlice_iff.1 (L.cast_mem_realSpan u))
    rwa [ad_concat_mulVec h, mulVec_zero] at this
  · rw [concat_sub, sub_self, mem_realSpan_secondSlice_iff]
theorem append_mem_pp_iff {a b} : hJT e a b ∈ E.pp (hJT e x y) ↔ a ∈ D.pp x ∧ b ∈ D'.pp y := by
  refine ⟨fun ⟨z, k⟩ => ?_, fun ⟨⟨s, u⟩, t, v⟩ => ⟨hJT e s t, u ▸ v ▸ ad_concat_mulVec h _ _ _ _⟩⟩
  obtain ⟨s, t, rfl⟩ := exists_concat_eq e z
  obtain ⟨u, v⟩ := (concat_inj_iff _ _ _ _).1 ((ad_concat_mulVec h _ _ _ _).symm.trans k)
  exact ⟨⟨s, u⟩, t, v⟩
theorem weight_product_eq_add (a : E.IsAdmissibleExtension G (hJT e x y)) : E.hFinMod G (hJT e x y) = D.hFinMod (firstProjectionSubspace e G) x + D'.hFinMod (tensor2 e G) y := by
  let Q := (project2 G ⊓ E.pp (hJT e x y)).comap (concatLinear ℝ e)
  have q : finrank ℝ ↥(project2 G ⊓ E.pp (hJT e x y)) = finrank ℝ Q := by
    rw [← Submodule.map_comap_eq_of_surjective (f := concatLinear ℝ e) (fun z => let ⟨s, t, k⟩ := exists_concat_eq e z; ⟨(s, t), k.symm⟩)
      (project2 G ⊓ E.pp (hJT e x y))]
    exact (Submodule.equivMapOfInjective _ (fun p q k => Prod.ext ((concat_inj_iff _ _ _ _).1 k).1 ((concat_inj_iff _ _ _ _).1 k).2) Q).finrank_eq.symm
  have r := ((LinearMap.fst ℝ _ _).domRestrict Q).finrank_range_add_finrank_ker
  have r1 : Q.map (LinearMap.fst ℝ _ _) = project2 (firstProjectionSubspace e G) ⊓ D.pp x := by
    refine le_antisymm (fun _ ⟨p, u, k⟩ => k ▸ ⟨mem_realSpan_firstProj_iff.2 ⟨_, u.1⟩, ((append_mem_pp_iff h).1 u.2).1⟩) fun s u => ?_
    obtain ⟨t, v⟩ := mem_realSpan_firstProj_iff.1 u.1
    have w : ad E.L ℝ _ *ᵥ ad E.L ℝ _ *ᵥ _ ∈ _ := L.realSpan_isSub a.2.1 _ a.2.2 _ (L.realSpan_isSub a.2.1 _ a.2.2 _ v)
    rw [ad_concat_mulVec h, ad_concat_mulVec h, L.ad_sq_on_pp_eq_neg (admissible_firstProj h a).1 u.2] at w
    exact neg_mem_iff.1 ⟨(_, _), ⟨w, (append_mem_pp_iff h).2 ⟨neg_mem u.2, _, rfl⟩⟩, rfl⟩
  have r2 : Q ⊓ LinearMap.ker (LinearMap.fst ℝ _ _) = (project2 (tensor2 e G) ⊓ D'.pp y).map (LinearMap.inr ℝ _ _) := by
    refine le_antisymm (fun ⟨s, t⟩ u => ?_) fun _ ⟨t, u, k⟩ => k ▸ ⟨⟨mem_realSpan_secondSlice_iff.1 u.1, (append_mem_pp_iff h).2 ⟨zero_mem _, u.2⟩⟩, rfl⟩
    obtain rfl : s = 0 := u.2
    exact ⟨t, ⟨mem_realSpan_secondSlice_iff.2 u.1.1, ((append_mem_pp_iff h).1 u.1.2).2⟩, rfl⟩
  rw [LinearMap.range_domRestrict, r1, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq Q,
    Submodule.map_comap_subtype, r2, ← (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq, ← q,
    L.finrank_inf_pp_eq_two_mul (L.compatible_of_admissible a), L.finrank_inf_pp_eq_two_mul (L.compatible_of_admissible (admissible_firstProj h a)), L.finrank_inf_pp_eq_two_mul (secondSlice_fiber_eq h a).1] at r
  omega
theorem specialDim_product_le (a : E.IsAdmissibleExtension G (hJT e x y)) : E.sd (hJT e x y) ≤ D.sd x + D'.hFinMod (tensor2 e G ⊓ D'.partner y) y := by
  obtain ⟨b, c⟩ := (concat_mem_domain_iff h x y).1 a.1
  have k : E.partner (hJT e x y) ≤ ((D.partner x).prod (D'.partner y)).map (concatLinear ℚ e) := partner_le_of_admissible ⟨a.1, by
    rintro _ ⟨p, u, rfl⟩ _ ⟨q, v, rfl⟩
    exact ⟨(_, _), ⟨(L.admissible_minimal_subspace b).2.1 _ u.1 _ v.1, (L.admissible_minimal_subspace c).2.1 _ u.2 _ v.2⟩, (ad_concat_mulVec h _ _ _ _).symm⟩,
    L.mem_real_span_iff_rho_add_central.2 fun φ => ⟨(_, _), ⟨L.mem_real_span_iff_rho_add_central.1 (L.admissible_minimal_subspace b).2.2 φ, L.mem_real_span_iff_rho_add_central.1 (L.admissible_minimal_subspace c).2.2 φ⟩, (linearMap_comp_append φ).symm⟩⟩
  have k' : ∀ s t, hJT e s t ∈ E.partner (hJT e x y) → s ∈ D.partner x ∧ t ∈ D'.partner y := fun s t u =>
    let ⟨_, v, w⟩ := k u; let ⟨hWidthBound, periodVector3⟩ := (concat_inj_iff _ _ _ _).1 w; ⟨hWidthBound ▸ v.1, periodVector3 ▸ v.2⟩
  exact (weight_product_eq_add h (L.admissible_minimal_subspace a.1)).le.trans (add_le_add (periodCoordinate_mono fun s u => (mem_firstProjection_iff.1 u).elim fun t w => (k' s t w).1)
    (periodCoordinate_mono fun t u => ⟨partner_le_of_admissible a u, (k' 0 t u).2⟩))

variable {Γ : Subgroup (IntGL D.n)} {Γ' : Subgroup (IntGL D'.n)} {Δ : Subgroup (IntGL E.n)} (v : Environment)
include v
theorem level_three_isProduct : IsProductSubgroup e (D.level2 3) (D'.level2 3) (E.level2 3) := mem_congruence_product_iff h v.lv dvd_rfl
theorem exists_product_arithmetic_subgroup (a : IsArithmeticSubgroup D.L D.y₀ Γ) (a' : IsArithmeticSubgroup D'.L D'.y₀ Γ') : ∃ Δ, IsProductSubgroup e Γ Γ' Δ ∧ IsArithmeticSubgroup E.L E.y₀ Δ := by
  obtain ⟨a, T, t, b⟩ := a
  obtain ⟨a', T', t', b'⟩ := a'
  obtain ⟨-, R, r, c⟩ := isArithmeticSubgroup_of_bounds v.lv ((v.finiteIndex E).1 3 three_pos)
  refine ⟨(Γ.prod Γ').map (productGLHom e), fun γ => ⟨fun ⟨p, u, k⟩ => ⟨_, u.1, _, u.2, k.symm⟩, fun ⟨α, u, β, w, k⟩ =>
    ⟨(α, β), ⟨u, w⟩, k.symm⟩⟩, fun _ ⟨p, u, k⟩ => k ▸ (isAut_pair_iff h _ _).2 ⟨a _ u.1, a' _ u.2⟩, _,
    r.image2 (fun s p => s * productGLHom e p) (t.prod t'), fun γ g => ?_⟩
  obtain ⟨s, u, k⟩ := c γ g
  obtain ⟨α, m, β, m', k⟩ := (level_three_isProduct h v _).1 k
  obtain ⟨i, w, l⟩ := b α (isAut_unipotent_real v.lv m)
  obtain ⟨i', w', l'⟩ := b' β (isAut_unipotent_real v.lv m')
  refine ⟨_, ⟨s, u, (i, i'), ⟨w, w'⟩, rfl⟩, (i, i')⁻¹ * (α, β), ⟨l, l'⟩, ?_⟩
  rw [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, k]
  rfl

variable {𝓕 : Set (Vec2 D.n ℝ → ℂ)} {𝓕' : Set (Vec2 D'.n ℝ → ℂ)} {𝓖 : Set (Vec2 E.n ℝ → ℂ)} (g : IsProductSubgroup e Γ Γ' Δ)
  (a : ArithmeticFamilyModel D Γ 𝓕) (a' : ArithmeticFamilyModel D' Γ' 𝓕') (b : ArithmeticFamilyModel E Δ 𝓖) {W : Set (Vec2 E.n ℝ)} {Z : Set (Vec2 D.n ℝ)} {V : Set (Vec2 D'.n ℝ)}
include g a' b
theorem closed_fiber_slice (w : Siegel2.F.Closed2 E.X 𝓖 W) (u : x ∈ D.X) : Siegel2.F.Closed2 D'.X 𝓕' (certificateBoxes e x W) := by
  obtain ⟨c, d⟩ := closed_iff2.1 ((b.cl W).1 w).1
  refine (a'.cl _).2 ⟨closed_iff2.2 ⟨fun y t => ((concat_mem_domain_iff h x y).1 (c t)).2, fun y t n => ?_⟩, orbit_eq_saturation.2 fun β m y t => ?_⟩
  · obtain ⟨f, f1, f2, hCombined3⟩ := d _ ((concat_mem_domain_iff h x y).2 ⟨u, t⟩) n
    exact ⟨_, growth_restrict_right_slice h v.ch f1 u, f2, fun s k => hCombined3 _ k⟩
  · have := b.inv2 w ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) t
    rwa [action_pair_concat, arithmeticAction_one_apply] at this
theorem change_support_weight_bound (s : IsSpecialSet E.L E.y₀ Δ W) (f : Siegel2.F.Subvariety2 D'.X 𝓕' V) (l : V ⊆ certificateBoxes e x W) (u : y ∈ V) :
    ∃ G, E.IsAdmissibleExtension G (hJT e x y) ∧ W = orbitSet Δ (E.subspaceSlice G (hJT e x y)) ∧ V ⊆ orbitSet Γ' (D'.subspaceSlice (tensor2 e G) y) := by
  obtain ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, z⟩ := a'.gen V f _ ((to_countable {G | ∃ t, E.IsAdmissibleExtension G (hJT e x t) ∧
    W = orbitSet Δ (E.subspaceSlice G (hJT e x t))}).image fun G => orbitSet Γ' (certificateBoxes e x (domain2 E.L E.y₀ G))) (by
      rintro _ ⟨G, ⟨t, m, -⟩, rfl⟩
      simp only [(admissible_compatible_and_domain_eq m).2, (secondSlice_fiber_eq h m).2]
      exact (a'.finite_orbit_dim_eq _ _ (secondSlice_fiber_eq h m).1).1.1) fun t w =>
    let ⟨G, m, k⟩ := b.exists_admissible_of_special v s (l w); ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, subset_arithmetic_saturation _ _ ⟨m.1, m.2.2⟩⟩
  obtain ⟨β, i, r, w, rfl⟩ := z u
  have j := (g _).2 ⟨1, one_mem _, β, i, rfl⟩
  obtain ⟨G', c, d⟩ := exists_sub_image_domain v.lv (b.g1 j) m.2.1
  have o : ∀ r, hJT e x r ∈ domain2 E.L E.y₀ G → hJT e x (act2 β r) ∈ domain2 E.L E.y₀ G' := fun r w =>
    d.le ⟨_, w, by rw [action_pair_concat, arithmeticAction_one_apply]⟩
  have m' : E.IsAdmissibleExtension G' (hJT e x (act2 β r)) := ⟨(o r w).1, c, (o r w).2⟩
  refine ⟨G', m', by rw [k, ← (admissible_compatible_and_domain_eq m').2, ← d, orbitSet_image_of_mem j, (admissible_compatible_and_domain_eq m).2], z.trans ?_⟩
  rw [← (secondSlice_fiber_eq h m').2, ← (admissible_compatible_and_domain_eq m').2]
  exact (orbitSet_image_of_mem i _).ge.trans (orbitSet_mono fun _ ⟨r, w, k⟩ => k ▸ o r w)
include a
theorem closed_product_set (z : Siegel2.F.Closed2 D.X 𝓕 Z) (w : Siegel2.F.Closed2 D'.X 𝓕' V) : Siegel2.F.Closed2 E.X 𝓖 (productSet3 e Z V) := by
  obtain ⟨c, d⟩ := closed_iff2.1 ((a.cl Z).1 z).1
  obtain ⟨c', d'⟩ := closed_iff2.1 ((a'.cl V).1 w).1
  refine (b.cl _).2 ⟨closed_iff2.2 ⟨fun _ ⟨x, s, y, t, k⟩ => k ▸ (concat_mem_domain_iff h x y).2 ⟨c s, c' t⟩, fun p t n => ?_⟩,
    orbit_eq_saturation.2 fun γ m _ ⟨x, s, y, t, k⟩ => ?_⟩
  · obtain ⟨x, y, rfl⟩ := exists_concat_eq e p
    rcases not_and_or.1 (mt append_mem_productSet_iff.2 n) with n | n
    · obtain ⟨f, f1, f2, hCombined3⟩ := d x ((concat_mem_domain_iff h x y).1 t).1 n
      exact ⟨_, growth_pullback_left h v.ch f1, by rwa [concat_left_part], fun _ ⟨r, s, _, _, k⟩ => by rw [k, concat_left_part]; exact hCombined3 r s⟩
    · obtain ⟨f, f1, f2, hCombined3⟩ := d' y ((concat_mem_domain_iff h x y).1 t).2 n
      exact ⟨_, growth_pullback_right h v.ch f1, by rwa [concat_right_part], fun _ ⟨_, _, r, s, k⟩ => by rw [k, concat_right_part]; exact hCombined3 r s⟩
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    exact ⟨_, a.inv2 z i s, _, a'.inv2 w j t, k ▸ action_pair_concat _ _ _ _⟩

end PureShimura2.FiniteCoords
