/- Reading edition
Relates locus inclusion to intersection dimensions and tangent spaces, establishes
arithmetic invariance, and derives bounded enlargements of compatible loci under
additional hypotheses.
-/

import P.Shimura.M.ModularActionOrbitBasics
import P.PureShimura.S.SliceDimensionAndCompatibilityBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open PureShimura2 PureShimura2.L Matrix Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
section
variable {D : Datum2} {U V : RationalSubspace D.n} {y y' : Vec2 D.n ℝ} {γ : IntGL D.n}
theorem partner_preserves_subspace (h : D.TorsionMatrixCompatibility U y) : ∀ a ∈ D.partner y, ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U := by
  let N : RationalSubspace D.n :=
    { carrier := {a | ∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U}
      add_mem' := fun a b x u => by rw [ad_add, add_mulVec]; exact add_mem (a x u) (b x u)
      zero_mem' := fun x _ => by rw [ad_zero, zero_mulVec]; exact zero_mem _
      smul_mem' := fun c _ a x u => by rw [ad_smul, smul_mulVec]; exact U.smul_mem c (a x u) }
  suffices D.partner y ≤ N from fun a u => this u
  refine sInf_le (show D.Sub N ∧ y ∈ project2 N from ⟨fun a u b v x w => ?_, mem_real_span_iff_rho_add_central.2 fun φ x w => ?_⟩)
  · rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact sub_mem (u _ (v x w)) (v _ (u x w))
  · rw [← functional_comp_ad_mulVec]; exact mem_real_span_iff_rho_add_central.1 (h.2.2 x w) φ
theorem real_cast_mulVec_eq_arithmetic_action (γ : IntGL D.n) (y : Vec2 D.n ℝ) : realMatrix (castMap2 γ) *ᵥ y = act2 γ y := by
  have : realMatrix (castMap2 γ) = γ.1.map (Int.cast : ℤ → ℝ) := by ext i j; simp [realMatrix, castMap2]
  rw [this]; rfl
theorem locus_mono2 (h : U ≤ V) : D.subspaceSlice U y ⊆ D.subspaceSlice V y := fun _ a => ⟨a.1, realSpan_le_realSpan_iff.2 h a.2⟩
variable (x : LieAndAnalyticInputs)
include x
theorem dim_le_inf_dim_of_locus_subset (h : D.TorsionMatrixCompatibility U y) (h' : D.TorsionMatrixCompatibility V y) (s : D.subspaceSlice U y ⊆ D.subspaceSlice V y) : D.hFinMod U y ≤ D.hFinMod (U ⊓ V) y :=
  ((x.energyBounds D U y h).2.1 _ (compatible_inf h h') fun _ a => ⟨a.1, by rw [realSpan_inf]; exact ⟨a.2, (s a).2⟩⟩).1
theorem locus_subset_of_dim_le_inf_dim (h : D.TorsionMatrixCompatibility U y) (h' : D.TorsionMatrixCompatibility V y) (s : D.hFinMod U y ≤ D.hFinMod (U ⊓ V) y) : D.subspaceSlice U y ⊆ D.subspaceSlice V y :=
  (((x.energyBounds D _ y (compatible_inf h h')).2.1 U h (locus_mono2 inf_le_left)).2 s).ge.trans (locus_mono2 inf_le_right)
omit x in
theorem real_inf_pp_le_of_dim_le_inf_dim (h : D.TorsionMatrixCompatibility U y) (h' : D.TorsionMatrixCompatibility V y) (s : D.hFinMod U y ≤ D.hFinMod (U ⊓ V) y) : project2 U ⊓ D.pp y ≤ project2 V :=
  (Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (realSpan_le_realSpan_iff.2 inf_le_left))
    (by rw [finrank_inf_pp_eq_two_mul h, finrank_inf_pp_eq_two_mul (compatible_inf h h')]; omega)).ge.trans (inf_le_left.trans (realSpan_le_realSpan_iff.2 inf_le_right))
theorem arithmetic_action_preserves_geometry (g : PureShimura2.IsAut2 D.L D.y₀ γ) (h : D.TorsionMatrixCompatibility U y) : D.TorsionMatrixCompatibility (U.map (castMap2 γ).mulVecLin) (act2 γ y) ∧
    act2 γ '' D.subspaceSlice U y = D.subspaceSlice (U.map (castMap2 γ).mulVecLin) (act2 γ y) ∧ D.hFinMod (U.map (castMap2 γ).mulVecLin) (act2 γ y) = D.hFinMod U y ∧
    D.partner (act2 γ y) = (D.partner y).map (castMap2 γ).mulVecLin ∧ (D.IsMinimalLie U y → D.IsMinimalLie (U.map (castMap2 γ).mulVecLin) (act2 γ y)) := by
  have := x.map_arithmeticAction2 D D _ U y ((x.lv D 1).2 γ g) h
  rwa [show (realMatrix (castMap2 γ)).mulVec = act2 γ from funext (real_cast_mulVec_eq_arithmetic_action γ)] at this
theorem sd_arithmetic_action (g : PureShimura2.IsAut2 D.L D.y₀ γ) (h : y ∈ D.X) : D.sd (act2 γ y) = D.sd y := by
  obtain ⟨-, -, a, b, -⟩ := arithmetic_action_preserves_geometry x g (compatible_of_admissible (admissible_minimal_subspace h))
  rw [Datum2.sd, b, a]; rfl
omit x in
theorem map_inverse_map_eq_self (γ : IntGL D.n) (U : RationalSubspace D.n) : (U.map (castMap2 γ).mulVecLin).map (castMap2 γ⁻¹).mulVecLin = U := by
  rw [← Submodule.map_comp, ← mulVecLin_mul, show castMap2 γ⁻¹ * castMap2 γ = 1 from (cast_integral_matrix_inv_products (R := ℚ) γ).2, mulVecLin_one, Submodule.map_id]
theorem size_preserved_level_three (consequence_of_common_and_shared : FinitenessEstimates.BoundedInvariantProjector) (g : γ ∈ D.level2 3) (h : D.TorsionMatrixCompatibility U y) {n : ℕ} (d : D.PrimePowerOrbitLocalSpec U n) : D.PrimePowerOrbitLocalSpec (U.map (castMap2 γ).mulVecLin) n := by
  obtain ⟨v, hv⟩ := ((x.overflow_le_bucket_capacity D U y h).2.1 n).1 d
  exact ((x.overflow_le_bucket_capacity D _ _ (arithmetic_action_preserves_geometry x (((x.lv D 3).1 γ).1 g).1 h).1).2.1 n).2 ⟨_, ((consequence_of_common_and_shared D).choose_spec U y n v h hv).2.2 γ g⟩
theorem small_preserved_level_three (consequence_of_common_and_shared : FinitenessEstimates.BoundedInvariantProjector) (g : γ ∈ D.level2 3) {c : ℝ} (h : H.Small2 D y c) : H.Small2 D (act2 γ y) c := by
  obtain ⟨U, X, a1, a2, a3, hUSpec, hRest⟩ := h
  obtain ⟨-, -, -, b1, b2⟩ := arithmetic_action_preserves_geometry x (((x.lv D 3).1 γ).1 g).1 a2.1
  exact ⟨_, X, fun e => a1 (by rw [← map_inverse_map_eq_self γ U, e, Submodule.map_bot]), b2 a2, b1 ▸ Submodule.map_mono a3, size_preserved_level_three x consequence_of_common_and_shared g a2.1 hUSpec, hRest⟩
theorem exists_uniform_sup_size_bound (consequence_of_common_and_shared : FinitenessEstimates.BoundedInvariantProjector) (D : Datum2) (N : ℕ) : ∃ N', ∀ (U V : RationalSubspace D.n) y, D.TorsionMatrixCompatibility U y → D.TorsionMatrixCompatibility V y → D.TorsionMatrixCompatibility (U ⊔ V) y →
    (∃ n ≤ N, D.PrimePowerOrbitLocalSpec U n) → (∃ n ≤ N, D.PrimePowerOrbitLocalSpec V n) → ∃ n ≤ N', D.PrimePowerOrbitLocalSpec (U ⊔ V) n := by
  classical
  obtain ⟨c, PP, c0, hr⟩ := x.red D
  have f := PP.finite_toSet.biUnion fun P _ => (Set.finite_Iic N).biUnion fun n _ => x.find D P c n c0
  obtain ⟨N', hN⟩ := ((f.prod f).image fun p => if h : ∃ n, D.PrimePowerOrbitLocalSpec (p.1 ⊔ p.2) n then h.choose else 0).bddAbove
  refine ⟨N', fun U V y a b s ⟨n, n1, neg_one_zpow_mul_self3⟩ ⟨m, m1, rho_inv_mul_rho⟩ => ?_⟩
  obtain ⟨γ, g, P, p, r⟩ := hr y a.1
  have g' := (((x.lv D 3).1 γ).1 g).1
  have s' := (arithmetic_action_preserves_geometry x g' s).1
  have e := (x.overflow_le_bucket_capacity D _ _ s').1
  have d := size_preserved_level_three x consequence_of_common_and_shared (inv_mem g) s' e.choose_spec
  rw [map_inverse_map_eq_self] at d
  refine ⟨_, hN ⟨(U.map (castMap2 γ).mulVecLin, V.map (castMap2 γ).mulVecLin), ⟨Set.mem_biUnion p (Set.mem_biUnion n1 ⟨size_preserved_level_three x consequence_of_common_and_shared g a neg_one_zpow_mul_self3, _, r, (arithmetic_action_preserves_geometry x g' a).1⟩),
    Set.mem_biUnion p (Set.mem_biUnion m1 ⟨size_preserved_level_three x consequence_of_common_and_shared g b rho_inv_mul_rho, _, r, (arithmetic_action_preserves_geometry x g' b).1⟩)⟩, ?_⟩, d⟩
  simp only [← Submodule.map_sup, dif_pos e]
theorem exists_bounded_larger_dimension (consequence_of_common_and_shared : FinitenessEstimates.BoundedInvariantProjector) (exists_iterated_contraction : LinearGroup.BoundedSymplecticDiagonalization) (D : Datum2) (N c : ℕ) : ∃ N', ∀ (U : RationalSubspace D.n) y y' t, D.TorsionMatrixCompatibility U y →
    D.subspaceSlice U y ⊆ D.subspaceSlice (D.partner y) y → y' ∈ D.subspaceSlice U y → LinearGroup.RationalSlTwoFrame D U t y' → (∃ n ≤ N, D.PrimePowerOrbitLocalSpec U n) → H.Small2 D y' c →
      ∃ V, D.TorsionMatrixCompatibility V y ∧ D.subspaceSlice V y ⊆ D.subspaceSlice (D.partner y) y ∧ D.hFinMod U y < D.hFinMod V y ∧ ∃ n ≤ N', D.PrimePowerOrbitLocalSpec V n := by
  obtain ⟨N', hN⟩ := exists_uniform_sup_size_bound x consequence_of_common_and_shared D (max N c)
  refine ⟨N', fun U y y' t h s w p ⟨n, n1, neg_one_zpow_mul_self3⟩ ⟨V, m, v0, v1, v2, v3, hV⟩ => ?_⟩
  have h' := compatible_of_mem_slice h w
  have nm := compatible_of_admissible (admissible_minimal_subspace h.1)
  have am := ((x.hBlock5 D _ y).1 (admissible_minimal_subspace h.1)).1 y' (s w)
  have hVLeInf : V ≤ D.partner y := v2.trans (sInf_le ⟨am.2.1, am.2.2⟩)
  have k : D.TorsionMatrixCompatibility (U ⊔ V) y' := by
    refine ⟨w.1, fun a ha b hb => ?_, fun a ha => ?_⟩
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      obtain ⟨b, b1, b', b2, rfl⟩ := Submodule.mem_sup.1 hb
      rw [ad_add, add_mulVec, mulVec_add, mulVec_add, ad_mul_vec_antisymm a b']
      exact add_mem (Submodule.mem_sup_left (add_mem (h.2.1 a a1 b b1) (neg_mem (partner_preserves_subspace h' b' (v2 b2) a a1))))
        (add_mem (Submodule.mem_sup_left (partner_preserves_subspace h' a' (v2 a2) b b1)) (Submodule.mem_sup_right (v1.1.2.1 a' a2 b' b2)))
    · obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 ha
      rw [ratCast_add, mulVec_add, realSpan_sup]
      exact Submodule.add_mem_sup (h'.2.2 a a1) (v1.1.2.2 a' a2)
  have k' : D.TorsionMatrixCompatibility (U ⊔ V) y := compatible_of_mem_slice k ⟨h.1, realSpan_le_realSpan_iff.2 le_sup_left (by simpa using neg_mem w.2)⟩
  refine ⟨_, k', slice_subset_of_le x.hc x.coe k' nm fun z hz => ?_, not_le.1 fun le => v0 ?_,
    hN U V y' h' v1.1 k ⟨n, le_max_of_le_left n1, neg_one_zpow_mul_self3⟩ ⟨m, le_max_of_le_right (by exact_mod_cast hV), v3⟩⟩
  · obtain ⟨a, a1, b, b1, rfl⟩ := Submodule.mem_sup.1 (realSpan_sup.le hz.1)
    rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg h.1 hz.2, mulVec_add, mulVec_add]
    exact add_mem (real_inf_pp_le_of_dim_le_inf_dim h nm (dim_le_inf_dim_of_locus_subset x h nm s) ⟨ad_mulVec_mem_of_generators h.2.2 _ (ad_mulVec_mem_of_generators h.2.2 a a1), _, rfl⟩)
      (ad_mulVec_mem_of_generators nm.2.2 _ (ad_mulVec_mem_of_generators nm.2.2 b (realSpan_le_realSpan_iff.2 hVLeInf b1)))
  · have e := ((x.energyBounds D U y' h').2.1 _ k (locus_mono2 le_sup_left)).2 (((periodCoordinate_le_of_compatible k' w.1).trans le).trans (periodCoordinate_le_of_compatible h' h.1))
    have hSubspaceSpec := ((x.minLie D V y').2 v1).2.2 U y' h' ((locus_mono2 le_sup_right).trans e.ge)
    have hPointProp := mem_centralizer_iff2.1 ((((exists_iterated_contraction D).2 y' w.1).1 _).2 (p.2 _ p.1 (ad_mulVec_self _)))
    refine le_bot_iff.1 (v1.2 ⊥ (fun a _ b hb => by rw [show b = 0 from hb, mulVec_zero]; exact zero_mem _) fun z hz => ?_)
    have : ad D.L ℝ y' *ᵥ z = 0 := ad_mulVec_mem_of_generators (W := ⊥) (fun a ha => p.2 a (hSubspaceSpec ha) (hPointProp a (v2 ha))) z hz.1
    rw [← neg_mem_iff, ← ad_sq_on_pp_eq_neg w.1 hz.2, this, mulVec_zero]; exact zero_mem _
end

section
open MixedShimura2 Siegel2
variable {g r M : ℕ} {𝔩 𝔨 𝔪 : Lie (g + r)} {T : CoordinateFamily (g + r)} (a : OptimalSubvarietyInputs)
theorem le_normalizer_of_block_condition (l : auxiliaryForms) (𝔲 : Sub r) (h : ∀ A ∈ 𝔩, IsParabolicInfinitesimal A) : 𝔩 ≤ (modular_uniform_below_budget g 𝔲).normalizer := fun A hA => by
  obtain ⟨a1, a2, a3, -⟩ := l.hML2 g r
  obtain ⟨b, c, hc⟩ := h A hA
  obtain ⟨a, v, S, b1, -, rfl⟩ := (a2 ℚ A (-c)).1 ⟨b, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => ?_
  obtain ⟨S', b2, rfl⟩ := (a3 𝔲 B).1 hB
  exact (a3 𝔲 _).2 ⟨_, 𝔲.smul_mem (2 * c) b2, ((a1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 b1 (by simp [IsInfinitesimallySymplectic])).trans (by simp [scaledBoxBudget])⟩
theorem tangent_span_mono (h : 𝔩 ≤ 𝔨) (T : CoordinateFamily (g + r)) : lieTangentSubspace 𝔩 T ≤ lieTangentSubspace 𝔨 T := Submodule.span_mono (Set.image_mono h)
include a
theorem locus_subset_iff_tangent_span_le (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) (h' : MixedShimura2.TorsionMatrixCompatibility 𝔨 T) : MixedShimura2.lieLocus 𝔩 T ⊆ MixedShimura2.lieLocus 𝔨 T ↔ lieTangentSubspace 𝔩 T ≤ lieTangentSubspace 𝔨 T := by
  obtain ⟨-, -, e, i, -⟩ := (a.l.hPartitionInput g r 𝔩 T h).2.2.2.1 𝔨 h'
  rw [i]
  show finrank ℂ (lieTangentSubspace 𝔩 T) ≤ finrank ℂ (lieTangentSubspace (𝔩 ⊓ 𝔨) T) ↔ _
  rw [e]
  exact ⟨fun u => (Submodule.eq_of_le_of_finrank_le inf_le_left u).ge.trans inf_le_right, fun u => by rw [inf_eq_left.2 u]⟩
theorem sup_locus_subset_of_normalizer (h : MixedShimura2.TorsionMatrixCompatibility 𝔩 T) (h' : MixedShimura2.TorsionMatrixCompatibility 𝔨 T) (n : 𝔨 ≤ 𝔩.normalizer) (m : MixedShimura2.TorsionMatrixCompatibility 𝔪 T) (s : MixedShimura2.lieLocus 𝔩 T ⊆ MixedShimura2.lieLocus 𝔪 T)
    (s' : MixedShimura2.lieLocus 𝔨 T ⊆ MixedShimura2.lieLocus 𝔪 T) : MixedShimura2.lieLocus (𝔩 ⊔ 𝔨) T ⊆ MixedShimura2.lieLocus 𝔪 T := by
  obtain ⟨-, -, e, -, i⟩ := (a.l.hPartitionInput g r 𝔩 T h).2.2.2.1 𝔨 h'
  obtain ⟨hFirst, hFinrankEq⟩ := i n
  have hFinrankSupInf : finrank ℂ (lieTangentSubspace (𝔩 ⊔ 𝔨) T) + finrank ℂ (lieTangentSubspace (𝔩 ⊓ 𝔨) T) = finrank ℂ (lieTangentSubspace 𝔩 T) + finrank ℂ (lieTangentSubspace 𝔨 T) := hFinrankEq
  have hDimFormula := Submodule.finrank_sup_add_finrank_inf_eq (lieTangentSubspace 𝔩 T) (lieTangentSubspace 𝔨 T)
  rw [e] at hFinrankSupInf
  exact (locus_subset_iff_tangent_span_le a hFirst m).2 ((Submodule.eq_of_le_of_finrank_le (sup_le (tangent_span_mono le_sup_left T) (tangent_span_mono le_sup_right T)) (by omega)).ge.trans
    (sup_le ((locus_subset_iff_tangent_span_le a h m).1 s) ((locus_subset_iff_tangent_span_le a h' m).1 s')))
theorem bounded_witness_arithmetic_action {𝔲 : Sub r} (hyPolar : Special2.depth4 𝔲) {γ : SubFamily (g + r)} (i : FixesLowVectors γ) {c : ℕ} (h : Special2.hasSmallSubSpecial 𝔲 c T) : Special2.hasSmallSubSpecial 𝔲 c (Siegel2.act2 γ.1 T) := by
  obtain ⟨𝔫, n1, neg_one_zpow_mul_self3, hNSpec, hNRest⟩ := h
  obtain ⟨hCase, c1⟩ := exists_conjugate_lie2 a.G γ 𝔫
  obtain ⟨t1, -, t2⟩ := eq_zero_of_posDef_adjoint_trace a.G a.l i c1
  obtain ⟨hEstimate13, -, zilber_pink_of_orthogonal_to_both, -⟩ := t2 T n1.1
  have all_statements_of_orthogonal_to_both := ((eq_zero_of_posDef_adjoint_trace a.G a.l i (conj_transport_special_hull a.G a.l i 𝔲 n1.1)).2.2 T n1.1).2.2.1
  have hTSpec := ((eq_zero_of_posDef_adjoint_trace a.G a.l i ((a.l.subvar g r _ ((a.l.hOptimalInput g r).2.2.1 γ i).1).2.1 𝔲)).2.2 T n1.1).2.2.1
  refine ⟨hCase, hEstimate13 n1, by rw [← zilber_pink_of_orthogonal_to_both, ← all_statements_of_orthogonal_to_both]; exact Set.image_mono neg_one_zpow_mul_self3, fun u => hNSpec fun Z z => ?_, t1 c hNRest⟩
  obtain ⟨Z', hOneLeZ2, dvd_of_hat_eq_zero⟩ := hTSpec.ge (u (zilber_pink_of_orthogonal_to_both.le ⟨Z, z, rfl⟩))
  rwa [← arithmetic_action_inv_apply2 a.G a.l i z.1, ← dvd_of_hat_eq_zero, arithmetic_action_inv_apply2 a.G a.l i hOneLeZ2.1]
theorem exists_bounded_lie_enlargement (g r N c : ℕ) : ∃ N', ∀ (𝔮 𝔫 ambientLie : Lie (g + r)) (𝔲 uPrime2 : Sub r) T T', Special2.depth4 𝔲 → Special2.depth4 uPrime2 → AdmissibleLieDecomposition 𝔮 𝔫 ambientLie uPrime2 → modular_uniform_below_budget g 𝔲 ≤ 𝔫 → MixedShimura2.IsAdmissibleExtension 𝔮 T →
    MixedShimura2.TorsionMatrixCompatibility 𝔫 T → T' ∈ MixedShimura2.lieLocus 𝔫 T → MixedShimura2.IsAdmissibleExtension ambientLie T' → MixedShimura2.lieLocus 𝔫 T ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T) T → SizeAtMost2 𝔫 N → Special2.hasSmallSubSpecial uPrime2 c T' →
      ∃ 𝔪, MixedShimura2.TorsionMatrixCompatibility 𝔪 T ∧ modular_uniform_below_budget g 𝔲 ≤ 𝔪 ∧ MixedShimura2.lieLocus 𝔪 T ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T) T ∧ MixedShimura2.hFinMod 𝔫 T < MixedShimura2.hFinMod 𝔪 T ∧ SizeAtMost2 𝔪 N' := by
  obtain ⟨c₀, c0, red⟩ := a.G.red g
  obtain ⟨𝒩, f, hN⟩ := (a.l.closureProp g r).2.1 c₀ (max N c) c0
  choose z hz using (a.l.closureProp g r).1
  obtain ⟨N', b⟩ := ((f.prod f).image fun p => z (p.1 ⊔ p.2 ⊓ p.1.normalizer)).bddAbove
  refine ⟨N', fun 𝔮 𝔫 ambientLie 𝔲 uPrime2 T T' hyPolar hSOneSpec s u hu n w hAdmissibleExt hWeightedBound sz ⟨𝔨, hAdjointPairs, hkAddTwo, hLower, hWeightedMulLe⟩ => ?_⟩
  have hEnergy := a.l.hPartitionInput g r
  have hEnergyRest := (a.l.hMatrixInput g r).2.2
  obtain ⟨n', hWidthBound, hNPrimeSpec⟩ := (hEnergy 𝔫 T n).2.1 T' w
  obtain ⟨γ, i, hr⟩ := (a.l.hSymmetricInput g r).2.2.2.2.2.2 c₀ red T' w.1
  have i' := fixes_low_inv a.l i
  have back : ∀ 𝔩, MixedShimura2.TorsionMatrixCompatibility 𝔩 T' → SizeAtMost2 𝔩 (max N c) → ∃ liftedLie ∈ 𝒩, ∃ liftWitness, HasBoundedDuplicationModel (intToRat γ⁻¹.1) liftedLie liftWitness ∧ MixedShimura2.TorsionMatrixCompatibility liftedLie (Siegel2.act2 γ.1 T') ∧
      MixedShimura2.lieLocus liftedLie (Siegel2.act2 γ.1 T') = Siegel2.act2 γ.1 '' MixedShimura2.lieLocus 𝔩 T' ∧ ∀ 𝔲, modular_uniform_below_budget g 𝔲 ≤ 𝔩 → modular_uniform_below_budget g 𝔲 ≤ liftedLie := fun 𝔩 h z => by
    obtain ⟨hCaseL, c1⟩ := exists_conjugate_lie2 a.G γ 𝔩
    obtain ⟨t1, t2, hEstimate13⟩ := eq_zero_of_posDef_adjoint_trace a.G a.l i c1
    obtain ⟨liftedLie, m, -, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := (hN _ _ hr (t1 _ z)).2 ((hEstimate13 T' w.1).1 h)
    exact ⟨liftedLie, m, _, (exists_conjugate_lie2 a.G γ⁻¹ liftedLie).choose_spec, x1, scaled_C_zero_add_beta_le_C_zero_aux.trans (hEstimate13 T' w.1).2.2.1.symm, fun 𝔲 e => cubic_constant_bound_le_n 𝔲 (t2 𝔲 e)⟩
  obtain ⟨liePart2, m1, -, -, x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := back 𝔫 n' (budget_mono2 sz (le_max_left _ _))
  obtain ⟨liePart, rho_inv_mul_rho, -, -, hPart, y2, -⟩ := back 𝔨 hAdjointPairs (budget_mono2 hWeightedMulLe (le_max_right _ _))
  have u1 : modular_uniform_below_budget g uPrime2 ≤ 𝔫 := s.le.2.2.2.trans inf_le_right
  have am := (hEnergyRest T n.1).2.2.2.2.2 𝔲 hyPolar |>.1
  have am' := am.mem_lie_domain_iff_admissible.1 (hWeightedBound w)
  have hWeight := ((hEnergy _ T (am.left_combined_of_linear_input a.l)).2.1 T' (hWeightedBound w)).2.1
  have km : MixedShimura2.lieLocus 𝔨 T' ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T) T' := hkAddTwo.trans (by
    rw [specialHull, sup_comm]
    exact sup_locus_subset_of_normalizer a ((hEnergyRest T' w.1).2.2.2.2.2 uPrime2 hSOneSpec).2.1 ((hEnergyRest T' w.1).1.left_combined_of_linear_input a.l) (le_normalizer_of_block_condition a.l uPrime2 (hEnergyRest T' w.1).1.2.1) (am'.left_combined_of_linear_input a.l)
      ((locus_mono u1 _).trans (by rw [hWidthBound, hWeight]; exact hWeightedBound)) (locus_mono (am'.partner_le a.l) _))
  have hOptimal : MixedShimura2.TorsionMatrixCompatibility (liePart ⊓ liePart2.normalizer) (Siegel2.act2 γ.1 T') ∧ MixedShimura2.lieLocus liePart (Siegel2.act2 γ.1 T') ⊆ MixedShimura2.lieLocus (liePart ⊓ liePart2.normalizer) (Siegel2.act2 γ.1 T') := by
    obtain ⟨𝔭, p1, p2⟩ := (a.l.hMatrixInput g r).2.1
    have ap := (p2 _ x1.1).1.admissible_inf_normalizer a.l x1
    obtain ⟨e1, e2, -⟩ := (hEnergy liePart _ hPart).2.2.2.1 _ (ap.left_combined_of_linear_input a.l)
    rw [← inf_assoc, inf_eq_left.2 (show liePart ≤ 𝔭 from fun A h => (p1 A).2 (hPart.2.1 A h))] at e1 e2
    refine ⟨e1, e2.ge.trans' (Set.subset_inter subset_rfl ?_)⟩
    rw [y2]
    refine (Set.image_mono hkAddTwo).trans (((eq_zero_of_posDef_adjoint_trace a.G a.l i (conj_transport_special_hull a.G a.l i uPrime2 w.1)).2.2 T' w.1).2.2.1.le.trans (locus_mono (sup_le (ap.partner_le a.l) ?_) _))
    exact le_inf (fun A h => (p1 A).2 (x1.2.1 A (cubic_constant_bound_le_n _ u1 h))) ((cubic_constant_bound_le_n _ u1).trans liePart2.le_normalizer)
  have hInfNormalizer := (((hEnergy liePart2 _ x1).2.2.2.1 _ hOptimal.1).2.2.2.2 inf_le_right).1
  obtain ⟨𝔪, c1⟩ := exists_conjugate_lie2 a.G γ⁻¹ (liePart2 ⊔ liePart ⊓ liePart2.normalizer)
  obtain ⟨t1, t2, hEstimate13⟩ := eq_zero_of_posDef_adjoint_trace a.G a.l i' c1
  obtain ⟨zilber_pink_of_orthogonal_to_both, -, all_statements_of_orthogonal_to_both, -⟩ := hEstimate13 _ x1.1
  rw [arithmetic_action_inv_apply2 a.G a.l i w.1] at zilber_pink_of_orthogonal_to_both all_statements_of_orthogonal_to_both
  have up : ∀ 𝔩, Siegel2.act2 γ.1 '' MixedShimura2.lieLocus 𝔩 T' ⊆ MixedShimura2.lieLocus (liePart2 ⊔ liePart ⊓ liePart2.normalizer) (Siegel2.act2 γ.1 T') → MixedShimura2.lieLocus 𝔩 T' ⊆ MixedShimura2.lieLocus 𝔪 T' :=
    fun 𝔩 h Z z => all_statements_of_orthogonal_to_both.le ⟨_, h ⟨Z, z, rfl⟩, arithmetic_action_inv_apply2 a.G a.l i z.1⟩
  have s1 := up 𝔫 (scaled_C_zero_add_beta_le_C_zero_aux.ge.trans (locus_mono le_sup_left _))
  have s2 := up 𝔨 (y2.ge.trans (hOptimal.2.trans (locus_mono le_sup_right _)))
  obtain ⟨hBoundedDefinable, hScalarsFormula, hEvalAdNeg⟩ := (hEnergy 𝔪 T' (zilber_pink_of_orthogonal_to_both hInfNormalizer)).2.1 T (s1 (hWidthBound.ge (mem_own_lie_domain _ n.1)))
  refine ⟨𝔪, hBoundedDefinable, t2 _ ((cubic_constant_bound_le_n _ u).trans le_sup_left), ?_, not_le.1 fun le => hLower ?_, budget_mono2 (t1 _ (hz _)) (b ⟨(liePart2, liePart), ⟨m1, rho_inv_mul_rho⟩, rfl⟩)⟩
  · obtain ⟨hCaseU, c2⟩ := exists_conjugate_lie2 a.G γ (specialHull 𝔲 T)
    obtain ⟨r1, -, r2, -⟩ := (eq_zero_of_posDef_adjoint_trace a.G a.l i c2).2.2 T' w.1
    have := sup_locus_subset_of_normalizer a x1 hOptimal.1 inf_le_right (r1 (am'.left_combined_of_linear_input a.l)) (by rw [scaled_C_zero_add_beta_le_C_zero_aux, ← r2, hWidthBound, hWeight]; exact Set.image_mono hWeightedBound)
      ((locus_mono inf_le_left _).trans (by rw [y2, ← r2]; exact Set.image_mono km))
    rw [hScalarsFormula, ← hWeight, ← all_statements_of_orthogonal_to_both]
    rintro _ ⟨Z, hOneLeZ2, rfl⟩
    obtain ⟨Z', dvd_of_hat_eq_zero, rfl⟩ := r2.ge (this hOneLeZ2)
    rwa [arithmetic_action_inv_apply2 a.G a.l i dvd_of_hat_eq_zero.1]
  · have e1 := dim_le_inf_of_subset a.l n' (zilber_pink_of_orthogonal_to_both hInfNormalizer) s1
    have e2 := ((hEnergy 𝔪 T' (zilber_pink_of_orthogonal_to_both hInfNormalizer)).2.2.2.1 𝔫 n').2.2.2.1.2 (by rw [inf_comm]; omega)
    rw [← (a.l.indepBound g r _ _ _ 𝔲 uPrime2 T T' s u hu w hAdmissibleExt).2.2]
    exact Set.subset_inter ((s2.trans e2).trans hWidthBound.le) (hkAddTwo.trans (locus_mono (sup_le (hAdmissibleExt.partner_le a.l) (s.le.2.2.2.trans inf_le_left)) _))
end
end MixedShimura3
