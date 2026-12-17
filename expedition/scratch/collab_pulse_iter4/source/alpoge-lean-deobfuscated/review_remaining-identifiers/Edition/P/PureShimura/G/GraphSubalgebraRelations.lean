/- Reading edition
Introduces the normalizer and the graph subspace of a rational subalgebra, characterizes
membership in their real forms and orbits, and deduces the existence of finitely many
relations describing paired weakly special sets.
-/

import P.PureShimura.P.ProductOfPeriodDomains
import P.PureShimura.B.BihomogeneousSeparatedExpansion
import P.PureShimura.S.SliceDimensionAndCompatibilityBounds
import P.PureShimura.Z.ZilberPinkStructuralHypotheses

set_option autoImplicit false
noncomputable section
namespace PureShimura2.G.GraphRelations
open Matrix PureShimura2.L PureShimura2.TranscendenceData MvPolynomial
variable {D : Datum2} {U : RationalSubspace D.n}

variable (D U) in
def nz : RationalSubspace D.n := ⨅ u ∈ U, U.comap (ad D.L ℚ u).mulVecLin
theorem mem_normalizer_iff2 {x : Vec2 D.n ℚ} : x ∈ nz D U ↔ ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U := by
  simp only [nz, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply]
  exact forall₂_congr fun u _ => by rw [ad_mul_vec_antisymm, neg_mem_iff]
theorem mem_real_normalizer_iff {y : Vec2 D.n ℝ} : y ∈ project2 (nz D U) ↔ ∀ u ∈ U, ad D.L ℝ y *ᵥ countable_algebraicClosure_rat u ∈ project2 U := by
  simp only [L.mem_real_span_iff_rho_add_central, mem_normalizer_iff2, functional_comp_ad_mulVec]
  exact ⟨fun h u a φ => h φ u a, fun h φ u a => h u a φ⟩
variable (D U) in
def inducedMap : RationalSubspace (D.n + D.n) := ((nz D U).comap (LinearMap.fst ℚ _ _) ⊓ U.comap (LinearMap.snd ℚ _ _ - LinearMap.fst ℚ _ _)).map (concatLinear ℚ)
theorem mem_iff3 {a b : Vec2 D.n ℚ} : hJT a b ∈ inducedMap D U ↔ a ∈ nz D U ∧ b - a ∈ U :=
  ⟨fun ⟨p, h, e⟩ => by
    obtain ⟨rfl, rfl⟩ := (concat_inj_iff p.1 a p.2 b).1 e
    exact h, fun h => ⟨(a, b), h, rfl⟩⟩
theorem mem_real_graph_iff {a b : Vec2 D.n ℝ} : hJT a b ∈ project2 (inducedMap D U) ↔ a ∈ project2 (nz D U) ∧ b - a ∈ project2 U := by
  have e : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ hJT a b = hJT (φ ∘ a) (φ ∘ b) := fun φ => map_concat_comp a b φ
  have e' : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ ∘ (b - a) = φ ∘ b - φ ∘ a := fun φ => funext fun i => φ.map_sub _ _
  simp only [L.mem_real_span_iff_rho_add_central, e, e', mem_iff3, forall_and]
theorem graph_isSubalgebra (h : D.Sub U) : (prodDatum D D).Sub (inducedMap D U) := fun x hx z hz => by
  obtain ⟨a, b, rfl⟩ := exists_concat_eq (n := D.n) (n' := D.n) x
  obtain ⟨a', b', rfl⟩ := exists_concat_eq (n := D.n) (n' := D.n) z
  obtain ⟨c, d⟩ := mem_iff3.1 hx
  obtain ⟨c', d'⟩ := mem_iff3.1 hz
  have e : ad (hPlaceLPos D.L D.L) ℚ (hJT a b) *ᵥ hJT a' b' = hJT (ad D.L ℚ a *ᵥ a') (ad D.L ℚ b *ᵥ b') := by rw [ad_concat, block_diag_mulVec_concat]
  refine e.symm ▸ mem_iff3.2 ⟨mem_normalizer_iff2.2 fun u hu => ?_, ?_⟩
  · rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (mem_normalizer_iff2.1 c _ (mem_normalizer_iff2.1 c' u hu)) (mem_normalizer_iff2.1 c' _ (mem_normalizer_iff2.1 c u hu))
  · have : ad D.L ℚ b *ᵥ b' - ad D.L ℚ a *ᵥ a' =
        ad D.L ℚ (b - a) *ᵥ (b' - a') + ad D.L ℚ a *ᵥ (b' - a') - ad D.L ℚ a' *ᵥ (b - a) := by
      rw [ad_mul_vec_antisymm a', ad_sub]
      simp only [sub_mulVec, mulVec_sub]
      abel
    rw [this]
    exact sub_mem (add_mem (h _ d _ d') (mem_normalizer_iff2.1 c _ d')) (mem_normalizer_iff2.1 c' _ d)
theorem mem_product_orbit_graph_iff {y a b : Vec2 D.n ℝ} (h : D.TorsionMatrixCompatibility U y) : hJT a b ∈ (prodDatum D D).subspaceSlice (inducedMap D U) (hJT y y) ↔ D.TorsionMatrixCompatibility U a ∧ b ∈ D.subspaceSlice U a := by
  have m := mem_real_normalizer_iff.2 h.2.2
  have e : (hJT a b - hJT y y ∈ project2 (inducedMap D U)) ↔ a ∈ project2 (nz D U) ∧ b - a ∈ project2 U := by
    rw [concat_sub, mem_real_graph_iff, sub_sub_sub_cancel_right, Submodule.sub_mem_iff_left _ m]
  exact ⟨fun k => ⟨⟨((concat_mem_domain_iff a b).1 k.1).1, h.2.1, mem_real_normalizer_iff.1 (e.1 k.2).1⟩, ((concat_mem_domain_iff a b).1 k.1).2, (e.1 k.2).2⟩,
    fun k => ⟨(concat_mem_domain_iff a b).2 ⟨k.1.1, k.2.1⟩, e.2 ⟨mem_real_normalizer_iff.2 k.1.2.2, k.2.2⟩⟩⟩
theorem mem_congruence_orbit_graph_iff (lv : F.CanonicalHeights2) {M : ℕ} (h3 : 3 ∣ M) {y p q : Vec2 D.n ℝ} (h : D.TorsionMatrixCompatibility U y) :
    hJT p q ∈ orbitSet ((prodDatum D D).level2 M) ((prodDatum D D).subspaceSlice (inducedMap D U) (hJT y y)) ↔
      ∃ a, D.TorsionMatrixCompatibility U a ∧ p ∈ orbitSet (D.level2 M) {a} ∧ q ∈ orbitSet (D.level2 M) (D.subspaceSlice U a) := by
  constructor
  · rintro ⟨γ, g, u, hu, e⟩
    obtain ⟨α, c, β, d, rfl⟩ := (mem_congruence_product_iff lv h3 γ).1 g
    obtain ⟨a, b, rfl⟩ := exists_concat_eq (n := D.n) (n' := D.n) u
    obtain ⟨e1, e2⟩ := (concat_inj_iff _ _ _ _).1 (e.trans (action_pair_concat α β a b))
    exact ⟨a, ((mem_product_orbit_graph_iff h).1 hu).1, ⟨α, c, a, rfl, e1⟩, β, d, b, ((mem_product_orbit_graph_iff h).1 hu).2, e2⟩
  · rintro ⟨a, k, ⟨α, c, _, rfl, rfl⟩, β, d, b, hb, rfl⟩
    exact ⟨pair2 α β, (mem_congruence_product_iff lv h3 _).2 ⟨α, c, β, d, rfl⟩, hJT _ b, (mem_product_orbit_graph_iff h).2 ⟨k, hb⟩, (action_pair_concat α β _ b).symm⟩

theorem rel (ch : N.BoundedFrobeniusPrime) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (lv : F.CanonicalHeights2) (base : ThetaBaseExistence) (alg : ThetaAlgebraicityFromTorsion) : BoundedSeminormKernelGenerators := by
  intro D M κ _ θ 𝒯 m0 hParam B U
  by_cases ex : ∃ y, D.TorsionMatrixCompatibility U y
  swap
  · exact ⟨{1}, 0, fun y h => (ex ⟨y, h⟩).elim, fun p _ q _ a b _ _ =>
      ⟨fun h => (one_ne_zero ((map_one _).symm.trans (h 1 (Finset.mem_singleton_self _)))).elim, fun ⟨y, h, _⟩ => (ex ⟨y, h⟩).elim⟩⟩
  obtain ⟨y, h⟩ := ex
  obtain ⟨r, Θ, 𝒮, E⟩ := base (prodDatum D D) M m0 hParam
  have hHomog : (prodDatum D D).TorsionMatrixCompatibility (inducedMap D U) (hJT y y) := L.compatible_of_admissible ⟨(concat_mem_domain_iff y y).2 ⟨h.1, h.1⟩, graph_isSubalgebra h.2.1,
    mem_real_graph_iff.2 ⟨mem_real_normalizer_iff.2 h.2.2, by rw [sub_self]; exact zero_mem _⟩⟩
  obtain ⟨T, hT, eT⟩ := (alg _ M _ Θ 𝒮 m0 hParam E _ _ hHomog).1.1
  obtain ⟨k, hBFull, hBSpec⟩ := B.full
  obtain ⟨l, -, hEFull⟩ := E.full
  have key : ∀ F ∈ T, ∃ f : MvPolynomial (κ ⊕ κ) ℂ, ∀ p ∈ D.X, ∀ q ∈ D.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
      (eval (Sum.elim (a • θ p) (b • θ q)) f = 0 ↔ F (hJT p q) = 0) := fun F hF => by
    obtain ⟨j, P, hP, -, rfl⟩ := hT hF
    have hPowHomog : (prodDatum D D).IsAutomorphicForm M (k * (l * j)) fun u => eval (Θ u) (P ^ k) := by
      rw [show k * (l * j) = l * (j * k) by ring]
      exact (hEFull _ _).2 ⟨_, hP.pow k, fun _ _ => rfl⟩
    obtain ⟨N, Q, R, ho, e⟩ := exists_finite_expansion D.X D.X θ θ (fun p q => eval (Θ (hJT p q)) (P ^ k)) (l * j) (l * j)
      (fun q hq => (hBSpec _ _).1 (homogeneous_left_slice ch cn lv hParam hPowHomog hq)) fun p hp => (hBSpec _ _).1 (homogeneous_right_slice ch cn lv hParam hPowHomog hp)
    refine ⟨∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i), fun p hp q hq a b a0 exists_injective_family_of_distinct_fibers => ?_⟩
    have : eval (Sum.elim (a • θ p) (b • θ q)) (∑ i, rename Sum.inl (Q i) * rename Sum.inr (R i)) =
        (a * b) ^ (l * j) * eval (Θ (hJT p q)) P ^ k := by
      rw [← map_pow, show eval (Θ (hJT p q)) (P ^ k) = _ from e p hp q hq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, eval_rename, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr, toFiltration_smul2 (ho i).1, toFiltration_smul2 (ho i).2, mul_pow]
      ring
    rw [this, mul_eq_zero, or_iff_right (pow_ne_zero _ (mul_ne_zero a0 exists_injective_family_of_distinct_fibers)), pow_eq_zero_iff hBFull.ne']
  choose! f hf using key
  obtain ⟨𝓡, e⟩ := IsNoetherian.noetherian (Ideal.span (f '' T))
  refine ⟨𝓡, D.hFinMod U y, fun x k => (periodCoordinate_le_of_compatible h k.1).antisymm (periodCoordinate_le_of_compatible k h.1), fun p hp q hq a b a0 exists_injective_family_of_distinct_fibers => ?_⟩
  have s : ∀ S : Set (MvPolynomial (κ ⊕ κ) ℂ), (∀ g ∈ S, eval (Sum.elim (a • θ p) (b • θ q)) g = 0) ↔
      Ideal.span S ≤ RingHom.ker (eval (Sum.elim (a • θ p) (b • θ q))) := fun S =>
    ⟨fun h => Ideal.span_le.2 fun g m => RingHom.mem_ker.2 (h g m), fun h g m => RingHom.mem_ker.1 (h (Ideal.subset_span m))⟩
  refine ((s 𝓡).trans ?_).trans (mem_congruence_orbit_graph_iff lv hParam h)
  rw [show Ideal.span (𝓡 : Set _) = Ideal.span (f '' T) from e, ← s, eT, Set.forall_mem_image]
  exact ⟨fun k => ⟨(concat_mem_domain_iff p q).2 ⟨hp, hq⟩, fun F hF => (hf F hF p hp q hq a b a0 exists_injective_family_of_distinct_fibers).1 (k hF)⟩,
    fun k F hF => (hf F hF p hp q hq a b a0 exists_injective_family_of_distinct_fibers).2 (k.2 F hF)⟩

end PureShimura2.G.GraphRelations
