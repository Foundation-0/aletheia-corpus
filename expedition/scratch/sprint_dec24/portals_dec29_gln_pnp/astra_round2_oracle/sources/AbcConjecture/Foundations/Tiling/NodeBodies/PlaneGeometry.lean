module

public import AbcConjecture.Foundations.Tiling.Plane

@[expose] public section

open Finset Filter Topology TopologicalSpace
noncomputable section
namespace AbcFoundations.Tiling.NodeBodies

def Near (δ : ℝ) (K K' : Set E2) : Prop := ∀ p ∈ K, ∃ q ∈ K', dist p q ≤ δ

private theorem convex_of_near {K : Set E2} (hK : IsClosed K)
    (h : ∀ δ > 0, ∃ K' : Set E2, Convex ℝ K' ∧ Near δ K K' ∧ Near δ K' K) : Convex ℝ K := by
  intro p hp q hq a b ha hb hab
  rw [← hK.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨K', hc, h1, h2⟩ := h (ε / 3) (by positivity)
  obtain ⟨p', hp', hpp⟩ := h1 p hp
  obtain ⟨q', hq', hqq⟩ := h1 q hq
  obtain ⟨r, hr, hrr⟩ := h2 _ (hc hp' hq' ha hb hab)
  refine ⟨r, hr, (dist_triangle _ (a • p' + b • q') _).trans_lt ?_⟩
  have h3 : dist (a • p + b • q) (a • p' + b • q') ≤ a * (ε / 3) + b * (ε / 3) := by
    refine (dist_add_add_le _ _ _ _).trans ?_
    rw [dist_smul₀, dist_smul₀, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    gcongr
  rw [← add_mul, hab] at h3
  linarith

theorem exists_lim_body {ι : Type} (𝒰 : Ultrafilter ι) {L : Set E2} (hL : IsCompact L) (Ks : ι → Set E2)
    (h : ∀ i, (Ks i).Nonempty ∧ IsCompact (Ks i) ∧ Convex ℝ (Ks i) ∧ Ks i ⊆ L) :
    ∃ K : Set E2, (K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧ K ⊆ L) ∧
      ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), Near δ K (Ks i) ∧ Near δ (Ks i) K := by
  let C : ι → NonemptyCompacts E2 := fun i => ⟨⟨Ks i, (h i).2.1⟩, (h i).1⟩
  obtain ⟨K, hKL, hlim⟩ := (NonemptyCompacts.isCompact_subsets_of_isCompact hL).ultrafilter_le_nhds (𝒰.map C)
    (by rw [Ultrafilter.coe_map, le_principal_iff, Filter.mem_map]; exact Eventually.of_forall fun i => (h i).2.2.2)
  have hnear : ∀ δ > 0, ∀ᶠ i in (𝒰 : Filter ι), Near δ K (Ks i) ∧ Near δ (Ks i) K := fun δ hδ => by
    filter_upwards [Metric.tendsto_nhds.1 (show Tendsto C 𝒰 (𝓝 K) from hlim) δ hδ] with i hi
    rw [NonemptyCompacts.dist_eq] at hi
    have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded (C i).nonempty K.nonempty
      (C i).isCompact.isBounded K.isCompact.isBounded
    refine ⟨fun p hp => ?_, fun p hp => ?_⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt' hp hi hfin
      exact ⟨q, hq, by rw [dist_comm]; exact hpq.le⟩
    · obtain ⟨q, hq, hpq⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt (s := (C i : Set E2)) hp hi hfin
      exact ⟨q, hq, hpq.le⟩
  refine ⟨K, ⟨K.nonempty, K.isCompact, convex_of_near K.isCompact.isClosed fun δ hδ => ?_, hKL⟩, hnear⟩
  obtain ⟨i, hi⟩ := (hnear δ hδ).exists
  exact ⟨Ks i, (h i).2.2.1, hi⟩

def shrink (c : E2) (τ : ℝ) (p : E2) : E2 := (1 - τ) • p + τ • c

open Pointwise in
theorem firstIntrinsicVolume_image_shrink {K : Set E2} (hK : Bornology.IsBounded K) (hne : K.Nonempty) (c : E2) {τ : ℝ} (hτ : τ ≤ 1) :
    HalfPerimeter (shrink c τ '' K) = (1 - τ) * HalfPerimeter K := by
  have e : shrink c τ '' K = (1 - τ) • K + {τ • c} := by
    rw [Set.add_singleton, ← Set.image_smul, Set.image_image]
    rfl
  rw [e, firstIntrinsicVolume_add (hK.smul₀ _) Bornology.isBounded_singleton hne.smul_set (Set.singleton_nonempty _),
    firstIntrinsicVolume_smul hK (sub_nonneg.2 hτ), firstIntrinsicVolume_singleton, add_zero]

private theorem exists_simplex {K : Set E2} (hne : K.Nonempty) : ∃ (S : Set E2) (c : E2) (r : ℝ),
    S.Finite ∧ S ⊆ K ∧ c ∈ convexHull ℝ S ∧ 0 < r ∧
      ∀ p ∈ K, ∀ q ∈ K, ∀ t : ℝ, ‖t • (p - q)‖ < r → t • (p - q) + c ∈ convexHull ℝ S := by
  obtain ⟨S, hSK, hspan, hind⟩ := exists_affineIndependent ℝ E2 K
  have hfin : S.Finite := (finiteDimensional_iff_setFinite ℝ hind).1 inferInstance
  have hS : S.Nonempty := by
    rw [← affineSpan_nonempty ℝ, hspan, affineSpan_nonempty]
    exact hne
  obtain ⟨_, c, hc, -⟩ := (hS.mono (subset_convexHull ℝ S)).intrinsicInterior (convex_convexHull ℝ S)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hc)
  have hK : K ⊆ affineSpan ℝ (convexHull ℝ S) := by
    rw [affineSpan_convexHull, hspan]
    exact subset_affineSpan ℝ K
  refine ⟨S, c, r, hfin, hSK, interior_subset (s := Subtype.val ⁻¹' _) hc, hr, fun p hp q hq t ht => ?_⟩
  refine @hball ⟨_, AffineSubspace.smul_vsub_vadd_mem _ t (hK hp) (hK hq) c.2⟩ ?_
  simpa only [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm, vsub_eq_sub, vadd_eq_add, add_sub_cancel_right]

theorem exists_polygon_between {K : Set E2} (hne : K.Nonempty) (hK : IsCompact K) (hc : Convex ℝ K) :
    ∃ c ∈ K, ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ S : Finset E2, S.Nonempty ∧ (S : Set E2) ⊆ K ∧
      shrink c τ '' K ⊆ convexHull ℝ (S : Set E2) := by
  obtain ⟨S₀, c, r, hfin₀, hS₀, hc₀, hr, hball⟩ := exists_simplex hne
  refine ⟨c, convexHull_min hS₀ hc hc₀, fun τ hτ hτ1 => ?_⟩
  obtain ⟨N, hNK, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded (τ * r) (by positivity)
  have hnet : ∀ p ∈ K, ∃ q ∈ N, dist p q < τ * r := fun p hp => by simpa using hcover hp
  refine ⟨(hfin₀.union hfin).toFinset, ?_, ?_, ?_⟩
  · obtain ⟨q, hq, -⟩ := hnet _ hne.choose_spec
    exact ⟨q, by simp [hq]⟩
  · simpa using ⟨hS₀, hNK⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, hpq⟩ := hnet p hp
    rw [Set.Finite.coe_toFinset]
    have hsmall : ‖((1 - τ) / τ) • (p - q)‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.2 hτ1) hτ.le), ← dist_eq_norm,
        div_mul_eq_mul_div, div_lt_iff₀ hτ]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have hmem := convex_convexHull ℝ (S₀ ∪ N) (subset_convexHull ℝ _ (Or.inr hq))
      (convexHull_mono Set.subset_union_left (hball p hp q (hNK hq) _ hsmall)) (sub_nonneg.2 hτ1) hτ.le
      (sub_add_cancel 1 τ)
    convert hmem using 1
    rw [shrink, smul_add, smul_smul, mul_div_cancel₀ _ hτ.ne']
    module

end AbcFoundations.Tiling.NodeBodies
