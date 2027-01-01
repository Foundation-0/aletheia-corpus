import Ising.Shared.Lattice.Clusters.MoebiusInversion
import Ising.Shared.Lattice.Clusters.ClusterDisjoint
import Ising.Shared.Arithmetic.Integrality.EulerIntegral3
import Ising.Shared.Lattice.Series.TorusHtDegree

/-!
# The linked-cluster expansion of the even-subgraph series of a finite graph

A finite graph is an edge set `K : Finset (Sym2 V)`. In one variable `z`:

* `torusHtIsEven S`: every vertex has even degree in the edge set `S`;
* `torusHtGraphSeries K = Σ_S z^{|S|}`, the sum over the even `S ⊆ K`, in `ℚ⟦z⟧`;
* `torusHtGraphLog K`, its formal logarithm;
* `torusHtGraphWeight K = Σ_{H ⊆ K} (-1)^{|K \ H|} log D_H`, the Möbius transform (the cluster
  weight of `K`).

Results: `torusHtGraphLog_eq_sum_weight` (Möbius inversion), `torusHtGraphSeries_image`
(invariance under a relabelling of the vertices that is injective on the vertices of `K`),
`torusHtGraphSeries_union` (multiplicativity on vertex-disjoint unions),
`torusHtGraphWeight_union_eq_zero` (the weight of a disconnected edge set vanishes) and
`torusHt_coeff_graphWeight_eq_zero` (the weight of `K` has order at least `|K|`).
-/

open PowerSeries

namespace Ising3D

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- Every vertex has even degree in the edge set `S`. -/
def torusHtIsEven (S : Finset (Sym2 V)) : Prop :=
  ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card

open Classical in
/-- The even-subgraph series `D_K(z) = Σ_S z^{|S|}` of the graph with edge set `K`, the sum
over the subsets `S ⊆ K` in which every vertex has even degree. -/
def torusHtGraphSeries (K : Finset (Sym2 V)) : ℚ⟦X⟧ :=
  ∑ S ∈ K.powerset.filter torusHtIsEven, (X : ℚ⟦X⟧) ^ S.card

/-- The formal logarithm `log D_K(z)` of the even-subgraph series. -/
def torusHtGraphLog (K : Finset (Sym2 V)) : ℚ⟦X⟧ :=
  (log ℚ).subst (torusHtGraphSeries K - 1)

/-- The cluster weight of the edge set `K`: the Möbius transform
`Σ_{H ⊆ K} (-1)^{|K \ H|} log D_H(z)`. -/
def torusHtGraphWeight (K : Finset (Sym2 V)) : ℚ⟦X⟧ :=
  ∑ H ∈ K.powerset, (-1 : ℚ) ^ (K \ H).card • torusHtGraphLog H

/-- Two edge sets are vertex-disjoint if no vertex lies on an edge of each. -/
def torusHtVertexDisjoint (K₁ K₂ : Finset (Sym2 V)) : Prop :=
  ∀ e₁ ∈ K₁, ∀ e₂ ∈ K₂, ∀ v, v ∈ e₁ → v ∉ e₂

/-! ### Coefficients -/

/-- The empty edge set is even. -/
theorem torusHtIsEven_empty : torusHtIsEven (∅ : Finset (Sym2 V)) :=
  fun _ ↦ ⟨0, by simp⟩

open Classical in
/-- The coefficient of `z^j` in `D_K` is the number of even `S ⊆ K` with `j` edges. -/
theorem torusHt_coeff_graphSeries (K : Finset (Sym2 V)) (j : ℕ) :
    coeff j (torusHtGraphSeries K) =
      ∑ S ∈ K.powerset, if torusHtIsEven S ∧ S.card = j then (1 : ℚ) else 0 := by
  rw [torusHtGraphSeries, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [PowerSeries.coeff_X_pow]
  by_cases h1 : torusHtIsEven S <;> by_cases h2 : S.card = j
  · simp [h1, h2]
  · simp [h1, h2, Ne.symm h2]
  · simp [h1]
  · simp [h1]

/-- The even-subgraph series has constant coefficient `1`. -/
theorem torusHt_constantCoeff_graphSeries (K : Finset (Sym2 V)) :
    constantCoeff (torusHtGraphSeries K) = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, torusHt_coeff_graphSeries,
    Finset.sum_eq_single_of_mem ∅ (Finset.empty_mem_powerset K) fun S _ hS ↦ ?_]
  · simp [torusHtIsEven_empty]
  · have : S.card ≠ 0 := fun h ↦ hS (Finset.card_eq_zero.1 h)
    simp [this]

/-- The even-subgraph series of the empty graph is `1`. -/
theorem torusHtGraphSeries_empty : torusHtGraphSeries (∅ : Finset (Sym2 V)) = 1 := by
  classical
  rw [torusHtGraphSeries, Finset.powerset_empty, Finset.filter_singleton]
  simp [torusHtIsEven_empty]

/-- The logarithm of the even-subgraph series of the empty graph is `0`. -/
theorem torusHtGraphLog_empty : torusHtGraphLog (∅ : Finset (Sym2 V)) = 0 := by
  rw [torusHtGraphLog, torusHtGraphSeries_empty]
  exact log_subst_one_sub_one

/-- The cluster weight of the empty edge set is `0`. -/
theorem torusHtGraphWeight_empty : torusHtGraphWeight (∅ : Finset (Sym2 V)) = 0 := by
  simp [torusHtGraphWeight, torusHtGraphLog_empty]

/-- The logarithm of the even-subgraph series has zero constant coefficient. -/
theorem torusHt_constantCoeff_graphLog (K : Finset (Sym2 V)) :
    constantCoeff (torusHtGraphLog K) = 0 := by
  have h : MvPowerSeries.constantCoeff (torusHtGraphSeries K - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact torusHt_constantCoeff_graphSeries K
  exact PowerSeries.constantCoeff_subst_eq_zero h _ PowerSeries.constantCoeff_log

/-- On the subsets `H` of `G`, the coefficient of `z^j` in `D_H - 1` is a set function of degree
`≤ j`: a combination of indicators `[S ⊆ H]` with `|S| = j`. -/
theorem torusHt_lowDeg_coeff_graphSeries (G : Finset (Sym2 V)) (j : ℕ) :
    ∃ f ∈ torusHtLowDeg (Sym2 V) j,
      ∀ H ⊆ G, coeff j (torusHtGraphSeries H - 1) = f H := by
  classical
  refine ⟨(∑ S ∈ G.powerset, if torusHtIsEven S ∧ S.card = j then
      (fun H ↦ if S ⊆ H then 1 else 0) else 0) -
      (if j = 0 then 1 else 0) • fun H ↦ if (∅ : Finset (Sym2 V)) ⊆ H then 1 else 0,
    Submodule.sub_mem _ (Submodule.sum_mem _ fun S _ ↦ ?_)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨∅, by simp, rfl⟩)), fun H hH ↦ ?_⟩
  · split_ifs with hS
    · exact Submodule.subset_span ⟨S, hS.2.le, rfl⟩
    · exact Submodule.zero_mem _
  · rw [map_sub, torusHt_coeff_graphSeries, PowerSeries.coeff_one, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply]
    rw [← Finset.sum_subset (Finset.powerset_mono.2 hH) fun S _ hS ↦ by
      split_ifs <;> simp [Finset.mem_powerset.not.1 hS]]
    refine congrArg₂ _ (Finset.sum_congr rfl fun S hS ↦ ?_) (by simp)
    split_ifs <;> simp [Finset.mem_powerset.1 hS]

/-- **Möbius inversion**: `log D_K = Σ_{H ⊆ K} w(H)`. -/
theorem torusHtGraphLog_eq_sum_weight (K : Finset (Sym2 V)) :
    torusHtGraphLog K = ∑ H ∈ K.powerset, torusHtGraphWeight H := by
  unfold torusHtGraphWeight
  exact (sum_powerset_moebius torusHtGraphLog K).symm

/-- **Degree bound**: the coefficient of `z^j` in the cluster weight of `K` vanishes for
`j < |K|`. -/
theorem torusHt_coeff_graphWeight_eq_zero (K : Finset (Sym2 V)) (j : ℕ) (hj : j < K.card) :
    coeff j (torusHtGraphWeight K) = 0 := by
  rw [torusHtGraphWeight, map_sum, ← torusHt_coeff_moebius_log_eq_zero K
    (fun H ↦ torusHtGraphSeries H - 1) (fun H ↦ by simp [torusHt_constantCoeff_graphSeries])
    (torusHt_lowDeg_coeff_graphSeries K) j hj]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  rfl

/-! ### Relabelling the vertices -/

omit [DecidableEq V] in
/-- A map of vertices that is injective on the vertices of `K` is injective on the edges of
`K`. -/
theorem torusHt_sym2_map_injOn {W : Type*} (φ : V → W) (K : Finset (Sym2 V))
    (hφ : ∀ e ∈ K, ∀ e' ∈ K, ∀ u ∈ e, ∀ v ∈ e', φ u = φ v → u = v) :
    Set.InjOn (Sym2.map φ) (K : Set (Sym2 V)) := by
  intro e he e' he' h
  have hv := hφ e he e' he'
  induction e using Sym2.ind with
  | h x y =>
    induction e' using Sym2.ind with
    | h x' y' =>
      simp only [Sym2.map_mk] at h
      rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hv x (Sym2.mem_mk_left x y) x' (Sym2.mem_mk_left x' y') h1,
          hv y (Sym2.mem_mk_right x y) y' (Sym2.mem_mk_right x' y') h2]
      · rw [hv x (Sym2.mem_mk_left x y) y' (Sym2.mem_mk_right x' y') h1,
          hv y (Sym2.mem_mk_right x y) x' (Sym2.mem_mk_left x' y') h2, Sym2.eq_swap]

/-- The degree of the image of a vertex `v` of `K` in the image of `S ⊆ K` is the degree of
`v` in `S`, for a relabelling injective on the vertices of `K`. -/
theorem torusHt_card_filter_image {W : Type*} [DecidableEq W] (φ : V → W)
    (K S : Finset (Sym2 V)) (hS : S ⊆ K)
    (hφ : ∀ e ∈ K, ∀ e' ∈ K, ∀ u ∈ e, ∀ v ∈ e', φ u = φ v → u = v)
    {e₀ : Sym2 V} (he₀ : e₀ ∈ K) {v : V} (hv : v ∈ e₀) :
    ((S.image (Sym2.map φ)).filter (fun e ↦ φ v ∈ e)).card =
      (S.filter (fun e ↦ v ∈ e)).card := by
  rw [Finset.filter_image, Finset.card_image_of_injOn
    ((torusHt_sym2_map_injOn φ K hφ).mono fun e he ↦ hS (Finset.mem_filter.1 he).1)]
  congr 1
  refine Finset.filter_congr fun e he ↦ ?_
  rw [Sym2.mem_map]
  constructor
  · rintro ⟨u, hu, huv⟩
    rwa [← hφ e (hS he) e₀ he₀ u hu v hv huv]
  · exact fun h ↦ ⟨v, h, rfl⟩

/-- Evenness is preserved by a relabelling injective on the vertices. -/
theorem torusHtIsEven_image {W : Type*} [DecidableEq W] (φ : V → W)
    (K S : Finset (Sym2 V)) (hS : S ⊆ K)
    (hφ : ∀ e ∈ K, ∀ e' ∈ K, ∀ u ∈ e, ∀ v ∈ e', φ u = φ v → u = v) :
    torusHtIsEven (S.image (Sym2.map φ)) ↔ torusHtIsEven S := by
  constructor
  · intro h v
    by_cases hv : ∃ e ∈ S, v ∈ e
    · obtain ⟨e, he, hve⟩ := hv
      rw [← torusHt_card_filter_image φ K S hS hφ (hS he) hve]
      exact h (φ v)
    · have h0 : S.filter (fun e ↦ v ∈ e) = ∅ :=
        Finset.filter_eq_empty_iff.2 fun e he hve ↦ hv ⟨e, he, hve⟩
      rw [h0]
      exact ⟨0, by simp⟩
  · intro h w
    by_cases hw : ∃ e ∈ S, ∃ v ∈ e, φ v = w
    · obtain ⟨e, he, v, hve, rfl⟩ := hw
      rw [torusHt_card_filter_image φ K S hS hφ (hS he) hve]
      exact h v
    · have h0 : (S.image (Sym2.map φ)).filter (fun e ↦ w ∈ e) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun e he hwe ↦ hw ?_
        obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
        obtain ⟨v, hv, hvw⟩ := Sym2.mem_map.1 hwe
        exact ⟨e', he', v, hv, hvw⟩
      rw [h0]
      exact ⟨0, by simp⟩

/-- **Relabelling**: the even-subgraph series is unchanged by a map of the vertices that is
injective on the vertices of `K`. -/
theorem torusHtGraphSeries_image {W : Type*} [DecidableEq W] (φ : V → W)
    (K : Finset (Sym2 V))
    (hφ : ∀ e ∈ K, ∀ e' ∈ K, ∀ u ∈ e, ∀ v ∈ e', φ u = φ v → u = v) :
    torusHtGraphSeries (K.image (Sym2.map φ)) = torusHtGraphSeries K := by
  classical
  have hinj := torusHt_sym2_map_injOn φ K hφ
  unfold torusHtGraphSeries
  rw [Finset.powerset_image, Finset.filter_image, Finset.sum_image
    ((Finset.image_injOn_powerset_of_injOn hinj).mono fun S hS ↦ (Finset.mem_filter.1 hS).1)]
  refine Finset.sum_congr (Finset.filter_congr fun S hS ↦
    torusHtIsEven_image φ K S (Finset.mem_powerset.1 hS) hφ) fun S hS ↦ ?_
  rw [Finset.card_image_of_injOn (hinj.mono fun e he ↦
    Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1 he)]

/-- The logarithm of the even-subgraph series is unchanged by a relabelling injective on the
vertices. -/
theorem torusHtGraphLog_image {W : Type*} [DecidableEq W] (φ : V → W)
    (K : Finset (Sym2 V))
    (hφ : ∀ e ∈ K, ∀ e' ∈ K, ∀ u ∈ e, ∀ v ∈ e', φ u = φ v → u = v) :
    torusHtGraphLog (K.image (Sym2.map φ)) = torusHtGraphLog K := by
  rw [torusHtGraphLog, torusHtGraphSeries_image φ K hφ, torusHtGraphLog]

/-! ### Vertex-disjoint unions -/

omit [DecidableEq V] in
/-- Vertex-disjoint edge sets are disjoint. -/
theorem torusHtVertexDisjoint_disjoint {K₁ K₂ : Finset (Sym2 V)}
    (h : torusHtVertexDisjoint K₁ K₂) : Disjoint K₁ K₂ := by
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | h x y => exact h _ h1 _ h2 x (Sym2.mem_mk_left x y) (Sym2.mem_mk_left x y)

omit [DecidableEq V] in
/-- Subsets of vertex-disjoint edge sets are vertex-disjoint. -/
theorem torusHtVertexDisjoint_mono {K₁ K₂ S₁ S₂ : Finset (Sym2 V)}
    (h : torusHtVertexDisjoint K₁ K₂) (h₁ : S₁ ⊆ K₁) (h₂ : S₂ ⊆ K₂) :
    torusHtVertexDisjoint S₁ S₂ :=
  fun e₁ he₁ e₂ he₂ ↦ h e₁ (h₁ he₁) e₂ (h₂ he₂)

/-- A vertex-disjoint union is even iff both parts are. -/
theorem torusHtIsEven_union_iff {S₁ S₂ : Finset (Sym2 V)}
    (h : torusHtVertexDisjoint S₁ S₂) :
    torusHtIsEven (S₁ ∪ S₂) ↔ torusHtIsEven S₁ ∧ torusHtIsEven S₂ := by
  have hd := torusHtVertexDisjoint_disjoint h
  have hcard : ∀ v : V, ((S₁ ∪ S₂).filter (fun e ↦ v ∈ e)).card =
      (S₁.filter (fun e ↦ v ∈ e)).card + (S₂.filter (fun e ↦ v ∈ e)).card := by
    intro v
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd)]
  have hzero : ∀ v : V, (S₁.filter (fun e ↦ v ∈ e)).card = 0 ∨
      (S₂.filter (fun e ↦ v ∈ e)).card = 0 := by
    intro v
    by_cases h1 : ∃ e ∈ S₁, v ∈ e
    · obtain ⟨e, he, hve⟩ := h1
      right
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun e₂ he₂ ↦ h e he e₂ he₂ v hve
    · left
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun e he hve ↦ h1 ⟨e, he, hve⟩
  constructor
  · intro hE
    refine ⟨fun v ↦ ?_, fun v ↦ ?_⟩
    · have h3 := hE v
      rw [hcard] at h3
      rcases hzero v with h0 | h0
      · rw [h0]
        exact ⟨0, rfl⟩
      · rwa [h0, add_zero] at h3
    · have h3 := hE v
      rw [hcard] at h3
      rcases hzero v with h0 | h0
      · rwa [h0, zero_add] at h3
      · rw [h0]
        exact ⟨0, rfl⟩
  · rintro ⟨h1, h2⟩ v
    rw [hcard]
    exact (h1 v).add (h2 v)

/-- **Multiplicativity**: the even-subgraph series of a vertex-disjoint union is the product of
the even-subgraph series of the parts. -/
theorem torusHtGraphSeries_union (K₁ K₂ : Finset (Sym2 V))
    (h : torusHtVertexDisjoint K₁ K₂) :
    torusHtGraphSeries (K₁ ∪ K₂) = torusHtGraphSeries K₁ * torusHtGraphSeries K₂ := by
  classical
  have hd := torusHtVertexDisjoint_disjoint h
  unfold torusHtGraphSeries
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun S ↦ (S ∩ K₁, S ∩ K₂)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S₁, S₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp ⊢
    exact ⟨Finset.union_subset_union hp.1.1 hp.2.1,
      (torusHtIsEven_union_iff (torusHtVertexDisjoint_mono h hp.1.1 hp.2.1)).2
        ⟨hp.1.2, hp.2.2⟩⟩
  · intro S hS
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    have hS' : S ∩ K₁ ∪ S ∩ K₂ = S := by
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS.1]
    have hev := hS.2
    rw [← hS'] at hev
    have h3 := (torusHtIsEven_union_iff (torusHtVertexDisjoint_mono h
      Finset.inter_subset_right Finset.inter_subset_right)).1 hev
    exact ⟨⟨Finset.inter_subset_right, h3.1⟩, ⟨Finset.inter_subset_right, h3.2⟩⟩
  · rintro ⟨S₁, S₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
    have e₁ : (S₁ ∪ S₂) ∩ K₁ = S₁ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2.1),
        Finset.union_empty]
    have e₂ : (S₁ ∪ S₂) ∩ K₂ = S₂ := by
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2.1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1.1),
        Finset.empty_union]
    simp [e₁, e₂]
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    simp only
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS.1]
  · rintro ⟨S₁, S₂⟩ hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hp
    simp only
    rw [Finset.card_union_of_disjoint ((hd.mono_left hp.1.1).mono_right hp.2.1), pow_add]

/-- The logarithm of the even-subgraph series is additive on vertex-disjoint unions. -/
theorem torusHtGraphLog_union (K₁ K₂ : Finset (Sym2 V)) (h : torusHtVertexDisjoint K₁ K₂) :
    torusHtGraphLog (K₁ ∪ K₂) = torusHtGraphLog K₁ + torusHtGraphLog K₂ := by
  unfold torusHtGraphLog
  rw [torusHtGraphSeries_union K₁ K₂ h]
  exact log_subst_mul _ _ (torusHt_constantCoeff_graphSeries K₁)
    (torusHt_constantCoeff_graphSeries K₂)

omit [DecidableEq V] in
/-- The Möbius transform at a disjoint union `G₁ ∪ G₂` of nonempty sets vanishes for a function
that is additive on the unions `H₁ ∪ H₂`, `H₁ ⊆ G₁`, `H₂ ⊆ G₂`. -/
theorem torusHt_moebius_union_eq_zero {α M : Type*} [DecidableEq α] [AddCommGroup M]
    [Module ℚ M] (F : Finset α → M) (G₁ G₂ : Finset α) (hd : Disjoint G₁ G₂)
    (h₁ : G₁.Nonempty) (h₂ : G₂.Nonempty)
    (hF : ∀ H₁ ⊆ G₁, ∀ H₂ ⊆ G₂, F (H₁ ∪ H₂) = F H₁ + F H₂) :
    ∑ H ∈ (G₁ ∪ G₂).powerset, (-1 : ℚ) ^ ((G₁ ∪ G₂) \ H).card • F H = 0 := by
  have hbij : ∑ H ∈ (G₁ ∪ G₂).powerset, (-1 : ℚ) ^ ((G₁ ∪ G₂) \ H).card • F H =
      ∑ p ∈ G₁.powerset ×ˢ G₂.powerset,
        (-1 : ℚ) ^ ((G₁ ∪ G₂) \ (p.1 ∪ p.2)).card • F (p.1 ∪ p.2) := by
    symm
    refine Finset.sum_nbij' (fun p ↦ p.1 ∪ p.2) (fun H ↦ (H ∩ G₁, H ∩ G₂)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_powerset] at hp ⊢
      exact Finset.union_subset_union hp.1 hp.2
    · intro H _
      simp only [Finset.mem_product, Finset.mem_powerset]
      exact ⟨Finset.inter_subset_right, Finset.inter_subset_right⟩
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_powerset] at hp
      have e₁ : (p.1 ∪ p.2) ∩ G₁ = p.1 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.1,
          Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp.2),
          Finset.union_empty]
      have e₂ : (p.1 ∪ p.2) ∩ G₂ = p.2 := by
        rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp.2,
          Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp.1),
          Finset.empty_union]
      simp [e₁, e₂]
    · intro H hH
      simp only [Finset.mem_powerset] at hH
      simp only
      rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hH]
    · intro p _
      rfl
  have hterm : ∀ p ∈ G₁.powerset ×ˢ G₂.powerset,
      (-1 : ℚ) ^ ((G₁ ∪ G₂) \ (p.1 ∪ p.2)).card • F (p.1 ∪ p.2) =
        (-1 : ℚ) ^ (G₂ \ p.2).card • ((-1 : ℚ) ^ (G₁ \ p.1).card • F p.1) +
          (-1 : ℚ) ^ (G₁ \ p.1).card • ((-1 : ℚ) ^ (G₂ \ p.2).card • F p.2) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have hcard : ((G₁ ∪ G₂) \ (p.1 ∪ p.2)).card = (G₁ \ p.1).card + (G₂ \ p.2).card := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset_union hp.1 hp.2),
        Finset.card_sdiff_of_subset hp.1, Finset.card_sdiff_of_subset hp.2,
        Finset.card_union_of_disjoint hd,
        Finset.card_union_of_disjoint ((hd.mono_left hp.1).mono_right hp.2)]
      have := Finset.card_le_card hp.1
      have := Finset.card_le_card hp.2
      omega
    rw [hcard, hF p.1 hp.1 p.2 hp.2, pow_add, smul_add, smul_smul, smul_smul,
      mul_comm ((-1 : ℚ) ^ (G₂ \ p.2).card)]
  rw [hbij, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_product,
    Finset.sum_product_right]
  simp only [← Finset.sum_smul, sum_powerset_neg_one_pow_card_sdiff G₁ h₁,
    sum_powerset_neg_one_pow_card_sdiff G₂ h₂, zero_smul, Finset.sum_const_zero, add_zero]

/-- **Connectedness**: the cluster weight of the union of two nonempty vertex-disjoint edge sets
vanishes. -/
theorem torusHtGraphWeight_union_eq_zero (K₁ K₂ : Finset (Sym2 V))
    (h : torusHtVertexDisjoint K₁ K₂) (h₁ : K₁.Nonempty) (h₂ : K₂.Nonempty) :
    torusHtGraphWeight (K₁ ∪ K₂) = 0 :=
  torusHt_moebius_union_eq_zero torusHtGraphLog K₁ K₂ (torusHtVertexDisjoint_disjoint h) h₁ h₂
    fun H₁ hH₁ H₂ hH₂ ↦ torusHtGraphLog_union H₁ H₂ (torusHtVertexDisjoint_mono h hH₁ hH₂)

end

end Ising3D
