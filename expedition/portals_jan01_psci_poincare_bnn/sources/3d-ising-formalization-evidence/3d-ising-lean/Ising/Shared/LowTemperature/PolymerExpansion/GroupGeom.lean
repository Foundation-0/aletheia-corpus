import Ising.Shared.LowTemperature.PolymerExpansion.MayerLT
import Ising.Shared.LowTemperature.PolymerExpansion.Place
import Ising.Shared.LowTemperature.Expansion.Coeff

/-!
# Translation classes of tuples of polymers: geometry (helper for `CombQLGroup.lean`)

Ingredients of the grouping of the connected-graph series `lt:eq:mayer` by translation classes
(l.1140-1151 of `manuscript/ising_obstructions_combined.tex`).

* Translation invariance: a common translation of a tuple of polymers preserves nearest-neighbour
  adjacency (`combQL_grp_cubic_adj_add`), incompatibility (`combQL_grp_inc_image_add`), the
  Ursell function (`combQL_grp_ursell_image_add`) and connectedness
  (`combQL_grp_connected_image_add`).
* A nonzero Ursell function yields a connected graph on the indices all of whose edges join
  incompatible polymers (`combQL_grp_exists_graph`); then the union of the polymers is
  connected (`combQL_grp_connected_biUnion`).
* A connected set of sites with `k` elements has every coordinate span `< k`
  (`combQL_grp_coord_lt_card`), and the union of a tuple of polymers with `Σ_i B(γ_i) = m` has
  at most `d(m)` sites (`combQL_grp_card_biUnion_le`).
-/

set_option autoImplicit false

namespace Ising3D

/-! ### Translation invariance -/

/-- Nearest-neighbour adjacency is invariant under translation. -/
theorem combQL_grp_cubic_adj_add (x y a : Site) :
    blockRed_cubicGraph.Adj (x + a) (y + a) ↔ blockRed_cubicGraph.Adj x y := by
  rw [combQL_cubic_adj, combQL_cubic_adj]
  constructor
  · rintro ⟨d, h | h⟩
    · exact ⟨d, Or.inl (add_right_cancel (h.trans (add_right_comm _ _ _)))⟩
    · exact ⟨d, Or.inr (add_right_cancel (h.trans (add_right_comm _ _ _)))⟩
  · rintro ⟨d, rfl | rfl⟩
    · exact ⟨d, Or.inl (add_right_comm _ _ _)⟩
    · exact ⟨d, Or.inr (add_right_comm _ _ _)⟩

/-- Incompatibility of two sets of sites is invariant under a common translation. -/
theorem combQL_grp_inc_image_add (γ γ' : Finset Site) (a : Site) :
    combQL_inc (γ.image (· + a)) (γ'.image (· + a)) ↔ combQL_inc γ γ' := by
  rw [combQL_inc_iff, combQL_inc_iff]
  constructor
  · rintro ⟨u, hu, v, hv, h⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨x, hx, y, hy, ?_⟩
    rcases h with h | ⟨d, h | h⟩
    · exact Or.inl (add_right_cancel h)
    · exact Or.inr ⟨d, Or.inl (add_right_cancel (h.trans (add_right_comm _ _ _)))⟩
    · exact Or.inr ⟨d, Or.inr (add_right_cancel (h.trans (add_right_comm _ _ _)))⟩
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨x + a, Finset.mem_image_of_mem _ hx, y + a, Finset.mem_image_of_mem _ hy, ?_⟩
    rcases h with rfl | ⟨d, rfl | rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨d, Or.inl (add_right_comm _ _ _)⟩
    · exact Or.inr ⟨d, Or.inr (add_right_comm _ _ _)⟩

/-- The Ursell function is invariant under a common translation of the tuple. -/
theorem combQL_grp_ursell_image_add {n : ℕ} (γ : Fin n → Finset Site) (a : Site) :
    combQL_ursell combQL_inc (fun i ↦ (γ i).image (· + a)) = combQL_ursell combQL_inc γ := by
  classical
  unfold combQL_ursell
  simp only [combQL_grp_inc_image_add]

/-- A translate of a nearest-neighbour connected set of sites is connected. -/
theorem combQL_grp_connected_image_add {γ : Finset Site} (a : Site)
    (hγ : (blockRed_cubicGraph.induce (γ : Set Site)).Connected) :
    (blockRed_cubicGraph.induce ((γ.image (· + a) : Finset Site) : Set Site)).Connected := by
  let f : blockRed_cubicGraph.induce (γ : Set Site) →g
      blockRed_cubicGraph.induce ((γ.image (· + a) : Finset Site) : Set Site) :=
    { toFun := fun x ↦ ⟨x.1 + a, Finset.mem_coe.2 (Finset.mem_image_of_mem _ x.2)⟩
      map_rel' := fun h ↦ (combQL_grp_cubic_adj_add _ _ a).2 h }
  refine hγ.map f ?_
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact ⟨⟨x, hx⟩, rfl⟩

/-- A polymer of `Λ_L` translated into `Λ_L` is a polymer of `Λ_L`. -/
theorem combQL_grp_image_add_mem_polymers {L L' : ℕ} {γ : Finset Site} (a : Site)
    (hγ : γ ∈ combQL_polymers L) (hsub : γ.image (· + a) ⊆ lowT_cube L') :
    γ.image (· + a) ∈ combQL_polymers L' :=
  combQL_mem_polymers.2 ⟨hsub, combQL_grp_connected_image_add a (combQL_mem_polymers.1 hγ).2⟩

/-! ### Nonzero Ursell function: connected unions -/

/-- If the Ursell function of a tuple of sets of sites is nonzero, some connected graph on the
indices has only edges joining incompatible members. -/
theorem combQL_grp_exists_graph {n : ℕ} {γ : Fin n → Finset Site}
    (h : combQL_ursell combQL_inc γ ≠ 0) :
    ∃ H : SimpleGraph (Fin n), H.Connected ∧ ∀ i j, H.Adj i j → combQL_inc (γ i) (γ j) := by
  classical
  obtain ⟨H, hH, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨H, (Finset.mem_filter.1 hH).2, ?_⟩
  have key : ∀ i j, i < j → H.Adj i j → combQL_inc (γ i) (γ j) := by
    intro i j hij hadj
    by_contra hc
    apply hne
    refine Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
    simp [hij, hadj, hc]
  intro i j hadj
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact key i j hij hadj
  · exact (H.irrefl hadj).elim
  · exact combQL_inc_symm (key j i hij hadj.symm)

/-- If the members of a tuple of sets of sites are connected and a connected graph on the
indices has only edges joining incompatible members, the union of the tuple is connected. -/
theorem combQL_grp_connected_biUnion {n : ℕ} (γ : Fin n → Finset Site)
    (H : SimpleGraph (Fin n)) (hH : H.Connected)
    (hγ : ∀ i, (blockRed_cubicGraph.induce (γ i : Set Site)).Connected)
    (hinc : ∀ i j, H.Adj i j → combQL_inc (γ i) (γ j)) :
    (blockRed_cubicGraph.induce ((Finset.univ.biUnion γ : Finset Site) : Set Site)).Connected := by
  set U := Finset.univ.biUnion γ with hU
  have hsub : ∀ i, (γ i : Set Site) ⊆ (U : Set Site) := fun i x hx ↦
    Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_coe.1 hx⟩)
  have hin : ∀ i, ∀ u (hu : u ∈ γ i), ∀ v (hv : v ∈ γ i),
      (blockRed_cubicGraph.induce (U : Set Site)).Reachable ⟨u, hsub i hu⟩ ⟨v, hsub i hv⟩ :=
    fun i u hu v hv ↦ ((hγ i).preconnected ⟨u, hu⟩ ⟨v, hv⟩).map
      (SimpleGraph.induceHomOfLE _ (hsub i)).toHom
  have hwalk : ∀ i j, H.Walk i j → ∀ u (hu : u ∈ γ i), ∀ v (hv : v ∈ γ j),
      (blockRed_cubicGraph.induce (U : Set Site)).Reachable ⟨u, hsub i hu⟩ ⟨v, hsub j hv⟩ := by
    intro i j w
    induction w with
    | nil => exact hin _
    | cons hadj w ih =>
      intro u hu v hv
      obtain ⟨u', hu', v', hv', h⟩ := combQL_inc_iff.1 (hinc _ _ hadj)
      refine (hin _ u hu u' hu').trans (SimpleGraph.Reachable.trans ?_ (ih v' hv' v hv))
      rcases h with rfl | h
      · rfl
      · exact SimpleGraph.Adj.reachable (SimpleGraph.induce_adj.2 (combQL_cubic_adj.2 h))
  obtain ⟨i₀⟩ := hH.nonempty
  obtain ⟨x₀, hx₀⟩ := magGerm_nonempty_of_connected (hγ i₀)
  refine (SimpleGraph.connected_iff _).2 ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_, ⟨⟨x₀, hsub i₀ hx₀⟩⟩⟩
  obtain ⟨i, -, hui⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hu)
  obtain ⟨j, -, hvj⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hv)
  obtain ⟨w⟩ := hH.preconnected i j
  exact hwalk i j w u hui v hvj

/-! ### Extents -/

/-- Along a walk of the nearest-neighbour graph induced on a set of sites, a coordinate changes
by at most the length of the walk. -/
theorem combQL_grp_walk_coord {s : Set Site} {u v : s}
    (p : (blockRed_cubicGraph.induce s).Walk u v) (d : Fin 3) :
    (u : Site) d - (v : Site) d ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rename_i x y z
    have hc : (x : Site) d - (y : Site) d ≤ 1 := by
      obtain ⟨d', h' | h'⟩ := combQL_cubic_adj.1 (SimpleGraph.induce_adj.1 h)
      · have h'' := congrFun h' d
        rw [lowTA_add_unitVec_apply] at h''
        split_ifs at h'' <;> omega
      · have h'' := congrFun h' d
        rw [lowTA_add_unitVec_apply] at h''
        split_ifs at h'' <;> omega
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    omega

/-- In a nearest-neighbour connected set of `k` sites, any two sites differ by less than `k` in
every coordinate. -/
theorem combQL_grp_coord_lt_card {U : Finset Site}
    (hU : (blockRed_cubicGraph.induce (U : Set Site)).Connected) {x y : Site} (hx : x ∈ U)
    (hy : y ∈ U) (d : Fin 3) : x d - y d < U.card := by
  classical
  obtain ⟨p⟩ := hU.preconnected ⟨x, hx⟩ ⟨y, hy⟩
  have h1 := combQL_grp_walk_coord p.toPath.1 d
  have h2 := p.toPath.2.length_lt
  have h3 : Fintype.card (U : Set Site) = U.card := by simp
  simp only at h1
  omega

/-- Superadditivity of `d(m) = ⌊m²/4⌋` over finite sums. -/
theorem combQL_grp_sum_d_le {ι : Type*} (s : Finset ι) (b : ι → ℕ) :
    ∑ i ∈ s, lowT_d (b i) ≤ lowT_d (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lowT_d]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (Nat.add_le_add_left ih _).trans (lowTM_d_add_le _ _)

/-- The union of a tuple of nonempty sets of sites with `Σ_i (A(γ_i), B(γ_i)) = (a, m)` has at
most `d(m)` sites. -/
theorem combQL_grp_card_biUnion_le {n : ℕ} {e : Fin 2 →₀ ℕ} (γ : Fin n → Finset Site)
    (hne : ∀ i, (γ i).Nonempty) (he : ∑ i, lowTM_expo (γ i) = e) :
    (Finset.univ.biUnion γ).card ≤ lowT_d (e 1) := by
  have h1 : e 1 = ∑ i, lowT_B (γ i) := by
    rw [← he, Finsupp.finsetSum_apply]
    simp [lowTM_expo, lowT_mono]
  rw [h1]
  calc (Finset.univ.biUnion γ).card ≤ ∑ i, (γ i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, lowT_d (lowT_B (γ i)) :=
        Finset.sum_le_sum fun i _ ↦ (lowT_allSet_bounds (γ i) (hne i)).2
    _ ≤ _ := combQL_grp_sum_d_le _ _

end Ising3D
