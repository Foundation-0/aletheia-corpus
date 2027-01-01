import Ising.Shared.HighField.BlockTrees.DecompSum

/-!
# The block-tree identity: dominators and the existence of the decomposition (stage K3, step B)

For a connected edge set `E` on the label type and a root `r`, say that a label `v ≠ r`
separates `u` from the root if `r` and `u` are not joined after deleting `v` (every path from
the root to `u` passes through `v`; in particular `u` separates itself).

* `blockEq_btdec_core r E`: the labels `v ≠ r` separated from the root by no label other than
  `r` and `v`.
* `blockEq_btdec_exists_dom`, `blockEq_btdec_dom_unique`: every label `u ≠ r` is separated
  from the root by exactly one label of the core.
* `blockEq_btdec_att r E`: the attachment map, sending `u ≠ r` to that label and `r` to `r`.
* `blockEq_btdec_att_edge`: every edge joins two labels of the core or the root, or two labels
  with the same attachment point.
* `blockEq_btdec_exists`: if moreover the root is not a cut vertex, `E` decomposes along the
  pair (core, attachment map) in the sense of `blockEq_btdec_dec`.
-/

namespace Ising3D

noncomputable section

open Classical

section Dominators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The labels `v ≠ r` that stay joined to the root after deleting any single label other than
`r` and `v`: the vertex set, without the root, of the block of the root when the root is not a
cut vertex. -/
def blockEq_btdec_core (r : ι) (E : Finset (Sym2 ι)) : Finset ι :=
  Finset.univ.filter fun v ↦ v ≠ r ∧ ∀ w, w ≠ r → w ≠ v →
    (blockEq_expf_graph (E.filter fun e ↦ w ∉ e)).Reachable r v

/-- Membership in the core. -/
theorem blockEq_btdec_mem_core {r v : ι} {E : Finset (Sym2 ι)} :
    v ∈ blockEq_btdec_core r E ↔ v ≠ r ∧ ∀ w, w ≠ r → w ≠ v →
      (blockEq_expf_graph (E.filter fun e ↦ w ∉ e)).Reachable r v := by
  simp [blockEq_btdec_core]

/-- **Existence of a dominator in the core.** In a connected graph every label `u ≠ r` is
separated from the root by some label of the core (possibly `u` itself): among the labels
separating `u` from the root, one whose deletion leaves the smallest component of the root. -/
theorem blockEq_btdec_exists_dom {r : ι} {E : Finset (Sym2 ι)}
    (hc : blockEq_expf_connOn Finset.univ E) {u : ι} (hu : u ≠ r) :
    ∃ v, v ∈ blockEq_btdec_core r E ∧
      ¬ (blockEq_expf_graph (E.filter fun e ↦ v ∉ e)).Reachable r u := by
  set D : Finset ι := Finset.univ.filter fun v ↦ v ≠ r ∧
    ¬ (blockEq_expf_graph (E.filter fun e ↦ v ∉ e)).Reachable r u with hD
  set C : ι → Finset ι := fun v ↦ Finset.univ.filter fun x ↦
    (blockEq_expf_graph (E.filter fun e ↦ v ∉ e)).Reachable r x with hC
  have huD : u ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu,
    fun h ↦ blockEq_btdec_reach_del_ne h (Ne.symm hu) rfl⟩
  obtain ⟨v, hvD, hmin⟩ := Finset.exists_min_image D (fun v ↦ (C v).card) ⟨u, huD⟩
  obtain ⟨-, hvr, hvu⟩ := Finset.mem_filter.mp hvD
  refine ⟨v, blockEq_btdec_mem_core.mpr ⟨hvr, fun w hwr hwv ↦ ?_⟩, hvu⟩
  by_contra hwv'
  have hwD : w ∈ D := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwr, fun hwu ↦ ?_⟩
    rcases eq_or_ne v u with rfl | hvu'
    · exact hwv' hwu
    · rcases blockEq_btdec_first_hit hwu hvu' with h | h
      · exact hvu (blockEq_btdec_reach_mono
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) h)
      · exact hwv' (blockEq_btdec_reach_mono (Finset.filter_subset _ _) h)
  have hsub : C w ⊆ C v := by
    intro x hx
    have hx' := (Finset.mem_filter.mp hx).2
    rcases eq_or_ne v x with rfl | hvx
    · exact absurd hx' hwv'
    · rcases blockEq_btdec_first_hit hx' hvx with h | h
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockEq_btdec_reach_mono
          (Finset.filter_subset_filter _ (Finset.filter_subset _ _)) h⟩
      · exact absurd (blockEq_btdec_reach_mono (Finset.filter_subset _ _) h) hwv'
  have hw1 : w ∈ C v := by
    rcases blockEq_btdec_first_hit (hc.2 r (Finset.mem_univ _) w (Finset.mem_univ _))
      (Ne.symm hwv) with h | h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact absurd h hwv'
  have hw2 : w ∉ C w := fun hw ↦
    blockEq_btdec_reach_del_ne (Finset.mem_filter.mp hw).2 (Ne.symm hwr) rfl
  exact absurd (Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨w, hw1, hw2⟩))
    (not_lt.mpr (hmin w hwD))

/-- **Uniqueness of the dominator in the core.** Two labels of the core separating the same
label from the root coincide. -/
theorem blockEq_btdec_dom_unique {r : ι} {E : Finset (Sym2 ι)}
    (hc : blockEq_expf_connOn Finset.univ E) {u v v' : ι}
    (hv : v ∈ blockEq_btdec_core r E) (hv' : v' ∈ blockEq_btdec_core r E)
    (hvu : ¬ (blockEq_expf_graph (E.filter fun e ↦ v ∉ e)).Reachable r u)
    (hvu' : ¬ (blockEq_expf_graph (E.filter fun e ↦ v' ∉ e)).Reachable r u) : v = v' := by
  by_contra hne
  obtain ⟨hvr, hv1⟩ := blockEq_btdec_mem_core.mp hv
  obtain ⟨hvr', hv1'⟩ := blockEq_btdec_mem_core.mp hv'
  have h1 := hv1 v' hvr' (Ne.symm hne)
  have h2 := hv1' v hvr hne
  rcases blockEq_btdec_first_hit (hc.2 u (Finset.mem_univ _) v (Finset.mem_univ _))
    (Ne.symm hne) with h | h
  · exact hvu' (h1.trans h.symm)
  · exact hvu (h2.trans h.symm)

/-- The attachment map of a connected graph: the root is sent to itself and a label `u ≠ r` to
the label of the core separating `u` from the root (`u` itself if `u` is in the core). -/
def blockEq_btdec_att (r : ι) (E : Finset (Sym2 ι)) (u : ι) : ι :=
  if h : u ≠ r ∧ ∃ v, v ∈ blockEq_btdec_core r E ∧
      ¬ (blockEq_expf_graph (E.filter fun e ↦ v ∉ e)).Reachable r u then h.2.choose else r

/-- The attachment map fixes the root. -/
theorem blockEq_btdec_att_root (r : ι) (E : Finset (Sym2 ι)) : blockEq_btdec_att r E r = r := by
  simp [blockEq_btdec_att]

/-- The attachment point of `u ≠ r` lies in the core and separates `u` from the root. -/
theorem blockEq_btdec_att_spec {r : ι} {E : Finset (Sym2 ι)}
    (hc : blockEq_expf_connOn Finset.univ E) {u : ι} (hu : u ≠ r) :
    blockEq_btdec_att r E u ∈ blockEq_btdec_core r E ∧
      ¬ (blockEq_expf_graph
        (E.filter fun e ↦ blockEq_btdec_att r E u ∉ e)).Reachable r u := by
  unfold blockEq_btdec_att
  split_ifs with h
  · exact h.2.choose_spec
  · exact absurd ⟨hu, blockEq_btdec_exists_dom hc hu⟩ h

/-- A label of the core separating `u ≠ r` from the root is the attachment point of `u`. -/
theorem blockEq_btdec_att_eq {r : ι} {E : Finset (Sym2 ι)}
    (hc : blockEq_expf_connOn Finset.univ E) {u v : ι} (hu : u ≠ r)
    (hv : v ∈ blockEq_btdec_core r E)
    (hvu : ¬ (blockEq_expf_graph (E.filter fun e ↦ v ∉ e)).Reachable r u) :
    blockEq_btdec_att r E u = v :=
  blockEq_btdec_dom_unique hc (blockEq_btdec_att_spec hc hu).1 hv
    (blockEq_btdec_att_spec hc hu).2 hvu

/-- The attachment map fixes the core. -/
theorem blockEq_btdec_att_core {r : ι} {E : Finset (Sym2 ι)}
    (hc : blockEq_expf_connOn Finset.univ E) {v : ι} (hv : v ∈ blockEq_btdec_core r E) :
    blockEq_btdec_att r E v = v := by
  obtain ⟨hvr, -⟩ := blockEq_btdec_mem_core.mp hv
  exact blockEq_btdec_att_eq hc hvr hv fun h ↦ blockEq_btdec_reach_del_ne h (Ne.symm hvr) rfl

/-- The neighbours of the root belong to the core. -/
theorem blockEq_btdec_nbr_mem_core {r y : ι} {E : Finset (Sym2 ι)} (h : s(r, y) ∈ E)
    (hy : r ≠ y) : y ∈ blockEq_btdec_core r E :=
  blockEq_btdec_mem_core.mpr ⟨Ne.symm hy, fun _ hwr hwy ↦
    (blockEq_btdec_adj_del h hy hwr hwy).reachable⟩

/-- An edge between two labels other than the root with different attachment points starts at
its own attachment point. -/
theorem blockEq_btdec_att_edge_aux {r : ι} {E : Finset (Sym2 ι)}
    (hc : blockEq_expf_connOn Finset.univ E) {x y : ι} (hxy : s(x, y) ∈ E) (hne : x ≠ y)
    (hx : x ≠ r) (hy : y ≠ r) (ha : blockEq_btdec_att r E x ≠ blockEq_btdec_att r E y) :
    blockEq_btdec_att r E x = x := by
  by_contra hxv
  obtain ⟨hv, hvx⟩ := blockEq_btdec_att_spec hc hx
  have hvr : blockEq_btdec_att r E x ≠ r := (blockEq_btdec_mem_core.mp hv).1
  have hry : (blockEq_expf_graph
      (E.filter fun e ↦ blockEq_btdec_att r E x ∉ e)).Reachable r y := by
    by_contra hry
    exact ha (blockEq_btdec_att_eq hc hy hv hry).symm
  have hyv : y ≠ blockEq_btdec_att r E x := blockEq_btdec_reach_del_ne hry (Ne.symm hvr)
  have hyx : s(y, x) ∈ E := Sym2.eq_swap ▸ hxy
  exact hvx (hry.trans (blockEq_btdec_adj_del hyx (Ne.symm hne) (Ne.symm hyv) hxv).reachable)

/-- **Edges respect the decomposition.** Every edge of a connected graph joins two labels of
the core or the root, or two labels with the same attachment point. -/
theorem blockEq_btdec_att_edge {r : ι} {E : Finset (Sym2 ι)}
    (hc : blockEq_expf_connOn Finset.univ E) {x y : ι} (hxy : s(x, y) ∈ E) (hne : x ≠ y) :
    (x ∈ insert r (blockEq_btdec_core r E) ∧ y ∈ insert r (blockEq_btdec_core r E)) ∨
      blockEq_btdec_att r E x = blockEq_btdec_att r E y := by
  rcases eq_or_ne x r with rfl | hx
  · exact Or.inl ⟨Finset.mem_insert_self _ _,
      Finset.mem_insert_of_mem (blockEq_btdec_nbr_mem_core hxy hne)⟩
  rcases eq_or_ne y r with rfl | hy
  · exact Or.inl ⟨Finset.mem_insert_of_mem
      (blockEq_btdec_nbr_mem_core (Sym2.eq_swap ▸ hxy) (Ne.symm hne)), Finset.mem_insert_self _ _⟩
  by_cases ha : blockEq_btdec_att r E x = blockEq_btdec_att r E y
  · exact Or.inr ha
  · have h1 := blockEq_btdec_att_edge_aux hc hxy hne hx hy ha
    have h2 := blockEq_btdec_att_edge_aux hc (Sym2.eq_swap ▸ hxy) (Ne.symm hne) hy hx (Ne.symm ha)
    refine Or.inl ⟨Finset.mem_insert_of_mem ?_, Finset.mem_insert_of_mem ?_⟩
    · exact h1 ▸ (blockEq_btdec_att_spec hc hx).1
    · exact h2 ▸ (blockEq_btdec_att_spec hc hy).1

/-- **Existence of the decomposition.** A connected edge set whose root is not a cut vertex
decomposes along the pair (core, attachment map). -/
theorem blockEq_btdec_exists {r : ι} {E : Finset (Sym2 ι)}
    (hE : E ⊆ blockEq_expf_pairs Finset.univ) (h : blockEq_bt_ncOn r Finset.univ E) :
    ∃ (M : Finset ι) (a : ι → ι), r ∉ M ∧ M.Nonempty ∧
      (a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M) ∧ blockEq_btdec_dec r M a E := by
  obtain ⟨hc, hnc⟩ := h
  have hrM : r ∉ blockEq_btdec_core r E := fun h' ↦ (blockEq_btdec_mem_core.mp h').1 rfl
  have hfix : ∀ x ∈ insert r (blockEq_btdec_core r E), blockEq_btdec_att r E x = x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact blockEq_btdec_att_root _ E
    · exact blockEq_btdec_att_core hc hx
  have hne : (blockEq_btdec_core r E).Nonempty := by
    obtain ⟨u, hu⟩ := hnc.1
    exact ⟨_, (blockEq_btdec_att_spec hc (Finset.mem_erase.mp hu).1).1⟩
  -- the retraction onto the block
  have hret : ∀ E' : Finset (Sym2 ι), E' ⊆ E → ∀ x y, (blockEq_expf_graph E').Reachable x y →
      (blockEq_expf_graph
        (E' ∩ blockEq_expf_pairs (insert r (blockEq_btdec_core r E)))).Reachable
        (blockEq_btdec_att r E x) (blockEq_btdec_att r E y) := by
    intro E' hE' x y hxy
    refine blockEq_btdec_reach_map _ (fun x y hxy hne hf ↦ ?_) hxy
    rcases blockEq_btdec_att_edge hc (hE' hxy) hne with h' | h'
    · rw [hfix x h'.1, hfix y h'.2]
      exact Finset.mem_inter.mpr ⟨hxy, blockEq_expf_mk_mem_pairs.mpr ⟨h'.1, h'.2, hne⟩⟩
    · exact absurd h' hf
  refine ⟨blockEq_btdec_core r E, blockEq_btdec_att r E, hrM, hne,
    ⟨blockEq_btdec_att_root r E, fun v hv ↦ blockEq_btdec_att_core hc hv,
      fun i hi ↦ (blockEq_btdec_att_spec hc hi).1⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · exact blockEq_btdec_cover hE fun x y hxy ↦
      blockEq_btdec_att_edge hc hxy (blockEq_expf_mk_mem_pairs.mp (hE hxy)).2.2
  · -- the block part connects `M ∪ {r}`
    refine ⟨⟨r, Finset.mem_insert_self _ _⟩, fun x hx y hy ↦ ?_⟩
    have := hret E (Finset.Subset.refl _) x y (hc.2 x (Finset.mem_univ _) y (Finset.mem_univ _))
    rwa [hfix x hx, hfix y hy] at this
  · -- deleting a label of `M ∪ {r}`
    intro w hw
    rw [← Finset.filter_inter]
    rcases Finset.mem_insert.mp hw with rfl | hwM
    · refine ⟨?_, fun x hx y hy ↦ ?_⟩
      · obtain ⟨v, hv⟩ := hne
        exact ⟨v, Finset.mem_erase.mpr ⟨fun h' ↦ hrM (h' ▸ hv), Finset.mem_insert_of_mem hv⟩⟩
      · obtain ⟨hxw, hx⟩ := Finset.mem_erase.mp hx
        obtain ⟨hyw, hy⟩ := Finset.mem_erase.mp hy
        have := hret _ (Finset.filter_subset _ _) x y
          (hnc.2 x (Finset.mem_erase.mpr ⟨hxw, Finset.mem_univ _⟩) y
            (Finset.mem_erase.mpr ⟨hyw, Finset.mem_univ _⟩))
        rwa [hfix x hx, hfix y hy] at this
    · have hwr : w ≠ r := fun h' ↦ hrM (h' ▸ hwM)
      refine ⟨⟨r, Finset.mem_erase.mpr ⟨Ne.symm hwr, Finset.mem_insert_self _ _⟩⟩, ?_⟩
      have key : ∀ x ∈ (insert r (blockEq_btdec_core r E)).erase w,
          (blockEq_expf_graph ((E.filter fun e ↦ w ∉ e) ∩
            blockEq_expf_pairs (insert r (blockEq_btdec_core r E)))).Reachable r x := by
        intro x hx
        obtain ⟨hxw, hx⟩ := Finset.mem_erase.mp hx
        have hrx : (blockEq_expf_graph (E.filter fun e ↦ w ∉ e)).Reachable r x := by
          rcases Finset.mem_insert.mp hx with rfl | hxM
          · exact SimpleGraph.Reachable.refl _
          · exact (blockEq_btdec_mem_core.mp hxM).2 w hwr (Ne.symm hxw)
        have := hret _ (Finset.filter_subset _ _) r x hrx
        rwa [blockEq_btdec_att_root, hfix x hx] at this
      exact fun x hx y hy ↦ (key x hx).symm.trans (key y hy)
  · -- the fibres are connected
    intro v hv
    have hvv : blockEq_btdec_att r E v = v := blockEq_btdec_att_core hc hv
    refine ⟨⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvv⟩⟩, fun x hx y hy ↦ ?_⟩
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have hmap := blockEq_btdec_reach_map (E := E)
      (E' := E ∩ blockEq_expf_pairs (Finset.univ.filter fun i ↦ blockEq_btdec_att r E i = v))
      (fun z ↦ if blockEq_btdec_att r E z = v then z else v) (fun p q hpq hne hf ↦ ?_)
      (hc.2 x (Finset.mem_univ _) y (Finset.mem_univ _))
    · simpa only [hx', hy', ↓reduceIte] using hmap
    · have hfixv : ∀ z ∈ insert r (blockEq_btdec_core r E),
          (if blockEq_btdec_att r E z = v then z else v) = v := by
        intro z hz
        by_cases hzv : blockEq_btdec_att r E z = v
        · simp only [hzv, ↓reduceIte]
          exact (hfix z hz).symm.trans hzv
        · simp only [hzv, ↓reduceIte]
      rcases blockEq_btdec_att_edge hc hpq hne with h' | h'
      · exact absurd ((hfixv p h'.1).trans (hfixv q h'.2).symm) hf
      · by_cases hpv : blockEq_btdec_att r E p = v
        · have hqv : blockEq_btdec_att r E q = v := h' ▸ hpv
          simp only [hpv, hqv, ↓reduceIte]
          exact Finset.mem_inter.mpr ⟨hpq, blockEq_expf_mk_mem_pairs.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqv⟩, hne⟩⟩
        · have hqv : ¬ blockEq_btdec_att r E q = v := fun h'' ↦ hpv (h'.trans h'')
          simp only [hpv, hqv, ↓reduceIte, ne_eq, not_true_eq_false] at hf

end Dominators

end

end Ising3D
