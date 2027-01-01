import Ising.Shared.HighField.BlockTrees.Core

/-!
# The block-tree identity: components of the graph minus the root (stage K3, step A, pointwise)

A connected graph on the labels `ι` with root `r` is classified by the vertex set `S` of the
component of a second label `q ≠ r` in the graph minus the root: the edges inside `S ∪ {r}` form
a connected graph on `S ∪ {r}` in which `r` is not a cut vertex, and the remaining edges form a
connected graph on `ι ∖ S` (which contains `r`); there are no edges between `S` and
`ι ∖ (S ∪ {r})`.  Hence `conn(ι) = Σ_{S ∋ q, r ∉ S} nc(S ∪ {r}) · conn(ι ∖ S)`
(`blockEq_bt_conn_expansion`).

Proof.  Graphs are edge sets `E : Finset (Sym2 ι)` as in `BlockEqExpCore.lean`.  On the fibre of
the edge sets `E` connecting `ι` with `S = blockEq_expf_comp q (E minus r)`, the map
`E ↦ (E ∩ pairs (S ∪ {r}), E ∩ pairs Sᶜ)` is a bijection onto the pairs (edge set on `S ∪ {r}`
connecting it without `r` being a cut vertex, edge set connecting `Sᶜ`), with inverse the union
(`blockEq_btcut_fibre_sum`):

* the two sets of pairs are disjoint and cover `E`, since an edge of `E` leaving `S` ends at `r`
  (`blockEq_btcut_pairs_disjoint`, `blockEq_btcut_cover`);
* `E ∩ pairs (S ∪ {r})` connects `S` without `r`, and a path of `E` from `q` to `r` leaves `S`
  through an edge to `r` (`blockEq_btcut_ncOn_inter`);
* a path of `E` from a label outside `S` to `r`, cut at its first visit of `r`, stays outside
  `S` (`blockEq_btcut_connOn_inter_compl`);
* conversely a union connects `ι` and has the right component
  (`blockEq_btcut_connOn_union`, `blockEq_btcut_comp_union`).
-/

namespace Ising3D

noncomputable section

open Classical

section Del

variable {ι : Type*} [DecidableEq ι]

/-- Membership of a pair in an edge set minus the root `r`. -/
theorem blockEq_btcut_mk_mem_del {E : Finset (Sym2 ι)} {r a b : ι} :
    s(a, b) ∈ E.filter (fun e ↦ r ∉ e) ↔ s(a, b) ∈ E ∧ a ≠ r ∧ b ≠ r := by
  rw [Finset.mem_filter, Sym2.mem_iff, not_or]
  exact ⟨fun h ↦ ⟨h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩,
    fun h ↦ ⟨h.1, Ne.symm h.2.1, Ne.symm h.2.2⟩⟩

end Del

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The root does not belong to the component of `q ≠ r` in the graph minus the root. -/
theorem blockEq_btcut_root_notMem_comp (E : Finset (Sym2 ι)) {r q : ι} (hqr : q ≠ r) :
    r ∉ blockEq_expf_comp q (E.filter fun e ↦ r ∉ e) := by
  rw [blockEq_expf_mem_comp, SimpleGraph.reachable_iff_reflTransGen]
  intro h
  have key : ∀ v, Relation.ReflTransGen
      (blockEq_expf_graph (E.filter fun e ↦ r ∉ e)).Adj q v → v ≠ r := by
    intro v hv
    induction hv with
    | refl => exact hqr
    | tail _ hbc _ =>
      exact (blockEq_btcut_mk_mem_del.mp (blockEq_expf_graph_adj.mp hbc).1).2.2
  exact key r h rfl

/-- The pairs of `S ∪ {r}` and the pairs of the complement of `S` are disjoint. -/
theorem blockEq_btcut_pairs_disjoint (r : ι) (S : Finset ι) :
    Disjoint (blockEq_expf_pairs (insert r S)) (blockEq_expf_pairs Sᶜ) := by
  refine Finset.disjoint_left.mpr fun e ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    simp only [blockEq_expf_mk_mem_pairs, Finset.mem_compl, Finset.mem_insert]
    rintro ⟨ha, hb, hab⟩ ⟨ha', hb', -⟩
    exact hab ((ha.resolve_right ha').trans (hb.resolve_right hb').symm)

/-- Every edge of `E` lies inside `S ∪ {r}` or inside the complement of `S`, where `S` is the
component of `q` in the graph minus the root `r`: an edge leaving `S` ends at `r`. -/
theorem blockEq_btcut_cover {E : Finset (Sym2 ι)} {r q : ι} {S : Finset ι} (hqr : q ≠ r)
    (hE : E ⊆ blockEq_expf_pairs Finset.univ)
    (hS : blockEq_expf_comp q (E.filter fun e ↦ r ∉ e) = S) :
    E ∩ blockEq_expf_pairs (insert r S) ∪ E ∩ blockEq_expf_pairs Sᶜ = E := by
  have hr : r ∉ S := hS ▸ blockEq_btcut_root_notMem_comp E hqr
  rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left]
  intro e he
  have hp := hE he
  induction e using Sym2.ind with
  | _ a b =>
    have hab := (blockEq_expf_mk_mem_pairs.mp hp).2.2
    have hiff : a ≠ r → b ≠ r → (a ∈ S ↔ b ∈ S) := fun har hbr ↦
      hS ▸ blockEq_expf_mem_comp_iff (r := q) (blockEq_btcut_mk_mem_del.mpr ⟨he, har, hbr⟩)
    by_cases ha : a ∈ S
    · have har : a ≠ r := fun h ↦ hr (h ▸ ha)
      refine Finset.mem_union_left _ (blockEq_expf_mk_mem_pairs.mpr
        ⟨Finset.mem_insert_of_mem ha, ?_, hab⟩)
      by_cases hbr : b = r
      · exact hbr ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem ((hiff har hbr).mp ha)
    · by_cases hb : b ∈ S
      · have hbr : b ≠ r := fun h ↦ hr (h ▸ hb)
        refine Finset.mem_union_left _ (blockEq_expf_mk_mem_pairs.mpr
          ⟨?_, Finset.mem_insert_of_mem hb, hab⟩)
        by_cases har : a = r
        · exact har ▸ Finset.mem_insert_self _ _
        · exact absurd ((hiff har hbr).mpr hb) ha
      · exact Finset.mem_union_right _ (blockEq_expf_mk_mem_pairs.mpr
          ⟨Finset.mem_compl.mpr ha, Finset.mem_compl.mpr hb, hab⟩)

/-- If `E` connects all labels and `S` is the component of `q` in the graph minus the root `r`,
then the edges of `E` inside `S ∪ {r}` connect `S ∪ {r}`, and connect `S` without `r`. -/
theorem blockEq_btcut_ncOn_inter {E : Finset (Sym2 ι)} {r q : ι} {S : Finset ι} (hqr : q ≠ r)
    (hc : blockEq_expf_connOn Finset.univ E)
    (hS : blockEq_expf_comp q (E.filter fun e ↦ r ∉ e) = S) :
    blockEq_bt_ncOn r (insert r S) (E ∩ blockEq_expf_pairs (insert r S)) := by
  have hr : r ∉ S := hS ▸ blockEq_btcut_root_notMem_comp E hqr
  have hq : q ∈ S := hS ▸ blockEq_expf_mem_comp.mpr (SimpleGraph.Reachable.refl q)
  have h1 : ∀ v ∈ S, (blockEq_expf_graph
      ((E ∩ blockEq_expf_pairs (insert r S)).filter fun e ↦ r ∉ e)).Reachable q v := by
    intro v hv
    rw [← hS] at hv
    refine (blockEq_expf_reachable_inter (blockEq_expf_mem_comp.mp hv)).mono
      (SimpleGraph.fromEdgeSet_mono ?_)
    rw [hS]
    intro e he
    have he' := Finset.mem_inter.mp (Finset.mem_coe.mp he)
    have he'' := Finset.mem_filter.mp he'.1
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr
      ⟨he''.1, blockEq_expf_pairs_mono (Finset.subset_insert r S) he'.2⟩, he''.2⟩)
  have h2 : ∀ v ∈ S,
      (blockEq_expf_graph (E ∩ blockEq_expf_pairs (insert r S))).Reachable q v := fun v hv ↦
    (h1 v hv).mono (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast Finset.filter_subset _ _))
  have h3 : (blockEq_expf_graph (E ∩ blockEq_expf_pairs (insert r S))).Reachable q r := by
    have key : ∀ v, Relation.ReflTransGen (blockEq_expf_graph E).Adj q v →
        v ∈ S ∨ ∃ w ∈ S, s(w, r) ∈ E := by
      intro v hv
      induction hv with
      | refl => exact Or.inl hq
      | @tail b c _ hbc ih =>
        rcases ih with hb | hw
        · obtain ⟨hmem, -⟩ := blockEq_expf_graph_adj.mp hbc
          by_cases hcr : c = r
          · exact Or.inr ⟨b, hb, hcr ▸ hmem⟩
          · have hbr : b ≠ r := fun h ↦ hr (h ▸ hb)
            have hiff : b ∈ S ↔ c ∈ S := hS ▸ blockEq_expf_mem_comp_iff (r := q)
              (blockEq_btcut_mk_mem_del.mpr ⟨hmem, hbr, hcr⟩)
            exact Or.inl (hiff.mp hb)
        · exact Or.inr hw
    rcases key r ((SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (hc.2 q (Finset.mem_univ _) r (Finset.mem_univ _))) with h | ⟨w, hw, hwr⟩
    · exact absurd h hr
    · have hne : w ≠ r := fun h ↦ hr (h ▸ hw)
      exact (h2 w hw).trans (SimpleGraph.Adj.reachable (blockEq_expf_graph_adj.mpr
        ⟨Finset.mem_inter.mpr ⟨hwr, blockEq_expf_mk_mem_pairs.mpr
          ⟨Finset.mem_insert_of_mem hw, Finset.mem_insert_self _ _, hne⟩⟩, hne⟩))
  have h4 : ∀ v ∈ insert r S,
      (blockEq_expf_graph (E ∩ blockEq_expf_pairs (insert r S))).Reachable q v := by
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact h3
    · exact h2 v hv
  refine ⟨⟨⟨r, Finset.mem_insert_self _ _⟩, fun u hu v hv ↦ (h4 u hu).symm.trans (h4 v hv)⟩, ?_⟩
  rw [Finset.erase_insert hr]
  exact ⟨⟨q, hq⟩, fun u hu v hv ↦ (h1 u hu).symm.trans (h1 v hv)⟩

/-- If `E` connects all labels and `S` is the component of `q` in the graph minus the root `r`,
then the edges of `E` outside `S` connect the complement of `S`: a path to `r`, cut at its
first visit of `r`, does not enter `S`. -/
theorem blockEq_btcut_connOn_inter_compl {E : Finset (Sym2 ι)} {r q : ι} {S : Finset ι}
    (hqr : q ≠ r) (hc : blockEq_expf_connOn Finset.univ E)
    (hS : blockEq_expf_comp q (E.filter fun e ↦ r ∉ e) = S) :
    blockEq_expf_connOn Sᶜ (E ∩ blockEq_expf_pairs Sᶜ) := by
  have hr : r ∉ S := hS ▸ blockEq_btcut_root_notMem_comp E hqr
  have key : ∀ u ∈ Sᶜ, (blockEq_expf_graph (E ∩ blockEq_expf_pairs Sᶜ)).Reachable u r := by
    intro u hu
    have aux : ∀ v, Relation.ReflTransGen (blockEq_expf_graph E).Adj u v →
        (blockEq_expf_graph (E ∩ blockEq_expf_pairs Sᶜ)).Reachable u r ∨
          (v ∉ S ∧ (blockEq_expf_graph (E ∩ blockEq_expf_pairs Sᶜ)).Reachable u v) := by
      intro v hv
      induction hv with
      | refl => exact Or.inr ⟨Finset.mem_compl.mp hu, SimpleGraph.Reachable.refl u⟩
      | @tail b c _ hbc ih =>
        rcases ih with h | ⟨hb, hub⟩
        · exact Or.inl h
        · by_cases hbr : b = r
          · exact Or.inl (hbr ▸ hub)
          · obtain ⟨hmem, hne⟩ := blockEq_expf_graph_adj.mp hbc
            have hcS : c ∉ S := by
              intro hcS
              have hcr : c ≠ r := fun h ↦ hr (h ▸ hcS)
              have hiff : b ∈ S ↔ c ∈ S := hS ▸ blockEq_expf_mem_comp_iff (r := q)
                (blockEq_btcut_mk_mem_del.mpr ⟨hmem, hbr, hcr⟩)
              exact hb (hiff.mpr hcS)
            exact Or.inr ⟨hcS, hub.trans (SimpleGraph.Adj.reachable
              (blockEq_expf_graph_adj.mpr ⟨Finset.mem_inter.mpr ⟨hmem,
                blockEq_expf_mk_mem_pairs.mpr
                  ⟨Finset.mem_compl.mpr hb, Finset.mem_compl.mpr hcS, hne⟩⟩, hne⟩))⟩
    rcases aux r ((SimpleGraph.reachable_iff_reflTransGen _ _).mp
      (hc.2 u (Finset.mem_univ _) r (Finset.mem_univ _))) with h | ⟨-, h⟩
    · exact h
    · exact h
  exact ⟨⟨r, Finset.mem_compl.mpr hr⟩, fun u hu v hv ↦ (key u hu).trans (key v hv).symm⟩

/-- The union of an edge set connecting `S ∪ {r}` and an edge set connecting the complement of
`S` (which contains `r`) connects all labels. -/
theorem blockEq_btcut_connOn_union {r : ι} {S : Finset ι} {E₁ E₂ : Finset (Sym2 ι)}
    (hr : r ∉ S) (h₁ : blockEq_expf_connOn (insert r S) E₁)
    (h₂ : blockEq_expf_connOn Sᶜ E₂) : blockEq_expf_connOn Finset.univ (E₁ ∪ E₂) := by
  have key : ∀ v, (blockEq_expf_graph (E₁ ∪ E₂)).Reachable r v := by
    intro v
    by_cases hv : v ∈ S
    · exact (h₁.2 r (Finset.mem_insert_self _ _) v (Finset.mem_insert_of_mem hv)).mono
        (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast Finset.subset_union_left))
    · exact (h₂.2 r (Finset.mem_compl.mpr hr) v (Finset.mem_compl.mpr hv)).mono
        (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast Finset.subset_union_right))
  exact ⟨⟨r, Finset.mem_univ _⟩, fun u _ v _ ↦ (key u).symm.trans (key v)⟩

/-- If `E₁` lives inside `S ∪ {r}` and connects `S ∋ q` without `r`, and `E₂` lives in the
complement of `S`, then the component of `q` in `E₁ ∪ E₂` minus `r` is `S`. -/
theorem blockEq_btcut_comp_union {r q : ι} {S : Finset ι} {E₁ E₂ : Finset (Sym2 ι)}
    (hq : q ∈ S) (h₁ : E₁ ⊆ blockEq_expf_pairs (insert r S))
    (h₂ : E₂ ⊆ blockEq_expf_pairs Sᶜ)
    (hc : blockEq_expf_connOn S (E₁.filter fun e ↦ r ∉ e)) :
    blockEq_expf_comp q ((E₁ ∪ E₂).filter fun e ↦ r ∉ e) = S := by
  ext v
  rw [blockEq_expf_mem_comp]
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hq
    | @tail b c _ hbc ih =>
      obtain ⟨hmem, -, hcr⟩ := blockEq_btcut_mk_mem_del.mp (blockEq_expf_graph_adj.mp hbc).1
      rcases Finset.mem_union.mp hmem with h | h
      · exact (Finset.mem_insert.mp (blockEq_expf_mk_mem_pairs.mp (h₁ h)).2.1).resolve_left hcr
      · exact absurd ih (Finset.mem_compl.mp (blockEq_expf_mk_mem_pairs.mp (h₂ h)).1)
  · intro hv
    exact (hc.2 q hq v hv).mono (SimpleGraph.fromEdgeSet_mono (by
      exact_mod_cast Finset.filter_subset_filter _ Finset.subset_union_left))

/-- **The fibre over `S`.** The edge sets connecting all labels for which the component of `q`
in the graph minus the root `r` is `S` are the unions of an edge set on `S ∪ {r}` connecting it
without `r` being a cut vertex and an edge set connecting the complement of `S`; the weights
multiply. -/
theorem blockEq_btcut_fibre_sum (t : Sym2 ι → ℝ) {r q : ι} (hqr : q ≠ r) {S : Finset ι}
    (hq : q ∈ S) (hr : r ∉ S) :
    ∑ E ∈ ((blockEq_expf_pairs (Finset.univ : Finset ι)).powerset.filter
        fun E ↦ blockEq_expf_connOn Finset.univ E) with
          blockEq_expf_comp q (E.filter fun e ↦ r ∉ e) = S, ∏ e ∈ E, t e =
      blockEq_bt_ncSum t r (insert r S) * blockEq_bt_connSum t Sᶜ := by
  unfold blockEq_bt_ncSum blockEq_bt_connSum
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hmem : ∀ E ∈ ((blockEq_expf_pairs (Finset.univ : Finset ι)).powerset.filter
      fun E ↦ blockEq_expf_connOn Finset.univ E).filter
        (fun E ↦ blockEq_expf_comp q (E.filter fun e ↦ r ∉ e) = S),
      E ⊆ blockEq_expf_pairs Finset.univ ∧ blockEq_expf_connOn Finset.univ E ∧
        blockEq_expf_comp q (E.filter fun e ↦ r ∉ e) = S := by
    intro E hE
    obtain ⟨hE1, hE3⟩ := Finset.mem_filter.mp hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE1
    exact ⟨Finset.mem_powerset.mp hE1, hE2, hE3⟩
  have hcov : ∀ E ∈ ((blockEq_expf_pairs (Finset.univ : Finset ι)).powerset.filter
      fun E ↦ blockEq_expf_connOn Finset.univ E).filter
        (fun E ↦ blockEq_expf_comp q (E.filter fun e ↦ r ∉ e) = S),
      E ∩ blockEq_expf_pairs (insert r S) ∪ E ∩ blockEq_expf_pairs Sᶜ = E := fun E hE ↦
    blockEq_btcut_cover hqr (hmem E hE).1 (hmem E hE).2.2
  refine Finset.sum_nbij'
    (fun E ↦ (E ∩ blockEq_expf_pairs (insert r S), E ∩ blockEq_expf_pairs Sᶜ))
    (fun p ↦ p.1 ∪ p.2) ?_ ?_ hcov ?_ ?_
  · intro E hE
    obtain ⟨-, hE2, hE3⟩ := hmem E hE
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        blockEq_btcut_ncOn_inter hqr hE2 hE3⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        blockEq_btcut_connOn_inter_compl hqr hE2 hE3⟩⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1, hnc⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp2, hc2⟩ := Finset.mem_filter.mp hp2
    rw [Finset.mem_powerset] at hp1 hp2
    have hnc2 := hnc.2
    rw [Finset.erase_insert hr] at hnc2
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.union_subset (hp1.trans (blockEq_expf_pairs_mono (Finset.subset_univ _)))
        (hp2.trans (blockEq_expf_pairs_mono (Finset.subset_univ _)))),
      blockEq_btcut_connOn_union hr hnc.1 hc2⟩,
      blockEq_btcut_comp_union hq hp1 hp2 hnc2⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hp2, -⟩ := Finset.mem_filter.mp hp2
    rw [Finset.mem_powerset] at hp1 hp2
    have hd := blockEq_btcut_pairs_disjoint r S
    refine Prod.ext ?_ ?_
    · simp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp2), Finset.union_empty]
    · simp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp2,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp1), Finset.empty_union]
  · intro E hE
    rw [← Finset.prod_union ((blockEq_btcut_pairs_disjoint r S).mono Finset.inter_subset_right
      Finset.inter_subset_right), hcov E hE]

/-- **Step A, pointwise.** For edge weights `t` and labels `q ≠ r`:
`conn(ι) = Σ_{S : q ∈ S, r ∉ S} nc_r(S ∪ {r}) · conn(ι ∖ S)`. -/
theorem blockEq_bt_conn_expansion (t : Sym2 ι → ℝ) {r q : ι} (hqr : q ≠ r) :
    blockEq_bt_connSum t Finset.univ =
      ∑ S : Finset ι with q ∈ S ∧ r ∉ S,
        blockEq_bt_ncSum t r (insert r S) * blockEq_bt_connSum t Sᶜ := by
  have h1 : blockEq_bt_connSum t (Finset.univ : Finset ι) =
      ∑ E ∈ (blockEq_expf_pairs (Finset.univ : Finset ι)).powerset.filter
        (fun E ↦ blockEq_expf_connOn Finset.univ E), ∏ e ∈ E, t e := rfl
  rw [h1, ← Finset.sum_fiberwise_of_maps_to
    (s := (blockEq_expf_pairs (Finset.univ : Finset ι)).powerset.filter
      (fun E ↦ blockEq_expf_connOn Finset.univ E))
    (g := fun E ↦ blockEq_expf_comp q (E.filter fun e ↦ r ∉ e))
    (t := Finset.univ.filter fun S : Finset ι ↦ q ∈ S ∧ r ∉ S)
    (fun E _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      blockEq_expf_mem_comp.mpr (SimpleGraph.Reachable.refl q),
      blockEq_btcut_root_notMem_comp E hqr⟩)]
  exact Finset.sum_congr rfl fun S hS ↦
    blockEq_btcut_fibre_sum t hqr (Finset.mem_filter.mp hS).2.1 (Finset.mem_filter.mp hS).2.2

end

end Ising3D
