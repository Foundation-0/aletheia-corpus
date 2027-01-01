import Ising.Shared.Foundations.Prelude

/-!
# The exponential formula for labelled graphs: the root expansion on general label types

Combinatorial core of Mayer's theorem (`blockEq_exp_formula` in `BlockEqExpFormula.lean`), for an
arbitrary finite label type `ι` instead of `Fin n`, with graphs represented by their edge sets
`E : Finset (Sym2 ι)` (sets of unordered pairs of distinct labels).

* `blockEq_expf_pairs S`: the unordered pairs of distinct elements of `S`;
  `blockEq_expf_connOn S E`: the edge set `E` connects `S`;
  `blockEq_expf_comp r E`: the vertex set of the connected component of the root `r`.
* `blockEq_expf_root_expansion`: for edge weights `t`,
  `Π_{pairs e} (1 + t_e) = Σ_{S ∋ r} (Σ_{E connecting S inside S} Π_{e ∈ E} t_e) ·
  Π_{pairs e of Sᶜ} (1 + t_e)` (classify the graphs by the component of the root; a graph with
  root component `S` is a connected graph on `S` together with an arbitrary graph on `Sᶜ`).
* `blockEq_expf_sum_connected`: connected graphs on `ι` correspond to the edge sets connecting
  `ι` (`blockEq_expf_edges`, `blockEq_expf_graph`).
* `blockEq_expf_conn_sum_map`, `blockEq_expf_pairs_prod_map`: relabelling along an embedding.
* `blockEq_expf_gas`, `blockEq_expf_urs`: the gas sum and the connected sum over positions, for
  a general label type `κ` and a family `Ts : κ → Finset V` of position sets (the constant family
  for the unrooted sums, a singleton at the root label for the rooted sums); they are invariant
  under bijections of label types (`blockEq_expf_gas_congr`, `blockEq_expf_urs_congr`).
* `blockEq_expf_gas_root`: `gas(ι) = Σ_{S ∋ r} urs(S) · gas(ι ∖ S)`.
-/

namespace Ising3D

noncomputable section

open Classical

section Graph

variable {ι : Type*}

/-- The graph on the label type whose edges are the non-diagonal elements of `E`. -/
abbrev blockEq_expf_graph (E : Finset (Sym2 ι)) : SimpleGraph ι :=
  SimpleGraph.fromEdgeSet (E : Set (Sym2 ι))

/-- Adjacency in the graph of an edge set. -/
theorem blockEq_expf_graph_adj {E : Finset (Sym2 ι)} {a b : ι} :
    (blockEq_expf_graph E).Adj a b ↔ s(a, b) ∈ E ∧ a ≠ b := by
  simp [blockEq_expf_graph]

/-- The edge set `E` connects the label set `S`: `S` is nonempty and any two of its elements are
joined by a path of edges of `E`. -/
def blockEq_expf_connOn (S : Finset ι) (E : Finset (Sym2 ι)) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, (blockEq_expf_graph E).Reachable u v

end Graph

section Core

variable {ι : Type*} [DecidableEq ι]

/-- The unordered pairs of distinct elements of a finite set `S` of labels. -/
def blockEq_expf_pairs (S : Finset ι) : Finset (Sym2 ι) := S.sym2.filter fun e ↦ ¬ e.IsDiag

/-- Membership in the set of pairs of `S`. -/
theorem blockEq_expf_mk_mem_pairs {S : Finset ι} {a b : ι} :
    s(a, b) ∈ blockEq_expf_pairs S ↔ a ∈ S ∧ b ∈ S ∧ a ≠ b := by
  simp [blockEq_expf_pairs, and_assoc]

/-- The pairs of `S` are monotone in `S`. -/
theorem blockEq_expf_pairs_mono {S S' : Finset ι} (h : S ⊆ S') :
    blockEq_expf_pairs S ⊆ blockEq_expf_pairs S' := by
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [blockEq_expf_mk_mem_pairs]
    exact fun ⟨ha, hb, hab⟩ ↦ ⟨h ha, h hb, hab⟩

variable [Fintype ι]

/-- The vertex set of the connected component of the root `r` in the graph of `E`. -/
def blockEq_expf_comp (r : ι) (E : Finset (Sym2 ι)) : Finset ι :=
  Finset.univ.filter fun v ↦ (blockEq_expf_graph E).Reachable r v

/-- Membership in the component of the root. -/
theorem blockEq_expf_mem_comp {r v : ι} {E : Finset (Sym2 ι)} :
    v ∈ blockEq_expf_comp r E ↔ (blockEq_expf_graph E).Reachable r v := by
  simp [blockEq_expf_comp]

/-- The pairs of `S` and of its complement are disjoint. -/
theorem blockEq_expf_pairs_disjoint (S : Finset ι) :
    Disjoint (blockEq_expf_pairs S) (blockEq_expf_pairs Sᶜ) := by
  refine Finset.disjoint_left.mpr fun e ↦ ?_
  induction e using Sym2.ind with
  | _ a b =>
    simp only [blockEq_expf_mk_mem_pairs, Finset.mem_compl]
    exact fun h h' ↦ h'.1 h.1

/-- An edge of `E` has both or none of its endpoints in the component of the root. -/
theorem blockEq_expf_mem_comp_iff {r a b : ι} {E : Finset (Sym2 ι)} (hab : s(a, b) ∈ E) :
    a ∈ blockEq_expf_comp r E ↔ b ∈ blockEq_expf_comp r E := by
  rcases eq_or_ne a b with rfl | hne
  · rfl
  · have hadj : (blockEq_expf_graph E).Adj a b := blockEq_expf_graph_adj.mpr ⟨hab, hne⟩
    simp only [blockEq_expf_mem_comp]
    exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩

/-- A vertex reachable from the root is reachable using only the edges of `E` inside the
component of the root. -/
theorem blockEq_expf_reachable_inter {r v : ι} {E : Finset (Sym2 ι)}
    (h : (blockEq_expf_graph E).Reachable r v) :
    (blockEq_expf_graph (E ∩ blockEq_expf_pairs (blockEq_expf_comp r E))).Reachable r v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hbc ih =>
    refine ih.tail ?_
    have hbc' := blockEq_expf_graph_adj.mp hbc
    refine blockEq_expf_graph_adj.mpr ⟨Finset.mem_inter.mpr ⟨hbc'.1,
      blockEq_expf_mk_mem_pairs.mpr ⟨?_, ?_, hbc'.2⟩⟩, hbc'.2⟩
    · exact blockEq_expf_mem_comp.mpr ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab)
    · exact blockEq_expf_mem_comp.mpr
        ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr (hab.tail hbc))

/-- If `E₁` connects `S ∋ r` inside `S` and `E₂` lives in the complement of `S`, then the
component of `r` in `E₁ ∪ E₂` is `S`. -/
theorem blockEq_expf_comp_union {r : ι} {S : Finset ι} {E₁ E₂ : Finset (Sym2 ι)} (hr : r ∈ S)
    (h₁ : E₁ ⊆ blockEq_expf_pairs S) (h₂ : E₂ ⊆ blockEq_expf_pairs Sᶜ)
    (hc : blockEq_expf_connOn S E₁) : blockEq_expf_comp r (E₁ ∪ E₂) = S := by
  ext v
  rw [blockEq_expf_mem_comp]
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact hr
    | tail _ hbc ih =>
      have hbc' := blockEq_expf_graph_adj.mp hbc
      rcases Finset.mem_union.mp hbc'.1 with h | h
      · exact (blockEq_expf_mk_mem_pairs.mp (h₁ h)).2.1
      · exact absurd ih (Finset.mem_compl.mp (blockEq_expf_mk_mem_pairs.mp (h₂ h)).1)
  · intro hv
    exact (hc.2 r hr v hv).mono
      (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast Finset.subset_union_left))

/-- The graphs whose root component is `S` are the unions of an edge set connecting `S` inside
`S` and an arbitrary edge set inside the complement; the weights multiply. -/
theorem blockEq_expf_fibre_sum (t : Sym2 ι → ℝ) {r : ι} {S : Finset ι} (hr : r ∈ S) :
    ∑ E ∈ (blockEq_expf_pairs (Finset.univ : Finset ι)).powerset with blockEq_expf_comp r E = S,
        ∏ e ∈ E, t e =
      (∑ E ∈ (blockEq_expf_pairs S).powerset with blockEq_expf_connOn S E, ∏ e ∈ E, t e) *
        ∏ e ∈ blockEq_expf_pairs Sᶜ, (1 + t e) := by
  rw [Finset.prod_one_add, Finset.sum_mul_sum, ← Finset.sum_product']
  have hcov : ∀ E ∈ (blockEq_expf_pairs (Finset.univ : Finset ι)).powerset.filter
      (fun E ↦ blockEq_expf_comp r E = S),
      E ∩ blockEq_expf_pairs S ∪ E ∩ blockEq_expf_pairs Sᶜ = E := by
    intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left]
    intro e he
    have hp := Finset.mem_powerset.mp hE1 he
    induction e using Sym2.ind with
    | _ a b =>
      have hab := (blockEq_expf_mk_mem_pairs.mp hp).2.2
      have hiff := blockEq_expf_mem_comp_iff (r := r) he
      rw [hE2] at hiff
      by_cases ha : a ∈ S
      · exact Finset.mem_union_left _ (blockEq_expf_mk_mem_pairs.mpr ⟨ha, hiff.mp ha, hab⟩)
      · exact Finset.mem_union_right _ (blockEq_expf_mk_mem_pairs.mpr
          ⟨Finset.mem_compl.mpr ha, Finset.mem_compl.mpr fun hb ↦ ha (hiff.mpr hb), hab⟩)
  refine Finset.sum_nbij' (fun E ↦ (E ∩ blockEq_expf_pairs S, E ∩ blockEq_expf_pairs Sᶜ))
    (fun p ↦ p.1 ∪ p.2) ?_ ?_ hcov ?_ ?_
  · intro E hE
    obtain ⟨-, hE2⟩ := Finset.mem_filter.mp hE
    subst hE2
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ⟨r, hr⟩, fun u hu v hv ↦ ?_⟩,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩
    exact (blockEq_expf_reachable_inter (blockEq_expf_mem_comp.mp hu)).symm.trans
      (blockEq_expf_reachable_inter (blockEq_expf_mem_comp.mp hv))
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1, hc⟩ := Finset.mem_filter.mp hp1
    rw [Finset.mem_powerset] at hp1 hp2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset
      (hp1.trans (blockEq_expf_pairs_mono (Finset.subset_univ _)))
      (hp2.trans (blockEq_expf_pairs_mono (Finset.subset_univ _)))),
      blockEq_expf_comp_union hr hp1 hp2 hc⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.mp hp1
    rw [Finset.mem_powerset] at hp1 hp2
    have hd := blockEq_expf_pairs_disjoint S
    refine Prod.ext ?_ ?_
    · simp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp1,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.symm.mono_left hp2), Finset.union_empty]
    · simp only
      rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp2,
        Finset.disjoint_iff_inter_eq_empty.mp (hd.mono_left hp1), Finset.empty_union]
  · intro E hE
    rw [← Finset.prod_union ((blockEq_expf_pairs_disjoint S).mono Finset.inter_subset_right
      Finset.inter_subset_right), hcov E hE]

/-- **Root expansion.** Classifying the graphs on the label type by the vertex set `S` of the
connected component of the root `r`:
`Π_{pairs} (1 + t_e) = Σ_{S ∋ r} (Σ_{E connecting S inside S} Π_{e ∈ E} t_e) ·
Π_{pairs of Sᶜ} (1 + t_e)`. -/
theorem blockEq_expf_root_expansion (t : Sym2 ι → ℝ) (r : ι) :
    ∏ e ∈ blockEq_expf_pairs (Finset.univ : Finset ι), (1 + t e) =
      ∑ S : Finset ι with r ∈ S,
        (∑ E ∈ (blockEq_expf_pairs S).powerset with blockEq_expf_connOn S E, ∏ e ∈ E, t e) *
          ∏ e ∈ blockEq_expf_pairs Sᶜ, (1 + t e) := by
  rw [Finset.prod_one_add,
    ← Finset.sum_fiberwise_of_maps_to (g := fun E ↦ blockEq_expf_comp r E)
      (t := Finset.univ.filter fun S : Finset ι ↦ r ∈ S)
      (fun E _ ↦ by simp [blockEq_expf_mem_comp])]
  exact Finset.sum_congr rfl fun S hS ↦ blockEq_expf_fibre_sum t (Finset.mem_filter.mp hS).2

omit [DecidableEq ι] in
/-- An edge set connects the whole label type iff its graph is connected. -/
theorem blockEq_expf_connOn_univ_iff (E : Finset (Sym2 ι)) :
    blockEq_expf_connOn Finset.univ E ↔ (blockEq_expf_graph E).Connected := by
  rw [SimpleGraph.connected_iff]
  unfold blockEq_expf_connOn
  constructor
  · rintro ⟨⟨r, -⟩, h⟩
    exact ⟨fun u v ↦ h u (Finset.mem_univ _) v (Finset.mem_univ _), ⟨r⟩⟩
  · rintro ⟨h, ⟨r⟩⟩
    exact ⟨⟨r, Finset.mem_univ _⟩, fun u _ v _ ↦ h u v⟩

/-- The edge set of a graph on a finite label type, as a finite set of unordered pairs. -/
def blockEq_expf_edges (H : SimpleGraph ι) : Finset (Sym2 ι) :=
  (blockEq_expf_pairs Finset.univ).filter fun e ↦ e ∈ H.edgeSet

/-- Membership of a pair in the edge set of a graph is adjacency. -/
theorem blockEq_expf_mk_mem_edges {H : SimpleGraph ι} {a b : ι} :
    s(a, b) ∈ blockEq_expf_edges H ↔ H.Adj a b := by
  simp only [blockEq_expf_edges, Finset.mem_filter, blockEq_expf_mk_mem_pairs, Finset.mem_univ,
    true_and, SimpleGraph.mem_edgeSet]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩

/-- The edge set of a graph consists of pairs of distinct labels. -/
theorem blockEq_expf_edges_subset (H : SimpleGraph ι) :
    blockEq_expf_edges H ⊆ blockEq_expf_pairs Finset.univ :=
  Finset.filter_subset _ _

/-- A graph is the graph of its edge set. -/
theorem blockEq_expf_graph_edges (H : SimpleGraph ι) :
    blockEq_expf_graph (blockEq_expf_edges H) = H := by
  ext a b
  rw [blockEq_expf_graph_adj, blockEq_expf_mk_mem_edges]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne⟩⟩

/-- A set of pairs of distinct labels is the edge set of its graph. -/
theorem blockEq_expf_edges_graph {E : Finset (Sym2 ι)}
    (hE : E ⊆ blockEq_expf_pairs Finset.univ) :
    blockEq_expf_edges (blockEq_expf_graph E) = E := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [blockEq_expf_mk_mem_edges, blockEq_expf_graph_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (blockEq_expf_mk_mem_pairs.mp (hE h)).2.2⟩⟩

/-- **Connected graphs as edge sets.** A sum over the connected graphs on the label type is the
sum over the edge sets connecting the label type. -/
theorem blockEq_expf_sum_connected (w : Finset (Sym2 ι) → ℝ) :
    ∑ H : SimpleGraph ι with H.Connected, w (blockEq_expf_edges H) =
      ∑ E ∈ (blockEq_expf_pairs (Finset.univ : Finset ι)).powerset with
        blockEq_expf_connOn Finset.univ E, w E := by
  refine Finset.sum_nbij' (fun H ↦ blockEq_expf_edges H) (fun E ↦ blockEq_expf_graph E)
    ?_ ?_ ?_ ?_ ?_
  · intro H hH
    refine Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (blockEq_expf_edges_subset H), ?_⟩
    rw [blockEq_expf_connOn_univ_iff, blockEq_expf_graph_edges]
    exact (Finset.mem_filter.mp hH).2
  · intro E hE
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (blockEq_expf_connOn_univ_iff E).mp (Finset.mem_filter.mp hE).2⟩
  · intro H _
    exact blockEq_expf_graph_edges H
  · intro E hE
    exact blockEq_expf_edges_graph (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  · intro H _
    rfl

/-- A finite type with `m + 1` elements and a root `r` is in bijection with `Fin (m + 1)`, the
root corresponding to `0`. -/
theorem blockEq_expf_exists_equiv_root (r : ι) {m : ℕ} (h : Fintype.card ι = m + 1) :
    ∃ σ : Fin (m + 1) ≃ ι, σ 0 = r :=
  ⟨(Fintype.equivFinOfCardEq h).symm.trans
    (Equiv.swap ((Fintype.equivFinOfCardEq h).symm 0) r), by simp⟩

end Core

section Transport

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The pairs of the image of `S` under an embedding are the images of the pairs of `S`. -/
theorem blockEq_expf_pairs_map (φ : κ ↪ ι) (S : Finset κ) :
    blockEq_expf_pairs (S.map φ) = (blockEq_expf_pairs S).map φ.sym2Map := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [blockEq_expf_mk_mem_pairs, Finset.mem_map]
    constructor
    · rintro ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, hab⟩
      exact ⟨s(a', b'), blockEq_expf_mk_mem_pairs.mpr ⟨ha', hb', fun h ↦ hab (h ▸ rfl)⟩, rfl⟩
    · rintro ⟨e', he', h⟩
      induction e' using Sym2.ind with
      | _ a' b' =>
        obtain ⟨ha', hb', hab'⟩ := blockEq_expf_mk_mem_pairs.mp he'
        rw [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨⟨a', ha', rfl⟩, ⟨b', hb', rfl⟩, fun h ↦ hab' (φ.injective h)⟩
        · exact ⟨⟨b', hb', rfl⟩, ⟨a', ha', rfl⟩, fun h ↦ hab' (φ.injective h).symm⟩

omit [DecidableEq ι] [DecidableEq κ] in
/-- Reachability is preserved and reflected by relabelling the edges along an embedding. -/
theorem blockEq_expf_reachable_map_iff (φ : κ ↪ ι) (E : Finset (Sym2 κ)) (u v : κ) :
    (blockEq_expf_graph (E.map φ.sym2Map)).Reachable (φ u) (φ v) ↔
      (blockEq_expf_graph E).Reachable u v := by
  constructor
  · intro h
    have key : ∀ w, Relation.ReflTransGen (blockEq_expf_graph (E.map φ.sym2Map)).Adj (φ u) w →
        ∃ w', φ w' = w ∧ Relation.ReflTransGen (blockEq_expf_graph E).Adj u w' := by
      intro w hw
      induction hw with
      | refl => exact ⟨u, rfl, Relation.ReflTransGen.refl⟩
      | tail _ hbc ih =>
        obtain ⟨b', rfl, hb'⟩ := ih
        obtain ⟨hmem, hne⟩ := blockEq_expf_graph_adj.mp hbc
        obtain ⟨e', he', h⟩ := Finset.mem_map.mp hmem
        induction e' using Sym2.ind with
        | _ x y =>
          rw [Function.Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at h
          rcases h with ⟨hx, rfl⟩ | ⟨rfl, hy⟩
          · obtain rfl := φ.injective hx
            exact ⟨y, rfl, hb'.tail (blockEq_expf_graph_adj.mpr ⟨he', fun h ↦ hne (h ▸ rfl)⟩)⟩
          · obtain rfl := φ.injective hy
            exact ⟨x, rfl, hb'.tail (blockEq_expf_graph_adj.mpr
              ⟨Sym2.eq_swap ▸ he', fun h ↦ hne (h ▸ rfl)⟩)⟩
    obtain ⟨w', hw', h'⟩ := key _ ((SimpleGraph.reachable_iff_reflTransGen _ _).mp h)
    obtain rfl := φ.injective hw'
    exact (SimpleGraph.reachable_iff_reflTransGen _ _).mpr h'
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h ⊢
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨hmem, hne⟩ := blockEq_expf_graph_adj.mp hbc
      exact ih.tail (blockEq_expf_graph_adj.mpr
        ⟨Finset.mem_map.mpr ⟨_, hmem, rfl⟩, fun h ↦ hne (φ.injective h)⟩)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Connecting a label set is invariant under relabelling along an embedding. -/
theorem blockEq_expf_connOn_map_iff (φ : κ ↪ ι) (S : Finset κ) (E : Finset (Sym2 κ)) :
    blockEq_expf_connOn (S.map φ) (E.map φ.sym2Map) ↔ blockEq_expf_connOn S E := by
  unfold blockEq_expf_connOn
  rw [Finset.map_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv ↦ ?_, fun h u hu v hv ↦ ?_⟩
  · exact (blockEq_expf_reachable_map_iff φ E u v).mp
      (h _ (Finset.mem_map_of_mem φ hu) _ (Finset.mem_map_of_mem φ hv))
  · obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp hu
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    exact (blockEq_expf_reachable_map_iff φ E u' v').mpr (h u' hu' v' hv')

/-- Relabelling of the connected sum of edge weights along an embedding with image `S'`. -/
theorem blockEq_expf_conn_sum_map (φ : κ ↪ ι) {S : Finset κ} {S' : Finset ι}
    (hS : S.map φ = S') (t : Sym2 ι → ℝ) :
    ∑ E ∈ (blockEq_expf_pairs S').powerset with blockEq_expf_connOn S' E, ∏ e ∈ E, t e =
      ∑ E ∈ (blockEq_expf_pairs S).powerset with blockEq_expf_connOn S E,
        ∏ e ∈ E, t (e.map φ) := by
  subst hS
  symm
  refine Finset.sum_nbij (fun E ↦ E.map φ.sym2Map) ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      (blockEq_expf_connOn_map_iff φ S E).mpr hE2⟩
    rw [blockEq_expf_pairs_map]
    exact Finset.map_subset_map.mpr (Finset.mem_powerset.mp hE1)
  · exact (Finset.map_injective _).injOn
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    rw [Finset.mem_powerset, blockEq_expf_pairs_map, Finset.subset_map_iff] at hE1
    obtain ⟨E', hE', rfl⟩ := hE1
    exact ⟨E', Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hE',
      (blockEq_expf_connOn_map_iff φ S E').mp hE2⟩, rfl⟩
  · intro E _
    rw [Finset.prod_map]
    rfl

/-- Relabelling of the product over pairs along an embedding with image `S'`. -/
theorem blockEq_expf_pairs_prod_map (φ : κ ↪ ι) {S : Finset κ} {S' : Finset ι}
    (hS : S.map φ = S') (t : Sym2 ι → ℝ) :
    ∏ e ∈ blockEq_expf_pairs S', (1 + t e) = ∏ e ∈ blockEq_expf_pairs S, (1 + t (e.map φ)) := by
  subst hS
  rw [blockEq_expf_pairs_map, Finset.prod_map]
  rfl

end Transport

section Positions

variable {V : Type*} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The "gas" sum for a general finite label type `κ`, the position of the label `i` ranging
over the finite set `Ts i`: `Σ_x Π_{pairs e of κ} (1 + g(x(e)))`, for a function `g` of unordered
pairs of positions. -/
def blockEq_expf_gas (g : Sym2 V → ℝ) (Ts : κ → Finset V) : ℝ :=
  ∑ x ∈ Fintype.piFinset Ts,
    ∏ e ∈ blockEq_expf_pairs (Finset.univ : Finset κ), (1 + g (e.map x))

/-- The connected (Ursell) sum for a general finite label type `κ`, the position of the label
`i` ranging over the finite set `Ts i`: `Σ_x Σ_{E connecting κ} Π_{e ∈ E} g(x(e))`. -/
def blockEq_expf_urs (g : Sym2 V → ℝ) (Ts : κ → Finset V) : ℝ :=
  ∑ x ∈ Fintype.piFinset Ts,
    ∑ E ∈ (blockEq_expf_pairs (Finset.univ : Finset κ)).powerset with
      blockEq_expf_connOn Finset.univ E, ∏ e ∈ E, g (e.map x)

/-- Reindexing a sum over positions along a bijection of label types. -/
theorem blockEq_expf_sum_pi_congr (Ts : ι → Finset V) (σ : κ ≃ ι) (F : (κ → V) → ℝ) :
    ∑ x ∈ Fintype.piFinset Ts, F (fun a ↦ x (σ a)) =
      ∑ y ∈ Fintype.piFinset (fun a ↦ Ts (σ a)), F y := by
  refine Finset.sum_nbij' (fun x a ↦ x (σ a)) (fun y b ↦ y (σ.symm b)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Fintype.mem_piFinset.mpr fun a ↦ Fintype.mem_piFinset.mp hx (σ a)
  · intro y hy
    exact Fintype.mem_piFinset.mpr fun b ↦ by
      simpa using Fintype.mem_piFinset.mp hy (σ.symm b)
  · intro x _
    funext b
    simp
  · intro y _
    funext a
    simp
  · intro x _
    rfl

/-- The gas sum is invariant under bijections of label types. -/
theorem blockEq_expf_gas_congr (g : Sym2 V → ℝ) (Ts : ι → Finset V) (σ : κ ≃ ι) :
    blockEq_expf_gas g Ts = blockEq_expf_gas g (fun a ↦ Ts (σ a)) := by
  unfold blockEq_expf_gas
  rw [← blockEq_expf_sum_pi_congr Ts σ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [blockEq_expf_pairs_prod_map σ.toEmbedding (Finset.map_univ_equiv σ)]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Sym2.map_map]
  rfl

/-- The connected sum is invariant under bijections of label types. -/
theorem blockEq_expf_urs_congr (g : Sym2 V → ℝ) (Ts : ι → Finset V) (σ : κ ≃ ι) :
    blockEq_expf_urs g Ts = blockEq_expf_urs g (fun a ↦ Ts (σ a)) := by
  unfold blockEq_expf_urs
  rw [← blockEq_expf_sum_pi_congr Ts σ]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [blockEq_expf_conn_sum_map σ.toEmbedding (Finset.map_univ_equiv σ)]
  refine Finset.sum_congr rfl fun E _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Sym2.map_map]
  rfl

/-- Fubini for position sums: a function of the positions that is a product of a function of
the restriction to `S` and a function of the restriction to the complement. -/
theorem blockEq_expf_sum_pi_split (Ts : ι → Finset V) (S : Finset ι)
    (A : ({i // i ∈ S} → V) → ℝ) (B : ({i // i ∉ S} → V) → ℝ) :
    ∑ x ∈ Fintype.piFinset Ts, A (fun i ↦ x i) * B (fun i ↦ x i) =
      (∑ y ∈ Fintype.piFinset (fun i : {i // i ∈ S} ↦ Ts i), A y) *
        ∑ z ∈ Fintype.piFinset (fun i : {i // i ∉ S} ↦ Ts i), B z := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i ↦ i ∈ S) (fun _ ↦ V)) ?_ ?_
  · intro x
    simp only [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨fun h ↦ ⟨fun a ↦ h a, fun a ↦ h a⟩,
      fun h a ↦ if ha : a ∈ S then h.1 ⟨a, ha⟩ else h.2 ⟨a, ha⟩⟩
  · intro x _
    rfl

/-- **The root recursion for general label types.** Classifying by the vertex set `S` of the
connected component of the root `r`: `gas(ι) = Σ_{S ∋ r} urs(S) · gas(ι ∖ S)`, every label keeping
its own set of positions. -/
theorem blockEq_expf_gas_root (g : Sym2 V → ℝ) (Ts : ι → Finset V) (r : ι) :
    blockEq_expf_gas g Ts = ∑ S : Finset ι with r ∈ S,
      blockEq_expf_urs g (fun i : {i // i ∈ S} ↦ Ts i) *
        blockEq_expf_gas g (fun i : {i // i ∉ S} ↦ Ts i) := by
  have h1 : blockEq_expf_gas g Ts = ∑ S : Finset ι with r ∈ S,
      ∑ x ∈ Fintype.piFinset Ts,
        (∑ E ∈ (blockEq_expf_pairs S).powerset with blockEq_expf_connOn S E,
          ∏ e ∈ E, g (e.map x)) * ∏ e ∈ blockEq_expf_pairs Sᶜ, (1 + g (e.map x)) := by
    unfold blockEq_expf_gas
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ blockEq_expf_root_expansion (fun e ↦ g (e.map x)) r
  rw [h1]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hS : (Finset.univ : Finset {i // i ∈ S}).map (Function.Embedding.subtype _) = S := by
    ext i
    simp
  have hSc : (Finset.univ : Finset {i // i ∉ S}).map (Function.Embedding.subtype _) = Sᶜ := by
    ext i
    simp
  unfold blockEq_expf_urs blockEq_expf_gas
  rw [← blockEq_expf_sum_pi_split Ts S
    (fun y ↦ ∑ E ∈ (blockEq_expf_pairs (Finset.univ : Finset {i // i ∈ S})).powerset with
      blockEq_expf_connOn Finset.univ E, ∏ e ∈ E, g (e.map y))
    (fun z ↦ ∏ e ∈ blockEq_expf_pairs (Finset.univ : Finset {i // i ∉ S}), (1 + g (e.map z)))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [blockEq_expf_conn_sum_map _ hS, blockEq_expf_pairs_prod_map _ hSc]
  congr 1
  · refine Finset.sum_congr rfl fun E _ ↦ Finset.prod_congr rfl fun e _ ↦ ?_
    rw [Sym2.map_map]
    rfl
  · refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [Sym2.map_map]
    rfl

end Positions

end

end Ising3D
