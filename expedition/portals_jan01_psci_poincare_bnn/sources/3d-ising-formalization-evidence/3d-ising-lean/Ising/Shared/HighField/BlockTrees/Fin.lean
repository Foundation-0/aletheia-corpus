import Ising.Shared.HighField.Virial.ExpFormula
import Ising.Shared.HighField.BlockTrees.Core
import Ising.Shared.HighField.Virial.Local

/-!
# The block-tree identity: labelled graphs on `Fin n`, rooted sums, truncation (stage K3)

Interface between the rooted graph sums of the block module (graphs `H : SimpleGraph (Fin n)`,
weights `blockRed_weight`, sums over all positions as `tsum`s) and the edge-set framework of
`BlockEqBtCore.lean`:

* `blockEq_bt_ncGraphs n`: the connected graphs on `Fin (n + 1)` whose root `0` is not a cut
  vertex; `blockEq_bt_ncRootSum G o β m`: the corresponding rooted sum `N_m`;
* `blockEq_bt_induce_connected_iff`, `blockEq_bt_connSum_fin`, `blockEq_bt_blockSum_fin`,
  `blockEq_bt_ncSum_fin`: the edge-set sums on `Fin n` are the sums over `blockRed_connGraphs`,
  `blockRed_blocks`, `blockEq_bt_ncGraphs`;
* `blockEq_bt_ball G hG o k`: the finite ball of radius `k` around `o` in a locally finite graph;
  `blockEq_bt_tsum_eq_sum`: a rooted sum over connected graphs with `m` non-root labels is the
  finite sum over positions in any finite set containing the ball of radius `m`.
-/

open scoped PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- The connected graphs on `Fin (n + 1)` whose root `0` is not a cut vertex: the graph minus
the root is connected (in particular nonempty). -/
def blockEq_bt_ncGraphs (n : ℕ) : Finset (SimpleGraph (Fin (n + 1))) :=
  Finset.univ.filter fun H ↦ H.Connected ∧ (H.induce ({0}ᶜ : Set (Fin (n + 1)))).Connected

/-- `N_m`: the rooted sum over the connected graphs on `m + 1` labels whose root is not a cut
vertex (`x₀ = o`). -/
def blockEq_bt_ncRootSum {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) (m : ℕ) : ℝ :=
  ∑' y : Fin m → V, ∑ H ∈ blockEq_bt_ncGraphs m,
    blockRed_weight G β H (Fin.cons o y : Fin (m + 1) → V)

/-- There is no such graph on the root alone. -/
theorem blockEq_bt_ncGraphs_zero : blockEq_bt_ncGraphs 0 = ∅ := by
  refine Finset.filter_eq_empty_iff.2 fun H _ h ↦ ?_
  obtain ⟨⟨v, hv⟩⟩ := h.2.nonempty
  exact hv (Fin.eq_zero v)

/-- `N_0 = 0`. -/
theorem blockEq_bt_ncRootSum_zero {V : Type*} (G : SimpleGraph V) (o : V) (β : ℝ) :
    blockEq_bt_ncRootSum G o β 0 = 0 := by
  simp [blockEq_bt_ncRootSum, blockEq_bt_ncGraphs_zero]

/-- Adjacency in the graph of the edges of `H` not containing `v`: adjacency in `H` between
labels different from `v`. -/
theorem blockEq_btfin_adj_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph ι) (v : ι) {a b : ι} :
    (blockEq_expf_graph ((blockEq_expf_edges H).filter fun e ↦ v ∉ e)).Adj a b ↔
      H.Adj a b ∧ a ≠ v ∧ b ≠ v := by
  rw [blockEq_expf_graph_adj, Finset.mem_filter, blockEq_expf_mk_mem_edges, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨h, hv⟩, -⟩
    exact ⟨h, fun h' ↦ hv (Or.inl h'.symm), fun h' ↦ hv (Or.inr h'.symm)⟩
  · rintro ⟨h, ha, hb⟩
    exact ⟨⟨h, fun h' ↦ h'.elim (fun h' ↦ ha h'.symm) (fun h' ↦ hb h'.symm)⟩, h.ne⟩

/-- A path of edges of `H` not containing `v` that starts outside `v` stays outside `v`, hence
is a path of the induced graph on the complement of `v`. -/
theorem blockEq_btfin_reachable_lift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph ι) (v : ι) {a b : ι} (ha : a ∈ ({v}ᶜ : Set ι))
    (h : (blockEq_expf_graph ((blockEq_expf_edges H).filter fun e ↦ v ∉ e)).Reachable a b) :
    ∃ hb : b ∈ ({v}ᶜ : Set ι), (H.induce ({v}ᶜ : Set ι)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ⟨ha, SimpleGraph.Reachable.refl _⟩
  | tail _ hbc ih =>
    obtain ⟨hb, hr⟩ := ih
    obtain ⟨hadj, -, hc⟩ := (blockEq_btfin_adj_iff H v).mp hbc
    exact ⟨hc, hr.trans (SimpleGraph.Adj.reachable (by exact hadj))⟩

/-- Deleting a vertex: the induced graph on the complement of `v` is connected iff the edges not
containing `v` connect the other labels. -/
theorem blockEq_bt_induce_connected_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : SimpleGraph ι) (v : ι) :
    (H.induce ({v}ᶜ : Set ι)).Connected ↔
      blockEq_expf_connOn (Finset.univ.erase v)
        ((blockEq_expf_edges H).filter fun e ↦ v ∉ e) := by
  constructor
  · intro h
    obtain ⟨⟨w, hw⟩⟩ := h.nonempty
    refine ⟨⟨w, Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩⟩, fun a ha b hb ↦ ?_⟩
    have ha' : a ∈ ({v}ᶜ : Set ι) := (Finset.mem_erase.mp ha).1
    have hb' : b ∈ ({v}ᶜ : Set ι) := (Finset.mem_erase.mp hb).1
    let φ : H.induce ({v}ᶜ : Set ι) →g
        blockEq_expf_graph ((blockEq_expf_edges H).filter fun e ↦ v ∉ e) :=
      ⟨Subtype.val, fun {x y} hxy ↦ (blockEq_btfin_adj_iff H v).mpr ⟨hxy, x.2, y.2⟩⟩
    exact (h.preconnected ⟨a, ha'⟩ ⟨b, hb'⟩).map φ
  · rintro ⟨⟨w, hw⟩, h⟩
    rw [SimpleGraph.connected_iff]
    refine ⟨fun a b ↦ ?_, ⟨⟨w, (Finset.mem_erase.mp hw).1⟩⟩⟩
    obtain ⟨_, hr⟩ := blockEq_btfin_reachable_lift H v a.2
      (h a (Finset.mem_erase.mpr ⟨a.2, Finset.mem_univ _⟩) b
        (Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩))
    exact hr

/-- The edge set of a graph is a block on the whole label type iff the graph is connected and
stays connected after deleting any one vertex. -/
theorem blockEq_btfin_blockOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (H : SimpleGraph ι) :
    blockEq_bt_blockOn Finset.univ (blockEq_expf_edges H) ↔
      H.Connected ∧ ∀ v : ι, (H.induce ({v}ᶜ : Set ι)).Connected := by
  unfold blockEq_bt_blockOn
  rw [blockEq_expf_connOn_univ_iff, blockEq_expf_graph_edges]
  exact and_congr_right fun _ ↦
    ⟨fun h v ↦ (blockEq_bt_induce_connected_iff H v).mpr (h v (Finset.mem_univ _)),
      fun h v _ ↦ (blockEq_bt_induce_connected_iff H v).mp (h v)⟩

/-- The edge set of a graph connects the label type with the root `r` not a cut vertex iff the
graph is connected and stays connected after deleting `r`. -/
theorem blockEq_btfin_ncOn_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (H : SimpleGraph ι)
    (r : ι) :
    blockEq_bt_ncOn r Finset.univ (blockEq_expf_edges H) ↔
      H.Connected ∧ (H.induce ({r}ᶜ : Set ι)).Connected := by
  unfold blockEq_bt_ncOn
  rw [blockEq_expf_connOn_univ_iff, blockEq_expf_graph_edges, blockEq_bt_induce_connected_iff]

/-- **Graphs as edge sets.** For a property `P` of edge sets, a sum over the graphs on the label
type whose edge set satisfies `P` is the sum over the sets of pairs of distinct labels
satisfying `P`. -/
theorem blockEq_btfin_sum_graphs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Finset (Sym2 ι) → Prop) (w : Finset (Sym2 ι) → ℝ) :
    ∑ H : SimpleGraph ι with P (blockEq_expf_edges H), w (blockEq_expf_edges H) =
      ∑ E ∈ (blockEq_expf_pairs (Finset.univ : Finset ι)).powerset with P E, w E := by
  refine Finset.sum_nbij' (fun H ↦ blockEq_expf_edges H) (fun E ↦ blockEq_expf_graph E)
    ?_ ?_ ?_ ?_ ?_
  · intro H hH
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (blockEq_expf_edges_subset H), (Finset.mem_filter.mp hH).2⟩
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [blockEq_expf_edges_graph (Finset.mem_powerset.mp hE1)]
    exact hE2
  · intro H _
    exact blockEq_expf_graph_edges H
  · intro E hE
    exact blockEq_expf_edges_graph (Finset.mem_powerset.mp (Finset.mem_filter.mp hE).1)
  · intro H _
    rfl

/-- The edge product over the edge set of a graph on `Fin n`, for the pair function `f`
evaluated at the positions `x`, is the weight `blockEq_gweight`. -/
theorem blockEq_btfin_prod_edges {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    {n : ℕ} (x : Fin n → V) (H : SimpleGraph (Fin n)) :
    ∏ e ∈ blockEq_expf_edges H, Sym2.lift ⟨f, hf⟩ (e.map x) = blockEq_gweight f H x := by
  rw [← blockEq_expf_prod_edges_fin (blockEq_expf_edges H) (blockEq_expf_edges_subset H)]
  unfold blockEq_gweight
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  simp [blockEq_expf_mk_mem_edges]

/-- The connected edge-set sum on `Fin n` is the sum over `blockRed_connGraphs n`. -/
theorem blockEq_bt_connSum_fin {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    {n : ℕ} (x : Fin n → V) :
    blockEq_bt_connSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) Finset.univ =
      ∑ H ∈ blockRed_connGraphs n, blockEq_gweight f H x :=
  blockEq_expf_conn_sum_fin f hf x

/-- The block edge-set sum on `Fin n` is the sum over `blockRed_blocks n`. -/
theorem blockEq_bt_blockSum_fin {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    {n : ℕ} (x : Fin n → V) :
    blockEq_bt_blockSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) Finset.univ =
      ∑ H ∈ blockRed_blocks n, blockEq_gweight f H x := by
  unfold blockEq_bt_blockSum
  rw [← blockEq_btfin_sum_graphs (blockEq_bt_blockOn Finset.univ)]
  refine Finset.sum_congr ?_ fun H _ ↦ blockEq_btfin_prod_edges f hf x H
  ext H
  simp only [blockRed_blocks, Finset.mem_filter, Finset.mem_univ, true_and]
  exact blockEq_btfin_blockOn_iff H

/-- The root-non-cut edge-set sum on `Fin (n + 1)` is the sum over `blockEq_bt_ncGraphs n`. -/
theorem blockEq_bt_ncSum_fin {V : Type*} (f : V → V → ℝ) (hf : ∀ x y, f x y = f y x)
    {n : ℕ} (x : Fin (n + 1) → V) :
    blockEq_bt_ncSum (fun e ↦ Sym2.lift ⟨f, hf⟩ (e.map x)) 0 Finset.univ =
      ∑ H ∈ blockEq_bt_ncGraphs n, blockEq_gweight f H x := by
  unfold blockEq_bt_ncSum
  rw [← blockEq_btfin_sum_graphs (blockEq_bt_ncOn 0 Finset.univ)]
  refine Finset.sum_congr ?_ fun H _ ↦ blockEq_btfin_prod_edges f hf x H
  ext H
  simp only [blockEq_bt_ncGraphs, Finset.mem_filter, Finset.mem_univ, true_and]
  exact blockEq_btfin_ncOn_iff H 0

/-- The ball of radius `k` around `o` in a locally finite graph is finite. -/
theorem blockEq_bt_ball_finite {V : Type*} (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Finite) (o : V) (k : ℕ) :
    {v : V | G.Reachable o v ∧ G.dist o v ≤ k}.Finite := by
  refine (blockEq_local_ball_finite G hG o k).subset ?_
  rintro v ⟨hr, hd⟩
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  exact ⟨p.reverse, by rw [SimpleGraph.Walk.length_reverse, hp]; exact hd⟩

/-- The ball of radius `k` around `o` in a locally finite graph, as a finite set. -/
def blockEq_bt_ball {V : Type*} (G : SimpleGraph V) (hG : ∀ v : V, (G.neighborSet v).Finite)
    (o : V) (k : ℕ) : Finset V :=
  (blockEq_bt_ball_finite G hG o k).toFinset

/-- Membership in the ball. -/
theorem blockEq_bt_mem_ball {V : Type*} (G : SimpleGraph V)
    (hG : ∀ v : V, (G.neighborSet v).Finite) (o : V) (k : ℕ) (v : V) :
    v ∈ blockEq_bt_ball G hG o k ↔ G.Reachable o v ∧ G.dist o v ≤ k := by
  simp [blockEq_bt_ball]

/-- **Truncation.** A rooted sum over a set of connected graphs with `m` non-root labels is the
finite sum over the positions in any finite set containing the ball of radius `m` around the
root. -/
theorem blockEq_bt_tsum_eq_sum {V : Type*} (G : SimpleGraph V) (β : ℝ) (o : V) (m : ℕ)
    (𝒢 : Finset (SimpleGraph (Fin (m + 1)))) (h𝒢 : ∀ H ∈ 𝒢, H.Connected) (T : Finset V)
    (hT : ∀ v, G.Reachable o v → G.dist o v ≤ m → v ∈ T) :
    ∑' y : Fin m → V, ∑ H ∈ 𝒢, blockRed_weight G β H (Fin.cons o y : Fin (m + 1) → V) =
      ∑ y ∈ Fintype.piFinset (fun _ : Fin m ↦ T),
        ∑ H ∈ 𝒢, blockRed_weight G β H (Fin.cons o y : Fin (m + 1) → V) := by
  refine tsum_eq_sum fun y hy ↦ Finset.sum_eq_zero fun H hH ↦ ?_
  by_contra hw
  apply hy
  rw [Fintype.mem_piFinset]
  intro i
  obtain ⟨hr, hd, hlt⟩ := blockEq_weight_dist G β (h𝒢 H hH) hw 0 i.succ
  simp only [Fin.cons_zero, Fin.cons_succ] at hr hd
  exact hT _ hr (by omega)

end

end Ising3D
