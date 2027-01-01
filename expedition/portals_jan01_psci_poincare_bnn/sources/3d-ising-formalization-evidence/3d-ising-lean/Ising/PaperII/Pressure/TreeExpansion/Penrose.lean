import Ising.Shared.HighField.Virial.ExpCore

/-!
# Paper II, stage P2K: the Penrose tree-graph identity

Paper II (`IsingNonDFinite_data/evidence/paper2_2026_12_16/source/`), appendix B.2
(`appendices/B-integer-reconstruction.tex`, l.215-229, audit B.23), (eq:treesum): for arbitrary
factors `f_{ab}` on the edges of the complete graph on a finite label set,

`Σ_{A connected} ∏_{ab ∈ E(A)} f_{ab} = Σ_T ∏_{ab ∈ E(T)} f_{ab} ∏_{ab ∈ R(T)} (1 + f_{ab})`,

the sum on the right over the spanning trees `T`. The edges of the complete graph carry distinct
real weights `w`, and `R(T)` consists of the edges outside `T` heavier than every edge on the path
in `T` joining their endpoints.

* `p2K_light G w c`: the graph of the edges of `G` of weight less than `c`;
* `p2K_mst G w`: the minimum spanning tree of Kruskal's algorithm: an edge `ab` of `G` is kept if
  `a`, `b` are not joined by edges of `G` lighter than `ab`;
* `p2K_heavy w T = R(T)`;
* `p2K_mst_isTree`, `p2K_mst_eq_iff`: "a connected graph `A` has minimum spanning tree `T` exactly
  when `E(T) ⊆ E(A) ⊆ E(T) ∪ R(T)`";
* `p2K_treesum`: the identity, over every commutative ring and for every finite label set.

Graphs are `SimpleGraph ι`; products over `E(A)` are over the finite set `blockEq_expf_edges A` of
unordered pairs.
-/

set_option autoImplicit false

namespace Ising3D

open SimpleGraph

section graph

variable {ι : Type*}

/-- The graph of the edges of `G` of weight less than `c`. -/
def p2K_light (w : Sym2 ι → ℝ) (G : SimpleGraph ι) (c : ℝ) : SimpleGraph ι where
  Adj a b := G.Adj a b ∧ w s(a, b) < c
  symm := ⟨fun a b h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun a h ↦ h.1.ne rfl⟩

/-- The light edges form a subgraph. -/
theorem p2K_light_le (w : Sym2 ι → ℝ) (G : SimpleGraph ι) (c : ℝ) : p2K_light w G c ≤ G :=
  fun _ _ h ↦ h.1

/-- The light part is monotone in the graph and in the threshold. -/
theorem p2K_light_mono (w : Sym2 ι → ℝ) {G H : SimpleGraph ι} (hGH : G ≤ H) {c d : ℝ}
    (hcd : c ≤ d) : p2K_light w G c ≤ p2K_light w H d :=
  fun _ _ h ↦ ⟨hGH h.1, h.2.trans_le hcd⟩

/-- The minimum spanning tree of a connected graph, by Kruskal's rule: an edge `ab` of `G` is kept
if and only if its endpoints are not joined by a path of edges of `G` lighter than `ab`. -/
def p2K_mst (w : Sym2 ι → ℝ) (G : SimpleGraph ι) : SimpleGraph ι where
  Adj a b := G.Adj a b ∧ ¬ (p2K_light w G (w s(a, b))).Reachable a b
  symm := ⟨fun a b h ↦ ⟨h.1.symm, fun hr ↦ h.2 (by rw [Sym2.eq_swap]; exact hr.symm)⟩⟩
  loopless := ⟨fun a h ↦ h.1.ne rfl⟩

/-- The minimum spanning tree is a subgraph. -/
theorem p2K_mst_le (w : Sym2 ι → ℝ) (G : SimpleGraph ι) : p2K_mst w G ≤ G := fun _ _ h ↦ h.1

/-- If every edge of `G` joins vertices connected in `H`, then `G`-connected vertices are
`H`-connected. -/
theorem p2K_reachable_of_adj {G H : SimpleGraph ι} (h : ∀ a b, G.Adj a b → H.Reachable a b)
    {u v : ι} (huv : G.Reachable u v) : H.Reachable u v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => exact Reachable.refl _
  | cons hab _ ih => exact (h _ _ hab).trans ih

/-- Vertices joined by edges of `G` lighter than `c` are joined by edges of the minimum spanning
tree lighter than `c` ("in increasing order of weight ..."). Induction on the number of light
edges. -/
theorem p2K_mst_light_reachable [Finite ι] (w : Sym2 ι → ℝ) (G : SimpleGraph ι) (c : ℝ) {u v : ι}
    (huv : (p2K_light w G c).Reachable u v) : (p2K_light w (p2K_mst w G) c).Reachable u v := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have key : ∀ (n : ℕ) (c : ℝ), {e : Sym2 ι | e ∈ G.edgeSet ∧ w e < c}.ncard = n →
      ∀ a b, (p2K_light w G c).Adj a b → (p2K_light w (p2K_mst w G) c).Reachable a b := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro c hc a b hab
      by_cases hM : (p2K_mst w G).Adj a b
      · exact Adj.reachable ⟨hM, hab.2⟩
      · have hr : (p2K_light w G (w s(a, b))).Reachable a b := by
          by_contra h
          exact hM ⟨hab.1, h⟩
        have hlt : {e : Sym2 ι | e ∈ G.edgeSet ∧ w e < w s(a, b)}.ncard < n := by
          rw [← hc]
          refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
          refine ⟨fun e he ↦ ⟨he.1, he.2.trans hab.2⟩, fun h ↦ ?_⟩
          have hmem : s(a, b) ∈ {e : Sym2 ι | e ∈ G.edgeSet ∧ w e < c} := ⟨hab.1, hab.2⟩
          exact lt_irrefl _ (h hmem).2
        have h1 := p2K_reachable_of_adj (ih _ hlt (w s(a, b)) rfl) hr
        exact h1.mono (p2K_light_mono w le_rfl hab.2.le)
  exact p2K_reachable_of_adj (key _ c rfl) huv

/-- The minimum spanning tree of a connected graph is connected. -/
theorem p2K_mst_connected [Finite ι] (w : Sym2 ι → ℝ) (G : SimpleGraph ι) (hG : G.Connected) :
    (p2K_mst w G).Connected := by
  have := hG.nonempty
  refine ⟨fun u v ↦ p2K_reachable_of_adj (fun a b hab ↦ ?_) (hG.preconnected u v)⟩
  have h1 : (p2K_light w G (w s(a, b) + 1)).Reachable a b :=
    Adj.reachable ⟨hab, lt_add_one _⟩
  exact (p2K_mst_light_reachable w G _ h1).mono (p2K_light_le w _ _)

/-- The graph selected by Kruskal's rule has no cycle: the heaviest edge of a cycle would have its
endpoints joined by lighter edges. The weights of distinct edges are distinct. -/
theorem p2K_mst_isAcyclic (w : Sym2 ι → ℝ)
    (hw : ∀ e e' : Sym2 ι, ¬ e.IsDiag → ¬ e'.IsDiag → w e = w e' → e = e') (G : SimpleGraph ι) :
    (p2K_mst w G).IsAcyclic := by
  classical
  intro v c hc
  have hne : c.edges.toFinset.Nonempty := by
    obtain ⟨e, he⟩ := c.edges.exists_mem_of_ne_nil (by simp [hc.not_nil])
    exact ⟨e, List.mem_toFinset.mpr he⟩
  obtain ⟨e₀, he₀, hmax⟩ := Finset.exists_max_image c.edges.toFinset w hne
  rw [List.mem_toFinset] at he₀
  -- the graph of the edges of the tree of weight at most `w e₀`
  set H : SimpleGraph ι := fromEdgeSet {e | e ∈ (p2K_mst w G).edgeSet ∧ w e ≤ w e₀} with hH
  have hHmem : ∀ e, e ∈ c.edges → e ∈ H.edgeSet := by
    intro e he
    have h1 := c.edges_subset_edgeSet he
    rw [hH, edgeSet_fromEdgeSet]
    exact ⟨⟨h1, hmax e (List.mem_toFinset.mpr he)⟩, (p2K_mst w G).not_isDiag_of_mem_edgeSet h1⟩
  have hc' : (c.transfer H hHmem).IsCycle := hc.transfer hHmem
  have he₀H : e₀ ∈ H.edgeSet := hHmem e₀ he₀
  have hnb : ¬ H.IsBridge e₀ := by
    rw [isBridge_iff_forall_cycle_notMem he₀H]
    push Not
    exact ⟨v, c.transfer H hHmem, hc', by rwa [Walk.edges_transfer]⟩
  have he₀M := c.edges_subset_edgeSet he₀
  induction e₀ using Sym2.ind with
  | _ a b =>
    rw [isBridge_iff, not_not] at hnb
    refine he₀M.2 (hnb.mono ?_)
    intro x y hxy
    have h1 : s(x, y) ∈ H.edgeSet ∧ s(x, y) ≠ s(a, b) := by
      have h2 := hxy
      simp only [deleteEdges_adj, Set.mem_singleton_iff] at h2
      exact h2
    have h3 := h1.1
    rw [hH, edgeSet_fromEdgeSet] at h3
    refine ⟨p2K_mst_le w G h3.1.1, lt_of_le_of_ne h3.1.2 fun h ↦ h1.2 ?_⟩
    exact hw _ _ h3.2 ((p2K_mst w G).not_isDiag_of_mem_edgeSet he₀M) h

/-- The minimum spanning tree of a connected graph is a tree. -/
theorem p2K_mst_isTree [Finite ι] (w : Sym2 ι → ℝ)
    (hw : ∀ e e' : Sym2 ι, ¬ e.IsDiag → ¬ e'.IsDiag → w e = w e' → e = e') (G : SimpleGraph ι)
    (hG : G.Connected) : (p2K_mst w G).IsTree :=
  ⟨p2K_mst_connected w G hG, p2K_mst_isAcyclic w hw G⟩

/-- In a tree `T`, all edges on the path from `a` to `b` are lighter than `c` if and only if `a`,
`b` are joined by edges of `T` lighter than `c`. -/
theorem p2K_tree_path_iff (w : Sym2 ι → ℝ) (T : SimpleGraph ι) (hT : T.IsTree) (c : ℝ) (a b : ι) :
    (∀ p : T.Walk a b, p.IsPath → ∀ e ∈ p.edges, w e < c) ↔ (p2K_light w T c).Reachable a b := by
  classical
  constructor
  · intro h
    obtain ⟨p, hp⟩ := hT.connected.exists_isPath a b
    refine ⟨p.transfer (p2K_light w T c) fun e he ↦ ?_⟩
    have h1 := p.edges_subset_edgeSet he
    have h2 := h p hp e he
    induction e using Sym2.ind with
    | _ x y => exact ⟨h1, h2⟩
  · rintro ⟨q⟩ p hp e he
    have hle := p2K_light_le w T c
    have hmem : ∀ e, e ∈ (q.toPath : (p2K_light w T c).Walk a b).edges → e ∈ T.edgeSet :=
      fun e he ↦ edgeSet_mono hle ((q.toPath : (p2K_light w T c).Walk a b).edges_subset_edgeSet he)
    have h1 : ((q.toPath : (p2K_light w T c).Walk a b).transfer T hmem).IsPath :=
      q.toPath.2.transfer hmem
    have h2 := congrArg Subtype.val ((hT.isAcyclic.subsingleton_path a b).elim ⟨p, hp⟩ ⟨_, h1⟩)
    simp only at h2
    rw [h2, Walk.edges_transfer] at he
    have h3 := (q.toPath : (p2K_light w T c).Walk a b).edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ x y => exact h3.2

end graph

/-! ### The edges `R(T)` and the fibres of the minimum spanning tree -/

section finite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- `R(T)`: the edges `e = {a, b}` of the complete graph outside `T` that are heavier than every
edge on the path in `T` joining `a` and `b` (App. B l.217-219). -/
noncomputable def p2K_heavy (w : Sym2 ι → ℝ) (T : SimpleGraph ι) : Finset (Sym2 ι) :=
  (blockEq_expf_pairs Finset.univ).filter fun e ↦ e ∉ T.edgeSet ∧
    ∀ a b, e = s(a, b) → ∀ p : T.Walk a b, p.IsPath → ∀ e' ∈ p.edges, w e' < w e

/-- Membership in `R(T)` for a tree `T`, through the light part of `T`. -/
theorem p2K_mem_heavy (w : Sym2 ι → ℝ) (T : SimpleGraph ι) (hT : T.IsTree) (a b : ι) :
    s(a, b) ∈ p2K_heavy w T ↔
      a ≠ b ∧ ¬ T.Adj a b ∧ (p2K_light w T (w s(a, b))).Reachable a b := by
  classical
  rw [p2K_heavy, Finset.mem_filter, blockEq_expf_mk_mem_pairs, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨⟨-, -, hab⟩, h1, h2⟩
    exact ⟨hab, h1, (p2K_tree_path_iff w T hT _ a b).mp (h2 a b rfl)⟩
  · rintro ⟨hab, h1, h2⟩
    refine ⟨⟨Finset.mem_univ _, Finset.mem_univ _, hab⟩, h1, fun x y hxy ↦ ?_⟩
    refine (p2K_tree_path_iff w T hT _ x y).mpr ?_
    rcases Sym2.eq_iff.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h2
    · exact h2.symm

/-- **The fibres of the minimum spanning tree** (App. B l.219-224): "a connected graph `A` has
minimum spanning tree `T` exactly when `E(T) ⊆ E(A) ⊆ E(T) ∪ R(T)`". -/
theorem p2K_mst_eq_iff (w : Sym2 ι → ℝ) (T : SimpleGraph ι) (hT : T.IsTree) (A : SimpleGraph ι) :
    (A.Connected ∧ p2K_mst w A = T) ↔
      (blockEq_expf_edges T ⊆ blockEq_expf_edges A ∧
        blockEq_expf_edges A ⊆ blockEq_expf_edges T ∪ p2K_heavy w T) := by
  constructor
  · rintro ⟨hA, rfl⟩
    constructor
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [blockEq_expf_mk_mem_edges] at he ⊢
        exact he.1
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
        rw [blockEq_expf_mk_mem_edges] at he
        rw [Finset.mem_union, blockEq_expf_mk_mem_edges]
        by_cases hM : (p2K_mst w A).Adj a b
        · exact Or.inl hM
        · refine Or.inr ((p2K_mem_heavy w _ hT a b).mpr ⟨he.ne, hM, ?_⟩)
          apply p2K_mst_light_reachable
          by_contra h
          exact hM ⟨he, h⟩
  · rintro ⟨h1, h2⟩
    have hTA : T ≤ A := by
      intro a b hab
      have h3 := h1 (blockEq_expf_mk_mem_edges.mpr hab)
      exact blockEq_expf_mk_mem_edges.mp h3
    have hA : A.Connected := hT.connected.mono hTA
    refine ⟨hA, ?_⟩
    have hle : p2K_mst w A ≤ T := by
      intro a b hab
      have h3 := h2 (blockEq_expf_mk_mem_edges.mpr hab.1)
      rw [Finset.mem_union, blockEq_expf_mk_mem_edges] at h3
      rcases h3 with h3 | h3
      · exact h3
      · exact absurd (((p2K_mem_heavy w T hT a b).mp h3).2.2.mono (p2K_light_mono w hTA le_rfl))
          hab.2
    exact ((isTree_iff_minimal_connected.mp hT).eq_of_le (p2K_mst_connected w A hA) hle)

open Classical in
/-- **The Penrose tree-graph identity (eq:treesum)** (App. B l.215-229, audit B.23). Let the edges
of the complete graph on a finite label set `ι` carry distinct real weights `w`. For arbitrary
elements `f_e` of a commutative ring, one for every edge `e`,
`Σ_{A connected} ∏_{e ∈ E(A)} f_e = Σ_T ∏_{e ∈ E(T)} f_e ∏_{e ∈ R(T)} (1 + f_e)`,
where `A` runs over the connected graphs on `ι`, `T` over the spanning trees, and `R(T)` consists of
the edges outside `T` heavier than every edge on the path in `T` joining their endpoints. (The
paper has `ι = [m]`.) -/
theorem p2K_treesum {R : Type*} [CommRing R] (w : Sym2 ι → ℝ)
    (hw : ∀ e e' : Sym2 ι, ¬ e.IsDiag → ¬ e'.IsDiag → w e = w e' → e = e') (f : Sym2 ι → R) :
    ∑ A : SimpleGraph ι with A.Connected, ∏ e ∈ blockEq_expf_edges A, f e =
      ∑ T : SimpleGraph ι with T.IsTree,
        (∏ e ∈ blockEq_expf_edges T, f e) * ∏ e ∈ p2K_heavy w T, (1 + f e) := by
  have hmaps : ∀ A ∈ Finset.univ.filter (fun A : SimpleGraph ι ↦ A.Connected),
      p2K_mst w A ∈ Finset.univ.filter (fun T : SimpleGraph ι ↦ T.IsTree) := by
    intro A hA
    rw [Finset.mem_filter] at hA ⊢
    exact ⟨Finset.mem_univ _, p2K_mst_isTree w hw A hA.2⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hT' := (Finset.mem_filter.mp hT).2
  have hdisj : Disjoint (blockEq_expf_edges T) (p2K_heavy w T) := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (Finset.mem_filter.mp he').2.1 (Finset.mem_filter.mp he).2
  have hprod : ∏ e ∈ p2K_heavy w T, (1 + f e) = ∑ B ∈ (p2K_heavy w T).powerset, ∏ e ∈ B, f e := by
    simp only [add_comm (1 : R)]
    rw [Finset.prod_add_one]
  rw [hprod, Finset.mul_sum, Finset.filter_filter]
  have hpairs : ∀ B ∈ (p2K_heavy w T).powerset,
      blockEq_expf_edges T ∪ B ⊆ blockEq_expf_pairs Finset.univ := by
    intro B hB
    exact Finset.union_subset (blockEq_expf_edges_subset T)
      ((Finset.mem_powerset.mp hB).trans (Finset.filter_subset _ _))
  symm
  refine Finset.sum_nbij' (fun B ↦ blockEq_expf_graph (blockEq_expf_edges T ∪ B))
    (fun A ↦ blockEq_expf_edges A \ blockEq_expf_edges T) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (p2K_mst_eq_iff w T hT' _).mpr ?_⟩
    rw [blockEq_expf_edges_graph (hpairs B hB)]
    exact ⟨Finset.subset_union_left,
      Finset.union_subset_union le_rfl (Finset.mem_powerset.mp hB)⟩
  · intro A hA
    have h := (p2K_mst_eq_iff w T hT' A).mp (Finset.mem_filter.mp hA).2
    rw [Finset.mem_powerset]
    intro e he
    rw [Finset.mem_sdiff] at he
    exact (Finset.mem_union.mp (h.2 he.1)).resolve_left he.2
  · intro B hB
    rw [blockEq_expf_edges_graph (hpairs B hB), Finset.union_sdiff_left]
    exact Finset.sdiff_eq_self_of_disjoint
      (hdisj.symm.mono_left (Finset.mem_powerset.mp hB))
  · intro A hA
    have h := (p2K_mst_eq_iff w T hT' A).mp (Finset.mem_filter.mp hA).2
    rw [Finset.union_sdiff_of_subset h.1, blockEq_expf_graph_edges]
  · intro B hB
    rw [blockEq_expf_edges_graph (hpairs B hB), Finset.prod_union
      (hdisj.mono_right (Finset.mem_powerset.mp hB))]

end finite

end Ising3D
