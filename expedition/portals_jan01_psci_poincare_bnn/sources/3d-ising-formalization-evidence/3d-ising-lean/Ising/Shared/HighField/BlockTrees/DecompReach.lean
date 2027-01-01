import Ising.Shared.HighField.BlockTrees.Core

/-!
# The block-tree identity: reachability tools for edge sets (stage K3, step B)

Elementary facts on reachability in the graph `blockEq_expf_graph E` of an edge set
`E : Finset (Sym2 ι)`, used in the decomposition of a rooted connected graph into the block of
the root and its pendants (`BlockEqBtDecomp.lean`).  Deleting a label `w` together with its
edges is `E.filter fun e ↦ w ∉ e`, as in `blockEq_bt_blockOn` and `blockEq_bt_ncOn`.

* `blockEq_btdec_reach_mono`: monotonicity in the edge set;
* `blockEq_btdec_reach_map`: transport along a map of labels sending every edge to an edge or
  to a single label (a retraction onto a part of the graph);
* `blockEq_btdec_reach_closed`: a property inherited along edges is inherited along paths;
* `blockEq_btdec_reach_del_ne`: a deleted label is isolated;
* `blockEq_btdec_first_hit`: a path from `x` to `y` avoids `v`, or its initial segment up to
  the first visit of `v` avoids `y`.
-/

namespace Ising3D

noncomputable section

open Classical

section Toolkit

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
/-- Reachability in the graph of an edge set is monotone in the edge set. -/
theorem blockEq_btdec_reach_mono {E E' : Finset (Sym2 ι)} (h : E ⊆ E') {x y : ι}
    (hxy : (blockEq_expf_graph E).Reachable x y) : (blockEq_expf_graph E').Reachable x y :=
  hxy.mono (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast h))

omit [DecidableEq ι] in
/-- Reachability is transported along a map of the labels that sends every edge of `E` either to
an edge of `E'` or to a single label. -/
theorem blockEq_btdec_reach_map {E E' : Finset (Sym2 ι)} (f : ι → ι)
    (h : ∀ x y, s(x, y) ∈ E → x ≠ y → f x ≠ f y → s(f x, f y) ∈ E') {x y : ι}
    (hxy : (blockEq_expf_graph E).Reachable x y) :
    (blockEq_expf_graph E').Reachable (f x) (f y) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy ⊢
  induction hxy with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    obtain ⟨hmem, hne⟩ := blockEq_expf_graph_adj.mp hbc
    by_cases hf : f b = f c
    · rw [← hf]
      exact ih
    · exact ih.tail (blockEq_expf_graph_adj.mpr ⟨h b c hmem hne hf, hf⟩)

omit [DecidableEq ι] in
/-- A property of labels that is inherited along every edge of `E` is inherited along
reachability. -/
theorem blockEq_btdec_reach_closed {E : Finset (Sym2 ι)} (A : ι → Prop)
    (h : ∀ x y, s(x, y) ∈ E → x ≠ y → A x → A y) {x y : ι}
    (hxy : (blockEq_expf_graph E).Reachable x y) (hx : A x) : A y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
  induction hxy with
  | refl => exact hx
  | tail _ hbc ih =>
    obtain ⟨hmem, hne⟩ := blockEq_expf_graph_adj.mp hbc
    exact h _ _ hmem hne ih

/-- An edge of `E` avoiding the label `w` is an edge of the graph of `E` with `w` deleted. -/
theorem blockEq_btdec_adj_del {E : Finset (Sym2 ι)} {w x y : ι} (h : s(x, y) ∈ E) (hxy : x ≠ y)
    (hx : w ≠ x) (hy : w ≠ y) : (blockEq_expf_graph (E.filter fun e ↦ w ∉ e)).Adj x y := by
  refine blockEq_expf_graph_adj.mpr ⟨Finset.mem_filter.mpr ⟨h, ?_⟩, hxy⟩
  rw [Sym2.mem_iff]
  exact fun h' ↦ h'.elim hx hy

/-- After deleting the label `w`, nothing but `w` itself is joined to `w`. -/
theorem blockEq_btdec_reach_del_ne {E : Finset (Sym2 ι)} {w x y : ι}
    (hxy : (blockEq_expf_graph (E.filter fun e ↦ w ∉ e)).Reachable x y) (hx : x ≠ w) :
    y ≠ w := by
  refine blockEq_btdec_reach_closed (fun z ↦ z ≠ w) (fun a b hab _ _ hb ↦ ?_) hxy hx
  exact (Finset.mem_filter.mp hab).2 (hb ▸ Sym2.mem_mk_right a b)

/-- **First hit.** A path from `x` to `y` either avoids the label `v ≠ y`, or its initial segment
up to the first visit of `v` avoids `y`. -/
theorem blockEq_btdec_first_hit {E : Finset (Sym2 ι)} {x y v : ι}
    (hxy : (blockEq_expf_graph E).Reachable x y) (hv : v ≠ y) :
    (blockEq_expf_graph (E.filter fun e ↦ v ∉ e)).Reachable x y ∨
      (blockEq_expf_graph (E.filter fun e ↦ y ∉ e)).Reachable x v := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hxy
  induction hxy using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl (SimpleGraph.Reachable.refl _)
  | @head a c hac _ ih =>
    obtain ⟨hmem, hne⟩ := blockEq_expf_graph_adj.mp hac
    by_cases hav : a = v
    · subst hav
      exact Or.inr (SimpleGraph.Reachable.refl _)
    by_cases hay : a = y
    · subst hay
      exact Or.inl (SimpleGraph.Reachable.refl _)
    rcases ih with ih | ih
    · by_cases hcv : c = v
      · subst hcv
        exact Or.inr (blockEq_btdec_adj_del hmem hne (Ne.symm hay) (Ne.symm hv)).reachable
      · exact Or.inl ((blockEq_btdec_adj_del hmem hne (Ne.symm hav) (Ne.symm hcv)).reachable.trans
          ih)
    · by_cases hcy : c = y
      · subst hcy
        exact Or.inl (blockEq_btdec_adj_del hmem hne (Ne.symm hav) hv).reachable
      · exact Or.inr ((blockEq_btdec_adj_del hmem hne (Ne.symm hay) (Ne.symm hcy)).reachable.trans
          ih)

end Toolkit

end

end Ising3D
