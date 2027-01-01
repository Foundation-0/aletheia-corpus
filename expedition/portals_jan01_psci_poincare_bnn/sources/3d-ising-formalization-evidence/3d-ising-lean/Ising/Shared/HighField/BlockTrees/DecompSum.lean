import Ising.Shared.HighField.BlockTrees.DecompReach

/-!
# The block-tree identity: edge sets decomposing along a pair `(M, a)` (stage K3, step B)

Fix a root `r`, a set `M ∌ r` of labels and a map `a : ι → ι` with `a r = r`, `a v = v` for
`v ∈ M` and `a i ∈ M` for `i ≠ r` (a retraction onto `M` away from the root).  The pair sets of
`M ∪ {r}` and of the fibres `a⁻¹(v)` are pairwise disjoint.

* `blockEq_btdec_dec r M a E`: the edge set `E` decomposes along `(M, a)` - it is the union of
  its parts inside `M ∪ {r}` and inside the fibres, the part inside `M ∪ {r}` is a block and
  the part inside `a⁻¹(v)` connects `a⁻¹(v)` for every `v ∈ M`.
* `blockEq_btdec_fibre_sum`: the sum of the edge products over the edge sets decomposing along
  `(M, a)` is `block(M ∪ {r}) · Π_{v ∈ M} conn(a⁻¹(v))`.
* `blockEq_btdec_dec_ncOn`: a decomposing edge set is connected and its root is not a cut
  vertex.
* `blockEq_btdec_dec_mem_iff`, `blockEq_btdec_dec_unique`: the pair `(M, a)` is determined by
  the edge set (`M` is the set of the labels not separated from the root by a single other
  label, and `a u` is the label of `M` separating `u` from the root).
-/

namespace Ising3D

noncomputable section

open Classical

section Decomp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The edge set `E` decomposes along the pair `(M, a)`: every edge lies inside `M ∪ {r}` or
inside one fibre `a⁻¹(v)`, the edges inside `M ∪ {r}` form a block on `M ∪ {r}`, and for every
`v ∈ M` the edges inside the fibre `a⁻¹(v)` connect that fibre. -/
def blockEq_btdec_dec (r : ι) (M : Finset ι) (a : ι → ι) (E : Finset (Sym2 ι)) : Prop :=
  E ∩ blockEq_expf_pairs (insert r M) ∪ Finset.univ.biUnion
      (fun v ↦ E ∩ blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v)) = E ∧
    blockEq_bt_blockOn (insert r M) (E ∩ blockEq_expf_pairs (insert r M)) ∧
    ∀ v ∈ M, blockEq_expf_connOn (Finset.univ.filter fun i ↦ a i = v)
      (E ∩ blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v))

omit [Fintype ι] in
/-- The pair sets of two label sets with at most one common element are disjoint. -/
theorem blockEq_btdec_pairs_disjoint {S S' : Finset ι}
    (h : ∀ x y, x ∈ S → x ∈ S' → y ∈ S → y ∈ S' → x = y) :
    Disjoint (blockEq_expf_pairs S) (blockEq_expf_pairs S') := by
  refine Finset.disjoint_left.mpr fun e ↦ ?_
  induction e using Sym2.ind with
  | _ x y =>
    simp only [blockEq_expf_mk_mem_pairs]
    exact fun h1 h2 ↦ h1.2.2 (h x y h1.1 h2.1 h1.2.1 h2.2.1)

/-- The pair sets of two distinct fibres are disjoint. -/
theorem blockEq_btdec_fib_disjoint (a : ι → ι) {v v' : ι} (h : v ≠ v') :
    Disjoint (blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v))
      (blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v')) := by
  refine blockEq_btdec_pairs_disjoint fun x y hx hx' _ _ ↦ ?_
  exact absurd ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hx').2) h

/-- The pair set of `M ∪ {r}` is disjoint from the pair set of every fibre of a retraction
onto `M`. -/
theorem blockEq_btdec_block_fib_disjoint {r : ι} {M : Finset ι} {a : ι → ι}
    (ha : a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M) (v : ι) :
    Disjoint (blockEq_expf_pairs (insert r M))
      (blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v)) := by
  have key : ∀ x, x ∈ insert r M → x ∈ Finset.univ.filter (fun i ↦ a i = v) → x = v := by
    intro x hx hx'
    have hxv := (Finset.mem_filter.mp hx').2
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha.1.symm.trans hxv
    · exact (ha.2.1 x hx).symm.trans hxv
  exact blockEq_btdec_pairs_disjoint fun x y hx hx' hy hy' ↦
    (key x hx hx').trans (key y hy hy').symm

/-- An edge of a decomposed edge set joins two labels of `M ∪ {r}` or two labels with the same
image under the attachment map. -/
theorem blockEq_btdec_dec_edge {r : ι} {M : Finset ι} {a : ι → ι} {E : Finset (Sym2 ι)}
    (h : blockEq_btdec_dec r M a E) {x y : ι} (hxy : s(x, y) ∈ E) :
    (x ∈ insert r M ∧ y ∈ insert r M) ∨ a x = a y := by
  rw [← h.1] at hxy
  rcases Finset.mem_union.mp hxy with h' | h'
  · have := blockEq_expf_mk_mem_pairs.mp (Finset.mem_inter.mp h').2
    exact Or.inl ⟨this.1, this.2.1⟩
  · obtain ⟨v, -, hv⟩ := Finset.mem_biUnion.mp h'
    have := blockEq_expf_mk_mem_pairs.mp (Finset.mem_inter.mp hv).2
    exact Or.inr ((Finset.mem_filter.mp this.1).2.trans (Finset.mem_filter.mp this.2.1).2.symm)

/-- An edge set inside the pairs of the label type all of whose edges join two labels of
`M ∪ {r}` or two labels with the same image is the union of its parts inside `M ∪ {r}` and
inside the fibres. -/
theorem blockEq_btdec_cover {r : ι} {M : Finset ι} {a : ι → ι} {E : Finset (Sym2 ι)}
    (hE : E ⊆ blockEq_expf_pairs Finset.univ)
    (h : ∀ x y, s(x, y) ∈ E → (x ∈ insert r M ∧ y ∈ insert r M) ∨ a x = a y) :
    E ∩ blockEq_expf_pairs (insert r M) ∪ Finset.univ.biUnion
      (fun v ↦ E ∩ blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v)) = E := by
  refine Finset.Subset.antisymm ?_ ?_
  · refine Finset.union_subset Finset.inter_subset_left ?_
    exact Finset.biUnion_subset.mpr fun v _ ↦ Finset.inter_subset_left
  · intro e he
    have hp := hE he
    induction e using Sym2.ind with
    | _ x y =>
      have hne := (blockEq_expf_mk_mem_pairs.mp hp).2.2
      rcases h x y he with h' | h'
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr
          ⟨he, blockEq_expf_mk_mem_pairs.mpr ⟨h'.1, h'.2, hne⟩⟩)
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a x, Finset.mem_univ _,
          Finset.mem_inter.mpr ⟨he, blockEq_expf_mk_mem_pairs.mpr ⟨?_, ?_, hne⟩⟩⟩)
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'.symm⟩

/-- **The edge sets decomposing along a fixed pair `(M, a)`.** They are the disjoint unions of a
block on `M ∪ {r}` and of connected edge sets on the fibres `a⁻¹(v)`, `v ∈ M`; the weights
multiply. -/
theorem blockEq_btdec_fibre_sum (t : Sym2 ι → ℝ) {r : ι} {M : Finset ι} {a : ι → ι}
    (ha : a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M) :
    ∑ E ∈ (blockEq_expf_pairs (Finset.univ : Finset ι)).powerset with blockEq_btdec_dec r M a E,
        ∏ e ∈ E, t e =
      blockEq_bt_blockSum t (insert r M) *
        ∏ v ∈ M, blockEq_bt_connSum t (Finset.univ.filter fun i ↦ a i = v) := by
  set T : ι → Finset (Finset (Sym2 ι)) := fun v ↦
    (blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v)).powerset.filter
      (fun F ↦ v ∈ M → blockEq_expf_connOn (Finset.univ.filter fun i ↦ a i = v) F) with hT
  have hprod : ∏ v ∈ M, blockEq_bt_connSum t (Finset.univ.filter fun i ↦ a i = v) =
      ∏ v : ι, ∑ F ∈ T v, ∏ e ∈ F, t e := by
    refine Finset.prod_subset_one_on_sdiff (Finset.subset_univ M) ?_ ?_
    · intro v hv
      have hvM : v ∉ M := (Finset.mem_sdiff.mp hv).2
      have hempty : blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v) = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun e ↦ ?_
        induction e using Sym2.ind with
        | _ x y =>
          rw [blockEq_expf_mk_mem_pairs]
          rintro ⟨hx, hy, hne⟩
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          have hxr : x = r := by
            by_contra hxr
            exact hvM (hx' ▸ ha.2.2 x hxr)
          have hyr : y = r := by
            by_contra hyr
            exact hvM (hy' ▸ ha.2.2 y hyr)
          exact hne (hxr.trans hyr.symm)
      simp [hT, hempty, hvM]
    · intro v hv
      unfold blockEq_bt_connSum
      refine Finset.sum_congr (Finset.filter_congr fun F _ ↦ ?_) fun _ _ ↦ rfl
      simp [hv]
  rw [hprod, Finset.prod_univ_sum, blockEq_bt_blockSum, Finset.sum_mul_sum,
    ← Finset.sum_product']
  have hd0 := blockEq_btdec_block_fib_disjoint ha
  have hright : ∀ p ∈ ((blockEq_expf_pairs (insert r M)).powerset.filter
      (fun E ↦ blockEq_bt_blockOn (insert r M) E)) ×ˢ Fintype.piFinset T,
      (p.1 ∪ Finset.univ.biUnion p.2) ∩ blockEq_expf_pairs (insert r M) = p.1 ∧
      ∀ v, (p.1 ∪ Finset.univ.biUnion p.2) ∩
        blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v) = p.2 v := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    have hp1' := Finset.mem_powerset.mp (Finset.mem_filter.mp hp1).1
    have hp2' : ∀ v, p.2 v ⊆ blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v) :=
      fun v ↦ Finset.mem_powerset.mp (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp2 v)).1
    constructor
    · rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hp1', Finset.biUnion_inter]
      refine Finset.union_eq_left.mpr (Finset.biUnion_subset.mpr fun v _ ↦ ?_)
      rw [Finset.disjoint_iff_inter_eq_empty.mp ((hd0 v).symm.mono_left (hp2' v))]
      exact Finset.empty_subset _
    · intro v
      rw [Finset.union_inter_distrib_right,
        Finset.disjoint_iff_inter_eq_empty.mp ((hd0 v).mono_left hp1'), Finset.empty_union,
        Finset.biUnion_inter]
      refine Finset.Subset.antisymm (Finset.biUnion_subset.mpr fun v' _ ↦ ?_) ?_
      · rcases eq_or_ne v' v with rfl | hne
        · exact Finset.inter_subset_left
        · rw [Finset.disjoint_iff_inter_eq_empty.mp
            ((blockEq_btdec_fib_disjoint a hne).mono_left (hp2' v'))]
          exact Finset.empty_subset _
      · intro e he
        exact Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, Finset.mem_inter.mpr ⟨he, hp2' v he⟩⟩
  refine Finset.sum_nbij' (fun E ↦ (E ∩ blockEq_expf_pairs (insert r M),
      fun v ↦ E ∩ blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = v)))
    (fun p ↦ p.1 ∪ Finset.univ.biUnion p.2) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨-, hdec⟩ := Finset.mem_filter.mp hE
    refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hdec.2.1⟩,
      Fintype.mem_piFinset.mpr fun v ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, fun hv ↦ hdec.2.2 v hv⟩⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := hright p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp1', hblock⟩ := Finset.mem_filter.mp hp1
    rw [Finset.mem_powerset] at hp1'
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset
      (hp1'.trans (blockEq_expf_pairs_mono (Finset.subset_univ _)))
      (Finset.biUnion_subset.mpr fun v _ ↦ ?_)), ?_, ?_, ?_⟩
    · exact (Finset.mem_powerset.mp (Finset.mem_filter.mp
        (Fintype.mem_piFinset.mp hp2 v)).1).trans (blockEq_expf_pairs_mono (Finset.subset_univ _))
    · rw [h1]
      simp only [h2]
    · rw [h1]
      exact hblock
    · intro v hv
      rw [h2]
      exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hp2 v)).2 hv
  · intro E hE
    exact (Finset.mem_filter.mp hE).2.1
  · intro p hp
    obtain ⟨h1, h2⟩ := hright p hp
    exact Prod.ext h1 (funext h2)
  · intro E hE
    have hcov := (Finset.mem_filter.mp hE).2.1
    rw [← Finset.prod_biUnion, ← Finset.prod_union, hcov]
    · refine (Finset.disjoint_biUnion_right _ _ _).mpr fun v _ ↦ ?_
      exact (hd0 v).mono Finset.inter_subset_right Finset.inter_subset_right
    · intro v _ v' _ hne
      exact (blockEq_btdec_fib_disjoint a hne).mono Finset.inter_subset_right
        Finset.inter_subset_right

end Decomp

section Converse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The edges of `E` inside a label set not containing `w` survive the deletion of `w`. -/
theorem blockEq_btdec_inter_pairs_subset_del {E : Finset (Sym2 ι)} {S : Finset ι} {w : ι}
    (hw : w ∉ S) : E ∩ blockEq_expf_pairs S ⊆ E.filter fun e ↦ w ∉ e := by
  intro e he
  obtain ⟨he1, he2⟩ := Finset.mem_inter.mp he
  refine Finset.mem_filter.mpr ⟨he1, ?_⟩
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨hx, hy, -⟩ := blockEq_expf_mk_mem_pairs.mp he2
    rw [Sym2.mem_iff]
    rintro (rfl | rfl)
    · exact hw hx
    · exact hw hy

/-- In a decomposed edge set every label `u ≠ r` is joined to its attachment point `a u` by
edges inside the fibre of `a u`. -/
theorem blockEq_btdec_dec_reach_fib {r : ι} {M : Finset ι} {a : ι → ι} {E : Finset (Sym2 ι)}
    (ha : a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M)
    (h : blockEq_btdec_dec r M a E) {u : ι} (hu : u ≠ r) :
    (blockEq_expf_graph
      (E ∩ blockEq_expf_pairs (Finset.univ.filter fun i ↦ a i = a u))).Reachable (a u) u := by
  have hv := ha.2.2 u hu
  exact (h.2.2 (a u) hv).2 (a u) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha.2.1 _ hv⟩) u
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

/-- **The union is connected and the root is not a cut vertex.** An edge set decomposing along
a pair `(M, a)` with `M ≠ ∅`, `r ∉ M` connects the label type, and still connects the labels
other than the root after deleting the root. -/
theorem blockEq_btdec_dec_ncOn {r : ι} {M : Finset ι} {a : ι → ι} {E : Finset (Sym2 ι)}
    (hr : r ∉ M) (hM : M.Nonempty)
    (ha : a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M)
    (h : blockEq_btdec_dec r M a E) : blockEq_bt_ncOn r Finset.univ E := by
  constructor
  · refine ⟨⟨r, Finset.mem_univ _⟩, ?_⟩
    have key : ∀ u, (blockEq_expf_graph E).Reachable r u := by
      intro u
      rcases eq_or_ne u r with rfl | hu
      · exact SimpleGraph.Reachable.refl _
      · have h1 := h.2.1.1.2 r (Finset.mem_insert_self r M) (a u)
          (Finset.mem_insert_of_mem (ha.2.2 u hu))
        exact (blockEq_btdec_reach_mono Finset.inter_subset_left h1).trans
          (blockEq_btdec_reach_mono Finset.inter_subset_left (blockEq_btdec_dec_reach_fib ha h hu))
    exact fun u _ v _ ↦ (key u).symm.trans (key v)
  · obtain ⟨v₀, hv₀⟩ := hM
    have hv₀r : v₀ ≠ r := fun h' ↦ hr (h' ▸ hv₀)
    refine ⟨⟨v₀, Finset.mem_erase.mpr ⟨hv₀r, Finset.mem_univ _⟩⟩, ?_⟩
    have key : ∀ u, u ≠ r → (blockEq_expf_graph (E.filter fun e ↦ r ∉ e)).Reachable v₀ u := by
      intro u hu
      have hau := ha.2.2 u hu
      have haur : a u ≠ r := fun h' ↦ hr (h' ▸ hau)
      have h1 := (h.2.1.2 r (Finset.mem_insert_self r M)).2 v₀
        (Finset.mem_erase.mpr ⟨hv₀r, Finset.mem_insert_of_mem hv₀⟩) (a u)
        (Finset.mem_erase.mpr ⟨haur, Finset.mem_insert_of_mem hau⟩)
      refine (blockEq_btdec_reach_mono
        (Finset.filter_subset_filter _ Finset.inter_subset_left) h1).trans
        (blockEq_btdec_reach_mono (blockEq_btdec_inter_pairs_subset_del ?_)
          (blockEq_btdec_dec_reach_fib ha h hu))
      rw [Finset.mem_filter, not_and, ha.1]
      exact fun _ h' ↦ haur h'.symm
    exact fun u hu v hv ↦ (key u (Finset.mem_erase.mp hu).1).symm.trans
      (key v (Finset.mem_erase.mp hv).1)

/-- In a decomposed edge set a label `u` attached at `v ≠ u` is separated from the root by
`v`. -/
theorem blockEq_btdec_dec_not_reach {r : ι} {M : Finset ι} {a : ι → ι} {E : Finset (Sym2 ι)}
    (hr : r ∉ M) (ha : a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M)
    (h : blockEq_btdec_dec r M a E) {u v : ι} (hv : v ∈ M) (huv : a u = v) (hne : u ≠ v) :
    ¬ (blockEq_expf_graph (E.filter fun e ↦ v ∉ e)).Reachable r u := by
  intro hreach
  have hcl : a r = v ∧ r ≠ v := by
    refine blockEq_btdec_reach_closed (fun x ↦ a x = v ∧ x ≠ v) (fun x y hxy _ hx ↦ ?_)
      hreach.symm ⟨huv, hne⟩
    obtain ⟨hxyE, hvxy⟩ := Finset.mem_filter.mp hxy
    rw [Sym2.mem_iff, not_or] at hvxy
    refine ⟨?_, Ne.symm hvxy.2⟩
    rcases blockEq_btdec_dec_edge h hxyE with h' | h'
    · exfalso
      rcases Finset.mem_insert.mp h'.1 with rfl | hxM
      · exact hr (by rw [← ha.1, hx.1]; exact hv)
      · exact hx.2 ((ha.2.1 x hxM).symm.trans hx.1)
    · exact h'.symm.trans hx.1
  exact hr (by rw [← ha.1, hcl.1]; exact hv)

/-- In a decomposed edge set a label `u ≠ r` stays joined to the root after deleting any
`w ∈ M` other than the attachment point of `u`. -/
theorem blockEq_btdec_dec_reach_del {r : ι} {M : Finset ι} {a : ι → ι} {E : Finset (Sym2 ι)}
    (hr : r ∉ M) (ha : a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M)
    (h : blockEq_btdec_dec r M a E) {u w : ι} (hu : u ≠ r) (hw : w ∈ M) (hwu : w ≠ a u) :
    (blockEq_expf_graph (E.filter fun e ↦ w ∉ e)).Reachable r u := by
  have hau := ha.2.2 u hu
  have hwr : w ≠ r := fun h' ↦ hr (h' ▸ hw)
  have h1 := (h.2.1.2 w (Finset.mem_insert_of_mem hw)).2 r
    (Finset.mem_erase.mpr ⟨Ne.symm hwr, Finset.mem_insert_self r M⟩) (a u)
    (Finset.mem_erase.mpr ⟨Ne.symm hwu, Finset.mem_insert_of_mem hau⟩)
  refine (blockEq_btdec_reach_mono
    (Finset.filter_subset_filter _ Finset.inter_subset_left) h1).trans
    (blockEq_btdec_reach_mono (blockEq_btdec_inter_pairs_subset_del ?_)
      (blockEq_btdec_dec_reach_fib ha h hu))
  rw [Finset.mem_filter, not_and, ha.2.1 w hw]
  exact fun _ ↦ hwu

/-- **The block labels are determined by the edge set.** If `E` decomposes along `(M, a)`,
then `M` consists of the labels `v ≠ r` that stay joined to the root after deleting any single
label other than `r` and `v`. -/
theorem blockEq_btdec_dec_mem_iff {r : ι} {M : Finset ι} {a : ι → ι} {E : Finset (Sym2 ι)}
    (hr : r ∉ M) (ha : a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M)
    (h : blockEq_btdec_dec r M a E) (v : ι) :
    v ∈ M ↔ v ≠ r ∧ ∀ w, w ≠ r → w ≠ v →
      (blockEq_expf_graph (E.filter fun e ↦ w ∉ e)).Reachable r v := by
  constructor
  · intro hv
    have hvr : v ≠ r := fun h' ↦ hr (h' ▸ hv)
    refine ⟨hvr, fun w hwr hwv ↦ ?_⟩
    by_cases hw : w ∈ M
    · exact blockEq_btdec_dec_reach_del hr ha h hvr hw (by rw [ha.2.1 v hv]; exact hwv)
    · have h1 := h.2.1.1.2 r (Finset.mem_insert_self r M) v (Finset.mem_insert_of_mem hv)
      refine blockEq_btdec_reach_mono (blockEq_btdec_inter_pairs_subset_del ?_) h1
      rw [Finset.mem_insert, not_or]
      exact ⟨hwr, hw⟩
  · rintro ⟨hvr, hall⟩
    by_contra hvM
    have hav := ha.2.2 v hvr
    have hne : a v ≠ v := fun h' ↦ hvM (h' ▸ hav)
    exact blockEq_btdec_dec_not_reach hr ha h hav rfl (Ne.symm hne)
      (hall (a v) (fun h' ↦ hr (h' ▸ hav)) hne)

/-- **Uniqueness of the decomposition.** An edge set decomposes along at most one pair
`(M, a)`. -/
theorem blockEq_btdec_dec_unique {r : ι} {M M' : Finset ι} {a a' : ι → ι}
    {E : Finset (Sym2 ι)} (hr : r ∉ M) (hr' : r ∉ M')
    (ha : a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M)
    (ha' : a' r = r ∧ (∀ v ∈ M', a' v = v) ∧ ∀ i, i ≠ r → a' i ∈ M')
    (h : blockEq_btdec_dec r M a E) (h' : blockEq_btdec_dec r M' a' E) : M = M' ∧ a = a' := by
  have hMM : M = M' := by
    ext v
    rw [blockEq_btdec_dec_mem_iff hr ha h, blockEq_btdec_dec_mem_iff hr' ha' h']
  subst hMM
  refine ⟨rfl, funext fun u ↦ ?_⟩
  rcases eq_or_ne u r with rfl | hu
  · rw [ha.1, ha'.1]
  by_contra hne
  have hau := ha.2.2 u hu
  by_cases huv : u = a u
  · exact hne (by rw [← huv]; exact (ha'.2.1 u (huv ▸ hau)).symm)
  · exact blockEq_btdec_dec_not_reach hr ha h hau rfl huv
      (blockEq_btdec_dec_reach_del hr ha' h' hu hau hne)

end Converse

end

end Ising3D
