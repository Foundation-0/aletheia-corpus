import Ising.Shared.LowTemperature.PolymerExpansion.KP
import Ising.Shared.LowTemperature.PolymerExpansion.MayerCore

/-!
# The vertex-removal recursion for connected sums of edge weights

Combinatorial input of the pinned-cluster bound of `combQL_kp_cluster`
(`CombQLKPCluster.lean`). For a finite label type `ι`, edge weights `t : Sym2 ι → ℝ` and a
label set `S`, `combQL_kpc_conn t S = Σ_E Π_{e ∈ E} t_e` is the sum over the edge sets `E`
connecting `S` inside `S` (the library's `blockEq_expf_connOn`).

* `combQL_kpc_conn_root`: for `r ≠ a` in `S`, classifying a connected edge set `E` on `S` by
  the vertex set `B` of the component of `a` after removal of `r`,
  `conn(S) = Σ_{a ∈ B ⊆ S ∖ r} conn(B) · (Π_{b ∈ B} (1 + t_{rb}) - 1) · conn(S ∖ B)`:
  the edges of `E` inside `B` connect `B`, the edges joining `r` to `B` form a nonempty set, the
  edges inside `S ∖ B` connect `S ∖ B`, and `E` has no other edges.
-/

set_option autoImplicit false

namespace Ising3D

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Classical in
/-- The connected sum of the edge weights `t` on the label set `S`: the sum over the edge sets
`E` connecting `S` inside `S` of `Π_{e ∈ E} t_e`. -/
noncomputable def combQL_kpc_conn (t : Sym2 ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ E ∈ (blockEq_expf_pairs S).powerset with blockEq_expf_connOn S E, ∏ e ∈ E, t e

/-- The edges joining the label `r` to the labels of `B`. -/
def combQL_kpc_star (r : ι) (B : Finset ι) : Finset (Sym2 ι) := B.image fun b ↦ s(r, b)

omit [Fintype ι] in
/-- Membership in the star of `r` towards `B`. -/
theorem combQL_kpc_mem_star {r : ι} {B : Finset ι} {e : Sym2 ι} :
    e ∈ combQL_kpc_star r B ↔ ∃ b ∈ B, s(r, b) = e := by
  simp [combQL_kpc_star]

/-- The component of a label `a ∈ U` for an edge set inside `U` lies in `U`. -/
theorem combQL_kpc_comp_subset {U : Finset ι} {E : Finset (Sym2 ι)} {a : ι}
    (hE : E ⊆ blockEq_expf_pairs U) (ha : a ∈ U) : blockEq_expf_comp a E ⊆ U := by
  intro v hv
  rw [blockEq_expf_mem_comp, SimpleGraph.reachable_iff_reflTransGen] at hv
  induction hv with
  | refl => exact ha
  | tail _ hbc _ =>
    exact (blockEq_expf_mk_mem_pairs.mp (hE (blockEq_expf_graph_adj.mp hbc).1)).2.1

omit [Fintype ι] [DecidableEq ι] in
/-- A set of labels closed under the edges of `E` contains everything reachable from it. -/
theorem combQL_kpc_reach_mem {E : Finset (Sym2 ι)} {C : Finset ι}
    (hC : ∀ u v, s(u, v) ∈ E → u ∈ C → v ∈ C) {a v : ι} (ha : a ∈ C)
    (h : (blockEq_expf_graph E).Reachable a v) : v ∈ C := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact ha
  | tail _ hbc ih => exact hC _ _ (blockEq_expf_graph_adj.mp hbc).1 ih

omit [Fintype ι] [DecidableEq ι] in
/-- Reachability is monotone in the edge set. -/
theorem combQL_kpc_reach_mono {E E' : Finset (Sym2 ι)} (h : E ⊆ E') {u v : ι}
    (huv : (blockEq_expf_graph E).Reachable u v) : (blockEq_expf_graph E').Reachable u v :=
  huv.mono (SimpleGraph.fromEdgeSet_mono (by exact_mod_cast h))

/-- An edge of `E` from the component `B` of `a` (after removal of `r`) to a label outside `B`
ends at `r`. -/
theorem combQL_kpc_cross {S : Finset ι} {r a u v : ι} {E : Finset (Sym2 ι)}
    (hE : E ⊆ blockEq_expf_pairs S) (ha : a ∈ S.erase r) (he : s(u, v) ∈ E)
    (hu : u ∈ blockEq_expf_comp a (E ∩ blockEq_expf_pairs (S.erase r)))
    (hv : v ∉ blockEq_expf_comp a (E ∩ blockEq_expf_pairs (S.erase r))) : v = r := by
  by_contra hvr
  obtain ⟨-, hvS, huv⟩ := blockEq_expf_mk_mem_pairs.mp (hE he)
  have hu' : u ∈ S.erase r := combQL_kpc_comp_subset Finset.inter_subset_right ha hu
  have hmem : s(u, v) ∈ E ∩ blockEq_expf_pairs (S.erase r) :=
    Finset.mem_inter.mpr ⟨he, blockEq_expf_mk_mem_pairs.mpr
      ⟨hu', Finset.mem_erase.mpr ⟨hvr, hvS⟩, huv⟩⟩
  apply hv
  rw [blockEq_expf_mem_comp] at hu ⊢
  exact hu.trans (blockEq_expf_graph_adj.mpr ⟨hmem, huv⟩).reachable

/-- The pairs of `B`, the star of `r ∉ B` towards `B` and the pairs of `S ∖ B` are pairwise
disjoint. -/
theorem combQL_kpc_disjoint {S B : Finset ι} {r : ι} (hrB : r ∉ B) :
    Disjoint (blockEq_expf_pairs B) (combQL_kpc_star r B) ∧
      Disjoint (blockEq_expf_pairs B) (blockEq_expf_pairs (S \ B)) ∧
      Disjoint (combQL_kpc_star r B) (blockEq_expf_pairs (S \ B)) := by
  refine ⟨Finset.disjoint_left.mpr fun e he he' ↦ ?_,
    ((blockEq_expf_pairs_disjoint B).mono_right (blockEq_expf_pairs_mono fun x hx ↦
      Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)),
    Finset.disjoint_left.mpr fun e he he' ↦ ?_⟩
  · obtain ⟨b, -, rfl⟩ := combQL_kpc_mem_star.mp he'
    exact hrB (blockEq_expf_mk_mem_pairs.mp he).1
  · obtain ⟨b, hb, rfl⟩ := combQL_kpc_mem_star.mp he
    exact (Finset.mem_sdiff.mp (blockEq_expf_mk_mem_pairs.mp he').2.1).2 hb

omit [Fintype ι] in
/-- For `r ∈ S` and `B ⊆ S ∖ r`, the star of `r` towards `B` consists of pairs of `S`. -/
theorem combQL_kpc_star_subset {S B : Finset ι} {r : ι} (hr : r ∈ S)
    (hB : B ⊆ S.erase r) : combQL_kpc_star r B ⊆ blockEq_expf_pairs S := by
  intro e he
  obtain ⟨b, hb, rfl⟩ := combQL_kpc_mem_star.mp he
  obtain ⟨hbr, hbS⟩ := Finset.mem_erase.mp (hB hb)
  exact blockEq_expf_mk_mem_pairs.mpr ⟨hr, hbS, fun h ↦ hbr h.symm⟩

/-- **Splitting a connected edge set.** Let `E` connect `S`, `r ≠ a` in `S`, and let `B` be the
component of `a` for the edges of `E` avoiding `r`. Then `a ∈ B ⊆ S ∖ r`, the edges of `E`
inside `B` connect `B`, some edge of `E` joins `r` to `B`, the edges of `E` inside `S ∖ B`
connect `S ∖ B`, and every edge of `E` is of one of these three kinds. -/
theorem combQL_kpc_split {S B : Finset ι} {r a : ι} {E : Finset (Sym2 ι)} (hr : r ∈ S)
    (ha : a ∈ S.erase r) (hE : E ⊆ blockEq_expf_pairs S) (hc : blockEq_expf_connOn S E)
    (hB : blockEq_expf_comp a (E ∩ blockEq_expf_pairs (S.erase r)) = B) :
    (B ⊆ S.erase r ∧ a ∈ B) ∧ blockEq_expf_connOn B (E ∩ blockEq_expf_pairs B) ∧
      (E ∩ combQL_kpc_star r B).Nonempty ∧
      blockEq_expf_connOn (S \ B) (E ∩ blockEq_expf_pairs (S \ B)) ∧
      E ∩ blockEq_expf_pairs B ∪ E ∩ combQL_kpc_star r B ∪ E ∩ blockEq_expf_pairs (S \ B) =
        E := by
  have hBsub : B ⊆ S.erase r := hB ▸ combQL_kpc_comp_subset Finset.inter_subset_right ha
  have haB : a ∈ B := hB ▸ blockEq_expf_mem_comp.mpr (SimpleGraph.Reachable.refl a)
  have hrB : r ∉ B := fun h ↦ (Finset.mem_erase.mp (hBsub h)).1 rfl
  have hcross : ∀ u v, s(u, v) ∈ E → u ∈ B → v ∉ B → v = r := by
    intro u v he hu hv
    rw [← hB] at hu hv
    exact combQL_kpc_cross hE ha he hu hv
  have hreach : ∀ u ∈ B, (blockEq_expf_graph (E ∩ blockEq_expf_pairs B)).Reachable a u := by
    intro u hu
    rw [← hB, blockEq_expf_mem_comp] at hu
    have h := blockEq_expf_reachable_inter hu
    rw [hB] at h
    exact combQL_kpc_reach_mono (Finset.inter_subset_inter_right Finset.inter_subset_left) h
  have hrSB : r ∈ S \ B := Finset.mem_sdiff.mpr ⟨hr, hrB⟩
  refine ⟨⟨hBsub, haB⟩, ⟨⟨a, haB⟩, fun u hu v hv ↦ (hreach u hu).symm.trans (hreach v hv)⟩,
    ?_, ?_, ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hclosed : ∀ u v, s(u, v) ∈ E → u ∈ B → v ∈ B := by
      intro u v he hu
      by_contra hv
      have hvr := hcross u v he hu hv
      subst hvr
      have hmem : s(v, u) ∈ E ∩ combQL_kpc_star v B :=
        Finset.mem_inter.mpr ⟨Sym2.eq_swap ▸ he, combQL_kpc_mem_star.mpr ⟨u, hu, rfl⟩⟩
      rw [hne] at hmem
      exact Finset.notMem_empty _ hmem
    exact hrB (combQL_kpc_reach_mem hclosed haB
      (hc.2 a (Finset.mem_of_mem_erase ha) r hr))
  · classical
    set C : Finset ι := (S \ B).filter fun u ↦
      (blockEq_expf_graph (E ∩ blockEq_expf_pairs (S \ B))).Reachable r u with hC
    have hrC : r ∈ C := Finset.mem_filter.mpr ⟨hrSB, SimpleGraph.Reachable.refl r⟩
    have hclosed : ∀ u v, s(u, v) ∈ E → u ∈ C ∪ B → v ∈ C ∪ B := by
      intro u v he hu
      by_cases hvB : v ∈ B
      · exact Finset.mem_union_right _ hvB
      refine Finset.mem_union_left _ ?_
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨huSB, hur⟩ := Finset.mem_filter.mp hu
        obtain ⟨-, hvS, huv⟩ := blockEq_expf_mk_mem_pairs.mp (hE he)
        have hvSB : v ∈ S \ B := Finset.mem_sdiff.mpr ⟨hvS, hvB⟩
        have hadj : (blockEq_expf_graph (E ∩ blockEq_expf_pairs (S \ B))).Adj u v :=
          blockEq_expf_graph_adj.mpr ⟨Finset.mem_inter.mpr ⟨he,
            blockEq_expf_mk_mem_pairs.mpr ⟨huSB, hvSB, huv⟩⟩, huv⟩
        exact Finset.mem_filter.mpr ⟨hvSB, hur.trans hadj.reachable⟩
      · rw [hcross u v he hu hvB]
        exact hrC
    have hreach' : ∀ u ∈ S \ B,
        (blockEq_expf_graph (E ∩ blockEq_expf_pairs (S \ B))).Reachable r u := by
      intro u hu
      obtain ⟨huS, huB⟩ := Finset.mem_sdiff.mp hu
      rcases Finset.mem_union.mp (combQL_kpc_reach_mem hclosed (Finset.mem_union_left _ hrC)
        (hc.2 r hr u huS)) with h | h
      · exact (Finset.mem_filter.mp h).2
      · exact absurd h huB
    exact ⟨⟨r, hrSB⟩, fun u hu v hv ↦ (hreach' u hu).symm.trans (hreach' v hv)⟩
  · ext e
    constructor
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · rcases Finset.mem_union.mp he with he | he
        · exact (Finset.mem_inter.mp he).1
        · exact (Finset.mem_inter.mp he).1
      · exact (Finset.mem_inter.mp he).1
    · intro he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨huS, hvS, huv⟩ := blockEq_expf_mk_mem_pairs.mp (hE he)
        by_cases hu : u ∈ B <;> by_cases hv : v ∈ B
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr
            ⟨he, blockEq_expf_mk_mem_pairs.mpr ⟨hu, hv, huv⟩⟩))
        · have hvr := hcross u v he hu hv
          subst hvr
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨he, combQL_kpc_mem_star.mpr ⟨u, hu, Sym2.eq_swap⟩⟩))
        · have hur := hcross v u (Sym2.eq_swap ▸ he) hv hu
          subst hur
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr
            ⟨he, combQL_kpc_mem_star.mpr ⟨v, hv, rfl⟩⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he,
            blockEq_expf_mk_mem_pairs.mpr ⟨Finset.mem_sdiff.mpr ⟨huS, hu⟩,
              Finset.mem_sdiff.mpr ⟨hvS, hv⟩, huv⟩⟩)

/-- **Gluing.** For `a ∈ B ⊆ S ∖ r`, an edge set `E₁` connecting `B`, a nonempty set `F` of
edges joining `r` to `B` and an edge set `E₂` connecting `S ∖ B`, the union connects `S`, and
the component of `a` for its edges avoiding `r` is `B`. -/
theorem combQL_kpc_glue {S B : Finset ι} {r a : ι} (hr : r ∈ S) (hBsub : B ⊆ S.erase r)
    (haB : a ∈ B) {E₁ F E₂ : Finset (Sym2 ι)} (h₁ : E₁ ⊆ blockEq_expf_pairs B)
    (hc₁ : blockEq_expf_connOn B E₁) (hF : F ⊆ combQL_kpc_star r B) (hFne : F.Nonempty)
    (h₂ : E₂ ⊆ blockEq_expf_pairs (S \ B)) (hc₂ : blockEq_expf_connOn (S \ B) E₂) :
    E₁ ∪ F ∪ E₂ ⊆ blockEq_expf_pairs S ∧ blockEq_expf_connOn S (E₁ ∪ F ∪ E₂) ∧
      blockEq_expf_comp a ((E₁ ∪ F ∪ E₂) ∩ blockEq_expf_pairs (S.erase r)) = B := by
  have hrB : r ∉ B := fun h ↦ (Finset.mem_erase.mp (hBsub h)).1 rfl
  have hBS : B ⊆ S := hBsub.trans (Finset.erase_subset r S)
  have hrSB : r ∈ S \ B := Finset.mem_sdiff.mpr ⟨hr, hrB⟩
  refine ⟨Finset.union_subset (Finset.union_subset (h₁.trans (blockEq_expf_pairs_mono hBS))
    (hF.trans (combQL_kpc_star_subset hr hBsub)))
    (h₂.trans (blockEq_expf_pairs_mono Finset.sdiff_subset)), ?_, ?_⟩
  · have key : ∀ u ∈ S, (blockEq_expf_graph (E₁ ∪ F ∪ E₂)).Reachable r u := by
      intro u hu
      by_cases huB : u ∈ B
      · obtain ⟨e, he⟩ := hFne
        obtain ⟨b, hb, rfl⟩ := combQL_kpc_mem_star.mp (hF he)
        have hrb : r ≠ b := fun h ↦ hrB (h ▸ hb)
        have hadj : (blockEq_expf_graph (E₁ ∪ F ∪ E₂)).Adj r b :=
          blockEq_expf_graph_adj.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ he),
            hrb⟩
        exact hadj.reachable.trans (combQL_kpc_reach_mono
          (Finset.subset_union_left.trans Finset.subset_union_left) (hc₁.2 b hb u huB))
      · exact combQL_kpc_reach_mono Finset.subset_union_right
          (hc₂.2 r hrSB u (Finset.mem_sdiff.mpr ⟨hu, huB⟩))
    exact ⟨⟨r, hr⟩, fun u hu v hv ↦ (key u hu).symm.trans (key v hv)⟩
  · have hset : (E₁ ∪ F ∪ E₂) ∩ blockEq_expf_pairs (S.erase r) =
        E₁ ∪ E₂ ∩ blockEq_expf_pairs (S.erase r) := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨(he | he) | he, hp⟩
        · exact Or.inl he
        · obtain ⟨b, -, rfl⟩ := combQL_kpc_mem_star.mp (hF he)
          exact absurd (blockEq_expf_mk_mem_pairs.mp hp).1 (Finset.notMem_erase r S)
        · exact Or.inr ⟨he, hp⟩
      · rintro (he | ⟨he, hp⟩)
        · exact ⟨Or.inl (Or.inl he), blockEq_expf_pairs_mono hBsub (h₁ he)⟩
        · exact ⟨Or.inr he, hp⟩
    rw [hset]
    exact blockEq_expf_comp_union haB h₁ (Finset.inter_subset_left.trans (h₂.trans
      (blockEq_expf_pairs_mono fun x hx ↦ Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2)))
      hc₁

omit [Fintype ι] in
/-- `Π_{b ∈ B} (1 + t_{rb}) - 1` is the sum over the nonempty sets of edges joining `r` to
`B` of the edge products. -/
theorem combQL_kpc_prod_star (t : Sym2 ι → ℝ) (r : ι) (B : Finset ι) :
    ∏ b ∈ B, (1 + t s(r, b)) - 1 =
      ∑ F ∈ (combQL_kpc_star r B).powerset.erase ∅, ∏ e ∈ F, t e := by
  have hinj : Set.InjOn (fun b ↦ s(r, b)) (B : Set ι) := fun b _ b' _ h ↦
    Sym2.congr_right.mp h
  rw [← Finset.prod_image (f := fun e ↦ 1 + t e) hinj]
  change ∏ e ∈ combQL_kpc_star r B, (1 + t e) - 1 = _
  rw [Finset.prod_one_add, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset _),
    Finset.prod_empty, add_sub_cancel_left]

open Classical in
/-- **The fibre of a component.** The connected edge sets on `S` for which the component of `a`
after removal of `r` is `B` contribute `conn(B) · (Π_{b ∈ B} (1 + t_{rb}) - 1) · conn(S ∖ B)`. -/
theorem combQL_kpc_fibre (t : Sym2 ι → ℝ) {S B : Finset ι} {r a : ι} (hr : r ∈ S)
    (hBsub : B ⊆ S.erase r) (haB : a ∈ B) (ha : a ∈ S.erase r) :
    ∑ E ∈ ((blockEq_expf_pairs S).powerset.filter (blockEq_expf_connOn S)).filter
        (fun E ↦ blockEq_expf_comp a (E ∩ blockEq_expf_pairs (S.erase r)) = B),
        ∏ e ∈ E, t e =
      combQL_kpc_conn t B * (∏ b ∈ B, (1 + t s(r, b)) - 1) * combQL_kpc_conn t (S \ B) := by
  have hrB : r ∉ B := fun h ↦ (Finset.mem_erase.mp (hBsub h)).1 rfl
  obtain ⟨D1, D2, D3⟩ := combQL_kpc_disjoint (S := S) hrB
  rw [combQL_kpc_prod_star, combQL_kpc_conn, combQL_kpc_conn, Finset.sum_mul_sum,
    ← Finset.sum_product', Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun E ↦ ((E ∩ blockEq_expf_pairs B, E ∩ combQL_kpc_star r B),
    E ∩ blockEq_expf_pairs (S \ B))) (fun p ↦ p.1.1 ∪ p.1.2 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    obtain ⟨hE1, hc⟩ := Finset.mem_filter.mp hE1
    obtain ⟨-, hcB, hne, hcSB, -⟩ :=
      combQL_kpc_split hr ha (Finset.mem_powerset.mp hE1) hc hE2
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hcB⟩, Finset.mem_erase.mpr
      ⟨hne.ne_empty, Finset.mem_powerset.mpr Finset.inter_subset_right⟩⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, hcSB⟩⟩
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp11, hp12⟩ := Finset.mem_product.mp hp1
    obtain ⟨h₁, hc₁⟩ := Finset.mem_filter.mp hp11
    obtain ⟨hFne, hF⟩ := Finset.mem_erase.mp hp12
    obtain ⟨h₂, hc₂⟩ := Finset.mem_filter.mp hp2
    obtain ⟨g1, g2, g3⟩ := combQL_kpc_glue hr hBsub haB (Finset.mem_powerset.mp h₁) hc₁
      (Finset.mem_powerset.mp hF) (Finset.ne_empty_iff_nonempty.mp hFne)
      (Finset.mem_powerset.mp h₂) hc₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr g1, g2⟩, g3⟩
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    obtain ⟨hE1, hc⟩ := Finset.mem_filter.mp hE1
    exact (combQL_kpc_split hr ha (Finset.mem_powerset.mp hE1) hc hE2).2.2.2.2
  · intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hp11, hp12⟩ := Finset.mem_product.mp hp1
    have h₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hp11).1
    have hF := Finset.mem_powerset.mp (Finset.mem_erase.mp hp12).2
    have h₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
    have e1 : p.1.2 ∩ blockEq_expf_pairs B = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (D1.symm.mono_left hF)
    have e2 : p.2 ∩ blockEq_expf_pairs B = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (D2.symm.mono_left h₂)
    have e3 : p.1.1 ∩ combQL_kpc_star r B = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (D1.mono_left h₁)
    have e4 : p.2 ∩ combQL_kpc_star r B = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (D3.symm.mono_left h₂)
    have e5 : p.1.1 ∩ blockEq_expf_pairs (S \ B) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (D2.mono_left h₁)
    have e6 : p.1.2 ∩ blockEq_expf_pairs (S \ B) = ∅ :=
      Finset.disjoint_iff_inter_eq_empty.mp (D3.mono_left hF)
    simp only [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr h₁,
      Finset.inter_eq_left.mpr hF, Finset.inter_eq_left.mpr h₂, e1, e2, e3, e4, e5, e6,
      Finset.union_empty, Finset.empty_union]
  · intro E hE
    obtain ⟨hE1, hE2⟩ := Finset.mem_filter.mp hE
    obtain ⟨hE1, hc⟩ := Finset.mem_filter.mp hE1
    have hcov := (combQL_kpc_split hr ha (Finset.mem_powerset.mp hE1) hc hE2).2.2.2.2
    conv_lhs => rw [← hcov]
    rw [Finset.prod_union ((D2.mono Finset.inter_subset_right Finset.inter_subset_right) |>
      fun h ↦ Finset.disjoint_union_left.mpr ⟨h, (D3.mono Finset.inter_subset_right
        Finset.inter_subset_right)⟩), Finset.prod_union (D1.mono Finset.inter_subset_right
        Finset.inter_subset_right)]

open Classical in
/-- **Vertex-removal recursion for connected sums.** For labels `r ≠ a` of `S`, classifying
the connected edge sets on `S` by the component `B` of `a` after removal of `r`:
`conn(S) = Σ_{a ∈ B ⊆ S ∖ r} conn(B) · (Π_{b ∈ B} (1 + t_{rb}) - 1) · conn(S ∖ B)`. -/
theorem combQL_kpc_conn_root (t : Sym2 ι → ℝ) {S : Finset ι} {r a : ι} (hr : r ∈ S)
    (ha : a ∈ S) (hra : r ≠ a) :
    combQL_kpc_conn t S = ∑ B ∈ (S.erase r).powerset with a ∈ B,
      combQL_kpc_conn t B * (∏ b ∈ B, (1 + t s(r, b)) - 1) * combQL_kpc_conn t (S \ B) := by
  have ha' : a ∈ S.erase r := Finset.mem_erase.mpr ⟨hra.symm, ha⟩
  rw [combQL_kpc_conn, ← Finset.sum_fiberwise_of_maps_to
    (g := fun E ↦ blockEq_expf_comp a (E ∩ blockEq_expf_pairs (S.erase r)))
    (t := (S.erase r).powerset.filter fun B ↦ a ∈ B)]
  · refine Finset.sum_congr rfl fun B hB ↦ ?_
    obtain ⟨hB1, hB2⟩ := Finset.mem_filter.mp hB
    exact combQL_kpc_fibre t hr (Finset.mem_powerset.mp hB1) hB2 ha'
  · intro E hE
    obtain ⟨hE1, hc⟩ := Finset.mem_filter.mp hE
    obtain ⟨⟨h1, h2⟩, -⟩ := combQL_kpc_split hr ha' (Finset.mem_powerset.mp hE1) hc rfl
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr h1, h2⟩

end

end Ising3D
