/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import PostMillenniumProblems.Combinatorics.BunkbedConjecture

/-!
# Cut-Vertex / Disjoint-Edge-Set Factorisation for `connProb` (Problem 19)

Proves `connProb_factor_of_disjoint_edges`: when `H.edgeFinset` splits as a
disjoint union `E₁ ⊔ E₂` and reachability `x ↔ y` in `S` factors as
`(x ↔ w in S ∩ E₁) ∧ (w ↔ y in S ∩ E₂)`, `connProb H p x y` factors as the
product of the two marginal sums over `E₁.powerset` and `E₂.powerset`.
-/

namespace PostMillenniumProblems.Combinatorics

/-- **Disjoint-edge-set factorisation:** if `H.edgeFinset` is partitioned into
disjoint `E₁` and `E₂`, and reachability `x ↔ y` in any edge subset `S` is
equivalent to `x ↔ w` in `S ∩ E₁` and `w ↔ y` in `S ∩ E₂`, then `connProb H p x y`
factors as the product of the two marginal percolation sums. -/
theorem connProb_factor_of_disjoint_edges {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℝ) (x w y : W)
    (E₁ E₂ : Finset (Sym2 W))
    (h_disj : Disjoint E₁ E₂)
    (h_union : E₁ ∪ E₂ = H.edgeFinset)
    (h_reach : ∀ S : Finset (Sym2 W), S ⊆ H.edgeFinset →
      letI := Classical.propDecidable
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable x y ↔
        (SimpleGraph.fromEdgeSet ((S ∩ E₁ : Finset (Sym2 W)) : Set (Sym2 W))).Reachable x w ∧
        (SimpleGraph.fromEdgeSet ((S ∩ E₂ : Finset (Sym2 W)) : Set (Sym2 W))).Reachable w y) :
    letI := Classical.propDecidable
    connProb H p x y =
      (∑ S₁ ∈ E₁.powerset,
        (if (SimpleGraph.fromEdgeSet (S₁ : Set (Sym2 W))).Reachable x w then (1 : ℝ) else 0) *
          p ^ S₁.card * (1 - p) ^ (E₁.card - S₁.card)) *
      (∑ S₂ ∈ E₂.powerset,
        (if (SimpleGraph.fromEdgeSet (S₂ : Set (Sym2 W))).Reachable w y then (1 : ℝ) else 0) *
          p ^ S₂.card * (1 - p) ^ (E₂.card - S₂.card)) := by
  unfold connProb
  have h_card_univ : H.edgeFinset.card = E₁.card + E₂.card := by
    rw [← h_union, Finset.card_union_of_disjoint h_disj]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  symm
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun q _ => q.1 ∪ q.2) ?_ ?_ ?_ ?_
  · intro ⟨S₁, S₂⟩ hq
    simp only [Finset.mem_product, Finset.mem_powerset] at hq
    dsimp only
    rw [Finset.mem_powerset]
    have h_sub : S₁ ∪ S₂ ⊆ E₁ ∪ E₂ :=
      Finset.union_subset (hq.1.trans Finset.subset_union_left)
        (hq.2.trans Finset.subset_union_right)
    rw [h_union] at h_sub
    convert h_sub
  · intro ⟨S₁, S₂⟩ h₁ ⟨T₁, T₂⟩ h₂ heq
    simp only [Finset.mem_product, Finset.mem_powerset] at h₁ h₂
    dsimp only at heq
    have h_inter1 : (S₁ ∪ S₂) ∩ E₁ = S₁ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim id fun h2 => absurd haE (Finset.disjoint_right.mp h_disj (h₁.2 h2)),
             fun ha => ⟨Or.inl ha, h₁.1 ha⟩⟩
    have h_inter2 : (S₁ ∪ S₂) ∩ E₂ = S₂ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim (fun h1 => absurd haE (Finset.disjoint_left.mp h_disj (h₁.1 h1))) id,
             fun ha => ⟨Or.inr ha, h₁.2 ha⟩⟩
    have h_inter1' : (T₁ ∪ T₂) ∩ E₁ = T₁ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim id fun h2 => absurd haE (Finset.disjoint_right.mp h_disj (h₂.2 h2)),
             fun ha => ⟨Or.inl ha, h₂.1 ha⟩⟩
    have h_inter2' : (T₁ ∪ T₂) ∩ E₂ = T₂ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim (fun h1 => absurd haE (Finset.disjoint_left.mp h_disj (h₂.1 h1))) id,
             fun ha => ⟨Or.inr ha, h₂.2 ha⟩⟩
    ext1
    · rw [← h_inter1, ← h_inter1', heq]
    · rw [← h_inter2, ← h_inter2', heq]
  · intro S hS
    rw [Finset.mem_powerset] at hS
    have hS' : S ⊆ E₁ ∪ E₂ := by
      rw [h_union]
      convert hS
    refine ⟨(S ∩ E₁, S ∩ E₂), Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
      Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hS']
  · intro ⟨S₁, S₂⟩ hmem
    simp only [Finset.mem_product, Finset.mem_powerset] at hmem
    have hS1_le : S₁.card ≤ E₁.card := Finset.card_le_card hmem.1
    have hS2_le : S₂.card ≤ E₂.card := Finset.card_le_card hmem.2
    have h_disj_S : Disjoint S₁ S₂ := h_disj.mono hmem.1 hmem.2
    have h_card_S : (S₁ ∪ S₂).card = S₁.card + S₂.card := Finset.card_union_of_disjoint h_disj_S
    have h_inter1 : (S₁ ∪ S₂) ∩ E₁ = S₁ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim id fun h2 => absurd haE (Finset.disjoint_right.mp h_disj (hmem.2 h2)),
             fun ha => ⟨Or.inl ha, hmem.1 ha⟩⟩
    have h_inter2 : (S₁ ∪ S₂) ∩ E₂ = S₂ := by
      ext a; simp only [Finset.mem_inter, Finset.mem_union]
      exact ⟨fun ⟨ha, haE⟩ => ha.elim (fun h1 => absurd haE (Finset.disjoint_left.mp h_disj (hmem.1 h1))) id,
             fun ha => ⟨Or.inr ha, hmem.2 ha⟩⟩
    have h_sub_card : H.edgeFinset.card - (S₁ ∪ S₂).card =
        (E₁.card - S₁.card) + (E₂.card - S₂.card) := by
      omega
    have h_reach_S :
        (SimpleGraph.fromEdgeSet ((S₁ ∪ S₂ : Finset (Sym2 W)) : Set (Sym2 W))).Reachable x y ↔
        (SimpleGraph.fromEdgeSet (S₁ : Set (Sym2 W))).Reachable x w ∧
        (SimpleGraph.fromEdgeSet (S₂ : Set (Sym2 W))).Reachable w y := by
      have h_sub : S₁ ∪ S₂ ⊆ H.edgeFinset := by
        have h0 : S₁ ∪ S₂ ⊆ E₁ ∪ E₂ :=
          Finset.union_subset (hmem.1.trans Finset.subset_union_left)
            (hmem.2.trans Finset.subset_union_right)
        rw [h_union] at h0
        convert h0
      have h0 := h_reach (S₁ ∪ S₂) h_sub
      convert h0 using 2
      · exact iff_of_eq (congrArg (fun T : Set (Sym2 W) =>
          (SimpleGraph.fromEdgeSet T).Reachable x w) (by ext a; simp; exact ⟨fun ha => ⟨Or.inl ha, hmem.1 ha⟩, fun ⟨ha, haE⟩ => ha.elim id fun h2 => absurd haE (Finset.disjoint_right.mp h_disj (hmem.2 h2))⟩))
      · exact iff_of_eq (congrArg (fun T : Set (Sym2 W) =>
          (SimpleGraph.fromEdgeSet T).Reachable w y) (by ext a; simp; exact ⟨fun ha => ⟨Or.inr ha, hmem.2 ha⟩, fun ⟨ha, haE⟩ => ha.elim (fun h1 => absurd haE (Finset.disjoint_left.mp h_disj (hmem.1 h1))) id⟩))
    dsimp only
    split_ifs with h1 h2 h3
    · have h_sub_card' :
          (@SimpleGraph.edgeFinset W H
            (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
              fun a b => Classical.propDecidable (H.Adj a b))).card - (S₁ ∪ S₂).card =
          (E₁.card - S₁.card) + (E₂.card - S₂.card) := by
        convert h_sub_card
      rw [h_sub_card', h_card_S, pow_add, pow_add]
      ring
    · exact absurd (h_reach_S.mpr ⟨h1, h2⟩) h3
    · exact absurd (h_reach_S.mp ‹_›).2 h2
    · simp
    · exact absurd (h_reach_S.mp ‹_›).1 h1
    · simp
    · exact absurd (h_reach_S.mp ‹_›).1 h1
    · simp

private lemma reachable_cut_vertex_aux {W : Type*}
    (A B : Set W) (w : W) (E₁ E₂ S : Set (Sym2 W))
    (h_inter : A ∩ B ⊆ {w})
    (h_E1 : ∀ e ∈ E₁, ∀ u ∈ e, u ∈ A)
    (h_E2 : ∀ e ∈ E₂, ∀ u ∈ e, u ∈ B)
    (hS : S ⊆ E₁ ∪ E₂) :
    ∀ {z y : W}, (SimpleGraph.fromEdgeSet S).Walk z y → y ∈ B →
      (z ∈ A → (SimpleGraph.fromEdgeSet (S ∩ E₁)).Reachable z w ∧
        (SimpleGraph.fromEdgeSet (S ∩ E₂)).Reachable w y) ∧
      (z ∈ B → (SimpleGraph.fromEdgeSet (S ∩ E₂)).Reachable z y) := by
  intro z y q
  induction q with
  | nil =>
    intro hy
    constructor
    · intro hzA
      have hzw : _ = w := Set.mem_singleton_iff.mp (h_inter ⟨hzA, hy⟩)
      rw [hzw]
      exact ⟨SimpleGraph.Reachable.refl _, SimpleGraph.Reachable.refl _⟩
    · intro _
      exact SimpleGraph.Reachable.refl _
  | @cons u v y' hadj q' ih =>
    intro hy
    have huv_mem : s(u, v) ∈ S := hadj.1
    have hne : u ≠ v := hadj.2
    rcases hS huv_mem with h1 | h2
    · have huA : u ∈ A := h_E1 s(u, v) h1 u (by simp)
      have hvA : v ∈ A := h_E1 s(u, v) h1 v (by simp)
      have hadj1 : (SimpleGraph.fromEdgeSet (S ∩ E₁)).Adj u v := ⟨⟨huv_mem, h1⟩, hne⟩
      obtain ⟨ihA, _⟩ := ih hy
      obtain ⟨hvw, hwy⟩ := ihA hvA
      constructor
      · intro _
        exact ⟨SimpleGraph.Reachable.trans ⟨SimpleGraph.Walk.cons hadj1 .nil⟩ hvw, hwy⟩
      · intro huB
        have huw : u = w := Set.mem_singleton_iff.mp (h_inter ⟨huA, huB⟩)
        subst huw
        exact hwy
    · have huB : u ∈ B := h_E2 s(u, v) h2 u (by simp)
      have hvB : v ∈ B := h_E2 s(u, v) h2 v (by simp)
      have hadj2 : (SimpleGraph.fromEdgeSet (S ∩ E₂)).Adj u v := ⟨⟨huv_mem, h2⟩, hne⟩
      obtain ⟨_, ihB⟩ := ih hy
      have hvy := ihB hvB
      have huy : (SimpleGraph.fromEdgeSet (S ∩ E₂)).Reachable u y' :=
        SimpleGraph.Reachable.trans ⟨SimpleGraph.Walk.cons hadj2 .nil⟩ hvy
      constructor
      · intro huA
        have huw : u = w := Set.mem_singleton_iff.mp (h_inter ⟨huA, huB⟩)
        subst huw
        exact ⟨SimpleGraph.Reachable.refl _, huy⟩
      · intro _
        exact huy

/-- **Walk-splitting at a cut vertex:** if `A ∩ B ⊆ {w}`, every edge in `E₁` has both
endpoints in `A`, every edge in `E₂` has both endpoints in `B`, `S ⊆ E₁ ∪ E₂`, `x ∈ A`,
and `y ∈ B`, then `x` reaches `y` in `fromEdgeSet S` iff `x` reaches `w` in `S ∩ E₁`
and `w` reaches `y` in `S ∩ E₂`. -/
theorem reachable_cut_vertex_iff {W : Type*}
    (A B : Set W) (w x y : W) (E₁ E₂ S : Set (Sym2 W))
    (h_inter : A ∩ B ⊆ {w})
    (h_E1 : ∀ e ∈ E₁, ∀ u ∈ e, u ∈ A)
    (h_E2 : ∀ e ∈ E₂, ∀ u ∈ e, u ∈ B)
    (hS : S ⊆ E₁ ∪ E₂)
    (hx : x ∈ A) (hy : y ∈ B) :
    (SimpleGraph.fromEdgeSet S).Reachable x y ↔
      (SimpleGraph.fromEdgeSet (S ∩ E₁)).Reachable x w ∧
      (SimpleGraph.fromEdgeSet (S ∩ E₂)).Reachable w y := by
  constructor
  · rintro ⟨p⟩
    exact (reachable_cut_vertex_aux A B w E₁ E₂ S h_inter h_E1 h_E2 hS p hy).1 hx
  · rintro ⟨hxw, hwy⟩
    have h1 : (SimpleGraph.fromEdgeSet S).Reachable x w :=
      hxw.mono (SimpleGraph.fromEdgeSet_mono Set.inter_subset_left)
    have h2 : (SimpleGraph.fromEdgeSet S).Reachable w y :=
      hwy.mono (SimpleGraph.fromEdgeSet_mono Set.inter_subset_left)
    exact h1.trans h2

/-- **Cut-vertex factorisation for `connProb`:** if `H.edgeFinset` splits as a
disjoint union `E₁ ⊔ E₂` with `E₁` supported on `A`, `E₂` supported on `B`,
`A ∩ B ⊆ {w}`, `x ∈ A`, and `y ∈ B`, then
`connProb H p x y = connProb (fromEdgeSet E₁) p x w * connProb (fromEdgeSet E₂) p w y`. -/
theorem connProb_cut_vertex {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj]
    (A B : Set W) (w x y : W) (E₁ E₂ : Finset (Sym2 W))
    (h_disj : Disjoint E₁ E₂)
    (h_union : E₁ ∪ E₂ = H.edgeFinset)
    (h_inter : A ∩ B ⊆ {w})
    (h_E1 : ∀ e ∈ E₁, ∀ u ∈ e, u ∈ A)
    (h_E2 : ∀ e ∈ E₂, ∀ u ∈ e, u ∈ B)
    (hx : x ∈ A) (hy : y ∈ B) (p : ℝ) :
    let H₁ := SimpleGraph.fromEdgeSet (E₁ : Set (Sym2 W))
    let H₂ := SimpleGraph.fromEdgeSet (E₂ : Set (Sym2 W))
    letI := Classical.propDecidable
    connProb H p x y = connProb H₁ p x w * connProb H₂ p w y := by
  intro H₁ H₂
  have h_fact := connProb_factor_of_disjoint_edges H p x w y E₁ E₂ h_disj h_union (fun S hS => by
    have hS' : (S : Set (Sym2 W)) ⊆ (E₁ : Set (Sym2 W)) ∪ (E₂ : Set (Sym2 W)) := by
      intro e he
      have he' : e ∈ E₁ ∪ E₂ := h_union ▸ hS he
      simpa [Finset.mem_union] using he'
    simpa only [Finset.coe_inter] using
      reachable_cut_vertex_iff A B w x y (E₁ : Set (Sym2 W)) (E₂ : Set (Sym2 W))
        (S : Set (Sym2 W)) h_inter h_E1 h_E2 hS' hx hy)
  have h_E1_edge : ∀ e ∈ E₁, ¬e.IsDiag := by
    intro e he
    have heH : e ∈ H.edgeFinset := h_union ▸ Finset.mem_union_left E₂ he
    exact H.not_isDiag_of_mem_edgeSet (H.mem_edgeFinset.mp heH)
  have h_E2_edge : ∀ e ∈ E₂, ¬e.IsDiag := by
    intro e he
    have heH : e ∈ H.edgeFinset := h_union ▸ Finset.mem_union_right E₁ he
    exact H.not_isDiag_of_mem_edgeSet (H.mem_edgeFinset.mp heH)
  have h_ef1 : @SimpleGraph.edgeFinset W H₁
      (@SimpleGraph.fintypeEdgeSet W H₁ Sym2.instFintype
        fun a b => Classical.propDecidable (H₁.Adj a b)) = E₁ := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, H₁, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun ⟨he, _⟩ => he, fun he => ⟨he, h_E1_edge e he⟩⟩
  have h_ef2 : @SimpleGraph.edgeFinset W H₂
      (@SimpleGraph.fintypeEdgeSet W H₂ Sym2.instFintype
        fun a b => Classical.propDecidable (H₂.Adj a b)) = E₂ := by
    ext e
    simp only [SimpleGraph.mem_edgeFinset, H₂, SimpleGraph.edgeSet_fromEdgeSet,
      Set.mem_sdiff, Finset.mem_coe]
    exact ⟨fun ⟨he, _⟩ => he, fun he => ⟨he, h_E2_edge e he⟩⟩
  rw [h_fact]
  unfold connProb
  simp only [h_ef1, h_ef2]
  congr 1 <;> refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring

/-- **Edge-deletion / conditioning identity for `connProb`:** for any edge `e ∈ H.edgeFinset`,
`connProb H p x y` splits into `p` times the conditional probability given `e` is open
plus `(1 - p)` times `connProb (H.deleteEdges {e}) p x y`. -/
theorem connProb_split_edge {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℝ) (x y : W)
    (e : Sym2 W) (he : e ∈ H.edgeFinset) :
    letI := Classical.propDecidable
    connProb H p x y =
      p * (∑ S ∈ (H.edgeFinset.erase e).powerset,
        (if (SimpleGraph.fromEdgeSet (insert e (S : Set (Sym2 W)))).Reachable x y then (1 : ℝ) else 0) *
          p ^ S.card * (1 - p) ^ ((H.edgeFinset.erase e).card - S.card)) +
      (1 - p) * connProb (H.deleteEdges {e}) p x y := by
  unfold connProb
  let _ := Classical.propDecidable
  have he' : e ∈ @SimpleGraph.edgeFinset W H
      (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
        fun a b => Classical.propDecidable (H.Adj a b)) := by
    convert he
  have h_ef_del : @SimpleGraph.edgeFinset W (H.deleteEdges {e})
      (@SimpleGraph.fintypeEdgeSet W (H.deleteEdges {e}) Sym2.instFintype
        fun a b => Classical.propDecidable ((H.deleteEdges {e}).Adj a b)) =
      (@SimpleGraph.edgeFinset W H
        (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
          fun a b => Classical.propDecidable (H.Adj a b))).erase e := by
    ext e'
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges,
      Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_erase, ne_eq]
    tauto
  rw [h_ef_del]
  have h_card : (@SimpleGraph.edgeFinset W H
      (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
        fun a b => Classical.propDecidable (H.Adj a b))).card =
      ((@SimpleGraph.edgeFinset W H
        (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
          fun a b => Classical.propDecidable (H.Adj a b))).erase e).card + 1 :=
    (Finset.card_erase_add_one he').symm
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun S => e ∈ S)]
  congr 1
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun S _ => insert e S) ?_ ?_ ?_ ?_
    · intro S hS
      rw [Finset.mem_powerset] at hS
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset he' (hS.trans (Finset.erase_subset _ _)), Finset.mem_insert_self e S⟩
    · intro S₁ h₁ S₂ h₂ heq
      rw [Finset.mem_powerset] at h₁ h₂
      have h1_not : e ∉ S₁ := fun h => (Finset.mem_erase.mp (h₁ h)).1 rfl
      have h2_not : e ∉ S₂ := fun h => (Finset.mem_erase.mp (h₂ h)).1 rfl
      have h_er := congrArg (fun T => Finset.erase T e) heq
      simpa [Finset.erase_insert h1_not, Finset.erase_insert h2_not] using h_er
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      refine ⟨S.erase e, Finset.mem_powerset.mpr (Finset.erase_subset_erase e hS.1),
        Finset.insert_erase hS.2⟩
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have h_not : e ∉ S := fun h => (Finset.mem_erase.mp (hS h)).1 rfl
      have h_le : S.card ≤ ((@SimpleGraph.edgeFinset W H
          (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
            fun a b => Classical.propDecidable (H.Adj a b))).erase e).card := Finset.card_le_card hS
      have h_ins_card : (insert e S).card = S.card + 1 := Finset.card_insert_of_notMem h_not
      have h_sub_card : (@SimpleGraph.edgeFinset W H
          (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
            fun a b => Classical.propDecidable (H.Adj a b))).card - (insert e S).card =
          ((@SimpleGraph.edgeFinset W H
            (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
              fun a b => Classical.propDecidable (H.Adj a b))).erase e).card - S.card := by
        rw [h_card, h_ins_card, Nat.add_sub_add_right]
      rw [Finset.coe_insert, h_sub_card, h_ins_card]
      split_ifs <;> ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr ?_ ?_
    · ext S
      simp only [Finset.mem_filter, Finset.mem_powerset]
      constructor
      · rintro ⟨hS, heS⟩
        exact Finset.subset_erase.mpr ⟨hS, heS⟩
      · intro hS
        exact ⟨hS.trans (Finset.erase_subset _ _), fun h => (Finset.mem_erase.mp (hS h)).1 rfl⟩
    · intro S hS
      rw [Finset.mem_powerset] at hS
      have h_le : S.card ≤ ((@SimpleGraph.edgeFinset W H
          (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
            fun a b => Classical.propDecidable (H.Adj a b))).erase e).card := Finset.card_le_card hS
      have h_sub_card : (@SimpleGraph.edgeFinset W H
          (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
            fun a b => Classical.propDecidable (H.Adj a b))).card - S.card =
          (((@SimpleGraph.edgeFinset W H
            (@SimpleGraph.fintypeEdgeSet W H Sym2.instFintype
              fun a b => Classical.propDecidable (H.Adj a b))).erase e).card - S.card) + 1 := by
        rw [h_card, Nat.sub_add_comm h_le]
      rw [h_sub_card, pow_succ]
      split_ifs <;> ring

/-- Contraction map identifying `v` with `u` on `W`. -/
def contractMap {W : Type*} [DecidableEq W] (u v : W) (w : W) : W :=
  if w = v then u else w

@[simp]
theorem contractMap_self {W : Type*} [DecidableEq W] (u v : W) :
    contractMap u v v = u := by
  simp [contractMap]

@[simp]
theorem contractMap_left {W : Type*} [DecidableEq W] (u v : W) :
    contractMap u v u = u := by
  simp [contractMap]

/-- **Edge contraction reachability:** with `s(u, v)` forced open, `x` reaches `y` in
`fromEdgeSet (insert s(u, v) S)` iff `contractMap u v x` reaches `contractMap u v y`
in `fromEdgeSet (Sym2.map (contractMap u v) '' S)`. -/
theorem reachable_insert_edge_iff_contract {W : Type*} [DecidableEq W]
    (u v x y : W) (S : Set (Sym2 W)) :
    (SimpleGraph.fromEdgeSet (insert s(u, v) S)).Reachable x y ↔
      (SimpleGraph.fromEdgeSet (Sym2.map (contractMap u v) '' S)).Reachable
        (contractMap u v x) (contractMap u v y) := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b _ hadj _ ih =>
      have hadj_mem : s(a, b) ∈ insert s(u, v) S := hadj.1
      rcases hadj_mem with h_uv | h_S
      · have h_eq : contractMap u v a = contractMap u v b := by
          rcases Sym2.eq_iff.mp h_uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
        rw [h_eq]
        exact ih
      · by_cases h_ab : contractMap u v a = contractMap u v b
        · rw [h_ab]; exact ih
        · have hadj' : (SimpleGraph.fromEdgeSet (Sym2.map (contractMap u v) '' S)).Adj
              (contractMap u v a) (contractMap u v b) :=
            ⟨⟨s(a, b), h_S, rfl⟩, h_ab⟩
          exact SimpleGraph.Reachable.trans ⟨SimpleGraph.Walk.cons hadj' .nil⟩ ih
  · rintro ⟨p⟩
    have h_uv : (SimpleGraph.fromEdgeSet (insert s(u, v) S)).Reachable u v := by
      by_cases huv : u = v
      · subst huv; exact SimpleGraph.Reachable.refl _
      · exact ⟨SimpleGraph.Walk.cons ⟨Set.mem_insert _ _, huv⟩ .nil⟩
    have h_fiber : ∀ w : W,
        (SimpleGraph.fromEdgeSet (insert s(u, v) S)).Reachable w (contractMap u v w) := by
      intro w
      by_cases hw : w = v
      · subst hw; simpa using h_uv.symm
      · simp [contractMap, hw]
    have h_lift : ∀ {a b : W},
        (SimpleGraph.fromEdgeSet (Sym2.map (contractMap u v) '' S)).Walk a b →
        (SimpleGraph.fromEdgeSet (insert s(u, v) S)).Reachable a b := by
      intro a b q
      induction q with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a' b' _ hadj _ ih =>
        obtain ⟨e, heS, he_map⟩ := hadj.1
        induction e using Sym2.ind with
        | _ c d =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at he_map
          have hcd : (SimpleGraph.fromEdgeSet (insert s(u, v) S)).Reachable c d := by
            by_cases hcd_eq : c = d
            · subst hcd_eq; exact SimpleGraph.Reachable.refl _
            · exact ⟨SimpleGraph.Walk.cons ⟨Set.mem_insert_of_mem _ heS, hcd_eq⟩ .nil⟩
          have hab : (SimpleGraph.fromEdgeSet (insert s(u, v) S)).Reachable a' b' := by
            rcases he_map with ⟨hc, hd⟩ | ⟨hc, hd⟩
            · rw [← hc, ← hd]
              exact (h_fiber c).symm.trans (hcd.trans (h_fiber d))
            · rw [← hc, ← hd]
              exact (h_fiber d).symm.trans (hcd.symm.trans (h_fiber c))
          exact hab.trans ih
    exact (h_fiber x).trans ((h_lift p).trans (h_fiber y).symm)

end PostMillenniumProblems.Combinatorics
