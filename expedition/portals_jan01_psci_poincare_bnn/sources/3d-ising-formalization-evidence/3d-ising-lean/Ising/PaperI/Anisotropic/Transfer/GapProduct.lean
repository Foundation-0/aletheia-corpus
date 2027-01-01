import Ising.Shared.Foundations.Prelude

/-!
# The gap product of an oriented tree (audit entries TAp3, TAp4)

`manuscript/ising_obstructions_combined.tex`, l.2676-2720 (proof of Lemma
`aniso:tree-amplitude`), for an arbitrary finite tree `G` on a vertex type `V` (in the
manuscript: the comparison tree of the edge-events of an all-odd tree, `CombQATreeOrder.lean`)
with an orientation `arcs` of its edges. For an arc `a : e → e'` let `D_a` be the component of
the tail `e` after removing `a` (`combQA_tailSide`), and for weights `v_e` with `∏_e v_e = 1` let
`U_a = ∏_{e ∈ D_a} v_e` (`combQA_cutProd`).

* `combQA_gap_product` (TAp3, eq. `aniso:gap-product`): for positive real `v` with all
  `U_a < 1`, `Σ_T ∏_e v_e^{-T_e} = ∏_a U_a^{ε_a} / (1 - U_a)`, the sum over the integer time
  assignments `T` anchored at `T_{e₀} = 0` whose gaps satisfy `T_{e'} - T_e ≥ ε_a` on every arc.
* `combQA_cutProd_bijective` (TAp3, l.2698-2702): on the hyperplane `∏_e v_e = 1` the map
  `v ↦ (U_a)_a` is a bijection onto the positive families; in particular the domain
  `0 < U_a < 1` is non-empty (`combQA_gap_domain_nonempty`).
* `combQA_cut_identity` (TAp4, l.2711-2716): for a set `C` of vertices closed under passing to
  the tail of an arc (an order ideal of the orientation), `U_C = ∏_{e ∈ C} v_e` is the product
  of the `U_a` over the arcs leaving `C`; hence `0 < U_C < 1` on the domain
  (`combQA_cut_lt_one`).
* `combQA_block_grouping` (TAp4, l.2704-2720): grouping the time assignments by their ordered
  equal-time blocks. `combQA_blockSum` is the sum over the ordered partitions `(B₁, …, B_s)`
  compatible with the arcs (the tail of an arc is in an earlier block than the head, or in the
  same block if `ε_a = 0`) of `∏_{i < s} U_{C_i} / (1 - U_{C_i})`, `C_i = B₁ ∪ ⋯ ∪ B_i`; it
  equals `∏_a U_a^{ε_a} / (1 - U_a)` as a rational function on `∏_e v_e = 1`, over any field.

The library proves the product formula for the tree amplitudes by induction over cherries
(`combA_chainSum_vertWeight`, `CombAnisoAuxTree.lean`), without time assignments.

## Proofs

* The cut sets enter through two facts: the two ends of an edge other than the edge of `a` lie
  on the same side of `a` (`combQA_gap_tailSide_adj`), and the head of `a` is not in `D_a`
  (`combQA_gap_head_notMem`, every edge of a tree is a bridge). Hence the potential
  `S(z) = Σ_{a : z ∈ D_a} c_a` of a family `c` on the arcs drops by `c_a` along `a`
  (`combQA_gap_potential`), and `∏_a U_a^{c_a} = ∏_z v_z^{h_z}` whenever `h` drops by `c_a`
  along every arc (`combQA_gap_cutProd_zpow`). This gives the cut identity, the inverse of
  `v ↦ (U_a)_a`, the gap coordinates of the time assignments and the summand of the gap
  product; the sum itself is a finite product of geometric series (`combQA_gap_hasSum_pi`).
* The block grouping is an identity over any field. The tree is built from one vertex by
  attaching leaves (`combQA_gap_IsOTree`, `combQA_gap_isOTree_of_tree`), and the block sums
  are followed through one attachment by induction on the order ideals: for a leaf `ℓ` that is
  the tail of its arc in `combQA_gap_tailLeaf_aux`, for a leaf that is the head in
  `combQA_gap_headLeaf_aux`; `combQA_gap_blockSum_otree` is the resulting induction.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `arcs` is an orientation of the graph `G`: every edge carries exactly one arc. -/
def combQA_IsOrientation (G : SimpleGraph V) (arcs : Finset (V × V)) : Prop :=
  (∀ x y, G.Adj x y ↔ (x, y) ∈ arcs ∨ (y, x) ∈ arcs) ∧ ∀ x y, (x, y) ∈ arcs → (y, x) ∉ arcs

open Classical in
/-- `D_a`: the component of the tail of the arc `a` in the graph with the edge of `a`
removed. -/
noncomputable def combQA_tailSide (G : SimpleGraph V) (a : V × V) : Finset V :=
  Finset.univ.filter fun z ↦ (G.deleteEdges {s(a.1, a.2)}).Reachable a.1 z

/-- The cut product `U_a = ∏_{e ∈ D_a} v_e`. -/
noncomputable def combQA_cutProd {K : Type*} [CommMonoid K] (G : SimpleGraph V) (v : V → K)
    (a : V × V) : K := ∏ z ∈ combQA_tailSide G a, v z

/-- Membership in the tail side `D_a`, unfolded. -/
theorem combQA_gap_mem_tailSide (G : SimpleGraph V) (a : V × V) (z : V) :
    z ∈ combQA_tailSide G a ↔ (G.deleteEdges {s(a.1, a.2)}).Reachable a.1 z := by
  simp [combQA_tailSide]

/-- (F1) The two ends of an edge of `G` other than the edge of `a` lie on the same side of
`a`. -/
theorem combQA_gap_tailSide_adj (G : SimpleGraph V) (a : V × V) {z w : V} (hzw : G.Adj z w)
    (hne : s(z, w) ≠ s(a.1, a.2)) :
    z ∈ combQA_tailSide G a ↔ w ∈ combQA_tailSide G a := by
  have hadj : (G.deleteEdges {s(a.1, a.2)}).Adj z w := by
    rw [SimpleGraph.deleteEdges_adj]
    exact ⟨hzw, hne⟩
  rw [combQA_gap_mem_tailSide, combQA_gap_mem_tailSide]
  exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩

/-- (F2a) The tail of `a` lies in `D_a`. -/
theorem combQA_gap_tail_mem (G : SimpleGraph V) (a : V × V) : a.1 ∈ combQA_tailSide G a := by
  rw [combQA_gap_mem_tailSide]

/-- (F2b) In a tree every edge is a bridge: the head of `a` does not lie in `D_a`. -/
theorem combQA_gap_head_notMem (G : SimpleGraph V) (hG : G.IsTree) {a : V × V}
    (ha : G.Adj a.1 a.2) : a.2 ∉ combQA_tailSide G a := by
  have hb : G.IsBridge s(a.1, a.2) :=
    SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic ha
  rw [combQA_gap_mem_tailSide]
  exact SimpleGraph.isBridge_iff.mp hb

omit [Fintype V] [DecidableEq V] in
/-- A function on the vertices of a connected graph that takes equal values at the two ends of
every edge is constant. -/
theorem combQA_gap_const_of_adj {α : Type*} (G : SimpleGraph V) (hG : G.Connected) (f : V → α)
    (h : ∀ z w, G.Adj z w → f z = f w) (z w : V) : f z = f w := by
  obtain ⟨p⟩ := hG.preconnected z w
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- For two arcs `a`, `b` of an oriented tree, the tail of `b` lies in `D_a` exactly when
`b = a` or the head of `b` lies in `D_a`. -/
theorem combQA_gap_fst_mem_iff (G : SimpleGraph V) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) {a b : V × V} (ha : a ∈ arcs) (hb : b ∈ arcs) :
    b.1 ∈ combQA_tailSide G a ↔ b = a ∨ b.2 ∈ combQA_tailSide G a := by
  by_cases hba : b = a
  · subst hba
    simp [combQA_gap_tail_mem]
  · have hne : s(b.1, b.2) ≠ s(a.1, a.2) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hba (Prod.ext h1 h2)
      · refine ho.2 a.1 a.2 ha ?_
        rw [← h1, ← h2]
        exact hb
    rw [combQA_gap_tailSide_adj G a ((ho.1 b.1 b.2).mpr (Or.inl hb)) hne]
    simp [hba]

/-- The head of an arc `a` of an oriented tree does not lie in `D_a`. -/
theorem combQA_gap_snd_notMem (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) {a : V × V} (ha : a ∈ arcs) :
    a.2 ∉ combQA_tailSide G a :=
  combQA_gap_head_notMem G hG ((ho.1 a.1 a.2).mpr (Or.inl ha))

/-- The arcs `b` whose tail side contains the tail of `a` are `a` and the arcs whose tail side
contains the head of `a`. -/
theorem combQA_gap_filter_tail (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) {a : V × V} (ha : a ∈ arcs) :
    arcs.filter (fun b ↦ a.1 ∈ combQA_tailSide G b) =
        insert a (arcs.filter (fun b ↦ a.2 ∈ combQA_tailSide G b)) ∧
      a ∉ arcs.filter (fun b ↦ a.2 ∈ combQA_tailSide G b) := by
  refine ⟨?_, ?_⟩
  · ext b
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hb, h⟩
      rcases (combQA_gap_fst_mem_iff G arcs ho hb ha).mp h with h1 | h1
      · exact Or.inl h1.symm
      · exact Or.inr ⟨hb, h1⟩
    · rintro (rfl | ⟨hb, h⟩)
      · exact ⟨ha, combQA_gap_tail_mem G b⟩
      · exact ⟨hb, (combQA_gap_fst_mem_iff G arcs ho hb ha).mpr (Or.inr h)⟩
  · simp [combQA_gap_snd_notMem G hG arcs ho ha]

/-- The arcs with tail in `D_a` are `a` and the arcs with head in `D_a`. -/
theorem combQA_gap_filter_fst (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) {a : V × V} (ha : a ∈ arcs) :
    arcs.filter (fun b ↦ b.1 ∈ combQA_tailSide G a) =
        insert a (arcs.filter (fun b ↦ b.2 ∈ combQA_tailSide G a)) ∧
      a ∉ arcs.filter (fun b ↦ b.2 ∈ combQA_tailSide G a) := by
  refine ⟨?_, ?_⟩
  · ext b
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hb, h⟩
      rcases (combQA_gap_fst_mem_iff G arcs ho ha hb).mp h with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨hb, h1⟩
    · rintro (rfl | ⟨hb, h⟩)
      · exact ⟨ha, combQA_gap_tail_mem G b⟩
      · exact ⟨hb, (combQA_gap_fst_mem_iff G arcs ho ha hb).mpr (Or.inr h)⟩
  · simp [combQA_gap_snd_notMem G hG arcs ho ha]

/-- The potential of a family `c` on the arcs: `S(z) = Σ_{a : z ∈ D_a} c_a` drops by exactly
`c_a` along the arc `a`. -/
theorem combQA_gap_potential (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) (c : V × V → ℤ) {a : V × V} (ha : a ∈ arcs) :
    ∑ b ∈ arcs.filter (fun b ↦ a.1 ∈ combQA_tailSide G b), c b =
      c a + ∑ b ∈ arcs.filter (fun b ↦ a.2 ∈ combQA_tailSide G b), c b := by
  obtain ⟨h1, h2⟩ := combQA_gap_filter_tail G hG arcs ho ha
  rw [h1, Finset.sum_insert h2]

/-- If `h` drops by `c_a` along every arc `a`, then `S - h` is constant, `S` the potential of
`c`. -/
theorem combQA_gap_potential_const (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) (c : V × V → ℤ) (h : V → ℤ)
    (hc : ∀ a ∈ arcs, h a.1 - h a.2 = c a) (z w : V) :
    (∑ b ∈ arcs.filter (fun b ↦ z ∈ combQA_tailSide G b), c b) - h z =
      (∑ b ∈ arcs.filter (fun b ↦ w ∈ combQA_tailSide G b), c b) - h w := by
  refine combQA_gap_const_of_adj G hG.connected
    (fun t ↦ (∑ b ∈ arcs.filter (fun b ↦ t ∈ combQA_tailSide G b), c b) - h t) ?_ z w
  intro x y hxy
  rcases (ho.1 x y).mp hxy with hxy | hxy
  · have h1 := combQA_gap_potential G hG arcs ho c hxy
    have h2 := hc _ hxy
    simp only at h1 h2 ⊢
    linarith
  · have h1 := combQA_gap_potential G hG arcs ho c hxy
    have h2 := hc _ hxy
    simp only at h1 h2 ⊢
    linarith

omit [DecidableEq V] in
/-- An edge of a connected graph leaves every proper non-empty set of vertices. -/
theorem combQA_gap_exists_boundary (G : SimpleGraph V) (hG : G.Connected) (C : Finset V)
    (hne : C.Nonempty) (hC1 : C ≠ Finset.univ) : ∃ z w, G.Adj z w ∧ z ∈ C ∧ w ∉ C := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ := hne
  have hall : ∀ z, (z ∈ C) = (x ∈ C) := by
    refine fun z ↦ combQA_gap_const_of_adj G hG (fun t ↦ t ∈ C) ?_ z x
    intro z w hzw
    exact propext ⟨fun h ↦ hcon z w hzw h, fun h ↦ hcon w z hzw.symm h⟩
  exact hC1 (Finset.eq_univ_iff_forall.mpr fun z ↦ by rw [hall z]; exact hx)

/-- **TAp4** (l.2711-2715), the cut identity. If `∏_e v_e = 1` and `C` is an order ideal of the
orientation (it contains the tail of every arc whose head it contains), then
`U_C = ∏_{e ∈ C} v_e = ∏_{a leaves C} U_a`. -/
theorem combQA_cut_identity {K : Type*} [CommMonoid K] (G : SimpleGraph V) (hG : G.IsTree)
    (arcs : Finset (V × V)) (ho : combQA_IsOrientation G arcs) (v : V → K)
    (hprod : ∏ e, v e = 1) (C : Finset V) (hC : ∀ a ∈ arcs, a.2 ∈ C → a.1 ∈ C) :
    ∏ e ∈ C, v e = ∏ a ∈ arcs.filter (fun a ↦ a.1 ∈ C ∧ a.2 ∉ C), combQA_cutProd G v a := by
  by_cases hC1 : C = Finset.univ
  · subst hC1
    simp [hprod]
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∉ C := by
    by_contra hcon
    push Not at hcon
    exact hC1 (Finset.eq_univ_iff_forall.mpr hcon)
  set L := arcs.filter (fun a ↦ a.1 ∈ C ∧ a.2 ∉ C) with hL
  set N : V → ℕ := fun z ↦ (L.filter (fun a ↦ z ∈ combQA_tailSide G a)).card with hN
  -- the exponent of `v z`
  have hNz : ∀ z, N z = N z₀ + if z ∈ C then 1 else 0 := by
    intro z
    have key := combQA_gap_potential_const G hG arcs ho
      (fun a ↦ if a.1 ∈ C ∧ a.2 ∉ C then 1 else 0) (fun t ↦ if t ∈ C then 1 else 0) ?_ z z₀
    · have hcard : ∀ t, (N t : ℤ) = ∑ b ∈ arcs.filter (fun b ↦ t ∈ combQA_tailSide G b),
          (if b.1 ∈ C ∧ b.2 ∉ C then 1 else 0 : ℤ) := by
        intro t
        rw [hN, hL]
        simp only
        rw [Finset.filter_comm, Finset.card_filter]
        push_cast
        rfl
      rw [← hcard, ← hcard] at key
      simp only [hz₀, ↓reduceIte, sub_zero] at key
      by_cases hz : z ∈ C
      · simp only [hz, ↓reduceIte] at key ⊢
        omega
      · simp only [hz, ↓reduceIte] at key ⊢
        omega
    · intro a ha
      by_cases h2 : a.2 ∈ C
      · simp [h2, hC a ha h2]
      · by_cases h1 : a.1 ∈ C <;> simp [h1, h2]
  calc ∏ e ∈ C, v e
      = (∏ z, v z) ^ N z₀ * ∏ z, v z ^ (if z ∈ C then 1 else 0) := by
        rw [hprod, one_pow, one_mul]
        simp [pow_ite, Finset.prod_ite_mem]
    _ = ∏ z, v z ^ N z := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun z _ ↦ by rw [hNz z, pow_add]
    _ = ∏ z, ∏ a ∈ L, (if z ∈ combQA_tailSide G a then v z else 1) := by
        refine Finset.prod_congr rfl fun z _ ↦ ?_
        rw [← Finset.prod_filter, Finset.prod_const]
    _ = ∏ a ∈ L, ∏ z, (if z ∈ combQA_tailSide G a then v z else 1) := Finset.prod_comm
    _ = ∏ a ∈ L, combQA_cutProd G v a := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter, combQA_cutProd]

/-- **TAp4** (l.2716): on the domain `0 < U_a < 1`, every proper non-empty order ideal `C` has
`0 < U_C < 1`. -/
theorem combQA_cut_lt_one (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) (v : V → ℝ) (hv : ∀ e, 0 < v e) (hprod : ∏ e, v e = 1)
    (hU : ∀ a ∈ arcs, combQA_cutProd G v a < 1) (C : Finset V) (hne : C.Nonempty)
    (hC1 : C ≠ Finset.univ) (hC : ∀ a ∈ arcs, a.2 ∈ C → a.1 ∈ C) :
    0 < ∏ e ∈ C, v e ∧ ∏ e ∈ C, v e < 1 := by
  refine ⟨Finset.prod_pos fun e _ ↦ hv e, ?_⟩
  rw [combQA_cut_identity G hG arcs ho v hprod C hC]
  obtain ⟨z, w, hzw, hz, hw⟩ := combQA_gap_exists_boundary G hG.connected C hne hC1
  have harc : (z, w) ∈ arcs := by
    rcases (ho.1 z w).mp hzw with h | h
    · exact h
    · exact absurd (hC _ h hz) hw
  have hpos : ∀ a, 0 < combQA_cutProd G v a := fun a ↦ Finset.prod_pos fun e _ ↦ hv e
  have hmem : (z, w) ∈ arcs.filter (fun a ↦ a.1 ∈ C ∧ a.2 ∉ C) := by
    simp [harc, hz, hw]
  rw [← Finset.mul_prod_erase _ _ hmem]
  have hle : ∏ a ∈ (arcs.filter (fun a ↦ a.1 ∈ C ∧ a.2 ∉ C)).erase (z, w),
      combQA_cutProd G v a ≤ 1 :=
    Finset.prod_le_one₀ (fun a _ ↦ (hpos a).le)
      fun a ha ↦ (hU a (Finset.mem_filter.mp (Finset.mem_erase.mp ha).2).1).le
  calc combQA_cutProd G v (z, w) * _ ≤ combQA_cutProd G v (z, w) * 1 :=
        mul_le_mul_of_nonneg_left hle (hpos _).le
    _ < 1 := by rw [mul_one]; exact hU _ harc

/-- `∏_{a ∈ s} x^{c_a} = x^{Σ_{a ∈ s} c_a}` for a nonzero `x` of a field. -/
theorem combQA_gap_prod_zpow_sum {K ι : Type*} [Field K] (x : K) (hx : x ≠ 0) (s : Finset ι)
    (c : ι → ℤ) : ∏ a ∈ s, x ^ c a = x ^ ∑ a ∈ s, c a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

/-- The exponent count over a field: if `∏_e v_e = 1` and `h` drops by `c_a` along every arc
`a`, then `∏_a U_a^{c_a} = ∏_z v_z^{h_z}`. -/
theorem combQA_gap_cutProd_zpow {K : Type*} [Field K] (G : SimpleGraph V) (hG : G.IsTree)
    (arcs : Finset (V × V)) (ho : combQA_IsOrientation G arcs) (v : V → K) (hv : ∀ e, v e ≠ 0)
    (hprod : ∏ e, v e = 1) (c : V × V → ℤ) (h : V → ℤ) (hc : ∀ a ∈ arcs, h a.1 - h a.2 = c a) :
    ∏ a ∈ arcs, combQA_cutProd G v a ^ c a = ∏ z, v z ^ h z := by
  obtain ⟨z₀⟩ := hG.connected.nonempty
  set S : V → ℤ := fun z ↦ ∑ b ∈ arcs.filter (fun b ↦ z ∈ combQA_tailSide G b), c b with hS
  have hSz : ∀ z, S z = (S z₀ - h z₀) + h z := by
    intro z
    have := combQA_gap_potential_const G hG arcs ho c h hc z z₀
    simp only [hS]
    linarith
  calc ∏ a ∈ arcs, combQA_cutProd G v a ^ c a
      = ∏ a ∈ arcs, ∏ z, (if z ∈ combQA_tailSide G a then v z ^ c a else 1) := by
        refine Finset.prod_congr rfl fun a _ ↦ ?_
        rw [Finset.prod_ite_mem, Finset.univ_inter, combQA_cutProd, Finset.prod_zpow]
    _ = ∏ z, ∏ a ∈ arcs, (if z ∈ combQA_tailSide G a then v z ^ c a else 1) := Finset.prod_comm
    _ = ∏ z, v z ^ S z := by
        refine Finset.prod_congr rfl fun z _ ↦ ?_
        rw [← Finset.prod_filter, hS]
        exact combQA_gap_prod_zpow_sum (v z) (hv z) _ c
    _ = (∏ z, v z) ^ (S z₀ - h z₀) * ∏ z, v z ^ h z := by
        rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun z _ ↦ by rw [hSz z, zpow_add₀ (hv z)]
    _ = ∏ z, v z ^ h z := by rw [hprod, one_zpow, one_mul]

omit [Fintype V] in
/-- A double product over the fibres of a map `p` on the arcs. -/
theorem combQA_gap_prod_fiber {M : Type*} [CommMonoid M] (arcs : Finset (V × V)) (D : Finset V)
    (u : V × V → M) (p : V × V → V) :
    ∏ z ∈ D, ∏ b ∈ arcs.filter (fun b ↦ p b = z), u b =
      ∏ b ∈ arcs.filter (fun b ↦ p b ∈ D), u b := by
  simp_rw [Finset.prod_filter]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  rw [Finset.prod_ite_eq]

/-- **TAp3** (l.2698-2702): leaf elimination on the tree shows that on `∏_e v_e = 1` the map
`v ↦ (U_a)_a` is invertible: every positive family `(u_a)` on the arcs is the family of cut
products of exactly one positive `v` with `∏_e v_e = 1`. -/
theorem combQA_cutProd_bijective (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) (u : V × V → ℝ) (hu : ∀ a ∈ arcs, 0 < u a) :
    ∃! v : V → ℝ, (∀ e, 0 < v e) ∧ ∏ e, v e = 1 ∧ ∀ a ∈ arcs, combQA_cutProd G v a = u a := by
  -- the weights are recovered from the cut products
  have hinj : ∀ v : V → ℝ, (∀ e, 0 < v e) → ∏ e, v e = 1 → ∀ z, v z =
      ∏ a ∈ arcs, combQA_cutProd G v a ^
        ((if a.1 = z then 1 else 0 : ℤ) - (if a.2 = z then 1 else 0)) := by
    intro v hv hprod z
    rw [combQA_gap_cutProd_zpow G hG arcs ho v (fun e ↦ (hv e).ne') hprod _
      (fun t ↦ if t = z then 1 else 0) (fun a _ ↦ rfl)]
    have hpow : ∀ t, v t ^ (if t = z then (1 : ℤ) else 0) = if t = z then v t else 1 :=
      fun t ↦ by split_ifs <;> simp
    simp only [hpow, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hex : ∃ v : V → ℝ, (∀ e, 0 < v e) ∧ ∏ e, v e = 1 ∧
      ∀ a ∈ arcs, combQA_cutProd G v a = u a := by
    refine ⟨fun z ↦ (∏ a ∈ arcs.filter (fun a ↦ a.1 = z), u a) /
      ∏ a ∈ arcs.filter (fun a ↦ a.2 = z), u a, ?_, ?_, ?_⟩
    · intro e
      exact div_pos (Finset.prod_pos fun a ha ↦ hu a (Finset.mem_filter.mp ha).1)
        (Finset.prod_pos fun a ha ↦ hu a (Finset.mem_filter.mp ha).1)
    · rw [Finset.prod_div_distrib, combQA_gap_prod_fiber, combQA_gap_prod_fiber]
      simp only [Finset.mem_univ, Finset.filter_true]
      exact div_self (Finset.prod_pos hu).ne'
    · intro a ha
      rw [combQA_cutProd, Finset.prod_div_distrib, combQA_gap_prod_fiber, combQA_gap_prod_fiber]
      obtain ⟨h1, h2⟩ := combQA_gap_filter_fst G hG arcs ho ha
      rw [h1, Finset.prod_insert h2]
      have hpos : 0 < ∏ b ∈ arcs.filter (fun b ↦ b.2 ∈ combQA_tailSide G a), u b :=
        Finset.prod_pos fun b hb ↦ hu b (Finset.mem_filter.mp hb).1
      field_simp
  obtain ⟨v, hv, hprod, hvU⟩ := hex
  refine ⟨v, ⟨hv, hprod, hvU⟩, ?_⟩
  rintro w ⟨hw, hwprod, hwU⟩
  funext z
  rw [hinj w hw hwprod z, hinj v hv hprod z]
  exact Finset.prod_congr rfl fun a ha ↦ by rw [hwU a ha, hvU a ha]

/-- **TAp3** (l.2698-2699): the domain `∏_e v_e = 1`, `0 < U_a < 1` is non-empty. -/
theorem combQA_gap_domain_nonempty (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) :
    ∃ v : V → ℝ, (∀ e, 0 < v e) ∧ ∏ e, v e = 1 ∧ ∀ a ∈ arcs, combQA_cutProd G v a < 1 := by
  obtain ⟨v, ⟨hv, hprod, hU⟩, -⟩ :=
    combQA_cutProd_bijective G hG arcs ho (fun _ ↦ 1 / 2) fun _ _ ↦ by norm_num
  exact ⟨v, hv, hprod, fun a ha ↦ by rw [hU a ha]; norm_num⟩

/-- The product of two convergent series with non-negative terms. -/
theorem combQA_gap_hasSum_mul {ι κ : Type*} (f : ι → ℝ) (g : κ → ℝ) {s t : ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j) (hs : HasSum f s) (ht : HasSum g t) :
    HasSum (fun x : ι × κ ↦ f x.1 * g x.2) (s * t) :=
  hs.mul ht (hs.summable.mul_of_nonneg ht.summable hf hg)

/-- A finite product of convergent series with non-negative terms, indexed by `Fin n`. -/
theorem combQA_gap_hasSum_pi_fin (n : ℕ) : ∀ (f : Fin n → ℕ → ℝ) (σ : Fin n → ℝ),
    (∀ i k, 0 ≤ f i k) → (∀ i, HasSum (f i) (σ i)) →
      HasSum (fun m : Fin n → ℕ ↦ ∏ i, f i (m i)) (∏ i, σ i) := by
  induction n with
  | zero =>
      intro f σ _ _
      have h := hasSum_unique (fun m : Fin 0 → ℕ ↦ ∏ i, f i (m i))
      simp only [Finset.univ_eq_empty, Finset.prod_empty] at h ⊢
      exact h
  | succ n ih =>
      intro f σ hf hs
      have ih2 := ih (fun i ↦ f i.succ) (fun i ↦ σ i.succ) (fun i k ↦ hf _ k) (fun i ↦ hs _)
      have h1 : ∀ m : Fin n → ℕ, 0 ≤ ∏ i : Fin n, f i.succ (m i) :=
        fun m ↦ Finset.prod_nonneg fun i _ ↦ hf _ _
      have hmul := combQA_gap_hasSum_mul (f 0)
        (fun m : Fin n → ℕ ↦ ∏ i : Fin n, f i.succ (m i)) (fun k ↦ hf 0 k) h1 (hs 0) ih2
      have h2 := (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)).symm.hasSum_iff.mpr hmul
      rw [Fin.prod_univ_succ]
      have hfun : (fun m : Fin (n + 1) → ℕ ↦ ∏ i, f i (m i)) =
          (fun x : ℕ × (Fin n → ℕ) ↦ f 0 x.1 * ∏ i : Fin n, f i.succ (x.2 i)) ∘
            (Fin.consEquiv (fun _ : Fin (n + 1) ↦ ℕ)).symm := by
        funext m
        rw [Fin.prod_univ_succ]
        rfl
      rw [hfun]
      exact h2

/-- A finite product of convergent series with non-negative terms:
`Σ_{m : ι → ℕ} ∏_i f_i(m_i) = ∏_i Σ_k f_i(k)`. -/
theorem combQA_gap_hasSum_pi {ι : Type*} [Fintype ι] (f : ι → ℕ → ℝ) (σ : ι → ℝ)
    (hf : ∀ i k, 0 ≤ f i k) (hs : ∀ i, HasSum (f i) (σ i)) :
    HasSum (fun m : ι → ℕ ↦ ∏ i, f i (m i)) (∏ i, σ i) := by
  set e := Fintype.equivFin ι
  have h := combQA_gap_hasSum_pi_fin _ (fun j ↦ f (e.symm j)) (fun j ↦ σ (e.symm j))
    (fun j k ↦ hf _ k) (fun j ↦ hs _)
  rw [Equiv.prod_comp e.symm σ] at h
  have h2 := (Equiv.arrowCongr e (Equiv.refl ℕ)).hasSum_iff.mpr h
  convert h2 using 1
  funext m
  simp only [Function.comp_apply, Equiv.arrowCongr_apply, Equiv.coe_refl, id_eq]
  exact (Equiv.prod_comp e.symm (fun i ↦ f i (m i))).symm

/-- **TAp3** (l.2676-2698, eq. `aniso:gap-product`). Let `G` be a finite tree with an
orientation, `ε_a ∈ ℕ` on the arcs, `e₀` an anchor and `v_e > 0` with `∏_e v_e = 1` and all
`U_a < 1`. The integer time assignments `T` with `T_{e₀} = 0` and gaps `T_{e'} - T_e ≥ ε_a`
along every arc `a : e → e'` satisfy `Σ_T ∏_e v_e^{-T_e} = ∏_a U_a^{ε_a} / (1 - U_a)` (the gaps
are independent coordinates, and raising the gap of `a` by one multiplies the summand by
`U_a`). -/
theorem combQA_gap_product (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) (ε : V × V → ℕ) (e₀ : V) (v : V → ℝ)
    (hv : ∀ e, 0 < v e) (hprod : ∏ e, v e = 1) (hU : ∀ a ∈ arcs, combQA_cutProd G v a < 1) :
    HasSum
      (fun T : {T : V → ℤ // T e₀ = 0 ∧ ∀ a ∈ arcs, (ε a : ℤ) ≤ T a.2 - T a.1} ↦
        ∏ e, v e ^ (-(T.1 e)))
      (∏ a ∈ arcs, combQA_cutProd G v a ^ ε a / (1 - combQA_cutProd G v a)) := by
  have hUpos : ∀ a, 0 < combQA_cutProd G v a := fun a ↦ Finset.prod_pos fun e _ ↦ hv e
  -- the gap coordinates
  set Φ : {T : V → ℤ // T e₀ = 0 ∧ ∀ a ∈ arcs, (ε a : ℤ) ≤ T a.2 - T a.1} → (↥arcs → ℕ) :=
    fun T a ↦ (T.1 a.1.2 - T.1 a.1.1 - ε a.1).toNat with hΦdef
  have hΦ : ∀ (T : {T : V → ℤ // T e₀ = 0 ∧ ∀ a ∈ arcs, (ε a : ℤ) ≤ T a.2 - T a.1})
      (a : ↥arcs), T.1 a.1.2 - T.1 a.1.1 = ((ε a.1 + Φ T a : ℕ) : ℤ) := by
    intro T a
    have := T.2.2 a.1 a.2
    simp only [hΦdef]
    omega
  have hinj : Function.Injective Φ := by
    intro T T2 hTT
    apply Subtype.ext
    funext z
    have hgap : ∀ a ∈ arcs, T.1 a.2 - T.1 a.1 = T2.1 a.2 - T2.1 a.1 := by
      intro a ha
      rw [hΦ T ⟨a, ha⟩, hΦ T2 ⟨a, ha⟩, hTT]
    have hconst := combQA_gap_const_of_adj G hG.connected (fun t ↦ T.1 t - T2.1 t) ?_ z e₀
    · simp only [T.2.1, T2.2.1, sub_zero] at hconst
      linarith
    · intro x y hxy
      rcases (ho.1 x y).mp hxy with h | h
      · have := hgap _ h
        simp only at this ⊢
        linarith
      · have := hgap _ h
        simp only at this ⊢
        linarith
  have hsurj : Function.Surjective Φ := by
    intro n
    set c : V × V → ℤ := fun a ↦ if h : a ∈ arcs then ((ε a + n ⟨a, h⟩ : ℕ) : ℤ) else 0 with hc
    set S : V → ℤ := fun z ↦ ∑ b ∈ arcs.filter (fun b ↦ z ∈ combQA_tailSide G b), c b with hS
    have hS1 : ∀ a (ha : a ∈ arcs), S a.1 - S a.2 = ((ε a + n ⟨a, ha⟩ : ℕ) : ℤ) := by
      intro a ha
      have h1 := combQA_gap_potential G hG arcs ho c ha
      have h2 : c a = ((ε a + n ⟨a, ha⟩ : ℕ) : ℤ) := by simp only [hc, ha, ↓reduceDIte]
      simp only [hS]
      rw [h1, h2]
      ring
    refine ⟨⟨fun z ↦ S e₀ - S z, by simp, fun a ha ↦ ?_⟩, ?_⟩
    · have := hS1 a ha
      simp only
      omega
    · funext a
      have := hS1 a.1 a.2
      simp only [Subtype.coe_eta] at this
      simp only [hΦdef]
      omega
  have hterm : ∀ T : {T : V → ℤ // T e₀ = 0 ∧ ∀ a ∈ arcs, (ε a : ℤ) ≤ T a.2 - T a.1},
      ∏ e, v e ^ (-(T.1 e)) = ∏ a : ↥arcs, combQA_cutProd G v a.1 ^ (ε a.1 + Φ T a) := by
    intro T
    rw [← combQA_gap_cutProd_zpow G hG arcs ho v (fun e ↦ (hv e).ne') hprod
      (fun a ↦ T.1 a.2 - T.1 a.1) (fun z ↦ -(T.1 z)) (fun a _ ↦ by ring)]
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [hΦ T a, zpow_natCast]
  have hgeo : HasSum (fun n : ↥arcs → ℕ ↦ ∏ a : ↥arcs, combQA_cutProd G v a.1 ^ (ε a.1 + n a))
      (∏ a : ↥arcs, combQA_cutProd G v a.1 ^ ε a.1 / (1 - combQA_cutProd G v a.1)) := by
    refine combQA_gap_hasSum_pi (fun (a : ↥arcs) k ↦ combQA_cutProd G v a.1 ^ (ε a.1 + k)) _
      (fun a k ↦ (pow_pos (hUpos _) _).le) fun a ↦ ?_
    have := (hasSum_geometric_of_lt_one (hUpos a.1).le (hU a.1 a.2)).mul_left
      (combQA_cutProd G v a.1 ^ ε a.1)
    simpa [pow_add, div_eq_mul_inv] using this
  have hfin := (Equiv.ofBijective Φ ⟨hinj, hsurj⟩).hasSum_iff.mpr hgeo
  rw [Finset.prod_coe_sort arcs
    (fun a ↦ combQA_cutProd G v a ^ ε a / (1 - combQA_cutProd G v a))] at hfin
  convert hfin using 1
  funext T
  exact hterm T

/-- The block sum of `C`: the sum over the chains `∅ = C₀ ⊂ C₁ ⊂ ⋯ ⊂ C_s = C` of order ideals in
which no arc with `ε_a ≠ 0` has both ends in the same block `C_i ∖ C_{i-1}`, of
`∏_{0 < i < s} g(C_i)`. For `C = univ` these chains are the ordered partitions into equal-time
blocks compatible with the arcs. Defined by recursion on the last block. -/
noncomputable def combQA_blockSum {K : Type*} [Field K] (arcs : Finset (V × V))
    (ε : V × V → ℕ) (g : Finset V → K) (C : Finset V) : K :=
  if C = ∅ then 1
  else ∑ C' ∈ C.ssubsets.attach,
    if (∀ a ∈ arcs, a.2 ∈ C → a.1 ∈ C) ∧ (∀ a ∈ arcs, ε a ≠ 0 → a.2 ∈ C → a.1 ∈ C'.1) then
      combQA_blockSum arcs ε g C'.1 * (if C'.1 = ∅ then 1 else g C'.1)
    else 0
termination_by C.card
decreasing_by exact Finset.card_lt_card (Finset.mem_ssubsets.mp C'.2)

section BlockSum

variable {K : Type*} [Field K]

/-- `C` is an order ideal of the arcs: it contains the tail of every arc whose head it
contains. -/
def combQA_gap_IsIdeal (arcs : Finset (V × V)) (C : Finset V) : Prop :=
  ∀ a ∈ arcs, a.2 ∈ C → a.1 ∈ C

/-- Being an order ideal is decidable. -/
instance combQA_gap_decIdeal (arcs : Finset (V × V)) (C : Finset V) :
    Decidable (combQA_gap_IsIdeal arcs C) :=
  inferInstanceAs (Decidable (∀ a ∈ arcs, a.2 ∈ C → a.1 ∈ C))

/-- `X` is an admissible prefix of `C`: every arc with `ε_a ≠ 0` and head in `C` has its tail
in `X`. -/
def combQA_gap_Compat (arcs : Finset (V × V)) (ε : V × V → ℕ) (X C : Finset V) : Prop :=
  ∀ a ∈ arcs, ε a ≠ 0 → a.2 ∈ C → a.1 ∈ X

/-- Being an admissible prefix is decidable. -/
instance combQA_gap_decCompat (arcs : Finset (V × V)) (ε : V × V → ℕ) (X C : Finset V) :
    Decidable (combQA_gap_Compat arcs ε X C) :=
  inferInstanceAs (Decidable (∀ a ∈ arcs, ε a ≠ 0 → a.2 ∈ C → a.1 ∈ X))

/-- The prefix weight `U_C / (1 - U_C)` of the weights `v`. -/
noncomputable def combQA_gap_g (v : V → K) (C : Finset V) : K :=
  (∏ e ∈ C, v e) / (1 - ∏ e ∈ C, v e)

/-- The contribution of the prefix `X` in the recursion of the block sum: the block sum of `X`
times the prefix factor of `X` (which is `1` for the empty prefix). -/
noncomputable def combQA_gap_term (arcs : Finset (V × V)) (ε : V × V → ℕ) (g : Finset V → K)
    (X : Finset V) : K :=
  combQA_blockSum arcs ε g X * (if X = ∅ then 1 else g X)

/-- The block sum of the empty set is `1`. -/
theorem combQA_gap_blockSum_empty (arcs : Finset (V × V)) (ε : V × V → ℕ) (g : Finset V → K) :
    combQA_blockSum arcs ε g ∅ = 1 := by
  rw [combQA_blockSum]
  simp

/-- The recursion of the block sum of a non-empty set over its last block. -/
theorem combQA_gap_blockSum_eq (arcs : Finset (V × V)) (ε : V × V → ℕ) (g : Finset V → K)
    {C : Finset V} (hC : C ≠ ∅) :
    combQA_blockSum arcs ε g C = if combQA_gap_IsIdeal arcs C then
      ∑ X ∈ C.ssubsets, if combQA_gap_Compat arcs ε X C then combQA_gap_term arcs ε g X else 0
    else 0 := by
  rw [combQA_blockSum]
  simp only [hC, ↓reduceIte]
  rw [Finset.sum_attach C.ssubsets (fun X ↦ if (∀ a ∈ arcs, a.2 ∈ C → a.1 ∈ C) ∧
    (∀ a ∈ arcs, ε a ≠ 0 → a.2 ∈ C → a.1 ∈ X) then
      combQA_blockSum arcs ε g X * (if X = ∅ then 1 else g X) else 0)]
  change (∑ X ∈ C.ssubsets, if combQA_gap_IsIdeal arcs C ∧ combQA_gap_Compat arcs ε X C then
    combQA_gap_term arcs ε g X else 0) = _
  by_cases h : combQA_gap_IsIdeal arcs C
  · simp only [h, true_and, ↓reduceIte]
  · simp only [h, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- The block sum of a non-empty set that is not an order ideal vanishes. -/
theorem combQA_gap_blockSum_eq_zero (arcs : Finset (V × V)) (ε : V × V → ℕ) (g : Finset V → K)
    {C : Finset V} (hC : C ≠ ∅) (h : ¬ combQA_gap_IsIdeal arcs C) :
    combQA_blockSum arcs ε g C = 0 := by
  rw [combQA_gap_blockSum_eq arcs ε g hC]
  simp only [h, ↓reduceIte]

/-- The recursion of the block sum of a non-empty order ideal. -/
theorem combQA_gap_blockSum_ideal (arcs : Finset (V × V)) (ε : V × V → ℕ) (g : Finset V → K)
    {C : Finset V} (hC : C ≠ ∅) (h : combQA_gap_IsIdeal arcs C) :
    combQA_blockSum arcs ε g C =
      ∑ X ∈ C.ssubsets, if combQA_gap_Compat arcs ε X C then combQA_gap_term arcs ε g X else 0 := by
  rw [combQA_gap_blockSum_eq arcs ε g hC]
  simp only [h, ↓reduceIte]

omit [Fintype V] in
/-- A sum over the proper subsets of `insert ℓ C` splits into the term of `C`, the proper
subsets of `C`, and the proper subsets of `C` with `ℓ` added. -/
theorem combQA_gap_sum_ssubsets_insert {ℓ : V} {C : Finset V} (hℓ : ℓ ∉ C)
    (F : Finset V → K) :
    ∑ X ∈ (insert ℓ C).ssubsets, F X =
      F C + ∑ X ∈ C.ssubsets, F X + ∑ X ∈ C.ssubsets, F (insert ℓ X) := by
  have h1 : ∀ (F2 : Finset V → K) (s : Finset V),
      ∑ X ∈ s.powerset, F2 X = F2 s + ∑ X ∈ s.ssubsets, F2 X := by
    intro F2 s
    rw [Finset.ssubsets, Finset.add_sum_erase _ _ (Finset.mem_powerset_self s)]
  have h2 := Finset.sum_powerset_insert hℓ F
  rw [h1 F, h1 F, h1 (fun X ↦ F (insert ℓ X))] at h2
  linear_combination h2

/-- The block sum of `C` only depends on the arcs with head in `C` and on the weights of the
non-empty subsets of `C`. -/
theorem combQA_gap_blockSum_congr (arcs₁ arcs₂ : Finset (V × V)) (ε : V × V → ℕ)
    (g₁ g₂ : Finset V → K) (C : Finset V) :
    (∀ a : V × V, a.2 ∈ C → (a ∈ arcs₁ ↔ a ∈ arcs₂)) → (∀ X, X ⊆ C → X ≠ ∅ → g₁ X = g₂ X) →
      combQA_blockSum arcs₁ ε g₁ C = combQA_blockSum arcs₂ ε g₂ C := by
  induction C using Finset.strongInduction with
  | H C ih =>
    intro ha hg
    by_cases hC : C = ∅
    · subst hC
      rw [combQA_gap_blockSum_empty, combQA_gap_blockSum_empty]
    have hI : combQA_gap_IsIdeal arcs₁ C ↔ combQA_gap_IsIdeal arcs₂ C :=
      ⟨fun h a ha2 h2 ↦ h a ((ha a h2).mpr ha2) h2, fun h a ha1 h2 ↦ h a ((ha a h2).mp ha1) h2⟩
    by_cases h1 : combQA_gap_IsIdeal arcs₁ C
    · rw [combQA_gap_blockSum_ideal arcs₁ ε g₁ hC h1,
        combQA_gap_blockSum_ideal arcs₂ ε g₂ hC (hI.mp h1)]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      have hXC := Finset.mem_ssubsets.mp hX
      have hcomp : combQA_gap_Compat arcs₁ ε X C ↔ combQA_gap_Compat arcs₂ ε X C :=
        ⟨fun h a ha2 he h2 ↦ h a ((ha a h2).mpr ha2) he h2,
          fun h a ha1 he h2 ↦ h a ((ha a h2).mp ha1) he h2⟩
      have hterm : combQA_gap_term arcs₁ ε g₁ X = combQA_gap_term arcs₂ ε g₂ X := by
        unfold combQA_gap_term
        rw [ih X hXC (fun a h ↦ ha a (hXC.1 h)) (fun Y hY hY0 ↦ hg Y (hY.trans hXC.1) hY0)]
        by_cases hX0 : X = ∅
        · simp only [hX0, ↓reduceIte]
        · simp only [hX0, ↓reduceIte, hg X hXC.1 hX0]
      by_cases hc : combQA_gap_Compat arcs₁ ε X C
      · simp only [hc, hcomp.mp hc, ↓reduceIte, hterm]
      · simp only [hc, mt hcomp.mpr hc, ↓reduceIte]
    · rw [combQA_gap_blockSum_eq_zero arcs₁ ε g₁ hC h1,
        combQA_gap_blockSum_eq_zero arcs₂ ε g₂ hC (mt hI.mpr h1)]

omit [Fintype V] in
/-- Changing the weight at `n` does not change the products over sets avoiding `n`. -/
theorem combQA_gap_prod_update_of_notMem (v : V → K) (n : V) (x : K) (C : Finset V)
    (h : n ∉ C) : ∏ e ∈ C, Function.update v n x e = ∏ e ∈ C, v e :=
  Finset.prod_congr rfl fun e he ↦ Function.update_of_ne (by rintro rfl; exact h he) _ _

omit [Fintype V] in
/-- Multiplying the weight at `n` by `v_ℓ` multiplies the products over sets containing `n` by
`v_ℓ`. -/
theorem combQA_gap_prod_update_of_mem (v : V → K) (n ℓ : V) (C : Finset V) (h : n ∈ C) :
    ∏ e ∈ C, Function.update v n (v n * v ℓ) e = (∏ e ∈ C, v e) * v ℓ := by
  rw [Finset.prod_update_of_mem h, ← Finset.mul_prod_erase C v h,
    Finset.sdiff_singleton_eq_erase]
  ring

end BlockSum

section BlockSumLeaf

variable {K : Type*} [Field K]

omit [Fintype V] [DecidableEq V] in
/-- The prefix weight, unfolded. -/
theorem combQA_gap_g_apply (v : V → K) (C : Finset V) :
    combQA_gap_g v C = (∏ e ∈ C, v e) / (1 - ∏ e ∈ C, v e) := rfl

omit [Fintype V] in
/-- Order ideals after adding one arc. -/
theorem combQA_gap_isIdeal_insert_arc (arcs : Finset (V × V)) (a₀ : V × V) (C : Finset V) :
    combQA_gap_IsIdeal (insert a₀ arcs) C ↔
      (a₀.2 ∈ C → a₀.1 ∈ C) ∧ combQA_gap_IsIdeal arcs C := by
  unfold combQA_gap_IsIdeal
  rw [Finset.forall_mem_insert]

omit [Fintype V] in
/-- Admissible prefixes after adding one arc. -/
theorem combQA_gap_compat_insert_arc (arcs : Finset (V × V)) (ε : V × V → ℕ) (a₀ : V × V)
    (X C : Finset V) :
    combQA_gap_Compat (insert a₀ arcs) ε X C ↔
      (ε a₀ ≠ 0 → a₀.2 ∈ C → a₀.1 ∈ X) ∧ combQA_gap_Compat arcs ε X C := by
  unfold combQA_gap_Compat
  rw [Finset.forall_mem_insert]

omit [Fintype V] in
/-- Adding a vertex that no arc touches does not change the order ideals. -/
theorem combQA_gap_isIdeal_insert_vertex (arcs : Finset (V × V)) (ℓ : V)
    (hAℓ : ∀ a ∈ arcs, a.1 ≠ ℓ ∧ a.2 ≠ ℓ) (C : Finset V) :
    combQA_gap_IsIdeal arcs (insert ℓ C) ↔ combQA_gap_IsIdeal arcs C := by
  unfold combQA_gap_IsIdeal
  refine forall₂_congr fun a ha ↦ ?_
  rw [Finset.mem_insert, Finset.mem_insert]
  simp only [(hAℓ a ha).1, (hAℓ a ha).2, false_or]

omit [Fintype V] in
/-- Adding a vertex that no arc touches does not change the admissible prefixes. -/
theorem combQA_gap_compat_insert_vertex (arcs : Finset (V × V)) (ε : V × V → ℕ) (ℓ : V)
    (hAℓ : ∀ a ∈ arcs, a.1 ≠ ℓ ∧ a.2 ≠ ℓ) (X C : Finset V) :
    (combQA_gap_Compat arcs ε (insert ℓ X) (insert ℓ C) ↔ combQA_gap_Compat arcs ε X C) ∧
      (combQA_gap_Compat arcs ε X (insert ℓ C) ↔ combQA_gap_Compat arcs ε X C) := by
  unfold combQA_gap_Compat
  constructor
  · refine forall₂_congr fun a ha ↦ ?_
    rw [Finset.mem_insert, Finset.mem_insert]
    simp only [(hAℓ a ha).1, (hAℓ a ha).2, false_or]
  · refine forall₂_congr fun a ha ↦ ?_
    rw [Finset.mem_insert]
    simp only [(hAℓ a ha).2, false_or]

/-- Attaching a leaf `ℓ` that is the tail of its arc `ℓ → n`: the block sums of the sets
`C ∪ {ℓ}`, `C ⊆ W`, in terms of the block sums of the tree without `ℓ` and with the weight of
`n` multiplied by `v_ℓ`. -/
theorem combQA_gap_tailLeaf_aux (arcs : Finset (V × V)) (ε : V × V → ℕ) (W : Finset V) (n ℓ : V)
    (hn : n ∈ W) (hℓ : ℓ ∉ W) (hA : ∀ a ∈ arcs, a.1 ∈ W ∧ a.2 ∈ W) (hε : ε (ℓ, n) ≤ 1)
    (v : V → K) (hu : v ℓ ≠ 1)
    (hne : ∀ C ⊆ W, n ∉ C → C ≠ ∅ → combQA_gap_IsIdeal arcs C →
      ∏ e ∈ C, v e ≠ 1 ∧ (∏ e ∈ C, v e) * v ℓ ≠ 1) (C : Finset V) : C ⊆ W →
    (n ∉ C → C ≠ ∅ →
      combQA_blockSum (insert (ℓ, n) arcs) ε (combQA_gap_g v) (insert ℓ C) *
          ((1 - ∏ e ∈ C, v e) * (1 - v ℓ)) =
        combQA_blockSum arcs ε (combQA_gap_g (Function.update v n (v n * v ℓ))) C *
          (1 - (∏ e ∈ C, v e) * v ℓ)) ∧
    (n ∈ C →
      combQA_blockSum (insert (ℓ, n) arcs) ε (combQA_gap_g v) (insert ℓ C) =
        v ℓ ^ ε (ℓ, n) / (1 - v ℓ) *
          combQA_blockSum arcs ε (combQA_gap_g (Function.update v n (v n * v ℓ))) C) := by
  induction C using Finset.strongInduction with
  | H C ih =>
  intro hCW
  have hnℓ : n ≠ ℓ := fun h ↦ hℓ (h ▸ hn)
  have hAℓ : ∀ a ∈ arcs, a.1 ≠ ℓ ∧ a.2 ≠ ℓ := fun a ha ↦
    ⟨fun h ↦ hℓ (h ▸ (hA a ha).1), fun h ↦ hℓ (h ▸ (hA a ha).2)⟩
  have hℓC : ℓ ∉ C := fun h ↦ hℓ (hCW h)
  have h1u : (1 : K) - v ℓ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  set v2 := Function.update v n (v n * v ℓ) with hv2
  set arcs2 := insert (ℓ, n) arcs with harcs2
  -- block sums of the sets avoiding `n` and `ℓ`
  have hb0 : ∀ X ⊆ C, n ∉ X → combQA_blockSum arcs2 ε (combQA_gap_g v) X =
      combQA_blockSum arcs ε (combQA_gap_g v2) X := by
    intro X _ hnX
    refine combQA_gap_blockSum_congr arcs2 arcs ε _ _ X (fun a ha2 ↦ ?_) (fun Y hY _ ↦ ?_)
    · rw [harcs2, Finset.mem_insert]
      refine ⟨fun h ↦ h.resolve_left ?_, Or.inr⟩
      rintro rfl
      exact hnX ha2
    · rw [combQA_gap_g_apply, combQA_gap_g_apply,
        combQA_gap_prod_update_of_notMem v n _ Y (fun h ↦ hnX (hY h))]
  have hterm0 : ∀ X ⊆ C, n ∉ X → combQA_gap_term arcs2 ε (combQA_gap_g v) X =
      combQA_gap_term arcs ε (combQA_gap_g v2) X := by
    intro X hX hnX
    unfold combQA_gap_term
    rw [hb0 X hX hnX]
    by_cases hX0 : X = ∅
    · simp only [hX0, ↓reduceIte]
    · simp only [hX0, ↓reduceIte]
      rw [combQA_gap_g_apply, combQA_gap_g_apply, combQA_gap_prod_update_of_notMem v n _ X hnX]
  -- the block sum of `{ℓ}`
  have hsingle : combQA_blockSum arcs2 ε (combQA_gap_g v) {ℓ} = 1 := by
    have hI : combQA_gap_IsIdeal arcs2 {ℓ} := by
      rw [harcs2, combQA_gap_isIdeal_insert_arc]
      exact ⟨fun _ ↦ Finset.mem_singleton_self ℓ,
        fun a ha h ↦ absurd (Finset.mem_singleton.mp h) (hAℓ a ha).2⟩
    rw [combQA_gap_blockSum_ideal arcs2 ε _ (Finset.singleton_nonempty ℓ).ne_empty hI]
    have hss : ({ℓ} : Finset V).ssubsets = {∅} := by
      ext X
      simp [Finset.ssubset_singleton_iff]
    rw [hss, Finset.sum_singleton]
    have hc : combQA_gap_Compat arcs2 ε ∅ {ℓ} := by
      rw [harcs2, combQA_gap_compat_insert_arc]
      exact ⟨fun _ h ↦ absurd (Finset.mem_singleton.mp h) hnℓ,
        fun a ha _ h ↦ absurd (Finset.mem_singleton.mp h) (hAℓ a ha).2⟩
    simp only [hc, ↓reduceIte, combQA_gap_term, combQA_gap_blockSum_empty, mul_one]
  -- prefixes `X ∪ {ℓ}` with `n ∉ X`
  have hins0 : ∀ X, X ⊂ C → n ∉ X → combQA_gap_term arcs2 ε (combQA_gap_g v) (insert ℓ X) =
      combQA_gap_term arcs ε (combQA_gap_g v2) X * (v ℓ / (1 - v ℓ)) := by
    intro X hX hnX
    have hℓX : ℓ ∉ X := fun h ↦ hℓC (hX.1 h)
    have hins : insert ℓ X ≠ ∅ := (Finset.insert_nonempty ℓ X).ne_empty
    unfold combQA_gap_term
    simp only [hins, ↓reduceIte]
    by_cases hX0 : X = ∅
    · subst hX0
      simp only [↓reduceIte, combQA_gap_blockSum_empty, mul_one, one_mul]
      rw [show insert ℓ (∅ : Finset V) = {ℓ} from rfl, hsingle, one_mul, combQA_gap_g_apply,
        Finset.prod_singleton]
    · simp only [hX0, ↓reduceIte]
      by_cases hI : combQA_gap_IsIdeal arcs X
      · obtain ⟨hy, hyu⟩ := hne X (hX.1.trans hCW) hnX hX0 hI
        have hih := (ih X hX (hX.1.trans hCW)).1 hnX hX0
        rw [combQA_gap_g_apply, combQA_gap_g_apply, Finset.prod_insert hℓX,
          combQA_gap_prod_update_of_notMem v n _ X hnX]
        have h1y : (1 : K) - ∏ e ∈ X, v e ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
        have h1yu : (1 : K) - v ℓ * ∏ e ∈ X, v e ≠ 0 := by
          rw [mul_comm]
          exact sub_ne_zero.mpr (Ne.symm hyu)
        generalize combQA_blockSum arcs2 ε (combQA_gap_g v) (insert ℓ X) = B at hih ⊢
        generalize combQA_blockSum arcs ε (combQA_gap_g v2) X = B2 at hih ⊢
        generalize ∏ e ∈ X, v e = y at *
        field_simp
        linear_combination (v ℓ * y) * hih
      · have hI2 : ¬ combQA_gap_IsIdeal arcs2 (insert ℓ X) := by
          rw [harcs2, combQA_gap_isIdeal_insert_arc, combQA_gap_isIdeal_insert_vertex arcs ℓ hAℓ]
          exact fun h ↦ hI h.2
        rw [combQA_gap_blockSum_eq_zero arcs2 ε _ hins hI2,
          combQA_gap_blockSum_eq_zero arcs ε _ hX0 hI]
        ring
  have hCne : insert ℓ C ≠ ∅ := (Finset.insert_nonempty ℓ C).ne_empty
  have hIiff : combQA_gap_IsIdeal arcs2 (insert ℓ C) ↔ combQA_gap_IsIdeal arcs C := by
    rw [harcs2, combQA_gap_isIdeal_insert_arc, combQA_gap_isIdeal_insert_vertex arcs ℓ hAℓ]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ Finset.mem_insert_self ℓ C, h⟩⟩
  by_cases hI : combQA_gap_IsIdeal arcs C
  swap
  · -- `C` is not an order ideal: all block sums vanish
    rw [combQA_gap_blockSum_eq_zero arcs2 ε _ hCne (mt hIiff.mp hI)]
    refine ⟨fun _ hC0 ↦ ?_, fun hnC ↦ ?_⟩
    · rw [combQA_gap_blockSum_eq_zero arcs ε _ hC0 hI]
      ring
    · rw [combQA_gap_blockSum_eq_zero arcs ε _ (Finset.ne_empty_of_mem hnC) hI]
      ring
  have hsplit : combQA_blockSum arcs2 ε (combQA_gap_g v) (insert ℓ C) =
      (if combQA_gap_Compat arcs2 ε C (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) C else 0) +
      ∑ X ∈ C.ssubsets, (if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0) +
      ∑ X ∈ C.ssubsets, (if combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) (insert ℓ X) else 0) := by
    rw [combQA_gap_blockSum_ideal arcs2 ε _ hCne (hIiff.mpr hI)]
    exact combQA_gap_sum_ssubsets_insert hℓC (fun X ↦
      if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0)
  have hc1 : ∀ X, combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) ↔
      combQA_gap_Compat arcs ε X C := by
    intro X
    rw [harcs2, combQA_gap_compat_insert_arc,
      (combQA_gap_compat_insert_vertex arcs ε ℓ hAℓ X C).1]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ _ ↦ Finset.mem_insert_self ℓ X, h⟩⟩
  have hc2 : ∀ X, ℓ ∉ X → (combQA_gap_Compat arcs2 ε X (insert ℓ C) ↔
      combQA_gap_Compat arcs ε X C ∧ (ε (ℓ, n) ≠ 0 → n ∉ C)) := by
    intro X hℓX
    rw [harcs2, combQA_gap_compat_insert_arc,
      (combQA_gap_compat_insert_vertex arcs ε ℓ hAℓ X C).2, and_comm]
    refine and_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    rw [Finset.mem_insert]
    simp only [hnℓ, false_or, hℓX, imp_false]
  refine ⟨fun hnC hC0 ↦ ?_, fun hnC ↦ ?_⟩
  · -- `n ∉ C`
    obtain ⟨hY, -⟩ := hne C hCW hnC hC0 hI
    have h1Y : (1 : K) - ∏ e ∈ C, v e ≠ 0 := sub_ne_zero.mpr (Ne.symm hY)
    have hb2 := combQA_gap_blockSum_ideal arcs ε (combQA_gap_g v2) hC0 hI
    have t1 : (if combQA_gap_Compat arcs2 ε C (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) C else 0) =
        combQA_blockSum arcs ε (combQA_gap_g v2) C * combQA_gap_g v C := by
      have hc : combQA_gap_Compat arcs2 ε C (insert ℓ C) :=
        (hc2 C hℓC).mpr ⟨fun a ha _ h2 ↦ hI a ha h2, fun _ ↦ hnC⟩
      simp only [hc, ↓reduceIte]
      unfold combQA_gap_term
      rw [hb0 C subset_rfl hnC]
      simp only [hC0, ↓reduceIte]
    have t2 : ∑ X ∈ C.ssubsets, (if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0) =
        combQA_blockSum arcs ε (combQA_gap_g v2) C := by
      rw [hb2]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      have hXC := Finset.mem_ssubsets.mp hX
      have hnX : n ∉ X := fun h ↦ hnC (hXC.1 h)
      have hℓX : ℓ ∉ X := fun h ↦ hℓC (hXC.1 h)
      rw [hterm0 X hXC.1 hnX]
      by_cases hc : combQA_gap_Compat arcs ε X C
      · have hc3 : combQA_gap_Compat arcs2 ε X (insert ℓ C) :=
          (hc2 X hℓX).mpr ⟨hc, fun _ ↦ hnC⟩
        simp only [hc, hc3, ↓reduceIte]
      · have hc3 : ¬ combQA_gap_Compat arcs2 ε X (insert ℓ C) :=
          fun h ↦ hc ((hc2 X hℓX).mp h).1
        simp only [hc, hc3, ↓reduceIte]
    have t3 : ∑ X ∈ C.ssubsets, (if combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) (insert ℓ X) else 0) =
        combQA_blockSum arcs ε (combQA_gap_g v2) C * (v ℓ / (1 - v ℓ)) := by
      rw [hb2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun X hX ↦ ?_
      have hXC := Finset.mem_ssubsets.mp hX
      have hnX : n ∉ X := fun h ↦ hnC (hXC.1 h)
      rw [hins0 X hXC hnX]
      by_cases hc : combQA_gap_Compat arcs ε X C
      · simp only [hc, (hc1 X).mpr hc, ↓reduceIte]
      · simp only [hc, mt (hc1 X).mp hc, ↓reduceIte, zero_mul]
    rw [hsplit, t1, t2, t3, combQA_gap_g_apply]
    generalize combQA_blockSum arcs ε (combQA_gap_g v2) C = B2
    generalize ∏ e ∈ C, v e = y at *
    field_simp
    ring
  · -- `n ∈ C`
    have hC0 : C ≠ ∅ := Finset.ne_empty_of_mem hnC
    have hb2 := combQA_gap_blockSum_ideal arcs ε (combQA_gap_g v2) hC0 hI
    have hzero : ∀ X ⊆ C, n ∈ X → combQA_blockSum arcs2 ε (combQA_gap_g v) X = 0 := by
      intro X hX hnX
      refine combQA_gap_blockSum_eq_zero arcs2 ε _ (Finset.ne_empty_of_mem hnX) ?_
      rw [harcs2, combQA_gap_isIdeal_insert_arc]
      exact fun h ↦ hℓC (hX (h.1 hnX))
    have t1 : (if combQA_gap_Compat arcs2 ε C (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) C else 0) = 0 := by
      unfold combQA_gap_term
      rw [hzero C subset_rfl hnC]
      simp only [zero_mul, ite_self]
    have t23 : ∀ X ∈ C.ssubsets,
        (if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
          combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0) +
        (if combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) then
          combQA_gap_term arcs2 ε (combQA_gap_g v) (insert ℓ X) else 0) =
        v ℓ ^ ε (ℓ, n) / (1 - v ℓ) * (if combQA_gap_Compat arcs ε X C then
          combQA_gap_term arcs ε (combQA_gap_g v2) X else 0) := by
      intro X hX
      have hXC := Finset.mem_ssubsets.mp hX
      have hℓX : ℓ ∉ X := fun h ↦ hℓC (hXC.1 h)
      by_cases hc : combQA_gap_Compat arcs ε X C
      swap
      · have hc3 : ¬ combQA_gap_Compat arcs2 ε X (insert ℓ C) :=
          fun h ↦ hc ((hc2 X hℓX).mp h).1
        simp only [hc, hc3, mt (hc1 X).mp hc, ↓reduceIte, add_zero, mul_zero]
      simp only [hc, (hc1 X).mpr hc, ↓reduceIte]
      by_cases hnX : n ∈ X
      · have e1 : (if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
            combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0) = 0 := by
          unfold combQA_gap_term
          rw [hzero X hXC.1 hnX]
          simp only [zero_mul, ite_self]
        rw [e1, zero_add]
        unfold combQA_gap_term
        rw [(ih X hXC (hXC.1.trans hCW)).2 hnX]
        simp only [(Finset.insert_nonempty ℓ X).ne_empty, Finset.ne_empty_of_mem hnX, ↓reduceIte]
        rw [combQA_gap_g_apply, combQA_gap_g_apply, Finset.prod_insert hℓX,
          combQA_gap_prod_update_of_mem v n ℓ X hnX]
        ring
      · have e1 : (if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
            combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0) =
            if ε (ℓ, n) = 0 then combQA_gap_term arcs ε (combQA_gap_g v2) X else 0 := by
          rw [hterm0 X hXC.1 hnX]
          by_cases he : ε (ℓ, n) = 0
          · have hc3 : combQA_gap_Compat arcs2 ε X (insert ℓ C) :=
              (hc2 X hℓX).mpr ⟨hc, fun h ↦ absurd he h⟩
            simp only [hc3, he, ↓reduceIte]
          · have hc3 : ¬ combQA_gap_Compat arcs2 ε X (insert ℓ C) :=
              fun h ↦ ((hc2 X hℓX).mp h).2 he hnC
            simp only [hc3, he, ↓reduceIte]
        rw [e1, hins0 X hXC hnX]
        have hε2 : ε (ℓ, n) = 0 ∨ ε (ℓ, n) = 1 := by omega
        rcases hε2 with he | he
        · simp only [he, ↓reduceIte, pow_zero]
          field_simp
          ring
        · simp only [he, one_ne_zero, ↓reduceIte, pow_one, zero_add]
          ring
    rw [hsplit, t1, zero_add, ← Finset.sum_add_distrib, Finset.sum_congr rfl t23,
      ← Finset.mul_sum, hb2]

/-- Attaching a leaf `ℓ` that is the head of its arc `n → ℓ`: the block sums of the sets
`C ∪ {ℓ}`, `n ∈ C ⊆ W`, in terms of the block sums of `C` for the weights `v` and for the
weights with `v_n` multiplied by `v_ℓ`. -/
theorem combQA_gap_headLeaf_aux (arcs : Finset (V × V)) (ε : V × V → ℕ) (W : Finset V) (n ℓ : V)
    (hn : n ∈ W) (hℓ : ℓ ∉ W) (hA : ∀ a ∈ arcs, a.1 ∈ W ∧ a.2 ∈ W) (hε : ε (n, ℓ) ≤ 1)
    (v : V → K)
    (hne : ∀ C ⊆ W, n ∈ C → combQA_gap_IsIdeal arcs C →
      ∏ e ∈ C, v e ≠ 1 ∧ (C ≠ W → (∏ e ∈ C, v e) * v ℓ ≠ 1)) (C : Finset V) : C ⊆ W → n ∈ C →
    combQA_blockSum (insert (n, ℓ) arcs) ε (combQA_gap_g v) (insert ℓ C) * (v ℓ - 1) =
      v ℓ ^ (1 - ε (n, ℓ)) *
          combQA_blockSum arcs ε (combQA_gap_g (Function.update v n (v n * v ℓ))) C -
        (1 - (∏ e ∈ C, v e) * v ℓ) / (1 - ∏ e ∈ C, v e) *
          combQA_blockSum arcs ε (combQA_gap_g v) C := by
  induction C using Finset.strongInduction with
  | H C ih =>
  intro hCW hnC
  have hnℓ : n ≠ ℓ := fun h ↦ hℓ (h ▸ hn)
  have hAℓ : ∀ a ∈ arcs, a.1 ≠ ℓ ∧ a.2 ≠ ℓ := fun a ha ↦
    ⟨fun h ↦ hℓ (h ▸ (hA a ha).1), fun h ↦ hℓ (h ▸ (hA a ha).2)⟩
  have hℓC : ℓ ∉ C := fun h ↦ hℓ (hCW h)
  have hC0 : C ≠ ∅ := Finset.ne_empty_of_mem hnC
  set v2 := Function.update v n (v n * v ℓ) with hv2
  set arcs2 := insert (n, ℓ) arcs with harcs2
  -- block sums of the sets avoiding `ℓ`
  have hb0 : ∀ X, ℓ ∉ X → combQA_blockSum arcs2 ε (combQA_gap_g v) X =
      combQA_blockSum arcs ε (combQA_gap_g v) X := by
    intro X hℓX
    refine combQA_gap_blockSum_congr arcs2 arcs ε _ _ X (fun a ha2 ↦ ?_) (fun Y _ _ ↦ rfl)
    rw [harcs2, Finset.mem_insert]
    refine ⟨fun h ↦ h.resolve_left ?_, Or.inr⟩
    rintro rfl
    exact hℓX ha2
  have hterm0 : ∀ X, ℓ ∉ X → combQA_gap_term arcs2 ε (combQA_gap_g v) X =
      combQA_gap_term arcs ε (combQA_gap_g v) X := by
    intro X hℓX
    unfold combQA_gap_term
    rw [hb0 X hℓX]
  -- terms of the sets avoiding `n`
  have hterm1 : ∀ X, n ∉ X → combQA_gap_term arcs ε (combQA_gap_g v) X =
      combQA_gap_term arcs ε (combQA_gap_g v2) X := by
    intro X hnX
    unfold combQA_gap_term
    rw [combQA_gap_blockSum_congr arcs arcs ε (combQA_gap_g v) (combQA_gap_g v2) X
      (fun _ _ ↦ Iff.rfl) (fun Y hY _ ↦ ?_)]
    · by_cases hX0 : X = ∅
      · simp only [hX0, ↓reduceIte]
      · simp only [hX0, ↓reduceIte]
        rw [combQA_gap_g_apply, combQA_gap_g_apply, combQA_gap_prod_update_of_notMem v n _ X hnX]
    · rw [combQA_gap_g_apply, combQA_gap_g_apply,
        combQA_gap_prod_update_of_notMem v n _ Y (fun h ↦ hnX (hY h))]
  have hIiff : ∀ X, combQA_gap_IsIdeal arcs2 (insert ℓ X) ↔
      combQA_gap_IsIdeal arcs X ∧ n ∈ X := by
    intro X
    rw [harcs2, combQA_gap_isIdeal_insert_arc, combQA_gap_isIdeal_insert_vertex arcs ℓ hAℓ,
      and_comm]
    refine and_congr_right fun _ ↦ ?_
    exact ⟨fun h ↦ (Finset.mem_insert.mp (h (Finset.mem_insert_self ℓ X))).resolve_left hnℓ,
      fun h _ ↦ Finset.mem_insert_of_mem h⟩
  have hCne : insert ℓ C ≠ ∅ := (Finset.insert_nonempty ℓ C).ne_empty
  by_cases hI : combQA_gap_IsIdeal arcs C
  swap
  · -- `C` is not an order ideal: all block sums vanish
    rw [combQA_gap_blockSum_eq_zero arcs2 ε _ hCne (fun h ↦ hI ((hIiff C).mp h).1),
      combQA_gap_blockSum_eq_zero arcs ε _ hC0 hI, combQA_gap_blockSum_eq_zero arcs ε _ hC0 hI]
    ring
  have hsplit : combQA_blockSum arcs2 ε (combQA_gap_g v) (insert ℓ C) =
      (if combQA_gap_Compat arcs2 ε C (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) C else 0) +
      ∑ X ∈ C.ssubsets, (if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0) +
      ∑ X ∈ C.ssubsets, (if combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) (insert ℓ X) else 0) := by
    rw [combQA_gap_blockSum_ideal arcs2 ε _ hCne ((hIiff C).mpr ⟨hI, hnC⟩)]
    exact combQA_gap_sum_ssubsets_insert hℓC (fun X ↦
      if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0)
  have hc1 : ∀ X, combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) ↔
      combQA_gap_Compat arcs ε X C ∧ (ε (n, ℓ) ≠ 0 → n ∈ X) := by
    intro X
    rw [harcs2, combQA_gap_compat_insert_arc,
      (combQA_gap_compat_insert_vertex arcs ε ℓ hAℓ X C).1, and_comm]
    refine and_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    exact ⟨fun h ↦ (Finset.mem_insert.mp (h (Finset.mem_insert_self ℓ C))).resolve_left hnℓ,
      fun h _ ↦ Finset.mem_insert_of_mem h⟩
  have hc2 : ∀ X, combQA_gap_Compat arcs2 ε X (insert ℓ C) ↔
      combQA_gap_Compat arcs ε X C ∧ (ε (n, ℓ) ≠ 0 → n ∈ X) := by
    intro X
    rw [harcs2, combQA_gap_compat_insert_arc,
      (combQA_gap_compat_insert_vertex arcs ε ℓ hAℓ X C).2, and_comm]
    refine and_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
    simp only [Finset.mem_insert_self, true_imp_iff]
  obtain ⟨hP, -⟩ := hne C hCW hnC hI
  have h1P : (1 : K) - ∏ e ∈ C, v e ≠ 0 := sub_ne_zero.mpr (Ne.symm hP)
  have hbc := combQA_gap_blockSum_ideal arcs ε (combQA_gap_g v) hC0 hI
  have hb2 := combQA_gap_blockSum_ideal arcs ε (combQA_gap_g v2) hC0 hI
  have t1 : (if combQA_gap_Compat arcs2 ε C (insert ℓ C) then
      combQA_gap_term arcs2 ε (combQA_gap_g v) C else 0) =
      combQA_blockSum arcs ε (combQA_gap_g v) C * combQA_gap_g v C := by
    have hc : combQA_gap_Compat arcs2 ε C (insert ℓ C) :=
      (hc2 C).mpr ⟨fun a ha _ h2 ↦ hI a ha h2, fun _ ↦ hnC⟩
    simp only [hc, ↓reduceIte]
    rw [hterm0 C hℓC]
    unfold combQA_gap_term
    simp only [hC0, ↓reduceIte]
  have hterm : ∀ X ∈ C.ssubsets,
      (v ℓ - 1) * (if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
          combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0) +
        (v ℓ - 1) * (if combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) then
          combQA_gap_term arcs2 ε (combQA_gap_g v) (insert ℓ X) else 0) +
        (if combQA_gap_Compat arcs ε X C then
          combQA_gap_term arcs ε (combQA_gap_g v) X else 0) =
      v ℓ ^ (1 - ε (n, ℓ)) * (if combQA_gap_Compat arcs ε X C then
          combQA_gap_term arcs ε (combQA_gap_g v2) X else 0) := by
    intro X hX
    have hXC := Finset.mem_ssubsets.mp hX
    have hℓX : ℓ ∉ X := fun h ↦ hℓC (hXC.1 h)
    have hins : insert ℓ X ≠ ∅ := (Finset.insert_nonempty ℓ X).ne_empty
    by_cases hc : combQA_gap_Compat arcs ε X C
    swap
    · have hc3 : ¬ combQA_gap_Compat arcs2 ε X (insert ℓ C) := fun h ↦ hc ((hc2 X).mp h).1
      have hc4 : ¬ combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) :=
        fun h ↦ hc ((hc1 X).mp h).1
      simp only [hc, hc3, hc4, ↓reduceIte, add_zero, mul_zero]
    by_cases hnX : n ∈ X
    · have hX0 : X ≠ ∅ := Finset.ne_empty_of_mem hnX
      have hc3 : combQA_gap_Compat arcs2 ε X (insert ℓ C) := (hc2 X).mpr ⟨hc, fun _ ↦ hnX⟩
      have hc4 : combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) :=
        (hc1 X).mpr ⟨hc, fun _ ↦ hnX⟩
      simp only [hc, hc3, hc4, ↓reduceIte]
      rw [hterm0 X hℓX]
      unfold combQA_gap_term
      simp only [hX0, hins, ↓reduceIte]
      by_cases hIX : combQA_gap_IsIdeal arcs X
      · have hih := ih X hXC (hXC.1.trans hCW) hnX
        have hpw := (hne X (hXC.1.trans hCW) hnX hIX).2
          (fun h ↦ hXC.2 (h ▸ hCW))
        rw [combQA_gap_g_apply, combQA_gap_g_apply, combQA_gap_g_apply,
          Finset.prod_insert hℓX, combQA_gap_prod_update_of_mem v n ℓ X hnX]
        have h1pw : (1 : K) - (∏ e ∈ X, v e) * v ℓ ≠ 0 := sub_ne_zero.mpr (Ne.symm hpw)
        generalize combQA_blockSum arcs2 ε (combQA_gap_g v) (insert ℓ X) = B at hih ⊢
        generalize combQA_blockSum arcs ε (combQA_gap_g v2) X = B2 at hih ⊢
        generalize combQA_blockSum arcs ε (combQA_gap_g v) X = Bc at hih ⊢
        generalize ∏ e ∈ X, v e = p at *
        have key : (v ℓ - 1) * (B * (v ℓ * p / (1 - v ℓ * p))) =
            v ℓ ^ (1 - ε (n, ℓ)) * (B2 * (p * v ℓ / (1 - p * v ℓ))) -
              p * v ℓ / (1 - p) * Bc := by
          rw [show (v ℓ - 1) * (B * (v ℓ * p / (1 - v ℓ * p))) =
            B * (v ℓ - 1) * (p * v ℓ / (1 - p * v ℓ)) by ring, hih]
          field_simp
        rw [key]
        ring
      · rw [combQA_gap_blockSum_eq_zero arcs2 ε _ hins (fun h ↦ hIX ((hIiff X).mp h).1),
          combQA_gap_blockSum_eq_zero arcs ε _ hX0 hIX,
          combQA_gap_blockSum_eq_zero arcs ε _ hX0 hIX]
        ring
    · have e1 : (if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
          combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0) =
          if ε (n, ℓ) = 0 then combQA_gap_term arcs ε (combQA_gap_g v2) X else 0 := by
        rw [hterm0 X hℓX, hterm1 X hnX]
        by_cases he : ε (n, ℓ) = 0
        · have hc3 : combQA_gap_Compat arcs2 ε X (insert ℓ C) :=
            (hc2 X).mpr ⟨hc, fun h ↦ absurd he h⟩
          simp only [hc3, he, ↓reduceIte]
        · have hc3 : ¬ combQA_gap_Compat arcs2 ε X (insert ℓ C) :=
            fun h ↦ hnX (((hc2 X).mp h).2 he)
          simp only [hc3, he, ↓reduceIte]
      have e2 : (if combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) then
          combQA_gap_term arcs2 ε (combQA_gap_g v) (insert ℓ X) else 0) = 0 := by
        unfold combQA_gap_term
        rw [combQA_gap_blockSum_eq_zero arcs2 ε _ hins (fun h ↦ hnX ((hIiff X).mp h).2)]
        simp only [zero_mul, ite_self]
      rw [e1, e2, hterm1 X hnX]
      simp only [hc, ↓reduceIte]
      have hε2 : ε (n, ℓ) = 0 ∨ ε (n, ℓ) = 1 := by omega
      rcases hε2 with he | he
      · simp only [he, ↓reduceIte, Nat.sub_zero, pow_one]
        ring
      · simp only [he, one_ne_zero, ↓reduceIte, Nat.sub_self, pow_zero]
        ring
  have hsum : (v ℓ - 1) * (∑ X ∈ C.ssubsets, (if combQA_gap_Compat arcs2 ε X (insert ℓ C) then
        combQA_gap_term arcs2 ε (combQA_gap_g v) X else 0)) +
      (v ℓ - 1) * (∑ X ∈ C.ssubsets,
        (if combQA_gap_Compat arcs2 ε (insert ℓ X) (insert ℓ C) then
          combQA_gap_term arcs2 ε (combQA_gap_g v) (insert ℓ X) else 0)) +
      combQA_blockSum arcs ε (combQA_gap_g v) C =
      v ℓ ^ (1 - ε (n, ℓ)) * combQA_blockSum arcs ε (combQA_gap_g v2) C := by
    rw [hbc, hb2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl hterm
  have e : combQA_blockSum arcs ε (combQA_gap_g v) C * combQA_gap_g v C * (v ℓ - 1) +
      (1 - (∏ e ∈ C, v e) * v ℓ) / (1 - ∏ e ∈ C, v e) *
        combQA_blockSum arcs ε (combQA_gap_g v) C =
      combQA_blockSum arcs ε (combQA_gap_g v) C := by
    rw [combQA_gap_g_apply]
    field_simp
    ring
  rw [hsplit, t1]
  linear_combination hsum + e

end BlockSumLeaf

/-- An oriented tree on the vertex set `W`, built from a single vertex by attaching leaves,
together with its tail sides: `D a` is the set of the vertices of `W` on the side of the tail
of the arc `a`. -/
inductive combQA_gap_IsOTree : Finset V → Finset (V × V) → (V × V → Finset V) → Prop
  /-- A single vertex without arcs. -/
  | single (x : V) (D : V × V → Finset V) : combQA_gap_IsOTree {x} ∅ D
  /-- Attach a new leaf `ℓ` to `n ∈ W` by the arc `n → ℓ`. -/
  | headLeaf (W : Finset V) (arcs : Finset (V × V)) (D D2 : V × V → Finset V) (n ℓ : V) :
      combQA_gap_IsOTree W arcs D → n ∈ W → ℓ ∉ W →
      (∀ a ∈ arcs, D2 a = if n ∈ D a then insert ℓ (D a) else D a) → D2 (n, ℓ) = W →
      combQA_gap_IsOTree (insert ℓ W) (insert (n, ℓ) arcs) D2
  /-- Attach a new leaf `ℓ` to `n ∈ W` by the arc `ℓ → n`. -/
  | tailLeaf (W : Finset V) (arcs : Finset (V × V)) (D D2 : V × V → Finset V) (n ℓ : V) :
      combQA_gap_IsOTree W arcs D → n ∈ W → ℓ ∉ W →
      (∀ a ∈ arcs, D2 a = if n ∈ D a then insert ℓ (D a) else D a) → D2 (ℓ, n) = {ℓ} →
      combQA_gap_IsOTree (insert ℓ W) (insert (ℓ, n) arcs) D2

omit [Fintype V] in
/-- The arcs and the tail sides of an oriented tree on `W` lie in `W`. -/
theorem combQA_gap_isOTree_subset {W : Finset V} {arcs : Finset (V × V)}
    {D : V × V → Finset V} (h : combQA_gap_IsOTree W arcs D) :
    ∀ a ∈ arcs, a.1 ∈ W ∧ a.2 ∈ W ∧ D a ⊆ W := by
  induction h with
  | single x D =>
    intro a ha
    exact absurd ha (Finset.notMem_empty a)
  | headLeaf W arcs D D2 n ℓ _ hn hℓ hD hD0 ih =>
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · refine ⟨Finset.mem_insert_of_mem hn, Finset.mem_insert_self _ _, ?_⟩
      rw [hD0]
      exact Finset.subset_insert _ _
    · obtain ⟨h1, h2, h3⟩ := ih a ha
      refine ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, ?_⟩
      rw [hD a ha]
      split_ifs
      · exact Finset.insert_subset_insert _ h3
      · exact h3.trans (Finset.subset_insert _ _)
  | tailLeaf W arcs D D2 n ℓ _ hn hℓ hD hD0 ih =>
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · refine ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hn, ?_⟩
      rw [hD0]
      exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    · obtain ⟨h1, h2, h3⟩ := ih a ha
      refine ⟨Finset.mem_insert_of_mem h1, Finset.mem_insert_of_mem h2, ?_⟩
      rw [hD a ha]
      split_ifs
      · exact Finset.insert_subset_insert _ h3
      · exact h3.trans (Finset.subset_insert _ _)

section BlockSumTree

variable {K : Type*} [Field K]

omit [Fintype V] in
/-- The cut products after attaching the leaf `ℓ` to `n` are the cut products of the smaller
tree for the weights with `v_n` multiplied by `v_ℓ`. -/
theorem combQA_gap_prod_tailSide_insert (W : Finset V) (D D2 : V × V → Finset V) (n ℓ : V)
    (hℓ : ℓ ∉ W) (v : V → K) (a : V × V) (hDa : D a ⊆ W)
    (hD : D2 a = if n ∈ D a then insert ℓ (D a) else D a) :
    ∏ z ∈ D2 a, v z = ∏ z ∈ D a, Function.update v n (v n * v ℓ) z := by
  rw [hD]
  split_ifs with h
  · rw [Finset.prod_insert (fun h2 ↦ hℓ (hDa h2)), combQA_gap_prod_update_of_mem v n ℓ (D a) h]
    ring
  · rw [combQA_gap_prod_update_of_notMem v n _ (D a) h]

/-- The block grouping for an oriented tree built by attaching leaves: if `∏_{e ∈ W} v_e = 1`,
no cut product and no product over a proper non-empty order ideal equals `1`, then the block
sum of `W` is `∏_a U_a^{ε_a} / (1 - U_a)`. -/
theorem combQA_gap_blockSum_otree {W : Finset V} {arcs : Finset (V × V)}
    {D : V × V → Finset V} (h : combQA_gap_IsOTree W arcs D) :
    ∀ (ε : V × V → ℕ) (v : V → K), (∀ a ∈ arcs, ε a ≤ 1) → ∏ e ∈ W, v e = 1 →
      (∀ a ∈ arcs, ∏ z ∈ D a, v z ≠ 1) →
      (∀ C ⊆ W, C ≠ ∅ → C ≠ W → combQA_gap_IsIdeal arcs C → ∏ e ∈ C, v e ≠ 1) →
      combQA_blockSum arcs ε (combQA_gap_g v) W =
        ∏ a ∈ arcs, (∏ z ∈ D a, v z) ^ ε a / (1 - ∏ z ∈ D a, v z) := by
  induction h with
  | single x D =>
    intro ε v _ _ _ _
    have hI : combQA_gap_IsIdeal (∅ : Finset (V × V)) {x} :=
      fun a ha ↦ absurd ha (Finset.notMem_empty a)
    rw [Finset.prod_empty,
      combQA_gap_blockSum_ideal ∅ ε _ (Finset.singleton_nonempty x).ne_empty hI]
    have hss : ({x} : Finset V).ssubsets = {∅} := by
      ext X
      simp [Finset.ssubset_singleton_iff]
    rw [hss, Finset.sum_singleton]
    have hc : combQA_gap_Compat (∅ : Finset (V × V)) ε ∅ {x} :=
      fun a ha ↦ absurd ha (Finset.notMem_empty a)
    simp only [hc, ↓reduceIte, combQA_gap_term, combQA_gap_blockSum_empty, mul_one]
  | headLeaf W arcs D D2 n ℓ hT hn hℓ hD hD0 ih =>
    intro ε v hε hprod hU hC
    have hsub := combQA_gap_isOTree_subset hT
    have hA : ∀ a ∈ arcs, a.1 ∈ W ∧ a.2 ∈ W := fun a ha ↦ ⟨(hsub a ha).1, (hsub a ha).2.1⟩
    have hnℓ : n ≠ ℓ := fun h ↦ hℓ (h ▸ hn)
    have ha0 : (n, ℓ) ∉ arcs := fun h ↦ hℓ (hA _ h).2
    have hprodW : (∏ e ∈ W, v e) * v ℓ = 1 := by
      rw [← hprod, Finset.prod_insert hℓ]
      ring
    have hw1 : v ℓ ≠ 1 := by
      intro h
      have h2 := hU (n, ℓ) (Finset.mem_insert_self _ _)
      rw [hD0] at h2
      rw [h, mul_one] at hprodW
      exact h2 hprodW
    have hprod2 : ∏ e ∈ W, Function.update v n (v n * v ℓ) e = 1 := by
      rw [combQA_gap_prod_update_of_mem v n ℓ W hn, hprodW]
    have hD2 : ∀ a ∈ arcs, ∏ z ∈ D2 a, v z = ∏ z ∈ D a, Function.update v n (v n * v ℓ) z :=
      fun a ha ↦ combQA_gap_prod_tailSide_insert W D D2 n ℓ hℓ v a (hsub a ha).2.2 (hD a ha)
    -- order ideals of the larger tree
    have hidealSame : ∀ C ⊆ W, combQA_gap_IsIdeal arcs C →
        combQA_gap_IsIdeal (insert (n, ℓ) arcs) C := by
      intro C hCW hIC
      rw [combQA_gap_isIdeal_insert_arc]
      exact ⟨fun h ↦ absurd (hCW h) hℓ, hIC⟩
    have hidealIns : ∀ C ⊆ W, n ∈ C → combQA_gap_IsIdeal arcs C →
        combQA_gap_IsIdeal (insert (n, ℓ) arcs) (insert ℓ C) := by
      intro C hCW hnC hIC
      rw [combQA_gap_isIdeal_insert_arc, combQA_gap_isIdeal_insert_vertex arcs ℓ
        (fun a ha ↦ ⟨fun h ↦ hℓ (h ▸ (hA a ha).1), fun h ↦ hℓ (h ▸ (hA a ha).2)⟩)]
      exact ⟨fun _ ↦ Finset.mem_insert_of_mem hnC, hIC⟩
    have hneSame : ∀ C ⊆ W, C ≠ insert ℓ W := fun C hCW h ↦
      hℓ (hCW (by rw [h]; exact Finset.mem_insert_self ℓ W))
    have hneIns : ∀ C ⊆ W, C ≠ W → insert ℓ C ≠ insert ℓ W := fun C hCW hCne h ↦
      hCne (by rw [← Finset.erase_insert (fun h2 ↦ hℓ (hCW h2)), h, Finset.erase_insert hℓ])
    have hih := ih ε (Function.update v n (v n * v ℓ))
      (fun a ha ↦ hε a (Finset.mem_insert_of_mem ha)) hprod2
      (fun a ha ↦ by rw [← hD2 a ha]; exact hU a (Finset.mem_insert_of_mem ha)) ?_
    · have haux := combQA_gap_headLeaf_aux arcs ε W n ℓ hn hℓ hA
        (hε _ (Finset.mem_insert_self _ _)) v ?_ W subset_rfl hn
      · rw [hprodW, sub_self, zero_div, zero_mul, sub_zero] at haux
        have hRHS : ∏ a ∈ arcs, (∏ z ∈ D2 a, v z) ^ ε a / (1 - ∏ z ∈ D2 a, v z) =
            ∏ a ∈ arcs, (∏ z ∈ D a, Function.update v n (v n * v ℓ) z) ^ ε a /
              (1 - ∏ z ∈ D a, Function.update v n (v n * v ℓ) z) :=
          Finset.prod_congr rfl fun a ha ↦ by rw [hD2 a ha]
        rw [Finset.prod_insert ha0, hD0, hRHS, ← hih]
        have hw0 : v ℓ ≠ 0 := right_ne_zero_of_mul_eq_one hprodW
        have hPW : ∏ e ∈ W, v e = (v ℓ)⁻¹ := eq_inv_of_mul_eq_one_left hprodW
        have hw2 : v ℓ - 1 ≠ 0 := sub_ne_zero.mpr hw1
        have h1 : (1 : K) - (v ℓ)⁻¹ = (v ℓ - 1) / v ℓ := by
          field_simp
        rw [hPW, h1, eq_div_of_mul_eq hw2 haux]
        have hε2 : ε (n, ℓ) = 0 ∨ ε (n, ℓ) = 1 := by
          have := hε _ (Finset.mem_insert_self (n, ℓ) arcs)
          omega
        rcases hε2 with he | he
        · simp only [he, Nat.sub_zero, pow_one, pow_zero]
          field_simp
        · simp only [he, Nat.sub_self, pow_zero, pow_one]
          field_simp
      · intro C hCW hnC hIC
        refine ⟨hC C (hCW.trans (Finset.subset_insert _ _)) (Finset.ne_empty_of_mem hnC)
          (hneSame C hCW) (hidealSame C hCW hIC), fun hCne ↦ ?_⟩
        have h2 := hC (insert ℓ C) (Finset.insert_subset_insert _ hCW)
          (Finset.insert_nonempty ℓ C).ne_empty (hneIns C hCW hCne) (hidealIns C hCW hnC hIC)
        rwa [Finset.prod_insert (fun h3 ↦ hℓ (hCW h3)), mul_comm] at h2
    · intro C hCW hC0 hCne hIC
      by_cases hnC : n ∈ C
      · rw [combQA_gap_prod_update_of_mem v n ℓ C hnC]
        have h2 := hC (insert ℓ C) (Finset.insert_subset_insert _ hCW)
          (Finset.insert_nonempty ℓ C).ne_empty (hneIns C hCW hCne) (hidealIns C hCW hnC hIC)
        rwa [Finset.prod_insert (fun h3 ↦ hℓ (hCW h3)), mul_comm] at h2
      · rw [combQA_gap_prod_update_of_notMem v n _ C hnC]
        exact hC C (hCW.trans (Finset.subset_insert _ _)) hC0 (hneSame C hCW)
          (hidealSame C hCW hIC)
  | tailLeaf W arcs D D2 n ℓ hT hn hℓ hD hD0 ih =>
    intro ε v hε hprod hU hC
    have hsub := combQA_gap_isOTree_subset hT
    have hA : ∀ a ∈ arcs, a.1 ∈ W ∧ a.2 ∈ W := fun a ha ↦ ⟨(hsub a ha).1, (hsub a ha).2.1⟩
    have hnℓ : n ≠ ℓ := fun h ↦ hℓ (h ▸ hn)
    have ha0 : (ℓ, n) ∉ arcs := fun h ↦ hℓ (hA _ h).1
    have hprodW : (∏ e ∈ W, v e) * v ℓ = 1 := by
      rw [← hprod, Finset.prod_insert hℓ]
      ring
    have hw1 : v ℓ ≠ 1 := by
      have h2 := hU (ℓ, n) (Finset.mem_insert_self _ _)
      rwa [hD0, Finset.prod_singleton] at h2
    have hprod2 : ∏ e ∈ W, Function.update v n (v n * v ℓ) e = 1 := by
      rw [combQA_gap_prod_update_of_mem v n ℓ W hn, hprodW]
    have hD2 : ∀ a ∈ arcs, ∏ z ∈ D2 a, v z = ∏ z ∈ D a, Function.update v n (v n * v ℓ) z :=
      fun a ha ↦ combQA_gap_prod_tailSide_insert W D D2 n ℓ hℓ v a (hsub a ha).2.2 (hD a ha)
    -- order ideals of the larger tree
    have hidealSame : ∀ C ⊆ W, n ∉ C → combQA_gap_IsIdeal arcs C →
        combQA_gap_IsIdeal (insert (ℓ, n) arcs) C := by
      intro C _ hnC hIC
      rw [combQA_gap_isIdeal_insert_arc]
      exact ⟨fun h ↦ absurd h hnC, hIC⟩
    have hidealIns : ∀ C ⊆ W, combQA_gap_IsIdeal arcs C →
        combQA_gap_IsIdeal (insert (ℓ, n) arcs) (insert ℓ C) := by
      intro C hCW hIC
      rw [combQA_gap_isIdeal_insert_arc, combQA_gap_isIdeal_insert_vertex arcs ℓ
        (fun a ha ↦ ⟨fun h ↦ hℓ (h ▸ (hA a ha).1), fun h ↦ hℓ (h ▸ (hA a ha).2)⟩)]
      exact ⟨fun _ ↦ Finset.mem_insert_self ℓ C, hIC⟩
    have hneSame : ∀ C ⊆ W, C ≠ insert ℓ W := fun C hCW h ↦
      hℓ (hCW (by rw [h]; exact Finset.mem_insert_self ℓ W))
    have hneIns : ∀ C ⊆ W, C ≠ W → insert ℓ C ≠ insert ℓ W := fun C hCW hCne h ↦
      hCne (by rw [← Finset.erase_insert (fun h2 ↦ hℓ (hCW h2)), h, Finset.erase_insert hℓ])
    have hih := ih ε (Function.update v n (v n * v ℓ))
      (fun a ha ↦ hε a (Finset.mem_insert_of_mem ha)) hprod2
      (fun a ha ↦ by rw [← hD2 a ha]; exact hU a (Finset.mem_insert_of_mem ha)) ?_
    · have haux := (combQA_gap_tailLeaf_aux arcs ε W n ℓ hn hℓ hA
        (hε _ (Finset.mem_insert_self _ _)) v hw1 ?_ W subset_rfl).2 hn
      · have hRHS : ∏ a ∈ arcs, (∏ z ∈ D2 a, v z) ^ ε a / (1 - ∏ z ∈ D2 a, v z) =
            ∏ a ∈ arcs, (∏ z ∈ D a, Function.update v n (v n * v ℓ) z) ^ ε a /
              (1 - ∏ z ∈ D a, Function.update v n (v n * v ℓ) z) :=
          Finset.prod_congr rfl fun a ha ↦ by rw [hD2 a ha]
        rw [Finset.prod_insert ha0, hD0, Finset.prod_singleton, hRHS, ← hih, haux]
      · intro C hCW hnC hC0 hIC
        have hCne : C ≠ W := fun h ↦ hnC (h ▸ hn)
        refine ⟨hC C (hCW.trans (Finset.subset_insert _ _)) hC0 (hneSame C hCW)
          (hidealSame C hCW hnC hIC), ?_⟩
        have h2 := hC (insert ℓ C) (Finset.insert_subset_insert _ hCW)
          (Finset.insert_nonempty ℓ C).ne_empty (hneIns C hCW hCne) (hidealIns C hCW hIC)
        rwa [Finset.prod_insert (fun h3 ↦ hℓ (hCW h3)), mul_comm] at h2
    · intro C hCW hC0 hCne hIC
      by_cases hnC : n ∈ C
      · rw [combQA_gap_prod_update_of_mem v n ℓ C hnC]
        have h2 := hC (insert ℓ C) (Finset.insert_subset_insert _ hCW)
          (Finset.insert_nonempty ℓ C).ne_empty (hneIns C hCW hCne) (hidealIns C hCW hIC)
        rwa [Finset.prod_insert (fun h3 ↦ hℓ (hCW h3)), mul_comm] at h2
      · rw [combQA_gap_prod_update_of_notMem v n _ C hnC]
        exact hC C (hCW.trans (Finset.subset_insert _ _)) hC0 (hneSame C hCW)
          (hidealSame C hCW hnC hIC)

end BlockSumTree

/-- Growing a subtree by one vertex: if `W` carries the oriented tree induced by `G` (with the
tail sides cut down to `W`) and is connected, and `w ∉ W` is adjacent to `z ∈ W`, then the
same holds for `W ∪ {w}`. -/
theorem combQA_gap_isOTree_grow (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) (W : Finset V) {z w : V} (hz : z ∈ W) (hw : w ∉ W)
    (hzw : G.Adj z w)
    (hT : combQA_gap_IsOTree W (arcs.filter (fun a ↦ a.1 ∈ W ∧ a.2 ∈ W))
      (fun a ↦ combQA_tailSide G a ∩ W))
    (hconn : ∀ S : Finset V, (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → (x ∈ S ↔ y ∈ S)) →
      ∀ x ∈ W, ∀ y ∈ W, (x ∈ S ↔ y ∈ S)) :
    combQA_gap_IsOTree (insert w W)
        (arcs.filter (fun a ↦ a.1 ∈ insert w W ∧ a.2 ∈ insert w W))
        (fun a ↦ combQA_tailSide G a ∩ insert w W) ∧
      ∀ S : Finset V, (∀ x ∈ insert w W, ∀ y ∈ insert w W, G.Adj x y → (x ∈ S ↔ y ∈ S)) →
        ∀ x ∈ insert w W, ∀ y ∈ insert w W, (x ∈ S ↔ y ∈ S) := by
  -- the two sides of the edge `{z, w}` are constant on `W`
  have hside : ∀ a : V × V, s(a.1, a.2) = s(z, w) → ∀ x ∈ W, ∀ y ∈ W,
      (x ∈ combQA_tailSide G a ↔ y ∈ combQA_tailSide G a) := by
    intro a ha
    refine hconn (combQA_tailSide G a) fun x hx y hy hxy ↦ combQA_gap_tailSide_adj G a hxy ?_
    rw [ha]
    intro h
    rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact hw (h2 ▸ hy)
    · exact hw (h1 ▸ hx)
  have hE : ∀ x ∈ W, x ∈ combQA_tailSide G (z, w) := fun x hx ↦
    (hside (z, w) rfl x hx z hz).mpr (combQA_gap_tail_mem G (z, w))
  have hwE : w ∉ combQA_tailSide G (z, w) := combQA_gap_head_notMem G hG (a := (z, w)) hzw
  have hE2 : ∀ x ∈ W, x ∉ combQA_tailSide G (w, z) := fun x hx h ↦
    combQA_gap_head_notMem G hG (a := (w, z)) hzw.symm
      ((hside (w, z) Sym2.eq_swap x hx z hz).mp h)
  -- `z` is the only neighbour of `w` in `W`
  have huniq : ∀ x ∈ W, G.Adj x w → x = z := by
    intro x hx hxw
    by_contra hne
    refine hwE ((combQA_gap_tailSide_adj G (z, w) hxw ?_).mp (hE x hx))
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact hne h1
    · have h2 : x = w := h1
      exact hw (h2 ▸ hx)
  have hcut : ∀ a ∈ arcs.filter (fun a ↦ a.1 ∈ W ∧ a.2 ∈ W),
      combQA_tailSide G a ∩ insert w W = if z ∈ combQA_tailSide G a ∩ W then
        insert w (combQA_tailSide G a ∩ W) else combQA_tailSide G a ∩ W := by
    intro a ha
    obtain ⟨-, ha1, ha2⟩ := Finset.mem_filter.mp ha
    have hiff : z ∈ combQA_tailSide G a ↔ w ∈ combQA_tailSide G a := by
      refine combQA_gap_tailSide_adj G a hzw ?_
      intro h
      rcases Sym2.eq_iff.mp h with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hw (h2 ▸ ha2)
      · exact hw (h2 ▸ ha1)
    by_cases hza : z ∈ combQA_tailSide G a
    · simp only [Finset.mem_inter, hza, hz, and_self, ↓reduceIte]
      exact Finset.inter_insert_of_mem (hiff.mp hza)
    · simp only [Finset.mem_inter, hza, false_and, ↓reduceIte]
      exact Finset.inter_insert_of_notMem (mt hiff.mpr hza)
  have hconn2 : ∀ S : Finset V,
      (∀ x ∈ insert w W, ∀ y ∈ insert w W, G.Adj x y → (x ∈ S ↔ y ∈ S)) →
        ∀ x ∈ insert w W, ∀ y ∈ insert w W, (x ∈ S ↔ y ∈ S) := by
    intro S hS x hx y hy
    have hW : ∀ x ∈ W, (x ∈ S ↔ z ∈ S) := fun x hx ↦
      hconn S (fun a ha b hb hab ↦
        hS a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb) hab) x hx z hz
    have hwz : w ∈ S ↔ z ∈ S :=
      (hS z (Finset.mem_insert_of_mem hz) w (Finset.mem_insert_self _ _) hzw).symm
    have hall : ∀ x ∈ insert w W, (x ∈ S ↔ z ∈ S) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hwz
      · exact hW x hx
    exact (hall x hx).trans (hall y hy).symm
  refine ⟨?_, hconn2⟩
  rcases (ho.1 z w).mp hzw with harc | harc
  · -- the new arc is `z → w`
    have hfilter : arcs.filter (fun a ↦ a.1 ∈ insert w W ∧ a.2 ∈ insert w W) =
        insert (z, w) (arcs.filter (fun a ↦ a.1 ∈ W ∧ a.2 ∈ W)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ha, h1, h2⟩
        have hadj : G.Adj a.1 a.2 := (ho.1 a.1 a.2).mpr (Or.inl ha)
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hadj.ne
          · have h3 := huniq a.2 h2 (h1 ▸ hadj.symm)
            refine absurd ?_ (ho.2 z w harc)
            rw [← h1, ← h3]
            exact ha
        · rcases h2 with h2 | h2
          · exact Or.inl (Prod.ext (huniq a.1 h1 (h2 ▸ hadj)) h2)
          · exact Or.inr ⟨ha, h1, h2⟩
      · rintro (rfl | ⟨ha, h1, h2⟩)
        · exact ⟨harc, Or.inr hz, Or.inl rfl⟩
        · exact ⟨ha, Or.inr h1, Or.inr h2⟩
    rw [hfilter]
    refine combQA_gap_IsOTree.headLeaf W _ _ _ z w hT hz hw hcut ?_
    rw [Finset.inter_insert_of_notMem hwE]
    exact Finset.inter_eq_right.mpr fun x hx ↦ hE x hx
  · -- the new arc is `w → z`
    have hfilter : arcs.filter (fun a ↦ a.1 ∈ insert w W ∧ a.2 ∈ insert w W) =
        insert (w, z) (arcs.filter (fun a ↦ a.1 ∈ W ∧ a.2 ∈ W)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨ha, h1, h2⟩
        have hadj : G.Adj a.1 a.2 := (ho.1 a.1 a.2).mpr (Or.inl ha)
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hadj.ne
          · exact Or.inl (Prod.ext h1 (huniq a.2 h2 (h1 ▸ hadj.symm)))
        · rcases h2 with h2 | h2
          · have h3 := huniq a.1 h1 (h2 ▸ hadj)
            refine absurd ?_ (ho.2 w z harc)
            rw [← h2, ← h3]
            exact ha
          · exact Or.inr ⟨ha, h1, h2⟩
      · rintro (rfl | ⟨ha, h1, h2⟩)
        · exact ⟨harc, Or.inl rfl, Or.inr hz⟩
        · exact ⟨ha, Or.inr h1, Or.inr h2⟩
    rw [hfilter]
    refine combQA_gap_IsOTree.tailLeaf W _ _ _ z w hT hz hw hcut ?_
    rw [Finset.inter_insert_of_mem (combQA_gap_tail_mem G (w, z))]
    have hempty : combQA_tailSide G (w, z) ∩ W = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx ↦
        hE2 x (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1
    rw [hempty]
    rfl

/-- An oriented finite tree, with the tail sides `D_a`, is built from a vertex by attaching
leaves. -/
theorem combQA_gap_isOTree_of_tree (G : SimpleGraph V) (hG : G.IsTree) (arcs : Finset (V × V))
    (ho : combQA_IsOrientation G arcs) :
    combQA_gap_IsOTree Finset.univ arcs (combQA_tailSide G) := by
  have key : ∀ (m : ℕ) (W : Finset V), Wᶜ.card = m → W.Nonempty →
      combQA_gap_IsOTree W (arcs.filter (fun a ↦ a.1 ∈ W ∧ a.2 ∈ W))
        (fun a ↦ combQA_tailSide G a ∩ W) →
      (∀ S : Finset V, (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → (x ∈ S ↔ y ∈ S)) →
        ∀ x ∈ W, ∀ y ∈ W, (x ∈ S ↔ y ∈ S)) →
      combQA_gap_IsOTree Finset.univ arcs (combQA_tailSide G) := by
    intro m
    induction m with
    | zero =>
      intro W hcard _ hT _
      have hW : W = Finset.univ := by
        rw [← Finset.compl_eq_empty_iff]
        exact Finset.card_eq_zero.mp hcard
      subst hW
      have h1 : arcs.filter (fun a ↦ a.1 ∈ (Finset.univ : Finset V) ∧
          a.2 ∈ (Finset.univ : Finset V)) = arcs := by
        simp
      have h2 : (fun a ↦ combQA_tailSide G a ∩ Finset.univ) = combQA_tailSide G := by
        funext a
        exact Finset.inter_univ _
      rw [h1, h2] at hT
      exact hT
    | succ m ih =>
      intro W hcard hne hT hconn
      have hW : W ≠ Finset.univ := by
        intro h
        rw [h, Finset.compl_univ, Finset.card_empty] at hcard
        omega
      obtain ⟨z, w, hzw, hz, hw⟩ := combQA_gap_exists_boundary G hG.connected W hne hW
      obtain ⟨hT2, hconn2⟩ := combQA_gap_isOTree_grow G hG arcs ho W hz hw hzw hT hconn
      refine ih (insert w W) ?_ (Finset.insert_nonempty w W) hT2 hconn2
      rw [Finset.compl_insert, Finset.card_erase_of_mem (Finset.mem_compl.mpr hw), hcard]
      rfl
  obtain ⟨x₀⟩ := hG.connected.nonempty
  refine key _ {x₀} rfl (Finset.singleton_nonempty x₀) ?_ ?_
  · have h1 : arcs.filter (fun a ↦ a.1 ∈ ({x₀} : Finset V) ∧ a.2 ∈ ({x₀} : Finset V)) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun a ha h ↦ ?_
      have hadj : G.Adj a.1 a.2 := (ho.1 a.1 a.2).mpr (Or.inl ha)
      exact hadj.ne ((Finset.mem_singleton.mp h.1).trans (Finset.mem_singleton.mp h.2).symm)
    rw [h1]
    exact combQA_gap_IsOTree.single x₀ _
  · intro S _ x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]


/-- **TAp4** (l.2704-2720), the block grouping, as an identity of rational functions on
`∏_e v_e = 1` over any field. Let `ε_a ∈ {0, 1}`. If no cut product `U_a` and no `U_C`, `C` a
proper non-empty order ideal, equals `1`, then the sum over the ordered partitions into
equal-time blocks compatible with the arcs of the prefix factors `U_C / (1 - U_C)` equals
`∏_a U_a^{ε_a} / (1 - U_a)`. -/
theorem combQA_block_grouping {K : Type*} [Field K] (G : SimpleGraph V) (hG : G.IsTree)
    (arcs : Finset (V × V)) (ho : combQA_IsOrientation G arcs) (ε : V × V → ℕ)
    (hε : ∀ a ∈ arcs, ε a ≤ 1) (v : V → K) (hprod : ∏ e, v e = 1)
    (hU : ∀ a ∈ arcs, combQA_cutProd G v a ≠ 1)
    (hC : ∀ C : Finset V, C.Nonempty → C ≠ Finset.univ → (∀ a ∈ arcs, a.2 ∈ C → a.1 ∈ C) →
      ∏ e ∈ C, v e ≠ 1) :
    combQA_blockSum arcs ε (fun C ↦ (∏ e ∈ C, v e) / (1 - ∏ e ∈ C, v e)) Finset.univ =
      ∏ a ∈ arcs, combQA_cutProd G v a ^ ε a / (1 - combQA_cutProd G v a) := by
  have hT := combQA_gap_isOTree_of_tree G hG arcs ho
  exact combQA_gap_blockSum_otree hT ε v hε hprod hU
    (fun C _ hC0 hC1 hI ↦ hC C (Finset.nonempty_of_ne_empty hC0) hC1 hI)

end Ising3D
