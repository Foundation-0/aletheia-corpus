import Ising.Shared.Lattice.CurrentResponse.Definitions
import Ising.Shared.Criticality.InfraredBounds.Torus

/-!
# Random-current responses: two disjoint short paths around the plaquette hole

Geometry of the torus `(ℤ/L)³` with the four bonds of the elementary plaquette removed
(`curResp_holedTorus`). For `L ≥ 5` the diagonal corners `0 ↦ 2` and `1 ↦ 3` of the plaquette are
joined in the holed torus by two vertex-disjoint paths of length four,
`(0,0,0) → (0,0,1) → (1,0,1) → (1,1,1) → (1,1,0)` and
`(1,0,0) → (1,0,-1) → (0,0,-1) → (0,1,-1) → (0,1,0)`, and at most `60` bonds of the holed
torus touch them.

* `curResp_corner_eq_zero`, `curResp_corner_eq_one`, `curResp_corner_eq_two`,
  `curResp_corner_eq_three`: the corners as explicit vectors.
* `curResp_holed_adj`: a unit step leaving the plane `z = 0` is a bond of the holed torus.
* `curResp_card_filter_le`: at most `6 |W|` bonds of the torus touch a set of sites `W`.
* `curResp_torus_paths`: the two paths and the bound on the bonds touching them.
-/

namespace Ising3D

noncomputable section

/-- The corner `0` of the plaquette is the origin `(0, 0, 0)`. -/
theorem curResp_corner_eq_zero (L : ℕ) : curResp_corner L 0 = ![0, 0, 0] := by
  funext j; fin_cases j <;> simp [curResp_corner]

/-- The corner `1` of the plaquette is `e₀ = (1, 0, 0)`. -/
theorem curResp_corner_eq_one (L : ℕ) : curResp_corner L 1 = ![1, 0, 0] := by
  funext j; fin_cases j <;> simp [curResp_corner, infraUnit]

/-- The corner `2` of the plaquette is `e₀ + e₁ = (1, 1, 0)`. -/
theorem curResp_corner_eq_two (L : ℕ) : curResp_corner L 2 = ![1, 1, 0] := by
  funext j; fin_cases j <;> simp [curResp_corner, infraUnit]

/-- The corner `3` of the plaquette is `e₁ = (0, 1, 0)`. -/
theorem curResp_corner_eq_three (L : ℕ) : curResp_corner L 3 = ![0, 1, 0] := by
  funext j; fin_cases j <;> simp [curResp_corner, infraUnit]

/-- All four corners of the plaquette lie in the plane `z = 0`. -/
theorem curResp_corner_apply_two (L : ℕ) (k : Fin 4) : curResp_corner L k 2 = 0 := by
  fin_cases k <;> simp [curResp_corner, infraUnit]

/-- A unit step `u ↔ v` of the torus with an endpoint off the plane `z = 0` is an adjacency of
the holed torus: the removed plaquette bonds have both endpoints in that plane. -/
theorem curResp_holed_adj (L : ℕ) [NeZero L] {u v : InfraSite L} (i : Fin 3)
    (h : v = u + infraUnit L i ∨ u = v + infraUnit L i) (hz : u 2 ≠ 0 ∨ v 2 ≠ 0)
    (hne : u ≠ v) :
    (SimpleGraph.fromEdgeSet (curResp_holedTorus L : Set (Sym2 (InfraSite L)))).Adj u v := by
  rw [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
  refine ⟨?_, hne⟩
  rw [curResp_holedTorus, Finset.mem_sdiff]
  refine ⟨infraEdges_mk_mem_iff.2 ⟨i, h⟩, fun hmem ↦ ?_⟩
  have key : ∀ x ∈ s(u, v), x 2 = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with he | he | he | he <;> rw [he] at hx <;>
      rcases Sym2.mem_iff.1 hx with rfl | rfl <;> exact curResp_corner_apply_two L _
  rcases hz with hz | hz
  · exact hz (key u (Sym2.mem_mk_left u v))
  · exact hz (key v (Sym2.mem_mk_right u v))

/-- At most `6 |W|` bonds of a subset `E` of the torus bonds satisfy a property `Q` forcing an
endpoint in `W`: every bond at a site `x` is one of `s(x, x + e_i)`, `s(x - e_i, x)`. -/
theorem curResp_card_filter_le (L : ℕ) [NeZero L] (E : Finset (Sym2 (InfraSite L)))
    (hE : E ⊆ infraEdges L) (W : Finset (InfraSite L)) (Q : Sym2 (InfraSite L) → Prop)
    {hd : DecidablePred Q} (hQ : ∀ e ∈ E, Q e → ∃ x ∈ e, x ∈ W) :
    (E.filter Q).card ≤ 6 * W.card := by
  classical
  let B : InfraSite L → Finset (Sym2 (InfraSite L)) := fun x ↦
    (Finset.univ.image fun i ↦ s(x, x + infraUnit L i)) ∪
      (Finset.univ.image fun i ↦ s(x - infraUnit L i, x))
  have hB : ∀ x, (B x).card ≤ 6 := by
    intro x
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
      (f := fun i ↦ s(x, x + infraUnit L i))
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
      (f := fun i ↦ s(x - infraUnit L i, x))
    rw [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  have hsub : E.filter Q ⊆ W.biUnion B := by
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨x, hxe, hxW⟩ := hQ e he.1 he.2
    obtain ⟨⟨y, i⟩, -, rfl⟩ := Finset.mem_image.1 (hE he.1)
    rw [Finset.mem_biUnion]
    refine ⟨x, hxW, ?_⟩
    rcases Sym2.mem_iff.1 hxe with rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, ?_⟩)
      simp only [add_sub_cancel_right]
  calc (E.filter Q).card ≤ (W.biUnion B).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ W, (B x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ W, 6 := Finset.sum_le_sum fun x _ ↦ hB x
    _ = 6 * W.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- At most `6 (|p| + 1 + |p'| + 1)` bonds of a subset `E` of the torus bonds have an endpoint
on one of two walks `p`, `p'` (for any decidability instance of the touching predicate). -/
theorem curResp_card_touch_le (L : ℕ) [NeZero L] {G : SimpleGraph (InfraSite L)}
    {a b c d : InfraSite L} (p : G.Walk a b) (p' : G.Walk c d) (E : Finset (Sym2 (InfraSite L)))
    (hE : E ⊆ infraEdges L)
    {hd : DecidablePred fun e : Sym2 (InfraSite L) ↦ ∃ x ∈ e, x ∈ p.support ∨ x ∈ p'.support} :
    (E.filter fun e ↦ ∃ x ∈ e, x ∈ p.support ∨ x ∈ p'.support).card ≤
      6 * (p.length + 1 + (p'.length + 1)) := by
  classical
  refine (curResp_card_filter_le L E hE (p.support.toFinset ∪ p'.support.toFinset) _
    fun e _ he ↦ ?_).trans ?_
  · obtain ⟨x, hxe, hx⟩ := he
    exact ⟨x, hxe, by rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset]; exact hx⟩
  · rw [← SimpleGraph.Walk.length_support, ← SimpleGraph.Walk.length_support]
    exact Nat.mul_le_mul_left 6 ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (List.toFinset_card_le _) (List.toFinset_card_le _)))

open Classical in
/-- For `L ≥ 5` the holed torus contains vertex-disjoint paths of length four from corner `0` to
corner `2` and from corner `1` to corner `3` of the removed plaquette, namely
`(0,0,0) → (0,0,1) → (1,0,1) → (1,1,1) → (1,1,0)` and
`(1,0,0) → (1,0,-1) → (0,0,-1) → (0,1,-1) → (0,1,0)`; at most `60` bonds of the holed torus
have an endpoint on one of the two paths. -/
theorem curResp_torus_paths (L : ℕ) [NeZero L] (hL : 5 ≤ L) :
    ∃ (p : (SimpleGraph.fromEdgeSet (curResp_holedTorus L : Set (Sym2 (InfraSite L)))).Walk
        (curResp_corner L 0) (curResp_corner L 2))
      (p' : (SimpleGraph.fromEdgeSet (curResp_holedTorus L : Set (Sym2 (InfraSite L)))).Walk
        (curResp_corner L 1) (curResp_corner L 3)),
      p.IsPath ∧ p'.IsPath ∧ List.Disjoint p.support p'.support ∧ p.length = 4 ∧
        p'.length = 4 ∧
        ((curResp_holedTorus L).filter
          (fun e ↦ ∃ x ∈ e, x ∈ p.support ∨ x ∈ p'.support)).card ≤ 60 := by
  have h10 : (1 : ZMod L) ≠ 0 := infra_one_ne_zero (by omega)
  have h2 : (1 : ZMod L) + 1 ≠ 0 := infra_two_ne_zero (by omega)
  have hn0 : (-1 : ZMod L) ≠ 0 := neg_ne_zero.2 h10
  have h1n : (1 : ZMod L) ≠ -1 := fun h ↦ h2 (eq_neg_iff_add_eq_zero.1 h)
  have hn1 : (-1 : ZMod L) ≠ 1 := fun h ↦ h1n h.symm
  rw [curResp_corner_eq_zero, curResp_corner_eq_one, curResp_corner_eq_two,
    curResp_corner_eq_three]
  have a1 := curResp_holed_adj L (u := ![0, 0, 0]) (v := ![0, 0, 1]) 2
    (Or.inl (by funext j; fin_cases j <;> simp [infraUnit])) (Or.inr (by simp [h10]))
    (by simp [h10.symm])
  have a2 := curResp_holed_adj L (u := ![0, 0, 1]) (v := ![1, 0, 1]) 0
    (Or.inl (by funext j; fin_cases j <;> simp [infraUnit])) (Or.inr (by simp [h10]))
    (by simp [h10.symm])
  have a3 := curResp_holed_adj L (u := ![1, 0, 1]) (v := ![1, 1, 1]) 1
    (Or.inl (by funext j; fin_cases j <;> simp [infraUnit])) (Or.inr (by simp [h10]))
    (by simp [h10.symm])
  have a4 := curResp_holed_adj L (u := ![1, 1, 1]) (v := ![1, 1, 0]) 2
    (Or.inr (by funext j; fin_cases j <;> simp [infraUnit])) (Or.inl (by simp [h10]))
    (by simp [h10])
  have b1 := curResp_holed_adj L (u := ![1, 0, 0]) (v := ![1, 0, -1]) 2
    (Or.inr (by funext j; fin_cases j <;> simp [infraUnit])) (Or.inr (by simp [h10]))
    (by simp [h10])
  have b2 := curResp_holed_adj L (u := ![1, 0, -1]) (v := ![0, 0, -1]) 0
    (Or.inr (by funext j; fin_cases j <;> simp [infraUnit])) (Or.inr (by simp [h10]))
    (by simp [h10])
  have b3 := curResp_holed_adj L (u := ![0, 0, -1]) (v := ![0, 1, -1]) 1
    (Or.inl (by funext j; fin_cases j <;> simp [infraUnit])) (Or.inr (by simp [h10]))
    (by simp [h10.symm])
  have b4 := curResp_holed_adj L (u := ![0, 1, -1]) (v := ![0, 1, 0]) 2
    (Or.inl (by funext j; fin_cases j <;> simp [infraUnit])) (Or.inl (by simp [h10]))
    (by simp [h10])
  refine ⟨.cons a1 (.cons a2 (.cons a3 (.cons a4 .nil))),
    .cons b1 (.cons b2 (.cons b3 (.cons b4 .nil))), ?_, ?_, ?_, rfl, rfl, ?_⟩
  · rw [SimpleGraph.Walk.isPath_def]
    simp [h10, h10.symm]
  · rw [SimpleGraph.Walk.isPath_def]
    simp [h10, h10.symm]
  · simp [h10, h10.symm, hn0, hn1]
  · refine le_trans (curResp_card_touch_le L _ _ _ Finset.sdiff_subset) ?_
    simp

end

end Ising3D
