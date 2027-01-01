/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Bunkbed Conjecture (Problem 19 — Refuted, PNAS 2025)

Formalizes the bunkbed graph `bunkbedGraph G` on `V × Bool` and the
`BunkbedConjecture` statement (refuted by Gladkov, Pak, and Zimin, *PNAS* 2025).
-/

namespace PostMillenniumProblems.Combinatorics

/-- The bunkbed graph `G □ K₂` on `V × Bool`: horizontal edges within each layer
`V × {b}` and vertical edges `(v, false) ~ (v, true)`. -/
def bunkbedGraph {V : Type*} (G : SimpleGraph V) : SimpleGraph (V × Bool) :=
  SimpleGraph.fromRel (fun x y => (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2))

theorem bunkbedGraph_vertical_adj {V : Type*} (G : SimpleGraph V) (v : V) :
    (bunkbedGraph G).Adj (v, false) (v, true) := by
  simp [bunkbedGraph, SimpleGraph.fromRel]

theorem bunkbedGraph_horizontal_adj {V : Type*} (G : SimpleGraph V) {u v : V} (b : Bool)
    (h : G.Adj u v) : (bunkbedGraph G).Adj (u, b) (v, b) := by
  simp [bunkbedGraph, SimpleGraph.fromRel, h, G.ne_of_adj h]

/-- Independent bond percolation connection probability `ℙ_p(x ↔ y)` on a finite graph `H`:
the sum over all edge subsets `S ⊆ E(H)` in which `x` reaches `y` of
`p ^ |S| * (1 - p) ^ (|E(H)| - |S|)`. -/
noncomputable def connProb {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℝ) (x y : W) : ℝ :=
  letI := Classical.propDecidable
  ∑ S ∈ H.edgeFinset.powerset,
    if (SimpleGraph.fromEdgeSet (S : Set (Sym2 W))).Reachable x y then
      p ^ S.card * (1 - p) ^ (H.edgeFinset.card - S.card)
    else 0

/-- **Bunkbed Conjecture (refuted, PNAS 2025):** under independent bond percolation
on `bunkbedGraph G`, `ℙ_p((u, false) ↔ (v, false)) ≥ ℙ_p((u, false) ↔ (v, true))`. -/
def BunkbedConjecture : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (p : ℝ), 0 ≤ p → p ≤ 1 →
    let := Classical.decRel (bunkbedGraph G).Adj
    connProb (bunkbedGraph G) p (u, false) (v, true) ≤
      connProb (bunkbedGraph G) p (u, false) (v, false)

/-- Normalization check: `connProb H p x x = 1` for any finite graph `H` and `p : ℝ`. -/
theorem connProb_self {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℝ) (x : W) :
    connProb H p x x = 1 := by
  unfold connProb
  simp only [SimpleGraph.Reachable.refl, ↓reduceIte]
  have hgen : ∀ s : Finset (Sym2 W),
      ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card - S.card) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
      rw [Finset.powerset_insert, Finset.sum_union]
      · rw [Finset.sum_image (by
          intro A _ B _ hAB
          have hA : e ∉ A := fun h => he (Finset.mem_powerset.mp (by assumption) h)
          have hB : e ∉ B := fun h => he (Finset.mem_powerset.mp (by assumption) h)
          exact (Finset.erase_insert hA).symm.trans (congrArg (·.erase e) hAB |>.trans (Finset.erase_insert hB)))]
        have h1 : ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ ((insert e s).card - S.card) =
            (1 - p) * ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card - S.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have hle : S.card ≤ s.card := Finset.card_le_card (Finset.mem_powerset.mp hS)
          rw [Finset.card_insert_of_notMem he, Nat.sub_add_comm hle, pow_add, pow_one]
          ring
        have h2 : ∑ S ∈ s.powerset, p ^ (insert e S).card * (1 - p) ^ ((insert e s).card - (insert e S).card) =
            p * ∑ S ∈ s.powerset, p ^ S.card * (1 - p) ^ (s.card - S.card) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S hS => ?_
          have heS : e ∉ S := fun h => he (Finset.mem_powerset.mp hS h)
          rw [Finset.card_insert_of_notMem he, Finset.card_insert_of_notMem heS,
            Nat.add_sub_add_right, pow_add, pow_one]
          ring
        rw [h1, h2, ih]
        ring
      · rw [Finset.disjoint_left]
        intro T hT1 hT2
        rw [Finset.mem_image] at hT2
        obtain ⟨S, _, rfl⟩ := hT2
        exact he (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self e S))
  convert hgen H.edgeFinset

/-- `connProb H p x y ≥ 0` for `0 ≤ p ≤ 1`. -/
theorem connProb_nonneg {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : W) : 0 ≤ connProb H p x y := by
  unfold connProb
  refine Finset.sum_nonneg fun S _ => ?_
  split_ifs
  · exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
  · exact le_rfl

/-- `connProb H p x y ≤ 1` for `0 ≤ p ≤ 1`. -/
theorem connProb_le_one {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : W) : connProb H p x y ≤ 1 := by
  calc connProb H p x y
      ≤ connProb H p x x := by
        unfold connProb
        simp only [SimpleGraph.Reachable.refl, ↓reduceIte]
        refine Finset.sum_le_sum fun S _ => ?_
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)
    _ = 1 := connProb_self H p x

/-- Symmetry of connection probability: `connProb H p x y = connProb H p y x`. -/
theorem connProb_symm {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (p : ℝ) (x y : W) :
    connProb H p x y = connProb H p y x := by
  unfold connProb
  refine Finset.sum_congr rfl fun S _ => ?_
  split_ifs with h1 h2
  · rfl
  · exact absurd h1.symm ‹_›
  · exact absurd (SimpleGraph.Reachable.symm ‹_›) h1
  · rfl

/-- Diagonal case of the bunkbed inequality: when `u = v`,
`connProb (bunkbedGraph G) p (u, false) (u, true) ≤ connProb (bunkbedGraph G) p (u, false) (u, false)`
holds for all `0 ≤ p ≤ 1`. -/
theorem bunkbed_eq_vertices {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel (bunkbedGraph G).Adj] (u : V) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    connProb (bunkbedGraph G) p (u, false) (u, true) ≤
      connProb (bunkbedGraph G) p (u, false) (u, false) := by
  rw [connProb_self]
  exact connProb_le_one (bunkbedGraph G) hp0 hp1 (u, false) (u, true)

/-- Fixed-post bunkbed connection probability: the `2 * |E(G)|` horizontal edges
(across both layers `false` and `true`) are open independently with probability `p`,
vertical posts in `T : Finset V` are deterministically open, and all other vertical
edges are closed. -/
noncomputable def connProbFixedPosts {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (p : ℝ) (x y : V × Bool) : ℝ :=
  letI := Classical.propDecidable
  let postEdges : Set (Sym2 (V × Bool)) :=
    {e | ∃ v ∈ T, e = s((v, false), (v, true))}
  Finset.univ.sum fun S : Finset (Bool × G.edgeSet) =>
    let horizEdges : Set (Sym2 (V × Bool)) :=
      {e | ∃ p₀ ∈ S, ∃ (u v : V), p₀.2.1 = s(u, v) ∧ e = s((u, p₀.1), (v, p₀.1))}
    let H' := SimpleGraph.fromEdgeSet (horizEdges ∪ postEdges)
    (if H'.Reachable x y then (1 : ℝ) else 0) *
      p ^ S.card * (1 - p) ^ (2 * Fintype.card G.edgeSet - S.card)

/-- **Fixed-post Bunkbed Conjecture:** for every finite graph `G`, post set `T`,
`p ∈ [0, 1]`, and `u, v ∈ V(G)`, the probability of connecting `(u, false)` to
`(v, false)` is at least that of connecting `(u, false)` to `(v, true)`.
(Refuted by `H54` and `P57`.) -/
def BunkbedConjectureFixedPosts : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : Finset V) (p : ℝ) (_ : 0 ≤ p) (_ : p ≤ 1) (u v : V),
    connProbFixedPosts G T p (u, false) (v, false) ≥
      connProbFixedPosts G T p (u, false) (v, true)

end PostMillenniumProblems.Combinatorics
