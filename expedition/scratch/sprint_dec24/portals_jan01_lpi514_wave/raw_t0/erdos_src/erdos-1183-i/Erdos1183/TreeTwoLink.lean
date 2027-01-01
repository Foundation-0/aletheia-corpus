import Erdos1183.TreeTouch
import Erdos1183.TreeCrossing

/-! Deterministic two-link accounting. X names the eligible sites for
each grandchild. Z is a shared relaxation on the crossing parent.
The transfer constant is 22 * (1 + 2 * 22), with no loss depending on
the number of carried traces or the number of levels. -/

namespace Erdos1183.Tree.Network
open Finset
open scoped Classical BigOperators

variable {α V ι : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
  [Fintype V] {wt : α → ℕ} (G : Network wt V)

/-- The direct child need not be short compared with the slot period.
A charged child has a full-copy bound. Below a grandchild it suffices
that incoming traces have one eligible site each. -/
structure Marks (D : Flow V) (v : V) (P : V → Prop) (charge : V → ℝ)
    (a : ℝ) (X : V → V → Finset ℕ) (Z : Finset ℕ) : Prop where
  nonneg : 0 ≤ a
  child : ∀ w, 0 < D.edge v w → P w →
    charge w ≤ a * G.average (mark Z) w
  spread : ∀ w, 0 < D.edge v w → P w → ∀ u, 0 < D.edge w u →
    (G.state u).CoversHits wt (X w u) Z
  deep : ∀ w, 0 < D.edge v w → P w → ∀ u, 0 < D.edge w u → ∀ y, D.Below u y →
    charge y ≤ a * (G.state y).touch wt (X w u) * Flow.price G.r G.stop G.n y

variable {G} {D : Flow V} {v w : V} {P : V → Prop} {charge : V → ℝ}
    {a : ℝ} {X : V → V → Finset ℕ} {Z : Finset ℕ}

theorem Marks.below (m : G.Marks D v P charge a X Z)
    (hd : G.DenseIndices) (he : D.edge = G.edge) (hwt : ∀ x, 0 < wt x)
    (h : D.Acyclic) (hw : 0 < D.edge v w) :
    Flow.restrict P (h.subtotal charge) w ≤ 45*a * G.average (mark Z) w := by
  by_cases hp : P w
  · rw [Flow.restrict,ite_eq_left hp,h.subtotal_eq]
    have h1 : D.out (h.subtotal charge) w ≤ D.out (fun u => 2*a*G.average (mark Z) u) w :=
      D.out_le fun u hu => G.charge_below he hwt h m.nonneg (m.spread _ hw hp _ hu)
        (m.deep _ hw hp _ hu)
    rw [D.out_scale] at h1
    have h2 := mul_le_mul_of_nonneg_left (hd.average_bound he hwt (mark_nn Z) w)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) m.nonneg)
    linarith only [h1,h2,m.child w hw hp]
  · rw [Flow.restrict,ite_eq_right hp]
    exact mul_nonneg (mul_nonneg (by norm_num) m.nonneg) (G.average_nn (mark_nn Z) _)

theorem Marks.release (m : G.Marks D v P charge a X Z)
    (hd : G.DenseIndices) (he : D.edge = G.edge) (hwt : ∀ x, 0 < wt x)
    (h : D.Acyclic) :
    h.release P charge v ≤ 990*a * Z.card := by
  by_cases hv : P v
  · rw [Flow.Acyclic.release,ite_eq_left hv]
    exact mul_nonneg (mul_nonneg (by norm_num) m.nonneg) (Nat.cast_nonneg _)
  · rw [Flow.Acyclic.release,ite_eq_right hv]
    have h1 := D.out_le (v := v) (H := fun w => 45*a*G.average (mark Z) w)
      (fun w hw => m.below hd he hwt h hw)
    rw [D.out_scale] at h1
    have h2 := mul_le_mul_of_nonneg_left (hd.average_bound he hwt (mark_nn Z) v)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 45) m.nonneg)
    have h3 : G.average (mark Z) v ≤ (Z.card : ℝ) := (G.state v).average_mark wt Z
    linarith only [h1,h2,mul_le_mul_of_nonneg_left h3 m.nonneg]

/-- Different slots, kinds, or dyadic ranges can use different finite
site lists. Only their aggregate cardinality cost is charged locally. -/
theorem two_link (hd : G.DenseIndices) (he : D.edge = G.edge) (hwt : ∀ x, 0 < wt x)
    (I : Finset ι) (pred : ι → V → Prop) (cost allowance : ι → V → ℝ)
    (hp : ∀ i ∈ I, D.Closed (pred i)) (hc : ∀ i ∈ I, ∀ v, ¬pred i v → cost i v = 0)
    (ht : ∀ i ∈ I, ¬pred i D.root) {cross : V → ℝ} (hu : ∀ v, cross v ≤ ∑ i ∈ I, cost i v)
    (ha : ∀ i ∈ I, ∀ v, 0 ≤ allowance i v)
    (hm : ∀ i ∈ I, ∀ v, ¬pred i v → ∃ a X Z,
      G.Marks D v (pred i) (cost i) a X Z ∧ 990*a*Z.card ≤ allowance i v)
    {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ v, (∑ i ∈ I, allowance i v) ≤ K * Flow.price G.r G.stop G.n v) :
    D.total cross ≤ (2*K)*G.n D.root := by
  have h := G.acyclic he
  refine h.cross_budget (G.rates he) G.n_nn (G.length he hwt) I pred cost
    hp hc ht hu hK (fun v => le_trans ?_ (hb v))
  refine sum_le_sum fun i hi => ?_
  by_cases hv : pred i v
  · rw [Flow.Acyclic.release,ite_eq_left hv]
    exact ha i hi v
  · obtain ⟨a,X,Z,m,hz⟩ := hm i hi v hv
    exact (m.release hd he hwt h).trans hz

end Erdos1183.Tree.Network
