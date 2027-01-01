import Erdos1183.TreeProject
import Erdos1183.TreeSites

/-! Earn a local charge from a sufficiently large family of source
ideals. The distinct weights of that family can be much fewer than its
number of traces. -/

namespace Erdos1183.Tree
open Finset Segment
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {P Q : Node α} {wt : α → ℕ} {V : Finset α} {T t A : ℕ}
    {U : Tile} {C : Tests T} {c a q : ℝ} {R : Finset α → Prop} {X Z : Finset ℕ}

namespace Node

/-- A charge c has enough eligible traces at relative allowance a
and base price q. -/
def Backed (P : Node α) (c a q : ℝ) (R : Finset α → Prop) : Prop :=
  ∃ F ⊆ traces P.carry, (∀ V ∈ F, R V) ∧ c * P.copies ≤ a * F.card * q

theorem Backed.zero (P : Node α) (a q : ℝ) (R : Finset α → Prop) : P.Backed 0 a q R :=
  ⟨∅,empty_subset _,fun _ h => (notMem_empty _ h).elim,by simp⟩

theorem Backed.many {F : Finset (Finset α)} {b p : ℝ}
    (ha : 0 ≤ b) (hq : 0 ≤ q) (hs : F ⊆ traces P.carry) (hr : ∀ V ∈ F, R V)
    (hc : c ≤ b*q) (hu : (P.copies : ℝ) ≤ p * F.card) :
    P.Backed c (b*p) q R := by
  refine ⟨F,hs,hr,?_⟩
  calc
    _ ≤ b*q * P.copies := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
    _ ≤ b*q * (p * F.card) := mul_le_mul_of_nonneg_left hu (mul_nonneg ha hq)
    _ = _ := by ring

theorem Backed.touch (h : P.Backed c a q R) (ha : 0 ≤ a) (hq : 0 ≤ q)
    (hr : ∀ V ∈ traces P.carry, R V → P.Hits wt X V) :
    c ≤ a * P.touch wt X * q := by
  obtain ⟨F,hs,hr',hc⟩ := h
  rw [touch_eq,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (Nat.cast_pos.mpr P.copies_pos)]
  refine hc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ ha) hq)
  exact Nat.cast_le.mpr (card_le_card fun V hv => mem_filter.mpr ⟨hs hv,hr V (hs hv) (hr' V hv)⟩)

theorem Backed.average (h : P.Backed c a (P.length wt) R) (ha : 0 ≤ a)
    (hr : ∀ V ∈ traces P.carry, R V → ∀ z, P.Copy wt V z → z ∈ Z) :
    c ≤ a * P.average wt (mark Z) := by
  obtain ⟨F,hs,hr',hc⟩ := h
  rw [Node.average,expect_eq_sum_div_card,← mul_div_assoc,
    le_div_iff₀ (Nat.cast_pos.mpr (card_pos.mpr (trace_nonempty _)))]
  rw [mul_assoc] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ ha)
  let J V := intervalCost (mark Z) (weight wt P.active) (P.start wt V)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := J) hs
    (fun _ _ _ => sum_nonneg fun _ _ => mark_nn _ _))
  rw [show (F.card : ℝ) * P.length wt = ∑ _V ∈ F, (P.length wt : ℝ) by simp]
  refine sum_le_sum fun V hv => ?_
  have he : ∀ u ∈ range (weight wt P.active+1), mark Z (P.start wt V + u) = 1 :=
    fun u hu => ite_eq_left (hr V (hs hv) (hr' V hv) _ ⟨u,mem_range.mp hu,rfl⟩)
  dsimp [J]
  rw [intervalCost,sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one,card_range]
  exact le_rfl

/-- A projected source at the first short child has a relaxed match on
the entire copy. A deeper source only needs one strict match. -/
def Direct (P Q : Node α) (wt : α → ℕ) (C : Tests T) (t : ℕ) (V : Finset α) : Prop :=
  P.projWt wt T t V ∈ C.names (groupAt (P.subwt wt) T t) ∧
  ∀ z, Q.Copy wt V z → C.relaxed (groupAt (P.subwt wt) T t) (P.projWt wt T t V) z

def Deep (P Q : Node α) (wt : α → ℕ) (C : Tests T) (t : ℕ) (V : Finset α) : Prop :=
  P.projWt wt T t V ∈ C.names (groupAt (P.subwt wt) T t) ∧
  ∃ z, Q.Copy wt V z ∧ C.tight (groupAt (P.subwt wt) T t) (P.projWt wt T t V) z

end Node

namespace Parent

theorem direct (h : Parent (P.child wt U) Q wt)
    (hu : (P.child wt U).length wt < T) (hT : 0 < T)
    (hc : U.Clean ↥P.active) (hw : U.Whole ↥P.active) (ha : Cap ↥P.active A)
    (hv : V ∈ traces Q.carry) (hd : P.Direct Q wt C U.b V) {z : ℕ} (hz : Q.Copy wt V z) :
    z ∈ C.sites (axis (P.subwt wt) T) P.base A :=
  Tests.mem_sites (U.ordered.trans hw) hd.1 (h.inside hu hT hc hw ha hv hz)
    (Nat.le_add_right _ _) (Nat.le_add_right _ _) (hd.2 _ hz)

theorem deep (h : Parent (P.child wt U) Q wt)
    (hu : (P.child wt U).length wt < T) (hT : 0 < T)
    (hc : U.Clean ↥P.active) (hw : U.Whole ↥P.active) (ha : Cap ↥P.active A)
    (hv : V ∈ traces Q.carry) (hd : P.Deep Q wt C U.b V) :
    Q.Hits wt (C.core (axis (P.subwt wt) T) P.base A) V := by
  obtain ⟨hy,z,hz,he⟩ := hd
  have hm : z ∈ C.core (axis (P.subwt wt) T) P.base A := Tests.mem_core (U.ordered.trans hw) hy (h.inside hu hT hc hw ha hv hz) he
  obtain ⟨u,hu,rfl⟩ := hz
  exact ⟨u,hu,hm⟩

end Parent
end Erdos1183.Tree

