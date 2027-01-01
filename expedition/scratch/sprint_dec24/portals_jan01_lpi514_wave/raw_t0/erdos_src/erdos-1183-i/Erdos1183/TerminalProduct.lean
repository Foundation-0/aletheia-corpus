import Erdos1183.TerminalRefine

/-! Combining independent rows and adjoining all remaining summands
whose entries are small positive multiples of the final direction. -/

namespace Erdos1183.Terminal

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]
variable {A : α → Finset ℕ} {X Y Z : Finset α} {x : α}
variable {a b e y N T B L : ℕ}

theorem independent_rectangle (hd : Disjoint X Y)
    (hr : row a e N ⊆ sums A X) (hs : row b y T ⊆ sums A Y) :
    Rectangle (sums A (X ∪ Y)) (a+b) e y N T := by
  intro j hj z hz
  obtain ⟨i,hi,rfl⟩ := mem_row.mp hz
  have hu := sums_add hd (hr (mem_row.mpr ⟨i,hi,rfl⟩)) (hs (mem_row.mpr ⟨j,hj,rfl⟩))
  rw [show a+i*e+(b+j*y) = a+b+j*y+i*e by omega] at hu
  exact hu

def GoodPart (A : α → Finset ℕ) (Y : Finset α) (e B : ℕ) : Prop :=
  ∀ i ∈ Y, ∀ v ∈ A i, GoodDirection e B v

def units (A : α → Finset ℕ) (e : ℕ) (x : α) : ℕ := maxVal A x/e

omit [DecidableEq α] in
theorem GoodPart.sub (h : GoodPart A Y e B) (hz : Z ⊆ Y) : GoodPart A Z e B :=
  fun i hi => h i (hz hi)

omit [DecidableEq α] in
theorem GoodPart.top (h : GoodPart A Y e B) (hn : Normalized A Y)
    (he : 0 < e) (hx : x ∈ Y) :
    maxVal A x = units A e x * e ∧ 0 < units A e x ∧ units A e x ≤ B := by
  have hu := h x hx _ (hn.maximum hx)
  have heq : maxVal A x = units A e x * e := (Nat.div_mul_cancel hu.1).symm
  have hl : maxVal A x ≤ B*e := hu.2
  obtain ⟨v,hv,hv'⟩ := (hn x hx).2
  have hp := hv'.trans_le (le_maxVal hv)
  refine ⟨heq,?_,Nat.le_of_mul_le_mul_right (heq ▸ hl) he⟩
  by_contra! h0
  rw [Nat.eq_zero_of_le_zero h0,Nat.zero_mul] at heq
  omega

omit [DecidableEq α] in
theorem GoodPart.factor_card (h : GoodPart A Y e B) (hx : x ∈ Y) :
    (A x).card ≤ units A e x + 1 := by
  have hc : (A x).card ≤ (range (units A e x + 1)).card := by
    refine card_le_card_of_injOn (fun v => v/e) ?_ ?_
    · intro v hv
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (le_maxVal hv)))
    · intro u hu v hv hq
      calc
        u = u/e*e := (Nat.div_mul_cancel (h x hx u hu).1).symm
        _ = v/e*e := congrArg (· * e) hq
        _ = v := Nat.div_mul_cancel (h x hx v hv).1
  simpa using hc

omit [DecidableEq α] in
theorem GoodPart.sum_lower (h : GoodPart A Y e B)
    (hb : ∀ i ∈ Y, b+1 ≤ (A i).card) : Y.card*b ≤ weight (units A e) Y := by
  calc
    Y.card*b = ∑ _i ∈ Y, b := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ weight (units A e) Y :=
      sum_le_sum fun i hi => Nat.le_of_succ_le_succ ((hb i hi).trans (h.factor_card hi))

theorem GoodPart.extend (h : GoodPart A Y e B) (hn : Normalized A Y)
    (he : 0 < e) (hb : B ≤ N) (hd : Disjoint X Y) (hr : row a e N ⊆ sums A X) :
    row a e (N + weight (units A e) Y) ⊆ sums A (X ∪ Y) := by
  induction Y using Finset.induction_on with
  | empty => simpa [weight] using hr
  | @insert i Y hi ih =>
    have hs := subset_insert i Y
    have hm := mem_insert_self i Y
    obtain ⟨heq,-,hle⟩ := h.top hn he hm
    have hprev := ih (h.sub hs) (hn.sub hs) (hd.mono_right hs)
    have hno : i ∉ X ∪ Y := by
      intro hx
      rcases mem_union.mp hx with h | h
      · exact disjoint_left.mp hd h hm
      · exact hi h
    let k := N + weight (units A e) Y
    have hsmall : units A e i ≤ k := hle.trans (hb.trans (Nat.le_add_right _ _))
    have hbase : row a e k ⊆ sums A (insert i (X ∪ Y)) := by
      intro z hz
      simpa using sums_insert hno (hn i hm).1 (hprev hz)
    have htop : row (a+units A e i*e) e k ⊆ sums A (insert i (X ∪ Y)) := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_row.mp hz
      have hu := sums_insert hno (hn.maximum hm) (hprev (mem_row.mpr ⟨j,hj,rfl⟩))
      rwa [heq,Nat.add_right_comm] at hu
    have hw : weight (units A e) (insert i Y) = units A e i + weight (units A e) Y :=
      sum_insert hi
    rw [union_insert,hw,Nat.add_left_comm]
    exact (row_union hsmall rfl).trans (union_subset hbase htop)

theorem GoodPart.capped {M : ℕ} (h : GoodPart A Y e B) (hn : Normalized A Y)
    (he : 0 < e) (hb : B ≤ N) (hd : Disjoint X Y) (hr : row a e N ⊆ sums A X)
    (hc : GridTests (sums A (X ∪ Y)) M T L) :
    N + weight (units A e) Y ≤ L :=
  hc.cap e he (h.extend hn he hb hd hr)

end Erdos1183.Terminal
