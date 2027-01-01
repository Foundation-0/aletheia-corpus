import Erdos1183.TreeEcho
import Erdos1183.TreePartial
import Erdos1183.TreeMenus

/-! One fixed angular fee for each hidden slot. It charges just the
fraction of physical coordinates with an observed pair. -/

namespace Erdos1183.Tree.Sweep
open Finset Segment Terminal.Giant
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {P Q : Node α} {wt : α → ℕ} {N A x y d z w : ℕ}
    {X Y : Finset α} {U : Tile} {M : ℤ} {V : Erdos1183.Angle.Channel M}

structure Meter (V : Erdos1183.Angle.Channel M) where
  J : ℕ
  Z : ℕ
  a : ℕ
  cash : Sweep V (Threshold.cutoff V) J Z
    (((J+1+1+2*J:ℕ):ℤ)*Threshold.cutoff V)
  span : Threshold.cutoff V ≤ V.D^16

namespace Meter
variable (D : Meter V)

def grid (P : Node α) (wt : α → ℕ) :=
  D.cash.tests (P.binsAt wt (Threshold.cutoff V) D.J D.J)

def event (Q : Node α) (wt : α → ℕ) :=
  Echo Q wt (Match V D.J (Threshold.cutoff V))

def sumLit (Q : Node α) (wt : α → ℕ) :=
  ∑ X ∈ traces Q.carry, ((Q.lit wt (D.event Q wt) X).card : ℝ)

def price (Q : Node α) (wt : α → ℕ) :=
  if Q.length wt < Threshold.cutoff V ∧ (Q.shifts wt).card ≤ D.J then
    D.a*Rate.error (Q.length wt)*D.sumLit Q wt/Q.copies else 0

theorem positive (Q : Node α) (wt : α → ℕ) : 0 ≤ D.price Q wt := by
  unfold price
  split
  · have := Rate.low (Q.length wt)
    have : 0 ≤ D.sumLit Q wt := sum_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  · exact le_rfl

theorem measured (Q : Node α) (wt : α → ℕ) :
    Q.Measured wt (D.price Q wt) (D.a*Rate.error (Q.length wt)) (D.event Q wt) := by
  unfold price
  split
  · unfold Node.Measured
    rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Q.copies_pos.ne')]
    exact le_rfl
  · exact Node.Measured.zero _ _ (mul_nonneg (Nat.cast_nonneg _) (Rate.low _)) _

theorem marked (B : Bridge P Q wt U (Threshold.cutoff V) D.J)
    (hw : ∀ x, 0 < wt x) (hg : (Q.shifts wt).card ≤ D.J)
    (hX : X ∈ traces Q.carry) (hx : Q.Copy wt X x) (h : D.event Q wt X x) :
    x ∈ (D.grid P wt).core (axis (P.subwt wt) (Threshold.cutoff V)) P.base (D.J+1) := by
  let j := groupAt (P.subwt wt) (Threshold.cutoff V) U.b
  have hl (I : Finset α) (hi : I ∈ traces Q.carry) :
      P.label wt (Threshold.cutoff V) U.b I ∈ (D.grid P wt).names j := by
    change _ ∈ P.binsAt wt (Threshold.cutoff V) D.J D.J j
    rw [(B.enabled hw hg).names.1]
    exact B.listed hi
  obtain ⟨Y,hY,y,hy,hm⟩ := h
  exact Tests.mem_core (U.ordered.trans B.whole) (hl _ hX) (B.inside hX hx)
    ⟨_,hl _ hY,hm.zone (B.inside hX hx) (B.inside hY hy) le_rfl⟩

theorem covered (B : Bridge P Q wt U (Threshold.cutoff V) D.J)
    (hw : ∀ x, 0 < wt x) :
    Q.Measured wt (D.price Q wt) (D.a*Rate.error (Q.length wt))
      (fun _ x => x ∈ (D.grid P wt).core (axis (P.subwt wt) (Threshold.cutoff V))
        P.base (D.J+1)) := by
  have ha := mul_nonneg (Nat.cast_nonneg (α := ℝ) D.a) (Rate.low (Q.length wt))
  by_cases hg : (Q.shifts wt).card ≤ D.J
  · exact (D.measured _ _).enlarge ha (fun _ hi _ hx => D.marked B hw hg hi hx)
  rw [price,ite_eq_right (fun h => hg h.2)]
  exact Node.Measured.zero _ _ ha _

end Meter
end
end Erdos1183.Tree.Sweep
