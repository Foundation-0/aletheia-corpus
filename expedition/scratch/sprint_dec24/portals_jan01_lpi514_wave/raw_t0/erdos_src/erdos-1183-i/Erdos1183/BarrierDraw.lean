import Erdos1183.CleanJointBackground
import Erdos1183.CleanSurvive

/-! One sufficient condition for a final mismatch. Force the
first trial in the unfavorable direction and exclude later hits
at the same prefix. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}

def debit (c : ℝ) (w o q : Bool) : ℝ :=
  if o = w then if q then c else 0 else 1/2

theorem debit_range (hc : c ∈ Set.Icc (0:ℝ) (1/2)) (w o q : Bool) :
    debit c w o q ∈ Set.Icc (0:ℝ) 1 := by
  unfold debit
  split_ifs <;> constructor <;> linarith only [hc.1,hc.2]

theorem open_debit (hc : c ≤ 1/2) (w o : Bool) :
    c ≤ debit c w o true := by
  unfold debit
  split
  · exact le_rfl
  exact hc

variable [DecidableEq ι]

def miss (v : ι) (w o q : Bool) : Set (ι → Bool) :=
  if o = w ∧ q = false then ∅ else ask v (decide (o = w))

def lateHit (L : Finset ι) := someHit L (fun k => ask k true)
def cutOff (v : ι) (L : Finset ι) (w o q : Bool) := miss v w o q \ lateHit L

variable {Z : Finset ι}

omit [DecidableEq ι] in
theorem miss_reads (v : ι) (w o q : Bool) :
    Reads (κ := fun _ : ι => Bool) {v} (fun f => f ∈ miss v w o q) := by
  unfold miss
  split
  · exact fun _ _ _ => rfl
  exact ask_reads _ _

omit [DecidableEq ι] in
theorem late_reads (Z : Finset ι) :
    Reads (κ := fun _ : ι => Bool) Z (fun f => f ∈ lateHit Z) :=
  hit_reads fun _ hk => (ask_reads _ _).mono (singleton_subset_iff.mpr hk)

theorem cut_reads (v : ι) (Z : Finset ι) (w o q : Bool) :
    Reads (κ := fun _ : ι => Bool) ({v} ∪ Z) (fun f => f ∈ cutOff v Z w o q) :=
  readSaved (miss_reads v w o q) (late_reads Z)

omit [DecidableEq ι] in
theorem mismatch (h : f ∈ cutOff v Z w o q) : (o ^^ (q && f v)) ≠ w := by
  have ha := h.1
  cases o <;> cases q <;> cases w <;> cases he : f v <;> simp_all [miss,ask]

variable [Fintype ι]

theorem cut_value (h : v ∉ Z) (hb : (b v).1 ≤ 1/2) (hc : c = (b v).1)
    (ht : ∑ k ∈ Z, (b k).1 ≤ 1/2) (w o q : Bool) :
    debit c w o q / 2 ≤ b.law.P (cutOff v Z w o q) := by
  have ha : debit c w o q ≤ b.law.P (miss v w o q) := by
    by_cases hh : o = w
    · subst o
      cases q <;> simp [miss,debit,b.asks,hc,empty_mass]
    simp only [miss,hh,false_and,ite_false,decide_false,debit,b.asks,Bool.false_eq_true]
    linarith only [hb]
  have he : b.law.P (lateHit Z) ≤ 1/2 :=
    (hit_price b.law (fun k _ => (b.asks k true).le)).trans ht
  rw [cutOff,Bank.law,saved_price _ (miss_reads v w o q) (late_reads Z) (disjoint_singleton_left.mpr h)]
  change _ ≤ b.law.P (miss v w o q)*(1-b.law.P (lateHit Z))
  rw [div_eq_mul_one_div]
  exact mul_le_mul ha (by linarith only [he]) (by norm_num) (b.law.P_nn _)
end Barrier
end World
end
end Erdos1183
