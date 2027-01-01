import Erdos1183.TerminalConicBasis
import Erdos1183.TerminalConicGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The five row moments used for exact conic separation. -/

namespace Erdos1183.Terminal.Conic
open Finset Matrix
open scoped Classical

abbrev Vec := Fin 5 → ℤ
abbrev Line := Point × Point

def monomials (x : Point) : Vec := ![x.1^2, x.1*x.2, x.2^2, x.1, x.2]
def square (x : Point) : Vec := ![x.1^2, x.1*x.2, x.2^2, 0, 0]
def row (e : Line) : Vec := monomials e.2 - monomials e.1
def direction (e : Line) : Point := (e.2.1-e.1.1,e.2.2-e.1.2)
def vertical : Point := (0,1)
def form (q : Vec) : Form := ⟨q 0,q 1,q 2,q 3,q 4⟩
def coeff (Q : Form) : Vec := ![Q.A,Q.B,Q.C,Q.D,Q.E]

theorem form_coeff (Q : Form) : form (coeff Q) = Q := rfl

theorem value (x : Point) (q : Vec) :
    q ⬝ᵥ monomials x = (form q).val x.1 x.2 := by
  simp [dotProduct,Fin.sum_univ_succ,monomials,form,Form.val,Form.pure]
  ring

theorem leading (x : Point) (q : Vec) :
    q ⬝ᵥ square x = (form q).pure x.1 x.2 := by
  simp [dotProduct,Fin.sum_univ_succ,square,form,Form.pure]
  ring

theorem change (e : Line) (q : Vec) :
    q ⬝ᵥ row e = (form q).val e.2.1 e.2.2 - (form q).val e.1.1 e.1.2 := by
  rw [row,dotProduct_sub,value,value]

variable {s N : ℕ} {x y : Point} {e : Line} {ok : Line → Prop}

theorem direction_size (hn : 2*s ≤ N) (ha : Bounded s e.1) (hb : Bounded s e.2) :
    Bounded N (direction e) := by
  have := abs_le.mp ha.1
  have := abs_le.mp ha.2
  have := abs_le.mp hb.1
  have := abs_le.mp hb.2
  simp only [Bounded,direction,abs_le]
  omega

theorem mono_bound (hx : Bounded s x) (i : Fin 5) :
    (monomials x i).natAbs ≤ (s+1)^2 := by
  have h1 : x.1.natAbs ≤ s := by have := abs_le.mp hx.1; omega
  have h2 : x.2.natAbs ≤ s := by have := abs_le.mp hx.2; omega
  have ht : s ≤ (s+1)^2 := (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
  fin_cases i <;> simp [monomials,Int.natAbs_pow,Int.natAbs_mul]
  · exact Nat.pow_le_pow_left (h1.trans (Nat.le_succ _)) _
  · rw [sq]; exact Nat.mul_le_mul (h1.trans (Nat.le_succ _)) (h2.trans (Nat.le_succ _))
  · exact Nat.pow_le_pow_left (h2.trans (Nat.le_succ _)) _
  · exact h1.trans ht
  · exact h2.trans ht

theorem square_bound (hx : Bounded N x) (i : Fin 5) :
    (square x i).natAbs ≤ N^2 := by
  have h1 : x.1.natAbs ≤ N := by have := abs_le.mp hx.1; omega
  have h2 : x.2.natAbs ≤ N := by have := abs_le.mp hx.2; omega
  fin_cases i <;> simp [square,Int.natAbs_pow,Int.natAbs_mul]
  · exact Nat.pow_le_pow_left h1 _
  · rw [sq]; exact Nat.mul_le_mul h1 h2
  · exact Nat.pow_le_pow_left h2 _

theorem row_bound (hn : 2*(s+1) ≤ N) (ha : Bounded s e.1) (hb : Bounded s e.2) (i : Fin 5) :
    (row e i).natAbs ≤ N^2 := by
  rw [row,Pi.sub_apply]
  have hd := Int.natAbs_sub_le (monomials e.2 i) (monomials e.1 i)
  refine hd.trans ((Nat.add_le_add (mono_bound hb i) (mono_bound ha i)).trans ?_)
  exact le_trans (by nlinarith) (Nat.pow_le_pow_left hn 2)

def ConstantOn (ok : Line → Prop) (Q : Form) :=
  ∀ e, ok e → Q.val e.1.1 e.1.2 = Q.val e.2.1 e.2.2

theorem conic_or (ho : ∃ i, ok i)
    (hb : ∀ e, ok e → Bounded s e.1 ∧ Bounded s e.2)
    (hn : 2*(s+1) ≤ N) (hx : Bounded N x) :
    (∃ Q, ConstantOn ok Q ∧ Q.pure x.1 x.2 ≠ 0) ∨
      Nonempty (Certificate ok row (square x) (N^2)) := by
  have ht := alternative (ok := ok) (v := row) ho (Nat.pow_pos (by omega : 0 < N) (n := 2))
    (fun e h => row_bound hn (hb e h).1 (hb e h).2)
    (square_bound hx)
  rcases ht with ⟨q,hq,hy⟩|h
  · left
    refine ⟨form q,?_,?_⟩
    · intro e he
      have hh := hq e he
      rw [change] at hh
      exact (sub_eq_zero.mp hh).symm
    · rwa [leading] at hy
  · exact Or.inr h

end Erdos1183.Terminal.Conic
