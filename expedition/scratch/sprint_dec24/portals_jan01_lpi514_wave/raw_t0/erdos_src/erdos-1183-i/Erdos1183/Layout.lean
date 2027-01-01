import Erdos1183.DigitGap
import Erdos1183.Joint

/-! Physical places of the slow word. A radix-one slot allows a
band with only an ordinary digit. The top quotient distinguishes
different blocks and costs nothing on an admissible footprint. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits


structure Pane where
  m : ℕ
  p : Fin m → ℕ
  b : Choice p
  q : ℕ
  L : ℕ
  B : ℕ
  C : ℕ
  factor : ℕ
  ppos : 0 < radix p
  bpos : 0 < B
  ratio : C = factor * B

namespace Pane

variable (A : Pane) {x y : ℤ}

def P := radix A.p
def rough := main A.b A.L A.B A.C
def fine := joint A.b A.L A.B
def Valid (M : ℕ) := Regular A.b M A.q A.L A.B A.C

theorem refine_main (he : A.fine x = A.fine y) : A.rough x = A.rough y :=
  joint_main (by exact_mod_cast A.bpos)
    (by exact_mod_cast A.ratio : (A.C:ℤ) = (A.factor:ℤ)*A.B) he

theorem periodic (he : x % (A.P:ℤ) = y % (A.P:ℤ)) : A.fine x = A.fine y := by
  have h : x ≡ y [ZMOD (radix A.p:ℤ)] := he
  have h1 : ∀ j, x ≡ y [ZMOD (A.p j:ℤ)] :=
    fun j => h.of_dvd (Int.natCast_dvd_natCast.mpr (p_dvd_radix A.p j))
  refine Prod.ext (funext fun j => ?_) (Prod.ext ?_ ?_)
  · exact congrArg (· / (A.L:ℤ)) ((h1 j).mul_left (amp A.b j))
  · exact congrArg (· / (A.B:ℤ)) (h.mul_left (phaseNum A.b))
  · exact congrArg (· / (A.B:ℤ)) ((h.pow 2).mul_left (phaseNum A.b))

end Pane

structure Layout where
  D : ℕ → ℕ
  R : ℕ → ℕ
  slot : ℕ → Pane
  first : D 0 = 1
  pos : ∀ i, 0 < D i
  raw_pos : ∀ i, 0 < R i
  next : ∀ i, D (i+1) = D i * (slot i).P * R i

namespace Layout

variable (U : Layout) (i : ℕ)

def P := (U.slot i).P
def Q (x : ℤ) := x/(U.D i:ℤ)
def raw := read (U.D i * U.P i) (U.R i)
def val := read (U.D i) (U.P i)
def rough (x : ℤ) := (U.slot i).rough (U.Q i x)
def fine (x : ℤ) := (U.slot i).fine (U.Q i x)

theorem ppos : 0 < U.P i := (U.slot i).ppos

theorem divides {i j : ℕ} (h : i ≤ j) : U.D i ∣ U.D j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ j _ ih =>
    rw [U.next]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ih _) _

theorem Q_higher {i j : ℕ} {x y : ℤ} (h : i ≤ j) (he : U.Q i x = U.Q i y) :
    U.Q j x = U.Q j y := by
  obtain ⟨k,hk⟩ := U.divides h
  unfold Q at *
  rw [hk,Nat.cast_mul,← Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _),
    ← Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _),he]

theorem raw_eq (x : ℤ) : U.raw i x = (U.Q i x/(U.P i:ℤ))%(U.R i:ℤ) := by
  rw [raw,Digits.read,Nat.cast_mul,← Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _)]
  rfl

end Layout
end
end Erdos1183.Word
