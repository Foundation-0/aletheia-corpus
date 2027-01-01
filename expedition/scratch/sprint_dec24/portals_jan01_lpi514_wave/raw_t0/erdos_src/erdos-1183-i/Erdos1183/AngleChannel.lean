import Erdos1183.AngleException
import Erdos1183.AngleSelect

/-! A family of unresolved angular digits read by a common observation.
The observation may also contain further information. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}


structure Channel (M : ℤ) where
  m : ℕ
  p : Fin m → ℕ
  b : Choice p
  D : ℕ
  R : ℕ
  q : ℤ
  L : ℤ
  B : ℤ
  C : ℤ
  w : ℕ
  G : ℕ
  Z : ℤ
  pos : 0 < D
  gap : 3*M < (R:ℤ)
  expand : 2 ≤ Z
  control : Regime b M q L B C (Z*B) w G

namespace Channel

variable (U : Channel M) {a : Pair} {d X : ℤ}

def Agrees (a : Pair) := joint U.b U.L U.B (a.v/(U.D:ℤ)) =
    joint U.b U.L U.B (a.u/(U.D:ℤ)) ∧ Gaps.Still U.D (radix U.p) U.R a

def Bad (d : ℤ) (a : Pair) := U.Agrees a ∧
    (U.D:ℤ)*(U.Z*U.B) < (d+(U.D:ℤ))*|a.drift U.D (radix U.p) (phaseNum U.b)|

theorem reliable (ha : U.Agrees a) (hh : |a.u-X| ≤ M*d)
    (ht : ¬U.Bad d a) : Reliable U.b U.D U.L U.B M X d (U.Z*U.B) a :=
  ⟨ha.1,hh,le_of_not_gt (fun h => ht ⟨ha,h⟩)⟩

def weight (a : Pair) := (U.D:ℤ)*a.p U.D (radix U.p)

theorem width : U.Z*U.B ≤ (radix U.p:ℤ) := by
  have hm := U.control.mpos
  have hb := U.control.bpos
  have hz := U.expand
  have hq := U.control.qpos
  have hh : U.Z*U.B ≤ U.B+2*M*(U.Z*U.B) :=
    le_trans (le_mul_of_one_le_left (by positivity) (show 1 ≤ 2*M by omega))
      (le_add_of_nonneg_left hb.le)
  have hr : 1 ≤ 2*U.q*3*M^2 := by
    have h : 1 ≤ M^2 := by nlinarith only [hm]
    exact one_le_mul_of_one_le_of_one_le (by omega) h
  have hs := le_mul_of_one_le_left (show 0 ≤ U.B+2*M*(U.Z*U.B) by positivity) hr
  exact hh.trans (hs.trans (by linarith only [U.control.sharp]))

theorem rare {H N A A' : ℤ} {T : Finset ℤ} (hn : 0 ≤ N) (hh : 0 ≤ H)
    (hd : d ≤ H*N) (hspan : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N)
    (ht : ∀ x ∈ T, U.Bad d (shifted A A' x)) :
    (T.card : ℤ)*U.Z ≤ (16+112*H)*N :=
  excess_count (A := A) (A' := A') U.control.toTame hn hh hd U.pos U.expand U.width hspan
    (fun x hx => ⟨(ht x hx).1.1,(ht x hx).2⟩)

end Channel
end
end Erdos1183.Angle
