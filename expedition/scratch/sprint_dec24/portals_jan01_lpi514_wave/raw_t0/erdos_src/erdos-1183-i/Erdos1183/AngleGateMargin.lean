import Erdos1183.AngleChannel

/-! Numerical room for shifting a site by J(d+D) positions. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}


namespace Channel

variable {U : Channel M} {a a' : Pair} {d E W A N Z : ℤ}

def tolerance (U : Channel M) (J : ℤ) : ℤ := 2*J*(U.Z*U.B)

theorem tolerates (U : Channel M) (hJ : 1 ≤ J) : U.B ≤ U.tolerance J := by
  have he := U.expand
  have hb := U.control.bpos
  exact (le_mul_of_one_le_left hb.le (by omega : 1 ≤ U.Z)).trans
    (le_mul_of_one_le_left (by positivity) (by omega : 1 ≤ 2*J))

theorem width_room (U : Channel M) (hJ : 1 ≤ J) (hz : 0 < Z) (hm : 128*Z*J ≤ M) :
    64*Z*U.tolerance J ≤ (radix U.p:ℤ) := by
  have hb := U.control.bpos
  have hv := U.expand
  have hv' : 0 ≤ U.Z*U.B := by positivity
  have hm' := U.control.mpos
  have h1 : 64*Z*U.tolerance J ≤ U.B+2*M*(U.Z*U.B) := by
    unfold tolerance
    linarith only [mul_le_mul_of_nonneg_right hm hv',hb,
      show 0 ≤ M*(U.Z*U.B) by positivity]
  have hn : 1 ≤ 3*M^2 := by nlinarith only [hm']
  exact h1.trans ((le_mul_of_one_le_left (by positivity) hn).trans (by
    linarith only [U.control.nowrap,show 0 ≤ M^2*U.C by
      have := U.control.cpos; positivity]))

theorem power_room (U : Channel M) (hJ : 1 ≤ J) (hz : 0 < Z) (hm : 128*Z*J ≤ M)
    (hn : 0 ≤ N) (hs : (U.D:ℤ)*U.G ≤ 2*M*N) :
    (U.D:ℤ)*(64*Z*U.tolerance J) ≤ N*U.G := by
  have hh := U.control.mpos
  have hb := U.control.bpos
  have hv := U.expand
  have h1 : (2*M)*(64*Z*U.tolerance J) ≤ (U.G:ℤ)^2 := by
    unfold tolerance
    linarith only [U.control.driftBudget,
      mul_le_mul_of_nonneg_right hm (show 0 ≤ 2*M*(U.Z*U.B) by positivity),
      show 0 ≤ M^2*(U.Z*U.B) by positivity]
  have h2 : (U.D:ℤ)*U.G ≤ 2*M*N := hs
  apply le_of_mul_le_mul_left _ (show 0 < 2*M by omega)
  linarith only [mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg U.D),
    mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg U.G)]

end Channel
end
end Erdos1183.Angle
