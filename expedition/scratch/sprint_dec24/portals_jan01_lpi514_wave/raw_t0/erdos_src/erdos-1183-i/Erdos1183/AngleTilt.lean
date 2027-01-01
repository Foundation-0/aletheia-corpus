import Erdos1183.AngleWitness
import Erdos1183.AngleGateMargin

/-! A projected first coordinate still lies in a common thin strip.
The displacement and slot are shared, the dyadic scale can vary. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}


namespace Channel
variable {U : Channel M} {a a' : Pair} {d E W A N Z : ℤ}

theorem Seen.lift {d' : ℤ} (h : U.Seen d a) (h' : U.Seen d' a')
    (he : U.changeOf a = U.changeOf a') :
    ∃ k : ℤ, |(2*U.speed a)*a'.u+(U.D:ℤ)*U.speed a*U.changeOf a-
      (U.D:ℤ)*radix U.p*k| ≤ 3*(U.D:ℤ)*U.B := by
  have hd : (0:ℤ) < U.D := by exact_mod_cast U.pos
  have ht : a'.u/U.D + U.changeOf a = a'.v/U.D := by
    rw [he,changeOf,Pair.g]; ring
  have hr : |delta (radix U.p) (phaseNum U.b*((a'.u+0)/U.D+U.changeOf a)^2)
      (phaseNum U.b*((a'.u+0)/U.D)^2)| ≤ U.B := by
    rw [add_zero,ht]
    exact delta_bound U.control.bpos (same_rough h'.agree.1)
  simpa only [mul_zero,zero_add,changeOf,speed] using drift_lift
    (a.drift_mod U.D (radix U.p) (phaseNum U.b)) h.upper hd hr

theorem Seen.shift {d' : ℤ} (h : U.Seen d a) (h' : U.Seen d' a')
    (he : U.changeOf a = U.changeOf a') (hJ : 1 ≤ J)
    (hx : |x-a'.u| ≤ J*(d'+(U.D:ℤ))) :
    ∃ k : ℤ, |(2*U.speed a)*x+(U.D:ℤ)*U.speed a*U.changeOf a-
      (U.D:ℤ)*radix U.p*k| ≤ 3*(U.D:ℤ)*U.tolerance J := by
  have hd := U.pos
  have hb := U.control.bpos
  have hz := U.expand
  obtain ⟨k,hk⟩ := h.lift h' he
  have hv : |(2*U.speed a)*(x-a'.u)| ≤ 2*J*(U.D:ℤ)*(U.Z*U.B) := by
    have hm : U.speed a = U.speed a' := by
      have ht := (a.drift_mod U.D (radix U.p) (phaseNum U.b)).trans
        ((congrArg (fun v : ℤ => (phaseNum U.b:ZMod (radix U.p))*v) he).trans
        (a'.drift_mod U.D (radix U.p) (phaseNum U.b)).symm)
      apply sub_eq_zero.mp
      apply cast_zero_small (P := radix U.p)
      · rw [Int.cast_sub,sub_eq_zero]; exact ht
      · exact (abs_sub _ _).trans_lt ((add_le_add h.upper h'.upper).trans_lt (by
          nlinarith only [U.control.fine,U.control.mpos,U.control.bpos]))
    rw [abs_mul,abs_mul,abs_of_pos (by decide : (0:ℤ)<2),hm]
    linarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg (U.speed a')),
      mul_le_mul_of_nonneg_left h'.small (show 0 ≤ J by omega)]
  refine ⟨k,?_⟩
  let C := (U.D:ℤ)*U.speed a*U.changeOf a
  let B := (U.D:ℤ)*radix U.p*k
  have hdif : (2*U.speed a)*x+C-B =
      ((2*U.speed a)*a'.u+C-B) + (2*U.speed a)*(x-a'.u) := by ring
  have hh : 3*(U.D:ℤ)*U.B ≤ 3*(U.D:ℤ)*(J*(U.Z*U.B)) :=
    mul_le_mul_of_nonneg_left ((le_mul_of_one_le_left hb.le (by omega : 1 ≤ U.Z)).trans
      (le_mul_of_one_le_left (by positivity) hJ)) (by positivity)
  change |(2*U.speed a)*x+C-B| ≤ _
  rw [hdif]
  refine (abs_add_le _ _).trans ((add_le_add hk hv).trans ?_)
  unfold tolerance
  linarith only [hh,show 0 ≤ J*(U.D:ℤ)*(U.Z*U.B) by positivity]

end Channel
end
end Erdos1183.Angle
