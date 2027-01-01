import Erdos1183.Paired

/-! Move a digit over an interval of starts. Lifting before counting
allows us to keep floor remainders at both ends of the interval. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


variable {P : ℕ} {F W A D g d x N : ℤ} {T : Finset ℤ}

theorem drift_lift (he : (d : ZMod P) = (F : ZMod P)*g)
    (hd : |d| ≤ W) (hD : 0 < D)
    (hr : |delta P (F*((x+A)/D+g)^2) (F*((x+A)/D)^2)| ≤ W) :
    ∃ k : ℤ, |(2*d)*x + (2*d*A+D*d*g) - (D*P)*k| ≤ 3*D*W := by
  let v := (x+A)/D
  let r := (x+A)%D
  let t := delta P (F*(v+g)^2) (F*v^2)
  have ht : (t : ZMod P) = ((d*(2*v+g) : ℤ) : ZMod P) := by
    unfold t
    rw [delta_cast]
    push_cast
    rw [he]
    ring
  obtain ⟨k,hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp ht
  refine ⟨k,?_⟩
  have hv : r + D*v = x+A := Int.emod_add_mul_ediv _ _
  have hl : |r| ≤ D := by
    rw [abs_of_nonneg (Int.emod_nonneg _ hD.ne')]
    exact (Int.emod_lt_of_pos _ hD).le
  have hm : (2*d)*x + (2*d*A+D*d*g) - (D*P)*k = D*t+2*d*r := by
    have hh := congrArg (fun z : ℤ => D*z) hk
    have hh' := congrArg (fun z : ℤ => 2*d*z) hv
    linarith only [hh,hh']
  rw [hm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos hD,abs_of_pos (by decide : (0 : ℤ) < 2)]
  change |t| ≤ W at hr
  have hh := mul_le_mul hd hl (abs_nonneg _) ((abs_nonneg _).trans hd)
  linarith only [hh,mul_le_mul_of_nonneg_left hr hD.le]

end
end Erdos1183.Row
