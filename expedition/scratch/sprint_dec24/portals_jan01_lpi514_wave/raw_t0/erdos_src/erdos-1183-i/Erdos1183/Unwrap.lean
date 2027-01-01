import Erdos1183.AngleIdentity

/-! An integral affine sequence with values in one residue class and
physical range strictly below two full radices is constant at three sites. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}


namespace Gaps

theorem flat (h : Gaps M r s) {p : ℤ} (_hp : 0 < p)
    (hy : p ∣ y-x) (hz : p ∣ z-x) (hx : |x| < p) (ht : |z| < p)
    (he : form r s x y z = 0) : x = y ∧ x = z := by
  have hzy : p ∣ z-y := by
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hz hy
  have hh : r*(z-y) = s*(y-x) := by unfold form at he; linarith
  rw [abs_lt] at hx ht
  rcases lt_trichotomy x y with hi|hi|hi
  · have hu : 0 < z-y := pos_of_mul_pos_right (hh.symm ▸ mul_pos h.right (sub_pos.mpr hi)) h.left.le
    have hd := Int.le_of_dvd hu hzy
    have hd' := Int.le_of_dvd (sub_pos.mpr hi) hy
    omega
  · rw [hi,sub_self,mul_zero] at hh
    have hz' := (mul_eq_zero.mp hh).resolve_left h.left.ne'
    exact ⟨hi,by omega⟩
  · have hu : 0 < y-z := by
      apply pos_of_mul_pos_right _ h.left.le
      have h1 := mul_pos h.right (sub_pos.mpr hi)
      linarith
    have hd := Int.le_of_dvd hu (by rwa [← neg_sub,dvd_neg] : p ∣ y-z)
    have hd' := Int.le_of_dvd (sub_pos.mpr hi) (by rwa [← neg_sub,dvd_neg] : p ∣ x-y)
    omega

theorem carry_zero (h : Gaps M r s)
    {p D R v a l : ℤ} (hp : 0 < p) (hd : 0 < D) (hr : 3*M < R)
    (hx : |x| < p) (hy : |y| < p) (hz : |z| < p)
    (hb : |v|+|l| < D*p)
    (he : v = l+D*(form r s x y z + p*R*a))
    (h1 : p ∣ y-x) (h2 : p ∣ z-x) : x = y ∧ x = z := by
  have hu : p ∣ form r s x y z := by
    rw [show form r s x y z = r*(z-x)-(r+s)*(y-x) by unfold form; ring]
    exact dvd_sub (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_right h1 _)
  have hv : v-l = 0 := by
    apply Int.eq_zero_of_abs_lt_dvd _ ((abs_sub _ _).trans_lt hb)
    rw [he,add_sub_cancel_left]
    exact mul_dvd_mul_left _ (dvd_add hu (dvd_mul_of_dvd_left (dvd_mul_right p R) _))
  have hm : form r s x y z + p*R*a = 0 := by
    apply (mul_eq_zero.mp (show D*(form r s x y z + p*R*a) = 0 by omega)).resolve_left hd.ne'
  refine h.flat hp h1 h2 hx hz ?_
  apply Int.eq_zero_of_abs_lt_dvd (m := p*R)
  · exact ⟨-a,by rw [mul_neg]; omega⟩
  · exact (h.bound hx.le hy.le hz.le).trans_lt
      ((mul_lt_mul_of_pos_right hr hp).trans_eq (mul_comm _ _))

end Gaps
end
end Erdos1183.Angle
