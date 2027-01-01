import Erdos1183.AngleScale

/-! The high-frequency geometric estimates are compatible with the
previous nested widths and the selected rotation. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {m : ℕ} {p : Fin m → ℕ} {b : Choice p}
    {q L B C : ℤ}


theorem angle_margins {z Z : ℕ} (H : Regular b M q L B C)
    (hw : C = B*(z:ℤ)^2) (hz : (z:ℤ)^2 ≤ q)
    (hf : B*(q*z) ≤ (radix p:ℤ))
    (hZ : 6*M^2*(1+2*M*Z) < (z:ℤ)) :
    let V := (Z:ℤ)*B
    4*M^2*C+3*M^2*(B+2*M*V) < (radix p:ℤ) ∧
    2*q*(3*M^2*(B+2*M*V)) < (radix p:ℤ) ∧
    3*M^2*V ≤ (radix p:ℤ) := by
  dsimp only
  have hb := H.bpos
  have hq : 0 < q := H.sep.pos
  have hm := H.mpos
  have vv : 0 ≤ (Z:ℤ)*B := by positivity
  have he : 2*q*(3*M^2*(B+2*M*((Z:ℤ)*B))) < (radix p:ℤ) := by
    apply lt_of_lt_of_le _ hf
    exact lt_of_eq_of_lt (by ring : _ = 6*M^2*(1+2*M*Z)*(B*q))
      ((mul_lt_mul_of_pos_right hZ (show 0 < B*q by positivity)).trans_eq (by ring))
  have h1 : 2*(3*M^2*(B+2*M*((Z:ℤ)*B))) < (radix p:ℤ) := by
    have hu := mul_le_mul_of_nonneg_right (show 1 ≤ q by omega)
      (show 0 ≤ 3*M^2*(B+2*M*((Z:ℤ)*B)) by positivity)
    linarith only [he,hu]
  have hc : C ≤ B*q := hw.le.trans (mul_le_mul_of_nonneg_left hz hb.le)
  have hm' : M^2 ≤ M^4 := by
    conv_rhs => rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    nlinarith only [show 1 ≤ M^2 by nlinarith only [hm]]
  have h2 : 2*(4*M^2*C) < (radix p:ℤ) := by
    have hh := mul_le_mul hm' hc H.cpos.le (by positivity)
    linarith only [hh,H.sep.scale,show 0 ≤ M^2*C by have := H.cpos; positivity]
  refine ⟨by linarith only [h1,h2],he,?_⟩
  have hl := le_mul_of_one_le_left vv hm
  linarith only [h1,mul_le_mul_of_nonneg_left hl (sq_nonneg M),
    mul_nonneg (sq_nonneg M) vv,mul_nonneg (sq_nonneg M) hb.le]

end
end Erdos1183.Angle
