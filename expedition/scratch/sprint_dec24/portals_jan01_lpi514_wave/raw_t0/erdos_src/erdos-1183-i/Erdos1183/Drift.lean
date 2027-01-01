import Erdos1183.LineCount
import Erdos1183.DriftLift

/-! Uniform counts for a specified displacement of one rounded digit. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


variable {P : ℕ} {F W A D g d N H : ℤ} {T : Finset ℤ}

/-- The parameter H absorbs part-slot and truncated intervals. -/
theorem drift_count (hp : 0 < P) (hn : 0 ≤ N)
    (he : (d : ZMod P) = (F : ZMod P)*g) (hd : |d| ≤ W)
    (hD : 0 < D) (hw : W ≤ (P : ℤ)) (hspan : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N)
    (hr : ∀ x ∈ T, |delta P (F*((x+A)/D+g)^2) (F*((x+A)/D)^2)| ≤ W)
    (hh : 0 ≤ H) (hl : D*(P:ℤ) ≤ H*N*|d|) :
    (T.card : ℤ)*(P:ℤ) ≤ (8+28*H)*N*W := by
  have hd' : 0 < |d| := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hl) (by positivity)
  have hw' := hd'.trans_le hd
  choose! f hf using (show ∀ x ∈ T, ∃ k : ℤ,
    |(2*d)*x+(2*d*A+D*d*g) - D*(P:ℤ)*k| ≤ 3*D*W from
      fun x hx => drift_lift he hd hD (hr x hx))
  have hs : Strip T (2*d) (2*d*A+D*d*g) (D*P) (3*D*W) N f :=
    ⟨hspan,hf,by positivity,hn,by positivity⟩
  have h := hs.count
  rw [abs_mul,abs_of_pos (by decide : 0 < (2:ℤ))] at h
  have h1 : 2*|d| *N+2*(3*D*W)+D*P ≤ (2+7*H)*N*|d| := by
    linarith only [mul_le_mul_of_nonneg_left hw hD.le,hl]
  have h2 : 2*(3*D*W)+2*|d| ≤ 8*D*W := by
    linarith only [hd,le_mul_of_one_le_left hw'.le (by omega : 1 ≤ D)]
  have h3 := h.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  apply le_of_mul_le_mul_left _ (show 0 < 2*D*|d| by positivity)
  linarith only [h3]

end
end Erdos1183.Row
