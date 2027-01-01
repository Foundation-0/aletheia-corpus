import Erdos1183.Drift

/-! For collisions with excessive drift the enlargement factor itself
controls the count, so no ceiling on an intermediate ratio is necessary. -/
namespace Erdos1183.Row
open Finset
open scoped Classical
noncomputable section

variable {α β γ : Type*} [LinearOrder α] {s : Finset α} {k l : ℕ}


variable {P : ℕ} {F W A D g d N H Z v : ℤ} {T : Finset ℤ}

theorem rate_count (hp : 0 < P) (hn : 0 ≤ N)
    (he : (d : ZMod P) = (F : ZMod P)*g) (hd : |d| ≤ W)
    (hD : 0 < D) (hw : 0 < W) (hspan : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N)
    (hr : ∀ x ∈ T, |delta P (F*((x+A)/D+g)^2) (F*((x+A)/D)^2)| ≤ W)
    (hh : 0 ≤ H) (hv : v ≤ H*N) (hz : 2 ≤ Z)
    (hb : Z*W ≤ (P:ℤ)) (hl : D*(Z*W) < (v+D)*|d|) :
    (T.card : ℤ)*Z ≤ (8+56*H)*N := by
  have hz' : 0 < Z := by omega
  have h1 : D*(Z*W) ≤ 2*H*N*|d| := by
    linarith only [mul_le_mul_of_nonneg_left hd hD.le,hl,
      mul_le_mul_of_nonneg_right hv (abs_nonneg d),
      mul_le_mul_of_nonneg_right hz (show 0 ≤ D*W by positivity)]
  have hd' : 0 < |d| := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h1) (by positivity)
  have hw' : W ≤ (P:ℤ) := (le_mul_of_one_le_left hw.le (by omega : 1 ≤ Z)).trans hb
  choose! f hf using (show ∀ x ∈ T, ∃ k : ℤ,
    |(2*d)*x+(2*d*A+D*d*g) - D*(P:ℤ)*k| ≤ 3*D*W from
      fun x hx => drift_lift he hd hD (hr x hx))
  have hs : Strip T (2*d) (2*d*A+D*d*g) (D*P) (3*D*W) N f :=
    ⟨hspan,hf,by positivity,hn,by positivity⟩
  have h := hs.count
  rw [abs_mul,abs_of_pos (by decide : 0 < (2:ℤ))] at h
  have h2 : 2*(3*D*W)+2*|d| ≤ 8*D*W := by
    linarith only [hd,le_mul_of_one_le_left hw.le (by omega : 1 ≤ D)]
  have h3 := h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have h4 : Z*W*(2*|d| *N+2*(3*D*W)+D*P) ≤ (2+14*H)*(P:ℤ)*N*|d| := by
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ N*|d| by positivity),
      mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg P),
      mul_le_mul_of_nonneg_left hw' (show 0 ≤ Z*W*D by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*D*|d| *(P:ℤ) by positivity)
  linarith only [mul_le_mul_of_nonneg_left h3 hz'.le,mul_le_mul_of_nonneg_left h4 hD.le]

end
end Erdos1183.Row
