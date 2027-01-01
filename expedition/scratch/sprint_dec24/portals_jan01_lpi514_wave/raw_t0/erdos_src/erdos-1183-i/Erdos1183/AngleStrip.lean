import Erdos1183.RateCount

/-! Sparse reception in a translated interval. The lift may use a
wider strip than the actual bin, allowing a change of origin. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row

variable {M r s V F J x y z : ℤ} {P : ℕ}


variable {D t b N W Z : ℤ} {T : Finset ℤ}

theorem strip_count (hp : 0 < P) (hD : 0 < D) (hn : 0 ≤ N)
    (hz : 0 < Z) (ht : 0 < |t|) (hw : |t| ≤ W)
    (hb : 64*Z*W ≤ (P:ℤ)) (hl : D*(64*Z*W) ≤ N*|t|)
    (hspan : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N)
    (hr : ∀ x ∈ T, ∃ k : ℤ, |(2*t)*x+b-D*P*k| ≤ 3*D*W) :
    (T.card:ℤ)*Z ≤ N := by
  have hw' := ht.trans_le hw
  choose! f hf using hr
  have hs : Strip T (2*t) b (D*P) (3*D*W) N f :=
    ⟨hspan,hf,by positivity,hn,by positivity⟩
  have h := hs.count
  rw [abs_mul,abs_of_pos (by decide : 0 < (2:ℤ))] at h
  have h2 : 2*(3*D*W)+2*|t| ≤ 8*D*W := by
    linarith only [hw,le_mul_of_one_le_left hw'.le (by omega : 1 ≤ D)]
  have h3 := h.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hW : W ≤ (P:ℤ) := (le_mul_of_one_le_left hw'.le
    (by omega : 1 ≤ 64*Z)).trans hb
  have h4 : 64*Z*W*(2*|t| *N+2*(3*D*W)+D*P) ≤ 16*(P:ℤ)*N*|t| := by
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ N*|t| by positivity),
      mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg P),
      mul_le_mul_of_nonneg_left hW (show 0 ≤ 64*Z*W*D*6 by positivity),
      show 0 ≤ N*|t| *P by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < 2*D*|t| *(P:ℤ) by positivity)
  linarith only [mul_le_mul_of_nonneg_left h3 hz.le,mul_le_mul_of_nonneg_left h4 hD.le]

end
end Erdos1183.Angle
