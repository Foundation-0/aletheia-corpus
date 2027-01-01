import Erdos1183.SignedPhase

/-! Rounding a CRT product back to an integer dot product. All errors
are integer inequalities in numerator units. -/
namespace Erdos1183.Metric
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row


structure Approx (P : ℕ) (q V d : ℤ) : Prop where
  small : 8*|V| < (P : ℤ)
  error : 4*|q*V - (P:ℤ)*d| < (P:ℤ)

variable {P : ℕ} {q V V' d d' E : ℤ}

theorem Approx.unique (h : Approx P q V d) (h' : Approx P q V' d')
    (hq : 1 ≤ q) (he : 2*q*E ≤ (P:ℤ))
    (hr : ShortMod P E (2*V-2*V')) : d = d' := by
  obtain ⟨z,hz,heq⟩ := hr
  have hr' : 2*|z| ≤ (P:ℤ) := by
    have hv := mul_le_mul_of_nonneg_left hz (by omega : 0 ≤ 2*q)
    linarith only [he,hv,le_mul_of_one_le_left (abs_nonneg z) hq]
  have hv := h.small
  have hv' := h'.small
  have hp : (0:ℤ) < P := by have := abs_nonneg V; omega
  have hs : 2*V-2*V' = z := by
    apply sub_eq_zero.mp
    apply cast_zero_small (P := P)
    · rw [Int.cast_sub,heq,sub_self]
    · rw [abs_lt]
      constructor <;> linarith only [hv,hv',hr',le_abs_self V,neg_le_abs V,
        le_abs_self V',neg_le_abs V',le_abs_self z,neg_le_abs z]
  have hu : 2*|q*z| ≤ (P:ℤ) := by
    rw [abs_mul,abs_of_pos (show 0 < q by omega)]
    linarith only [he,mul_le_mul_of_nonneg_left hz (show 0 ≤ q by omega)]
  have hu' := h.error
  have hu'' := h'.error
  have hm : |d-d'| < 1 := by
    rw [abs_lt]
    have hh := congrArg (fun x : ℤ => q*x) hs
    have hc (x : ℤ) (h : 4*|x| < (P:ℤ)) : -(P:ℤ) < 4*x ∧ 4*x < (P:ℤ) := by
      constructor <;> linarith only [h,le_abs_self x,neg_le_abs x]
    have h1 := hc _ hu'
    have h2 := hc _ hu''
    constructor <;> apply lt_of_mul_lt_mul_left _ hp.le <;>
      linarith only [hp,h1.1,h1.2,h2.1,h2.2,hh,hu,le_abs_self (q*z),neg_le_abs (q*z)]
  rw [abs_lt] at hm
  omega

end
end Erdos1183.Metric
