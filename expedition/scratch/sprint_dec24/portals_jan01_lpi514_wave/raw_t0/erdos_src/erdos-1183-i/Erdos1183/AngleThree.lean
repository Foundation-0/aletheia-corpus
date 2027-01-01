import Erdos1183.AngleExtent

/-! Complete geometric alternatives for three matches at one slot. A
large primary extent forces every displacement individually to wrap. -/
namespace Erdos1183.Angle
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot

variable {M r s V F J x y z : ℤ} {P : ℕ}

variable {m : ℕ} {p : Fin m → ℕ} {b : Choice p}
    {q L B C : ℤ}

open Gaps
variable {D R : ℕ} {a a' a'' : Pair}

variable {d X : ℤ}

variable {w G : ℕ}

theorem Gaps.same_digit (h : Gaps M r s)
    (H : Regime b M q L B C V w G)
    (hd : 0 ≤ d) (hD : 0 < D) (hR : 3*M < (R:ℤ))
    (ha : Reliable b D L B M X d V a)
    (hb : Reliable b D L B M X d V a')
    (hc : Reliable b D L B M X d V a'')
    (h1 : Still D (radix p) R a) (h2 : Still D (radix p) R a') (h3 : Still D (radix p) R a'')
    (hu : |form r s a.offset a'.offset a''.offset| ≤ 3*M^2*d) :
    a.p D (radix p) = a'.p D (radix p) ∧ a.p D (radix p) = a''.p D (radix p) := by
  have hp := radix_pos H.prime
  by_cases ht : 3*M^2*(d+(D:ℤ)) < (D:ℤ)*G
  · have hs : |form r s a.offset a'.offset a''.offset|+3*M*D < (D:ℤ)*G := by
      have hh : M ≤ M^2 := by nlinarith only [H.mpos]
      linarith only [ht,hu,mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg D)]
    have hq := ha.vector H.toTame
    have hq' := hb.vector H.toTame
    have hq'' := hc.vector H.toTame
    have hz := h.form_zero H hD hq hq' hq'' hs
    obtain ⟨he,he'⟩ := triple_mod H.toTame h hz hq hq' hq'' H.nowrap H.sharp
      (ha.phase H.toTame hD) (hb.phase H.toTame hD) (hc.phase H.toTame hD)
    have hh := hs.trans_le (mul_le_mul_of_nonneg_left
      (show (G:ℤ) ≤ radix p by exact_mod_cast H.size) (Int.natCast_nonneg D))
    exact h.physical hD hp hR h1 h2 h3 hh he he'
  · have hh (y : Pair) (hy : Reliable b D L B M X d V y) : y.p D (radix p) = 0 := by
      apply Pair.zero hp
      by_contra hn
      exact ht (hy.extent H hd hD hn)
    rw [hh a ha,hh a' hb,hh a'' hc]
    exact ⟨rfl,rfl⟩

end
end Erdos1183.Angle
