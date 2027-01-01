import Erdos1183.AngleScale
import Erdos1183.AnglePhase
import Erdos1183.AnglePhysical

/-! In a slot, a single nontrivial reliable match makes the whole
primary extent too short for a nonzero small-coordinate combination. -/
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

theorem Reliable.extent (ha : Reliable b D L B M X d V a)
    (H : Regime b M q L B C V w G) (hd : 0 ≤ d) (hD : 0 < D)
    (hn : ¬(radix p:ℤ) ∣ a.g D) :
    3*M^2*(d+(D:ℤ)) < (D:ℤ)*G := by
  have ht : (G:ℤ) < |a.drift D (radix p) (phaseNum b)| := H.lowerDrift _ _ ha.hit hn
  have hm : 0 < M := by have := H.mpos; omega
  have h1 := mul_lt_mul_of_pos_left ht (show 0 < d+(D:ℤ) by positivity)
  have h2 := mul_lt_mul_of_pos_left (h1.trans_le ha.slow) (show 0 < 3*M^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left H.driftBudget (Int.natCast_nonneg D)
  apply lt_of_mul_lt_mul_right _ (Int.natCast_nonneg G)
  linarith only [h2,h3]

theorem Reliable.close (ha : Reliable b D L B M X d V a)
    (H : Regime b M q L B C V w G) (hd : 0 ≤ d) (hD : 0 < D)
    (hs : |a.offset| ≤ 3*M^2*d) : a.p D (radix p) = 0 := by
  by_cases hn : (radix p:ℤ) ∣ a.g D
  · exact Pair.zero (radix_pos H.prime) hn
  have he := ha.extent H hd hD hn
  have hm := H.mpos
  have hu : L ≤ 3*M*L := le_mul_of_one_le_left H.lpos.le (by omega)
  have hv : NearZero b (3*M*L) (a.g D) := by
    obtain ⟨v,hv,hz⟩ := (ha.vector H.toTame).witness
    exact ⟨v,hv,fun i => (hz i).trans hu⟩
  have hh := H.gap _ (fun hz => hn (by rw [hz]; exact dvd_zero _)) hv
  have hDp : (0:ℤ) < D := by exact_mod_cast hD
  have hf : (D:ℤ)*|a.g D| ≤ |a.offset|+D := floor_move hD a.v a.u
  have hw : 1 ≤ 3*M^2 := by nlinarith only [hm]
  exfalso
  linarith only [he,hf,hs,mul_lt_mul_of_pos_left hh hDp,le_mul_of_one_le_left hDp.le hw]

theorem Gaps.form_zero (h : Gaps M r s)
    (H : Regime b M q L B C V w G) (hD : 0 < D)
    (ha : NearZero b L (a.g D)) (hb : NearZero b L (a'.g D)) (hc : NearZero b L (a''.g D))
    (ht : |form r s a.offset a'.offset a''.offset| + 3*M*D < (D:ℤ)*G) :
    form r s (a.g D) (a'.g D) (a''.g D) = 0 := by
  by_contra hn
  have he := H.gap _ hn (h.near ha hb hc)
  have hp : (0:ℤ) < D := by exact_mod_cast hD
  have hu := (transfer h hD a a' a'').trans_lt ht
  rw [abs_mul,abs_of_pos hp] at hu
  exact (mul_lt_mul_of_pos_left he hp).not_ge hu.le

end
end Erdos1183.Angle
