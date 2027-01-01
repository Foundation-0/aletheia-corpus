import Erdos1183.AliasCount
import Erdos1183.GapProduct

/-! Nontrivial main aliases over all starts of a partially traversed slot. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {a M L w R z : ℕ} [NeZero R] {banned : Finset ℕ}


namespace Data

variable {U : Data a m L w R banned} {B C q M' : ℤ}

theorem wide_drift (h : Regular U.choice M' q L B C)
    (hm : 6 ≤ m) (hq : 2 ≤ U.q)
    (hl : L ≤ w) (hw : (4*w)^4 ≤ U.q)
    {x y : ℤ} (he : main U.choice L B C x = main U.choice L B C y)
    (hg : ¬ (radix U.prime : ℤ) ∣ x-y) :
    WideDrift (radix U.prime) (phaseNum U.choice) B (x-y) := by
  have hp := radix_pos U.isPrime
  have : NeZero (radix U.prime) := ⟨hp.ne'⟩
  let d := delta (radix U.prime) (phaseNum U.choice*x) (phaseNum U.choice*y)
  have hd : |d| ≤ B := delta_bound h.bpos (same_phase he)
  have hd' : (d : ZMod (radix U.prime)) = (phaseNum U.choice : ZMod (radix U.prime)) * ↑(x-y) := by
    unfold d
    rw [delta_cast]
    push_cast
    ring
  refine ⟨d,hd',hd,?_⟩
  have hl' : 0 < L := by have := h.lpos; omega
  have hw' := hl'.trans_le hl
  have hq' : 0 < U.q := by omega
  have hs := short_of_main U.isPrime hl' hl he
  have hh := U.certified.wide _ (fun hz => hg (by rw [hz]; exact dvd_zero _)) hs
  have ht := U.certified.drift _ hg hs
  have hdv : ((↑(phaseNum U.choice*(x-y)) : ZMod (radix U.prime))).valMinAbs = d := by
    rw [ZMod.valMinAbs_spec,Int.cast_mul,← hd']
    have hm' := h.mpos
    have h1 : 2*B < (radix U.prime : ℤ) := by
      nlinarith only [h.fine,h.bpos,hm']
    rw [abs_le] at hd
    exact ⟨rfl,by rw [Set.mem_Ioc]; omega⟩
  rw [hdv] at ht
  exact product_gap (by positivity : 0 < U.q*(4*w)^m)
    (gap_room hq hm hw (fun i => (U.narrow i).1)) hh ht


theorem count_starts (h : Regular U.choice M' U.q L (U.B z) (U.C z))
    (ha : 0 < a) (hm : 6 ≤ m) (hz : 0 < z) (hza : z ≤ a)
    (hl : L ≤ w) (hw : (4*w)^4 ≤ U.q)
    {D A A' N H : ℤ} {T : Finset ℤ} (hn : 0 ≤ N) (hh : 0 ≤ H)
    (hD : 0 < D) (hspan : ∀ x ∈ T, ∀ y ∈ T, |x-y| ≤ N)
    (hoff : |A'-A| ≤ H*N)
    (he : ∀ x ∈ T, main U.choice L (U.B z) (U.C z) ((x+A')/D) =
      main U.choice L (U.B z) (U.C z) ((x+A)/D))
    (hg : ∀ x ∈ T, ¬ (radix U.prime : ℤ) ∣ travel D A A' x) :
    (T.card : ℤ)*U.q ≤ (16+56*H)*N*z := by
  have hp := radix_pos U.isPrime
  have hq : 2 ≤ U.q := by have := h.qpos; omega
  have hbc : (U.B z : ℤ) ≤ U.C z := by
    have hu := U.estimate ha (by omega) hz hza
    have hc := hu.wide
    exact_mod_cast (show U.B z ≤ U.C z from
      (Nat.le_mul_of_pos_right _ (show 0 < z^2 by positivity)).trans_eq hc.symm)
  have hh' (x : ℤ) (hx : x ∈ T) : WideDrift (radix U.prime) (phaseNum U.choice)
      (U.C z) (travel D A A' x) := by
    obtain ⟨d,h1,h2,h3⟩ := wide_drift h hm hq hl hw (he x hx) (hg x hx)
    exact ⟨d,h1,h2.trans hbc,h3⟩
  have hc := drift_all hp hn hh hD h.cpos.le h.csmall hspan hoff hh'
    (fun x hx => delta_bound h.cpos (same_rough (he x hx)))
  have hw' : (U.q : ℤ)*U.C z ≤ (radix U.prime : ℤ)*z := by
    exact_mod_cast (U.estimate ha (by omega) hz hza).below
  apply le_of_mul_le_mul_left _ (show (0:ℤ) < radix U.prime by positivity)
  have hu := mul_le_mul_of_nonneg_left hw' (show 0 ≤ (16+56*H)*N by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_right hc (Int.natCast_nonneg U.q)]

end Data
end
end Erdos1183.Slot
