import Erdos1183.BinMoment
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Int.Interval

/-! Counting exceptional primes separately at each fixed frequency. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical Real
noncomputable section

variable {R : ℕ} [NeZero R]
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod R) ℂ)


def High (L : ℕ) (y : ZMod R) : Prop :=
  ∀ h : ℕ, 0 < h → h < L → (h : ZMod R)*y ≠ 0

def badSet (L : ℕ) (y : ZMod R) : Finset ℕ :=
  (range L).biUnion fun h => (Icc (-(L+1 : ℤ)) (L+1 : ℤ)).biUnion fun k =>
    (((((h : ZMod R)*y).val : ℤ) + R*k).natAbs).primeFactors

theorem card_pp {n b : ℕ} (h : n ≤ 2^b) : n.primeFactors.card ≤ b := by
  by_cases e : n = 0
  · simp [e]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero e) (Nat.prod_primeFactors_dvd _)
    _ ≤ _ := h

theorem bad_count (L : ℕ) (y : ZMod R) {r : ℕ} (h : (L+2)*R ≤ 2^r) :
    (badSet L y).card ≤ L*((2*L+3)*r) := by
  unfold badSet
  refine (card_biUnion_le_card_mul _ _ ((2*L+3)*r) ?_).trans (by rw [card_range])
  intro a _
  have hi : (Icc (-(L+1 : ℤ)) (L+1 : ℤ)).card = 2*L+3 := by
    rw [Int.card_Icc]; omega
  refine (card_biUnion_le_card_mul _ _ r ?_).trans (by rw [hi])
  intro k hk
  have hk' : k.natAbs ≤ L+1 := by
    obtain ⟨hl,hr⟩ := mem_Icc.mp hk
    omega
  apply card_pp
  refine (Int.natAbs_add_le _ _).trans (le_trans ?_ h)
  rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast]
  have ha := ((a : ZMod R)*y).val_lt
  nlinarith only [ha, Nat.mul_le_mul_left R hk']


theorem gap_of_not_bad {L h p : ℕ} {y z : ZMod R} (hp : p.Prime)
    (hh : h < L) (hy : (h : ZMod R)*y ≠ 0) (he : (p : ZMod R)*z = h*y)
    (good : p ∉ badSet L y) :
    L * R ≤ p * z.valMinAbs.natAbs := by
  by_contra! ht
  let w : ZMod R := h*y
  let t := z.valMinAbs
  have hd : (R : ℤ) ∣ (p:ℤ)*t - w.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [w,t,he]
  obtain ⟨k,hk⟩ := hd
  have hr : 0 < R := Nat.pos_of_ne_zero (NeZero.ne _)
  have heq : (w.val : ℤ) + R*k = p*t := by linarith only [hk]
  have ht' : ((p : ℤ)*t).natAbs < L*R := by simpa [Int.natAbs_mul,t] using ht
  have hb : k.natAbs ≤ L+1 := by
    apply Nat.le_of_mul_le_mul_left _ hr
    have ha := Int.natAbs_sub_le ((p:ℤ)*t) w.val
    rw [hk,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at ha
    rw [Nat.mul_add,mul_one,mul_comm R L]
    have hw := w.val_lt
    omega
  have hn : (w.val : ℤ) + R*k ≠ 0 := by
    intro h0
    have he' := congrArg (fun a : ℤ => (a : ZMod R)) h0
    simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,Int.cast_mul,
      ZMod.natCast_self,zero_mul,add_zero,Int.cast_zero] at he'
    exact hy he'
  apply good
  apply mem_biUnion.mpr
  refine ⟨h,mem_range.mpr hh,mem_biUnion.mpr ⟨k,mem_Icc.mpr (by omega),?_⟩⟩
  refine Nat.mem_primeFactors.mpr ⟨hp,?_,Int.natAbs_ne_zero.mpr hn⟩
  change p ∣ ((w.val : ℤ) + R*k).natAbs
  rw [heq,Int.natAbs_mul,Int.natAbs_natCast]
  exact dvd_mul_right p _

theorem spread_of_not_bad {L p : ℕ} {y z : ZMod R} (hp : p.Prime)
    (hy : High L y) (he : (p : ZMod R)*z = y) (good : p ∉ badSet L y) :
    Spread L (p-1) z := by
  intro h hh hl
  let t := (h : ZMod R)*z
  have hh' : (p : ZMod R)*t = h*y := by unfold t; rw [mul_left_comm,he]
  have hn := gap_of_not_bad hp hl (hy h hh hl) hh' good
  have hb : (L : ℝ) * R ≤ (p : ℝ) * |(t.valMinAbs : ℝ)| := by
    have hz : ((t.valMinAbs.natAbs : ℤ) : ℝ) = |(t.valMinAbs : ℝ)| := by
      rw [Int.natCast_natAbs,Int.cast_abs]
    rw [← hz]
    exact_mod_cast hn
  have hp' : (p : ℝ) ≤ 2 * ((p-1 : ℕ) : ℝ) := by
    exact_mod_cast (by have := hp.two_le; omega : p ≤ 2*(p-1))
  have hr : (0:ℝ) < R := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R)
  apply le_of_mul_le_mul_right _ hr
  have hc := mul_le_mul_of_nonneg_left (char_chord t) (Nat.cast_nonneg (α := ℝ) p)
  have hu := mul_le_mul_of_nonneg_right hp' (mul_nonneg (norm_nonneg (χ t-1)) hr.le)
  change 2 * (L:ℝ) * R ≤ ((p-1:ℕ):ℝ) * ‖χ t - 1‖ * R
  linarith only [hb,hc,hu]

end
end Erdos1183.Slot
