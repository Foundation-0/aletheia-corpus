import Erdos1183.TerminalRegime

/-! Sufficient width at both ends of the interval of row tests. The
left endpoint has room for two factors of the slowly growing cutoff. -/
namespace Erdos1183.World
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open Terminal Terminal.Run Terminal.Run.Recipe.Tuning
open scoped Classical
noncomputable section

variable {B H τ D C n i k j : ℕ} {F : Profile B} {A : Setup F}


theorem row_width (H : ℕ) : ∀ᶠ n in atTop, ∀ z : Kit H, n^2 < z.book.D (idx n+2) := by
  apply Eventually.of_forall
  intro n z
  have h : lg n+1 ≤ 2^(idx n+1) := lg_hi _
  refine lt_of_lt_of_le ?_ (z.place (Nat.zero_lt_succ (idx n+1))).1
  refine (Nat.pow_lt_pow_left (lg_hi n) (show 2 ≠ 0 by decide)).trans_le ?_
  rw [← pow_mul,Nat.succ_eq_add_one (idx n+1),pow_succ 2 (idx n+1)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)

theorem row_start (ha : Calibrated A D C) (H : ℕ) :
    ∀ᶠ n in atTop, ∀ z : Kit H,
      2^wAt n*(2^wAt n*z.book.D (idx n-C)) ≤ 2^(A.lower n) := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  filter_upwards [hi.eventually (spend_low (4*A.denom) 1),
    hi.eventually (eventually_gt_atTop C),lg_large.eventually (eventually_gt_atTop 0)]
    with n hs hn hl
  rw [pow_one] at hs
  change 4*A.denom*wAt n ≤ _ at hs
  have h : 2^(idx n) ≤ lg n := lg_lo hl
  have hk : 4*A.denom*2^(idx n-C) ≤ 2^(idx n) := by
    have hc : 4*A.denom ≤ 2^C := (Nat.mul_le_mul_right _ (by decide)).trans ha.space
    refine (Nat.mul_le_mul_right _ hc).trans_eq ?_
    rw [← pow_add,Nat.add_sub_of_le hn.le]
  have hu : 4*A.denom ≤ 4*A.denom*2^(idx n-C) :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  rw [mul_assoc] at hs hk hu
  intro z
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (z.place (Nat.sub_pos_of_lt hn)).2.le)).trans ?_
  rw [← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.le_div_iff_mul_le (show 0 < A.denom by have := A.early;omega)).mpr ?_
  rw [mul_comm _ A.denom,mul_add,mul_add,mul_add,mul_one]
  omega

theorem row_room (C : ℕ) :
    ∀ᶠ n in atTop, Bits (Run.volume n) (stretch (idx n-C)/256) := by
  have hi : Tendsto idx atTop atTop := lg_large.comp lg_large
  obtain ⟨k,hk⟩ := eventually_atTop.mp (stretch_large 1024 1)
  filter_upwards [hi.eventually (eventually_ge_atTop (k+2*C))] with n hn
  have h := hk (idx n-C) (by omega)
  rw [pow_one] at h
  exact (Run.volume.order _).trans (Nat.pow_le_pow_right (by decide) (by omega))

end
end Erdos1183.World
