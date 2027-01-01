import Erdos1183.TerminalAnchorPrice
import Erdos1183.TerminalAnchorFees
import Erdos1183.PriceExp
import Erdos1183.PriceSize

/-! At physical height i, the entire candidate count within a common
letter costs o(budget i * i²) bits. -/

namespace Erdos1183.Terminal.Run.Anchor
open Finset Filter Growth Growth.Time Growth.Design Word Near.Schedule
open scoped Classical
noncomputable section

variable {P : World} {i n d t q b K : ℕ} {J S A : Finset ℕ}
variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} {B E : Set Ω} {X : Ω → Finset ℕ}

theorem cost_ratio (C : ℕ) : ∀ᶠ i in atTop, C*cost (i+1) ≤ budget i*i := by
  obtain ⟨a,ha⟩ := eventually_atTop.mp (lg_large.eventually (weak_base 4 (C+260)))
  filter_upwards [eventually_ge_atTop a,rank_adjacent,budget_base,eventually_gt_atTop 0]
    with i hi hr hb h
  have hw : 4*(order (i+1)+1) + (C+260) ≤ lg (i+1) := ha _ (by omega)
  have hl : lg (i+1) ≤ lg i+1 :=
    lg_le (by rw [pow_succ];have := lg_hi i;omega)
  have he : C+costLog (i+1)+1 ≤ rank i+lg i := by
    unfold costLog
    linarith only [hr,hw,hl]
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
  calc
    _ ≤ 2*(2^C*2^costLog (i+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le)
    _ ≤ 2^rank i*2^lg i := by
      rw [← pow_add,← pow_succ',← pow_add]
      exact Nat.pow_le_pow_right (by decide) he
    _ ≤ 2*budget i*i := Nat.mul_le_mul hb (lg_lo h)
    _ = _ := by rw [mul_assoc]

theorem alias_ratio (K : ℕ) :
    ∀ᶠ i in atTop, K*(Layout.aliasCost (cost (i+1)) (i+1)+1) ≤ budget i*i^2 := by
  filter_upwards [cost_ratio (10*K),eventually_ge_atTop 4] with i h hi
  have hc : 0 < cost (i+1) := Nat.pow_pos (by decide)
  have hg : Layout.aliasCost (cost (i+1)) (i+1)+1 ≤ 10 * cost (i+1) * i := by
    have hm := Nat.mul_le_mul
      (show cost (i+1)+3 ≤ 4*cost (i+1) by omega)
      (show i+1+3 ≤ 2*i by omega)
    unfold Layout.aliasCost
    have : 0 < cost (i+1)*i := Nat.mul_pos hc (by omega)
    linarith only [hm,this]
  calc
    _ ≤ K*(10*cost (i+1)*i) := Nat.mul_le_mul_left _ hg
    _ = 10*K*cost (i+1)*i := by ring
    _ ≤ budget i*i*i := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem pay (hk : 0 < K) (hc : K*(b+1) ≤ budget i*i^2) :
    (2:ℝ)^(b*q)*anchorPrice i q K*2^q ≤ 1 := by
  have hu : ((b*q+q:ℕ):ℝ) ≤ ((budget i*i^2*q:ℕ):ℝ) / K := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hh : (b*q+q)*K ≤ budget i*i^2*q := by
      rw [show (b*q+q)*K = K*(b+1)*q by ring]
      exact Nat.mul_le_mul_right _ hc
    exact_mod_cast hh
  have he : (2:ℝ)^(b*q+q) ≤ Real.exp (((budget i*i^2*q:ℕ):ℝ) / K) := by
    exact_mod_cast bit_exp (Bits.refl _) hu
  rw [mul_right_comm,← pow_add,anchorPrice,neg_div,Real.exp_neg,← div_eq_mul_inv]
  exact div_le_one_of_le₀ he (by positivity)

structure Ready (P : World) (i K : ℕ) : Prop where
  fees : Fees P i
  bits : P.book.RemoteSize (back i) (i+1) (cost (i+1))
  pos : 0 < K
  ratio : K*(Layout.aliasCost (cost (i+1)) (i+1)+1) ≤ budget i*i^2

theorem ready (H : ℕ) (hk : 0 < K) : ∀ᶠ i in atTop, ∀ P : World, P.H = H → Ready P i K := by
  filter_upwards [fees H,back_low,alias_ratio K] with i hf hb hc
  intro P hp
  have hm : rank i ≤ rank (i+1) := rank_mono (Nat.le_succ i)
  exact ⟨hf _ hp,Layout.book_size P.kit (by unfold costLog;omega) le_rfl,hk,hc⟩

theorem FixedAt.paid_price (h : FixedAt P i d t J)
    (hp : Ready P i K) (hQ : AnchorQuote μ B X P S A i q K)
    (hl : n ≤ length P i d) (hq : q ≤ 2^(4*i)) (ht : t < n)
    (hf : ∀ y ∈ J, (World.Ray.mk i y d n).Fits P S)
    (ha : ∀ y ∈ J, ∀ r < n, y+r*d ∈ A)
    (he : ∀ ω ∈ E, ω ∈ B ∧ ¬ Cheap i d n (winner J n d (X ω)).card) :
    μ.P E * 2^q ≤ 1 :=
  (mul_le_mul_of_nonneg_right
    (h.price hp.bits hp.fees hQ hl hq ht hf ha he) (by positivity)).trans (pay hp.pos hp.ratio)

end
end Erdos1183.Terminal.Run.Anchor
