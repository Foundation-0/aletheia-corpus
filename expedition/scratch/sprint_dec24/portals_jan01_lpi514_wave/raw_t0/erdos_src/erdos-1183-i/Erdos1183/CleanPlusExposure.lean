import Erdos1183.CleanJointState
import Erdos1183.CleanSitePanel
import Erdos1183.WorldScanned

/-! Exposure on the first and on any subsequent sign key uses
its own comparison ledger entry, with no cost for all other keys. -/

namespace Erdos1183.World.Scan
open Finset Filter Growth Growth.Time Growth.Design Word
open Erdos1183.Tree Erdos1183.Tree.Dyadic Erdos1183.Tree.Compare.Clock
open scoped Classical
noncomputable section

variable {B H a i j r D R N L m n t C x τ : ℕ} {F : Profile B}
    {A : Setup F} {v : Kit H} {P : World} {S : Finset ℕ}

open Near.Schedule

theorem comparison_loss : Real.exp (1/4) ^ 3 ≤ 4 := by
  rw [← Real.exp_nat_mul]
  have ht := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (-(3*(1/4:ℝ)))) (Real.exp_pos (3*(1/4:ℝ))).le
  rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at ht
  norm_num
  linarith only [ht]

theorem plain_state (z : P.State S C (t+1)) (hf : Solvent P.B)
    (hi : P.B < i) (ht : i < P.day (t+1)) {Y : Finset ℕ} (hs : Y ⊆ S)
    (hu : Set.InjOn (P.refined i) ↑Y) (w : ℕ → Bool) :
    z.law.P {a | ∀ x ∈ Y, (z.read a).output P (P.day t) x = w x} ≤
      Real.exp (1/4)^Y.card * (1/2:ℝ)^Y.card := by
  have ho : i < assign (P.day t) := before_sign hi ht
  obtain ⟨q⟩ := z.ledger (reveal P.B i) (Nat.lt_succ_of_le (reveal_iff.mpr ho))
  have hh : Span P i (assign (P.day t)) (P.beginSign (reveal P.B i))
      (P.day (reveal P.B i)) (P.beginSign (t+1)) :=
    ⟨hi,(starts hi).mpr le_rfl,(P.ahead _ hi).trans (epoch_le hi),ho,le_rfl⟩
  have hl := (hf _ (sign_gt P.B i)).2.band (D := P.beginSign (t+1))
    (U := P.day (t+1)) (V := P.day (t+1)) (assigned_here P.B i)
    (Nat.zero_le (horizon i + 1))
  have hp := plain hh hs hu (w := w) (q.raise ((le_div_iff₀ (by positivity)).mpr hl))
  rw [← Real.exp_nat_mul,mul_comm (Y.card:ℝ)]
  simp only [pow_zero,mul_one] at hp
  exact hp

theorem sign_exposure (z : P.State S C (t+1)) (hf : Solvent P.B)
    (hi : P.B < i) (ht : i < P.day (t+1)) (hs : range (N+1) ⊆ S)
    (hx : x+n ≤ N+1) (b : Bool) :
    Many.Exposure z.law (P.refined i) (interval x n)
      (fun a => colour ((z.read a).output P (P.day t)) b x n) := by
  apply Many.Exposure.of_loss (Real.exp_pos _).le comparison_loss
  intro Y hy hu
  refine le_trans ?_ (plain_state z hf hi ht
    (hy.trans ((window_sub hx).trans hs)) hu (fun _ => b))
  apply z.law.P_mono
  exact fun ω hω y hy => (mem_filter.mp (hω hy)).2

end
end Erdos1183.World.Scan
