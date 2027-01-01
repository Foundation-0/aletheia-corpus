import Erdos1183.BarrierSelect
import Erdos1183.BarrierCompare
import Erdos1183.WorldPrepare

/-! Old anchor probability for any number of starts, on their
actual physical support. Neither extrapolated sites nor extra
signs are charged in the likelihood comparison. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
namespace Barrier
variable {A B D U V g x y : ℕ} {S' L H I : Finset ℕ}
    {ι Y Ξ : Type*} {v : ι} {a : Y} {p : Pins ι Y} {r s : Record} {b : Bank ι}
    {read : (ι → Bool) → Record} {f f' : ι → Bool}
    {α : Type} [Fintype α] {R : α → Record} {μ : Law α}
    {c d' : ℝ} {w o q : Bool} {z : Cut}
open Terminal.Run
variable {C m₀ Q : ℕ} (v₀ : P.State S C (m₀+1))
    {X : v₀.sample → Finset ℕ} {E : Set v₀.sample}

theorem area_large {J n : ℕ} (h : Scale J i n (budget i)) :
    32 ≤ area i := by
  have h₀ : (1:ℝ) ≤ i := by exact_mod_cast h.large.1
  have h₁ : (1:ℝ) ≤ (i:ℝ)^2 := one_le_pow₀ h₀
  unfold area
  exact le_trans (by linarith only [h.mass,h₀] : (32:ℝ) ≤ budget i)
    (le_mul_of_one_le_right (Nat.cast_nonneg _) h₁)

theorem quote (hf : Solvent P.B) (hi : P.B < i) (ht : i < P.day (m₀+1))
    (he : ∀ a ∈ E, ∀ x ∈ X a, (v₀.read a).output P (P.day m₀) x = w) :
    AnchorQuote v₀.law E X P S T i Q 32 := by
  intro n d t x h
  have hv := (P.ready _ hi).scale i le_rfl (2^i) (Nat.le_mul_of_pos_left _ (by decide))
    (Nat.le_mul_of_pos_left _ (by decide))
  have hg := assign_mono (active_day hi ht)
  obtain ⟨H,hs,hh,hu,hw⟩ := Family.select h hv.large ht hg
  have ho : i < assign (P.day m₀) := before_sign hi ht
  obtain ⟨m⟩ := v₀.ledger (reveal P.B i) (Nat.lt_succ_of_le (reveal_iff.mpr ho))
  have hz : Zone P S H (P.beginSign (reveal P.B i)) (P.day (reveal P.B i))
      (P.beginSign (m₀+1)) (P.day (m₀+1)) i (assign (P.day m₀)) :=
    ⟨⟨hi,(starts hi).mpr le_rfl,(P.ahead _ hi).trans (epoch_le hi),ho,le_rfl⟩,ht,hs,hu,hv.large⟩
  refine le_trans ?_ ((hz.model m w (area i*Q/8)).trans ?_)
  · apply E_mono_support
    intro a ha
    by_cases he' : a ∈ {a | a ∈ E ∧ ∀ j, ∀ k < n, x j+k*d ∈ X a}
    · have hE := hw (v₀.read a) (v₀.guards _ ha).legal (v₀.issued _ ha) w (P.day (m₀+1))
        (fun j k hk => he _ he'.1 _ (he'.2 _ _ hk))
      rw [ind_of_mem (show a ∈ {a | fails P H i (assign (P.day m₀)) (P.day (m₀+1)) w
        (area i*Q/8) (v₀.read a)} from hE)]
      exact ind_le _ _
    rw [ind_of_notMem he']
    exact ind_nn _ _

  have hc : H.card ≤ Q * pad i := by
    rcases eq_zero_or_pos Q with h₀|h₀
    · simpa [h₀] using hh
    exact hh.trans (Nat.mul_le_mul_left _ (h.fits ⟨0,h₀⟩).bound)
  have hb : (H.card:ℝ) ≤ Q*((4:ℝ)*2^i) := by exact_mod_cast hc
  let c := Fees.balance (P.day (reveal P.B i)) (P.beginSign (m₀+1)) (P.day (m₀+1)) (P.day (m₀+1))
  have h₁ : c*(4*2^i) ≤ 1 := (hf _ (sign_gt P.B i)).2.band (assigned_here ..)
    ((horizon_ge i).trans (Nat.le_succ _))
  have h₂ : c*H.card ≤ Q := by
    refine (mul_le_mul_of_nonneg_left hb (Fees.total_nn ..)).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) h₁
  have h₃ := mul_le_mul_of_nonneg_right (area_large hv) (Nat.cast_nonneg (α := ℝ) Q)
  apply Real.exp_le_exp.mpr
  change c*H.card - area i*Q/8/2 ≤ _
  push_cast
  unfold area at h₃ ⊢
  linarith only [h₂,h₃]
end Barrier
end World
end
end Erdos1183
