import Erdos1183.BarrierGather
import Erdos1183.BarrierQuote

/-! One comparison on the union of the physical supports.
There is no upper bound on the number of requests. -/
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

theorem pay_anchors (hf : Solvent P.B) (hi : P.B < i) (ht : i < P.day (m₀+1))
    (he : ∀ a ∈ E, ∀ x ∈ X a, (v₀.read a).output P (P.day m₀) x = w) :
    PayAnchors v₀.law E X P S i := by
  intro L h
  rw [starts_price L]
  let Q := startsCount L
  have hv := (P.ready _ hi).scale i le_rfl (2^i) (Nat.le_mul_of_pos_left _ (by decide))
    (Nat.le_mul_of_pos_left _ (by decide))
  have hg := assign_mono (active_day hi ht)
  obtain ⟨H,hh⟩ := gather L h hv.large ht hg
  have ho : i < assign (P.day m₀) := before_sign hi ht
  obtain ⟨m⟩ := v₀.ledger (reveal P.B i) (Nat.lt_succ_of_le (reveal_iff.mpr ho))
  have hz : Zone P S H (P.beginSign (reveal P.B i)) (P.day (reveal P.B i))
      (P.beginSign (m₀+1)) (P.day (m₀+1)) i (assign (P.day m₀)) :=
    ⟨⟨hi,(starts hi).mpr le_rfl,(P.ahead _ hi).trans (epoch_le hi),ho,le_rfl⟩,ht,hh.legal,hh.unique,hv.large⟩
  refine le_trans ?_ ((hz.model m w (area i*Q/8)).trans ?_)
  · apply E_mono_support
    intro a ha
    by_cases he' : a ∈ {a | a ∈ E ∧ ∀ r ∈ L, FixedAnchor.sites r ⊆ X a}
    · have hE := hh.miss (v₀.read a) (v₀.guards _ ha).legal (v₀.issued _ ha) w (P.day (m₀+1))
        (fun x hx => he _ he'.1 _ (all_subset he'.2 hx))
      rw [ind_of_mem (show a ∈ {a | fails P H i (assign (P.day m₀)) (P.day (m₀+1)) w
        (area i*Q/8) (v₀.read a)} from hE)]
      exact ind_le _ _
    rw [ind_of_notMem he']
    exact ind_nn _ _

  have hc : H.card ≤ Q * pad i := hh.size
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
