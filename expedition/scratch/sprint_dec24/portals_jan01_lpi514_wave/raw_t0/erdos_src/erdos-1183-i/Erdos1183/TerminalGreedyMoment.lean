import Erdos1183.TerminalGreedyCount
import Erdos1183.Factors
import Erdos1183.Uniform

/-! A pruned moment estimate for arbitrary finite laws. It suffices
to bound the probability of each fixed admissible tuple on the
event in question. -/

namespace Erdos1183.Terminal.Run
open Finset Law
open scoped Classical
noncomputable section

variable {α β Ω : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {V : Finset α} {L : α → Finset β} {r q : ℕ} {d b : ℝ}
variable {X : Ω → Finset α}

theorem pruned_moment
    (h : ∀ x ∈ V, (V.filter fun y => ¬ Disjoint (L y) (L x)).card ≤ r)
    (hd : 0 ≤ d) (hb : 0 ≤ b)
    (hx : ∀ ω ∈ B, X ω ⊆ V ∧ d+↑(q*r) ≤ ((X ω).card:ℝ))
    (hm : ∀ t ∈ records L V q, μ.P {ω | ω ∈ B ∧ ∀ i, t i ∈ X ω} ≤ b^q) :
    d^q * μ.P B ≤ ((V.card:ℝ)*b)^q := by
  let A (t : Fin q → α) := {ω | ω ∈ B ∧ ∀ i, t i ∈ X ω}
  let g (ω : Ω) := ∑ t ∈ records L V q, ind (A t) ω
  have hmark : d^q * μ.P B ≤ μ.E g := by
    refine μ.markov (fun ω => sum_nonneg fun _ _ => ind_nn _ _) ?_
    intro ω hω
    obtain ⟨hs,hc⟩ := hx ω hω
    have h₀ : d ≤ ((X ω).card-q*r:ℕ) := by
      have hh : q*r ≤ (X ω).card := by
        exact_mod_cast show ((q*r:ℕ):ℝ) ≤ ((X ω).card:ℝ) by linarith
      rw [Nat.cast_sub hh]
      linarith
    have hr : ((X ω).card-q*r)^q ≤ (records L (X ω) q).card := by
      apply records_lower
      intro x hxi
      exact (card_le_card (filter_subset_filter _ hs)).trans (h x (hs hxi))
    refine (pow_le_pow_left₀ hd h₀ q).trans ?_
    rw [← Nat.cast_pow]
    refine (Nat.cast_le.mpr hr).trans ?_
    calc
      ((records L (X ω) q).card:ℝ) =
          ∑ t ∈ records L (X ω) q, ind (A t) ω := by
        rw [sum_congr rfl (g := fun _ => (1:ℝ))
          (fun t ht => ind_of_mem (show ω ∈ A t from ⟨hω,(mem_records.mp ht).1⟩))]
        simp
      _ ≤ g ω := sum_le_sum_of_subset_of_nonneg (records_mono hs L q)
        (fun _ _ _ => ind_nn _ _)
  refine hmark.trans ?_
  unfold g
  rw [μ.E_sum _ (fun t => ind (A t)),mul_pow]
  refine (sum_le_sum hm).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast records_upper L V q) (pow_nonneg hb _)

end
end Erdos1183.Terminal.Run
