import Erdos1183.TerminalGreedyMoment

/-! Stack witnesses from a prescribed finite menu. Their choices
may vary by position, by start and by outcome. -/

namespace Erdos1183.Terminal.Run
open Finset Law
open scoped Classical
noncomputable section

variable {α β Ω ι : Type*} [Fintype Ω] {μ : Law Ω} {B : Set Ω}
variable {V : Finset α} {L : α → Finset β} {r q : ℕ} {d b : ℝ}
variable {X : Ω → Finset α}

theorem menu_probability (Y : Finset ι) (ok : Ω → Fin q → ι → Prop)
    (ho : ∀ ω ∈ B, ∀ i, ∃ y ∈ Y, ok ω i y)
    (hm : ∀ u : Fin q → ι, (∀ i, u i ∈ Y) →
      μ.P {ω | ω ∈ B ∧ ∀ i, ok ω i (u i)} ≤ b^q) :
    μ.P B ≤ ((Y.card:ℝ)*b)^q := by
  let T := Fintype.piFinset fun _ : Fin q => Y
  let E (u : Fin q → ι) := {ω | ω ∈ B ∧ ∀ i, ok ω i (u i)}
  have hh : ∀ ω ∈ B, ∃ u ∈ T, ω ∈ E u := by
    intro ω hω
    choose u hu hv using ho ω hω
    exact ⟨u,Fintype.mem_piFinset.mpr hu,hω,hv⟩
  refine (μ.union_bound T E hh).trans ?_
  refine (sum_le_sum (fun u hu => hm u (Fintype.mem_piFinset.mp hu))).trans ?_
  simp [Fintype.card_piFinset,mul_pow]

theorem pruned_half
    (h : ∀ x ∈ V, (V.filter fun y => ¬ Disjoint (L y) (L x)).card ≤ r)
    (hd : 0 < d) (hb : 0 ≤ b) (hv : 2*((V.card:ℝ)*b) ≤ d)
    (hx : ∀ ω ∈ B, X ω ⊆ V ∧ d+↑(q*r) ≤ ((X ω).card:ℝ))
    (hm : ∀ t ∈ records L V q, μ.P {ω | ω ∈ B ∧ ∀ i, t i ∈ X ω} ≤ b^q) :
    μ.P B * 2^q ≤ 1 := by
  have hh := pruned_moment h hd.le hb hx hm
  apply le_of_mul_le_mul_left _ (pow_pos hd q)
  calc
    d^q * (μ.P B * 2^q) = 2^q * (d^q * μ.P B) := by ring
    _ ≤ 2^q * ((V.card:ℝ)*b)^q := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ d^q * 1 := by
      rw [← mul_pow,mul_one]
      exact pow_le_pow_left₀ (by positivity) hv q

end
end Erdos1183.Terminal.Run
