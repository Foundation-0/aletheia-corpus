import Erdos1183.TreeTrial

/-! Add a deterministic expense that is already amortized over
sites. Its contribution need not be bounded at a fixed site. -/

namespace Erdos1183.Tree.Defect
open Finset
open scoped Classical BigOperators
noncomputable section

variable {Ω : Type} [Fintype Ω] {μ : Law Ω} {N : ℕ}
    {C H K D : ℝ} {f : Ω → ℕ → ℕ → ℝ} {g : ℕ → ℕ → ℝ}
    {word : Ω → ℕ → Bool}

abbrev Fixed (μ : Law Ω) (f : Ω → ℕ → ℕ → ℝ) (N : ℕ) (C : ℝ) : Prop :=
  Budget μ (fun _ => μ) (fun _ => f) N C

def joined (f : Ω → ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℝ) (ω : Ω) (x n : ℕ) :=
  f ω x n + g x n

omit [Fintype Ω] in
theorem joined_nn (hf : ∀ ω x n, 0 ≤ f ω x n) (hg : ∀ x n, 0 ≤ g x n) :
    ∀ ω x n, 0 ≤ joined f g ω x n := fun _ _ _ => add_nonneg (hf ..) (hg ..)

theorem Fixed.mean (h : Fixed μ f N C) (hC : 0 ≤ C) :
    μ.E (defectSum N (fun ω => bill N (f ω))) ≤ C * (N+1 : ℕ) := by
  simpa only [Law.E_const] using Budget.mean h hC

theorem Fixed.select (h : Fixed μ f N C) (hC : 0 ≤ C)
    (hf : ∀ ω x n, 0 ≤ f ω x n) (hg : ∀ x n, 0 ≤ g x n)
    (hd : ∑ x ∈ range (N+1), bill N g x ≤ ((N+1:ℕ):ℝ))
    (hc : ∀ ω, 0 < μ.mass ω →
      Certified N (word ω) (bill N (joined f g ω)) H K) :
    GoodWord N H K (2*(C+1+1)) := by
  refine GoodWord.of_law μ (w := word) (f := fun ω => bill N (joined f g ω))
    (bad := ∅) (by positivity) (fun ω => nonneg (joined_nn hf hg ω) N) ?_ ?_
    (fun ω hω _ => hc ω hω)
  · have he : defectSum N (fun ω => bill N (joined f g ω)) = fun ω =>
        defectSum N (fun a => bill N (f a)) ω + ∑ x ∈ range (N+1), bill N g x := by
      funext ω
      simp only [defectSum,bill,joined,sum_add_distrib]
    rw [he,Law.E_add,Law.E_const,add_mul,one_mul]
    exact add_le_add (Fixed.mean h hC) hd
  simp [Law.P,Law.E,Law.ind,Law.cut]

end
end Erdos1183.Tree.Defect
