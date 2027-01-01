import Erdos1183.TreeWord

/-! A stronger simultaneous statement for all dimensions. Cut at a maximum
of the cumulative excess of the local cost, retaining at least half the word.
Every prefix of the remainder now has a controlled average. -/
namespace Erdos1183.Tree
open Finset Filter
open scoped Classical BigOperators

variable {N m j B : ℕ} {f : ℕ → ℝ} {w : ℕ → Bool} {H K : ℝ}


theorem balanced_origin (m : ℕ) (hf : ∀ z, 0 ≤ f z)
    (ht : (∑ z ∈ range (2*m+1+1), f z) ≤ 64 * ((2*m+1+1 : ℕ) : ℝ)) :
    ∃ j ≤ m+1, ∀ n ≤ m, (∑ z ∈ range (n+1), f (j+z)) ≤ 128 * ((n+1 : ℕ) : ℝ) := by
  let E (j : ℕ) : ℝ := (∑ z ∈ range j, f z) - 128 * (j:ℝ)
  let J := range (2*m+1+1+1)
  have h₀ : 0 ∈ J := mem_range.mpr (by omega)
  obtain ⟨j,hj,he⟩ := exists_max_image J E ⟨0,h₀⟩
  have hj' := mem_range.mp hj
  have hpos : 0 ≤ E j := by simpa [E] using he 0 h₀
  have hall : (∑ z ∈ range j, f z) ≤ ∑ z ∈ range (2*m+1+1), f z :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => hf _)
  have hjm : j ≤ m+1 := by
    have hh := hall.trans ht
    unfold E at hpos
    push_cast at hh
    have h : (j:ℝ) ≤ (m:ℝ)+1 := by linarith
    exact_mod_cast h
  refine ⟨j,hjm,?_⟩
  intro n hn
  have hk := he (j+(n+1)) (mem_range.mpr (by omega))
  unfold E at hk
  rw [sum_range_add, Nat.cast_add] at hk
  linarith

theorem Certified.prefix (p : Certified N w f H K)
    (hf : ∀ z, 0 ≤ f z) (hh : 0 ≤ H) (hk : 0 ≤ K)
    (hb : H+5*K+2*K*128 ≤ B)
    (hfit : j+m ≤ N) (hs : (∑ z ∈ range (m+1), f (j+z)) ≤ 128 * ((m+1 : ℕ) : ℝ)) :
    WordBound m (fun z => w (j+z)) (B*(m+1)) := by
  intro α _ _ wt a b hwt ha hm
  have he : j+a+weight wt univ ≤ N := by omega
  obtain ⟨P⟩ := p α wt (j+a) b hwt (Node.root_feasible he (by
    intro I hi
    rw [Nat.add_assoc]
    exact hm I hi))
  have hd := P.estimate hwt hf hk
  have hu : intervalCost f (weight wt univ) (j+a) ≤ 128 * ((m+1 : ℕ) : ℝ) := by
    have ht := intervalCost_le (f := fun z => f (j+z)) (fun _ => hf _) ha
    simpa only [intervalCost,Nat.add_assoc] using ht.trans hs
  have hn : ((weight wt univ+1 : ℕ) : ℝ) ≤ (m+1 : ℕ) := Nat.cast_le.mpr (by omega)
  have h₁ := add_le_add (mul_le_mul_of_nonneg_left hn (show 0 ≤ H+5*K by positivity))
    (mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*K by positivity))
  rw [← mul_assoc,← add_mul] at h₁
  exact_mod_cast hd.trans (h₁.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))

end Erdos1183.Tree
