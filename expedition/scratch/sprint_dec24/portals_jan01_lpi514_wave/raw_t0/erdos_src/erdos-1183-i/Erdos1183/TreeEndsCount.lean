import Erdos1183.TreeReference

/-! Two elementary time-window counts. Long optional items are few by
double counting their active sites. An item contributes to the increase
of the required ideal at most b times over all sliding windows of width b. -/

namespace Erdos1183.Tree.Active
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
  {x : α} {A m b t : ℕ}

theorem span_eq (x : α) :
    span x = ∑ t ∈ range (Fintype.card α+1), if x ∈ optional α t then 1 else 0 := by
  have he : ((range (Fintype.card α+1)).filter fun t => x ∈ optional α t) =
      Icc (first x) (last x) := by
    ext t
    have := last_lt x
    simp only [mem_filter,mem_range,mem_optional,mem_Icc]
    omega
  rw [← sum_filter,he,sum_const,Nat.nsmul_eq_mul,Nat.mul_one,Nat.card_Icc,span]

theorem span_total (ha : Cap α A) :
    ∑ x : α, span x ≤ (Fintype.card α+1)*A := by
  simp_rw [span_eq]
  rw [sum_comm]
  calc
    _ ≤ ∑ _t ∈ range (Fintype.card α+1), A := by
      refine sum_le_sum fun t ht => ?_
      rw [← sum_filter,show (univ.filter fun x => x ∈ optional α t) = optional α t by
        ext; simp only [mem_filter,mem_univ,true_and],sum_const,Nat.nsmul_eq_mul,Nat.mul_one]
      exact ha t (Nat.lt_succ_iff.mp (mem_range.mp ht))
    _ = _ := by simp

theorem long_count (ha : Cap α A) (m : ℕ) :
    (Nest.long α m).card * m ≤ (Fintype.card α+1)*A := by
  calc
    _ = ∑ _x ∈ Nest.long α m, m := by simp
    _ ≤ ∑ x ∈ Nest.long α m, span x := sum_le_sum fun _ hx => (mem_filter.mp hx).2
    _ ≤ ∑ x : α, span x := sum_le_sum_of_subset (subset_univ _)
    _ ≤ _ := span_total ha

def ends (v b : ℕ) := (range b).image fun u => v-u

theorem ends_mem {v : ℕ} (h1 : t ≤ v) (h2 : v < t+b) : t ∈ ends v b :=
  mem_image.mpr ⟨v-t,mem_range.mpr (by omega),by omega⟩

theorem ends_card (v b : ℕ) : (ends v b).card ≤ b :=
  card_image_le.trans (card_range _).le

noncomputable def boundary (α : Type*) [PartialOrder α] [Fintype α] (m b : ℕ) :=
  (Nest.long α m).biUnion fun x => ends (last x) b

theorem boundary_count (ha : Cap α A) (m b : ℕ) :
    (boundary α m b).card * m ≤ (Fintype.card α+1)*A*b := by
  have h1 : (boundary α m b).card ≤ (Nest.long α m).card * b :=
    union_cost _ _ (fun _ _ => ends_card _ _)
  refine (Nat.mul_le_mul_right _ h1).trans ?_
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (long_count ha m)

theorem persists (hn : t ∉ boundary α m b) (hx : x ∈ Nest.busy α m t) :
    x ∈ optional α t ∧ x ∈ optional α (t+b) := by
  obtain ⟨hx,hf,hl⟩ := mem_filter.mp hx
  have hu : t+b ≤ last x := le_of_not_gt fun h =>
    hn (mem_biUnion.mpr ⟨_,hx,ends_mem hl h⟩)
  exact ⟨mem_optional.mpr ⟨hf,hl⟩,mem_optional.mpr ⟨by omega,hu⟩⟩

noncomputable def rise (wt : α → ℕ) (b t : ℕ) :=
  weight wt (required α (t+b) \ required α t)

theorem rise_eq (wt : α → ℕ) (b t : ℕ) :
    rise wt b t = ∑ x : α, if t ≤ last x ∧ last x < t+b then wt x else 0 := by
  rw [← sum_filter,rise,weight]
  apply sum_congr _ (fun _ _ => rfl)
  ext x
  simp [and_comm]

theorem total_rise (wt : α → ℕ) (b : ℕ) (U : Finset ℕ) :
    ∑ t ∈ U, rise wt b t ≤ weight wt univ * b := by
  simp_rw [rise_eq]
  rw [sum_comm,weight,sum_mul]
  refine sum_le_sum fun x _ => ?_
  have h : (U.filter fun t => t ≤ last x ∧ last x < t+b) ⊆ ends (last x) b :=
    fun _ ht => ends_mem (mem_filter.mp ht).2.1 (mem_filter.mp ht).2.2
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  exact Nat.mul_le_mul_left _ ((card_le_card h).trans (ends_card _ _))

end Erdos1183.Tree.Active

