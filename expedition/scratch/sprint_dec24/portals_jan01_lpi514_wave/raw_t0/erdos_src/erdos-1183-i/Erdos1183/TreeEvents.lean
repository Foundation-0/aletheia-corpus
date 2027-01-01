import Erdos1183.TreeBoxes

/-! Expensive payments are controlled by a backward induction, avoiding
disjoint-range extraction. A cheap payment must have a distant origin. -/

namespace Erdos1183.Tree.Nest
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {i j k t u b : ℕ} {x : α} {S : Finset α}

noncomputable def count (P : ℕ → Prop) (k : ℕ) : ℕ :=
  ∑ i ∈ range k, if P i then 1 else 0

theorem count_card (P : ℕ → Prop) (k : ℕ) :
    count P k = ((range k).filter P).card := by
  rw [count,← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem count_step (P : ℕ → Prop) (k : ℕ) :
    count P (k+1) = count P k + (if P k then 1 else 0) := sum_range_succ _ _

theorem count_mono (P : ℕ → Prop) : Monotone (count P) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [count_step]
  exact Nat.le_add_right _ _

theorem count_gap (P : ℕ → Prop) (h : j ≤ k) : count P k ≤ count P j + (k-j) := by
  have hsum : count P k = count P j +
      ∑ i ∈ range (k-j), (if P (j+i) then 1 else 0 : ℕ) := by
    have h1 := sum_range_add (fun i => (if P i then 1 else 0 : ℕ)) j (k-j)
    rw [Nat.add_sub_of_le h] at h1
    exact h1
  rw [hsum]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _i ∈ range (k-j), 1 := sum_le_sum fun _ _ => by split <;> omega
    _ = _ := by simp

namespace Rows

variable (r : Rows)

noncomputable def expense (S : Finset α) (t k : ℕ) :=
  count (fun i => r.Costly S i t) k

/-- The length of the final expensive jump pays for every intermediate
level, regardless of how many other expensive jumps intersect it. -/
theorem expense_bound (S : Finset α) (t : ℕ) (hk : k ≤ r.N) :
    2 ^ r.expense S t k ≤ R S (r.D k) t ^ 8 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      have h1 := R_pos S (r.D 0) t
      simp only [expense,count,range_zero,sum_empty,pow_zero]
      exact Nat.one_le_pow 8 _ h1
    | succ i =>
      by_cases he : r.Costly S i t
      · obtain ⟨j,hj,hq⟩ := he
        have hj' : j < i+1 := Nat.lt_succ_iff.mpr hj
        have hv := ih j hj' (hj'.le.trans hk)
        have he' : r.expense S t (i+1) ≤ (i+1-j) + r.expense S t j :=
          (count_gap _ hj'.le).trans (Nat.add_comm _ _).le
        refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) he') ?_
        rw [pow_add]
        exact (Nat.mul_le_mul_left _ hv).trans hq
      · have h1 := ih i (Nat.lt_succ_self _) (Nat.le_of_succ_le hk)
        have h2 := r.grows S (Nat.le_succ _) hk t
        rw [expense,count_step,ite_eq_right he,Nat.add_zero]
        exact h1.trans (Nat.pow_le_pow_left h2 _)

/-- A cheap witness, grouped at the last ancestor that contains its interval. -/
structure Origin (S : Finset α) (i j t : ℕ) (x : α) : Prop where
  member : x ∈ core S (r.D (i+1)) t
  fresh : ¬ Contains x (r.D i) t
  inside : Inside x (r.D j) t
  exit : ¬ Inside x (r.D (j+1)) t
  far : j + 8 < i+1
  slow : R S (r.D (i+1)) t < 2^(i+1-j) * R S (r.D j) t

theorem cheap_origin (hi : i < r.N) (hroot : Fintype.card α ≤ r.D 0)
    (ht : t < r.D 0) (h : r.Cheap S i t) :
    ∃ j ≤ i, ∃ x, r.Origin S i j t x := by
  obtain ⟨⟨x,hx,hc,hn⟩,he⟩ := h
  have hx0 : Inside x (r.D 0) t := by
    have hl := last_lt x
    simp only [Inside,right,left,Nat.div_eq_of_lt ht,mul_zero]
    omega
  let J := (range (i+1)).filter fun j => Inside x (r.D j) t
  have hne : J.Nonempty := ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),hx0⟩⟩
  obtain ⟨j,hj,hm⟩ := J.exists_max_image id hne
  obtain ⟨hj,ha⟩ := mem_filter.mp hj
  have hji := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hji' := Nat.le_succ_of_le hji
  have hn' : ¬ Contains x (r.D j) t :=
    fun hh => hn (hh.down (r.pos _ hi.le) (r.pos _ (hji.trans hi.le)) (r.divides hji hi.le))
  have hm' : x ∈ core S (r.D (i+1)) t := mem_core.mpr ⟨hx,hc⟩
  have hg := R_double (r.pos _ hi) (r.pos _ (hji'.trans hi)) (r.divides hji' hi) hm' ha hn'
  have hf : j+8 < i+1 := by
    by_contra! hn''
    have h8 := Nat.pow_le_pow_left hg 8
    rw [mul_pow] at h8
    exact he ⟨j,hji,(Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : i+1-j ≤ 8))).trans h8⟩
  refine ⟨j,hji,x,hm',hn,ha,?_,hf,?_⟩
  · intro hi'
    have := hm (j+1) (mem_filter.mpr ⟨mem_range.mpr (by omega),hi'⟩)
    simp at this
  · by_contra! hge
    have h8 := Nat.pow_le_pow_left hge 8
    rw [mul_pow] at h8
    have hg' : 2^(i+1-j) ≤ (2^(i+1-j) : ℕ)^8 := by
      exact Nat.le_self_pow (by decide) _
    exact he ⟨j,hji,(Nat.mul_le_mul_right _ hg').trans h8⟩

end Rows
end Erdos1183.Tree.Nest


