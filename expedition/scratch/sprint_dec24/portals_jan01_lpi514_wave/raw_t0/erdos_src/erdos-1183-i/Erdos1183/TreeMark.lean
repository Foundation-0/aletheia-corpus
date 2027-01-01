import Erdos1183.TreeBlock

/-! Endpoint marks in one deterministic grid. A central bad site supplies a
whole child of the grid at controlled nonzero distance from an endpoint. -/

namespace Erdos1183.Tree.Block
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] {c j r t u v : ℕ}

def Central (r : ℕ) : Prop := 64 ≤ r ∧ r < 448

/-- A strong scale test, also suitable for the coarse overlap argument.
At tile length 16c it detects every interval of length at least 2c. -/
def StrongGood (α : Type*) [PartialOrder α] [Fintype α] (t c : ℕ) : Prop :=
  ∀ x : α, 2*c ≤ span x →
    (first x + 48*c < t ∨ t + 48*c < first x) ∧
    (last x + 48*c < t ∨ t + 48*c < last x)

theorem StrongGood.good (h : StrongGood α t c) : Tile.Good α t (16*c) := by
  intro x hx
  have := h x (by omega)
  omega

def Marked (α : Type*) [PartialOrder α] [Fintype α] (c j : ℕ) : Prop :=
  ∃ t, t/c/512 = j ∧ Central (t/c % 512) ∧ ¬ StrongGood α t c

def Tagged (α : Type*) [PartialOrder α] [Fintype α] (c t : ℕ) : Prop :=
  ∃ x : α, 2*c ≤ span x ∧ first x ≤ c*(t/c) ∧ c*(t/c)+c ≤ last x+1 ∧
    ¬ (first x ≤ c*512*(t/c/512) ∧ c*512*(t/c/512)+c*512 ≤ last x+1)

def Reward (α : Type*) [PartialOrder α] [Fintype α] (c j : ℕ) : Prop :=
  ∀ u, u/c = j → Tagged α c u

theorem central_room (hc : 0 < c) (hj : t/c/512 = j) (ht : Central (t/c % 512)) :
    c*512*j + 64*c ≤ t ∧ t < c*512*j + 448*c := by
  obtain ⟨h1,h2⟩ := cell_bounds (t := t) hc rfl
  obtain ⟨hr,hs⟩ := ht
  have hm := Nat.mod_add_div (t/c) 512
  rw [hj,Nat.add_comm] at hm
  have he := congrArg (c * ·) hm
  rw [Nat.mul_add,← Nat.mul_assoc] at he
  have h3 := Nat.mul_le_mul_left c hr
  have h4 := Nat.mul_le_mul_left c (show t/c%512+1 ≤ 448 from hs)
  rw [Nat.mul_succ] at h4
  omega

theorem parent_child (hu : c*512*j ≤ u) (hv : u < c*512*j+c*512)
    (hr : u/c/512 = j → Reward α c (u/c)) :
    ∃ r ∈ range 512, Reward α c (512*j+r) := by
  have hj : u/(c*512) = j := by
    apply Nat.div_eq_of_lt_le
    · rwa [Nat.mul_comm]
    · rwa [Nat.succ_mul,Nat.mul_comm j]
  specialize hr (by rwa [Nat.div_div_eq_div_mul])
  have hm := Nat.mod_add_div (u/c) 512
  rw [Nat.div_div_eq_div_mul,hj,Nat.add_comm] at hm
  exact ⟨u/c%512, mem_range.mpr (Nat.mod_lt _ (by decide)),by rwa [hm]⟩

theorem bad_endpoint (h : ¬StrongGood α t c) :
    ∃ x : α, 2*c ≤ span x ∧
      ((first x ≤ t+48*c ∧ t ≤ first x+48*c) ∨
       (last x ≤ t+48*c ∧ t ≤ last x+48*c)) := by
  by_contra hn
  apply h
  intro x hs
  have ha : ¬ (first x ≤ t+48*c ∧ t ≤ first x+48*c) := fun h => hn ⟨x,hs,.inl h⟩
  have hb : ¬ (last x ≤ t+48*c ∧ t ≤ last x+48*c) := fun h => hn ⟨x,hs,.inr h⟩
  omega

theorem Marked.reward (h : Marked α c j) (hc : 0 < c) :
    ∃ r ∈ range 512, Reward α c (512*j+r) := by
  obtain ⟨t,hj,ht,hb⟩ := h
  obtain ⟨h1,h2⟩ := central_room hc hj ht
  obtain ⟨x,hs,hx⟩ := bad_endpoint hb
  have h3 := hs
  unfold span at h3
  rcases hx with hl|hr
  · apply parent_child (u := first x+c) (by omega) (by omega)
    intro hu v hv
    have h4 := cell_bounds (t := first x+c) hc rfl
    refine ⟨x,hs,?_⟩
    rw [hv,hu]
    omega
  · apply parent_child (u := last x-c) (by omega) (by omega)
    intro hu v hv
    have h4 := cell_bounds (t := last x-c) hc rfl
    refine ⟨x,hs,?_⟩
    rw [hv,hu]
    omega



/-- A fixed price outside the marked parents compensates for the first and
last 64 children, where a witness might live in the adjacent parent. -/
noncomputable def multiplier (α : Type*) [PartialOrder α] [Fintype α] (c k : ℕ) : ℝ :=
  if Marked α c (k/512) then
    if Reward α c k then q/2 else q
  else if Central (k%512) then 1/q else q

theorem multiplier_nn (α : Type*) [PartialOrder α] [Fintype α] (c k : ℕ) :
    0 ≤ multiplier α c k := by
  have := q_pos
  unfold multiplier
  split_ifs <;> positivity

theorem deficit_nn (α : Type*) [PartialOrder α] [Fintype α] (c k : ℕ) :
    0 ≤ q - multiplier α c k := by
  unfold multiplier
  split_ifs <;> norm_num [q]

theorem central_card : 384 ≤ ((range 512).filter Central).card := by
  rw [← card_range 384]
  apply card_le_card_of_injOn (fun i => 64 + i)
  · intro i hi
    have := mem_range.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp; omega),
      show 64 ≤ 64+i ∧ 64+i < 448 by omega⟩
  · intro i _ j _ h
    exact Nat.add_left_cancel h

theorem marked_budget (h : Marked α c j) (hc : 0 < c) :
    1/2 ≤ ∑ r ∈ range 512, (q - multiplier α c (512*j+r)) := by
  obtain ⟨r,hr,hs⟩ := h.reward hc
  refine le_trans ?_ (single_le_sum (f := fun r => q - multiplier α c (512*j+r))
    (fun _ _ => deficit_nn _ _ _) hr)
  rw [multiplier,cell (by decide : 0 < 512) (mem_range.mp hr),ite_eq_left h,ite_eq_left hs]
  norm_num [q]

theorem unmarked_budget (h : ¬Marked α c j) :
    1/2 ≤ ∑ r ∈ range 512, (q - multiplier α c (512*j+r)) := by
  let S := (range 512).filter Central
  have h1 : (384 : ℝ) ≤ S.card := by exact_mod_cast central_card
  calc
    _ ≤ 384 * (q - 1/q) := by norm_num [q]
    _ ≤ S.card * (q - 1/q) := mul_le_mul_of_nonneg_right h1 (by norm_num [q])
    _ = ∑ _r ∈ S, (q - 1/q) := by rw [sum_const,nsmul_eq_mul]
    _ = ∑ r ∈ S, (q - multiplier α c (512*j+r)) := by
      apply sum_congr rfl
      intro r hr
      obtain ⟨hr,hc⟩ := mem_filter.mp hr
      rw [multiplier,cell (by decide : 0 < 512) (mem_range.mp hr),ite_eq_right h,
          Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hr),ite_eq_left hc]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => deficit_nn _ _ _)

theorem budget (α : Type*) [PartialOrder α] [Fintype α] (hc : 0 < c) (j : ℕ) :
    (∑ r ∈ range 512, multiplier α c (512*j+r)) ≤ 512 := by
  have h : 1/2 ≤ ∑ r ∈ range 512, (q - multiplier α c (512*j+r)) :=
    (em (Marked α c j)).elim (fun h => marked_budget h hc) unmarked_budget
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_range,Nat.cast_ofNat] at h
  unfold q at h
  linarith


noncomputable def payment (α : Type*) [PartialOrder α] [Fintype α] (c t : ℕ) : ℕ :=
  (if StrongGood α t c then 2 else 0) + (if Tagged α c t then 1024 else 0)

theorem pay (α : Type*) [PartialOrder α] [Fintype α] (c t : ℕ) :
    q ≤ multiplier α c (t/c) * q ^ payment α c t := by
  have hp := q_pos
  have hp' {a b : ℕ} (hab : a ≤ b) : q ^ a ≤ q ^ b := pow_le_pow_right₀ q_gt.le hab
  have one : 1 ≤ q ^ payment α c t := one_le_pow₀ q_gt.le
  rw [multiplier]
  by_cases hm : Marked α c (t/c/512)
  · rw [ite_eq_left hm]
    by_cases hr : Reward α c (t/c)
    · rw [ite_eq_left hr]
      have h : 1024 ≤ payment α c t := by
        rw [payment,ite_eq_left (hr t rfl)]
        omega
      calc
        q = q/2 * 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (q_pow.trans (hp' h)) (by positivity)
    · rw [ite_eq_right hr]
      exact le_mul_of_one_le_right hp.le one
  · rw [ite_eq_right hm]
    by_cases hc : Central (t/c%512)
    · rw [ite_eq_left hc]
      have hg : StrongGood α t c := by_contra fun hn => hm ⟨t,rfl,hc,hn⟩
      have h : 2 ≤ payment α c t := by
        rw [payment,ite_eq_left hg]
        omega
      calc
        q = (1/q) * q^2 := by rw [one_div,sq,inv_mul_cancel_left₀ hp.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left (hp' h) (by positivity)
    · rw [ite_eq_right hc]
      exact le_mul_of_one_le_right hp.le one

variable {C : ℕ → ℕ} {n : ℕ}

noncomputable def goodCount (α : Type*) [PartialOrder α] [Fintype α]
    (C : ℕ → ℕ) (n t : ℕ) : ℕ :=
  ((range n).filter fun i => StrongGood α t (C i)).card

noncomputable def tagCount (α : Type*) [PartialOrder α] [Fintype α]
    (C : ℕ → ℕ) (n t : ℕ) : ℕ :=
  ((range n).filter fun i => Tagged α (C i) t).card

theorem total_payment (α : Type*) [PartialOrder α] [Fintype α]
    (C : ℕ → ℕ) (n t : ℕ) :
    (∑ i ∈ range n, payment α (C i) t) =
      2*goodCount α C n t + 1024*tagCount α C n t := by
  unfold payment
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const]
  simp only [goodCount,tagCount,smul_eq_mul]
  omega

theorem gain (h : 2*goodCount α C n t + 1024*tagCount α C n t + r ≤ n) :
    q^r ≤ wealth C (fun i => multiplier α (C i)) n t := by
  have h1 := prod_le_prod₀ (s := range n) (fun _ _ => q_pos.le) (fun i _ => pay α (C i) t)
  rw [prod_const,card_range,prod_mul_distrib,prod_pow_eq_pow_sum,total_payment] at h1
  apply le_of_mul_le_mul_right _ (pow_pos q_pos (2*goodCount α C n t + 1024*tagCount α C n t))
  rw [← pow_add]
  exact (pow_le_pow_right₀ q_gt.le ((Nat.add_comm _ _).le.trans h)).trans h1

end Erdos1183.Tree.Block




