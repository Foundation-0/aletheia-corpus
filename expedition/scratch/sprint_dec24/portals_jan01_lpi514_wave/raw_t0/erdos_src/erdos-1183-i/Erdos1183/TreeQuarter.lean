import Erdos1183.TreeExposure

/-! A deterministic overlap bound for sets missing at least one extreme
quarter of each good cell. Apply to the set matched by a single path. -/

namespace Erdos1183.Tree.Nest
open Finset Block
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α]
    {c p i j k n t u L : ℕ} {C : ℕ → ℕ} {H : Finset ℕ}

def Clear (α : Type*) [PartialOrder α] [Fintype α] (c p : ℕ) : Prop :=
  ∃ v, v / (16*c) = p ∧ StrongGood α v c

theorem quarters (c t : ℕ) : t/(4*c)/4 = t/(16*c) := by
  rw [Nat.div_div_eq_div_mul,show 4*c*4 = 16*c by omega]

theorem first_quarter (ht : t/(4*c) = 4*p) : t/(16*c) = p := by
  rw [← quarters,ht,Nat.mul_div_cancel_left _ (by decide)]

theorem last_quarter (hu : u/(4*c) = 4*p+3) : u/(16*c) = p := by
  rw [← quarters,hu]
  exact cell (by decide) (by decide) _

theorem far_quarters (hc : 0 < c) (ht : t/(4*c) = 4*p) (hu : u/(4*c) = 4*p+3) :
    t + 8*c < u := by
  obtain ⟨_,h1⟩ := cell_bounds (by omega : 0 < 4*c) ht
  obtain ⟨h2,_⟩ := cell_bounds (by omega : 0 < 4*c) hu
  rw [Nat.mul_add] at h2
  omega

def Excludes (α : Type*) [PartialOrder α] [Fintype α] (H : Finset ℕ)
    (C : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i < n, ∀ p, Clear α (C i) p →
    ∀ t ∈ H, ∀ u ∈ H, t/(4*C i) = 4*p → u/(4*C i) ≠ 4*p+3

noncomputable def drop (H : Finset ℕ) (c p : ℕ) : ℕ :=
  if ∃ t ∈ H, t/(4*c) = 4*p then 3 else 0

noncomputable def quarterPay (α : Type*) [PartialOrder α] [Fintype α]
    (H : Finset ℕ) (c q : ℕ) : ℝ :=
  if Clear α c (q/4) then (if q%4 = drop H c (q/4) then 0 else 4/3) else 1

theorem quarter_nn (α : Type*) [PartialOrder α] [Fintype α] (H : Finset ℕ) (c q : ℕ) :
    0 ≤ quarterPay α H c q := by unfold quarterPay; split_ifs <;> norm_num

theorem quarter_budget (α : Type*) [PartialOrder α] [Fintype α]
    (H : Finset ℕ) (c p : ℕ) :
    (∑ r ∈ range 4, quarterPay α H c (4*p+r)) ≤ 4 := by
  have he : (∑ r ∈ range 4, quarterPay α H c (4*p+r)) =
      ∑ r ∈ range 4, if Clear α c p then
        (if r = drop H c p then (0 : ℝ) else 4/3) else 1 := by
    apply sum_congr rfl
    intro r hr
    rw [quarterPay, cell (by decide : 0 < 4) (mem_range.mp hr),
      Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp hr)]
  rw [he]
  by_cases hm : Clear α c p <;> by_cases hs : ∃ t ∈ H, t/(4*c) = 4*p <;>
    norm_num [sum_range_succ,hm,drop,hs]

theorem quarter_sum (α : Type*) [PartialOrder α] [Fintype α] (H : Finset ℕ)
    (hc : 0 < c) (p : ℕ) :
    (∑ r ∈ range (4*c*4), quarterPay α H c ((4*c*4*p+r)/(4*c))) ≤ ((4*c*4 : ℕ) : ℝ) := by
  rw [blocks (fun r => quarterPay α H c ((4*c*4*p+r)/(4*c))) (4*c) 4]
  calc
    _ = ∑ i ∈ range 4, ((4*c : ℕ) : ℝ) * quarterPay α H c (4*p+i) := by
      apply sum_congr rfl
      intro i _
      rw [← nsmul_eq_mul,← card_range (4*c),← sum_const,card_range]
      apply sum_congr rfl
      intro r hr
      rw [Nat.mul_assoc (4*c) 4 p,← Nat.add_assoc,← Nat.mul_add,
        cell (by omega : 0 < 4*c) (mem_range.mp hr)]
    _ ≤ _ := by
      rw [← mul_sum,Nat.cast_mul (4*c) 4,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (quarter_budget α H c p) (Nat.cast_nonneg (4*c))

theorem Excludes.site (h : Excludes α H C n) (hi : i < n) (ht : t ∈ H) :
    (4/3 : ℝ)^(if StrongGood α t (C i) then 1 else 0 : ℕ) ≤
      quarterPay α H (C i) (t/(4*C i)) := by
  let p := t/(4*C i)/4
  let u := t/(4*C i)
  have he : u%4 + 4*p = u := Nat.mod_add_div u 4
  have hg : StrongGood α t (C i) → Clear α (C i) p :=
    fun hg => ⟨t,(quarters _ _).symm,hg⟩
  by_cases hp : Clear α (C i) p
  · have hs : u%4 ≠ drop H (C i) p := by
      unfold drop
      split
      · rintro hu
        rename_i h'
        obtain ⟨v,hv,hv'⟩ := h'
        exact h i hi p hp v hv t ht hv' (show u = 4*p+3 by omega)
      · rename_i hn
        intro hu
        exact hn ⟨t,ht,show u = 4*p by omega⟩
    change _ ≤ if Clear α (C i) p then
      (if u%4 = drop H (C i) p then 0 else 4/3) else 1
    rw [ite_eq_left hp,ite_eq_right hs]
    split <;> norm_num
  · have hn := mt hg hp
    change _ ≤ if Clear α (C i) p then
      (if u%4 = drop H (C i) p then 0 else 4/3) else 1
    rw [ite_eq_right hp,ite_eq_right hn,pow_zero]


noncomputable def quarterTotal (α : Type*) [PartialOrder α] [Fintype α]
    (H : Finset ℕ) (C : ℕ → ℕ) (k t : ℕ) : ℝ :=
  ∏ i ∈ range k, quarterPay α H (C i) (t/(4*C i))

theorem quarter_nn_total (α : Type*) [PartialOrder α] [Fintype α]
    (H : Finset ℕ) (C : ℕ → ℕ) (k t : ℕ) : 0 ≤ quarterTotal α H C k t :=
  prod_nonneg fun _ _ => quarter_nn _ _ _ _

theorem quarter_divides (h : Nested C n) (hij : i < j) (hj : j < n) :
    4*C j*4 ∣ 4*C i := by
  obtain ⟨r,hr⟩ := h.divides i j hij hj
  rw [hr]
  exact ⟨128*r, by ring⟩

theorem quarter_total (α : Type*) [PartialOrder α] [Fintype α] (H : Finset ℕ)
    (h : Nested C n) (hL : 4*C 0*4 ∣ L) (hk : k ≤ n) :
    (∑ t ∈ range L, quarterTotal α H C k t) ≤ (L : ℝ) := by
  induction k with
  | zero => simp [quarterTotal]
  | succ k ih =>
    have hk' : k < n := hk
    have hd := h.positive k hk'
    have hp : 4*C k*4 ∣ L := by
      by_cases he : k = 0
      · rwa [he]
      exact (quarter_divides h (by omega : 0 < k) hk').trans ((dvd_mul_right _ _).trans hL)
    have he : ∀ u v, u/(4*C k*4) = v/(4*C k*4) →
        quarterTotal α H C k u = quarterTotal α H C k v := by
      intro u v hu
      apply prod_congr rfl
      intro i hi
      exact congrArg (quarterPay α H (C i)) (coarser (quarter_divides h (mem_range.mp hi) hk') hu)
    have hs := grow (by omega : 0 < 4*C k*4) hp
      (quarter_nn_total α H C k) he (g := fun t => quarterPay α H (C k) (t/(4*C k)))
      (quarter_sum α H hd)
    simpa only [quarterTotal,prod_range_succ] using hs.trans (ih (Nat.le_of_succ_le hk))

theorem Excludes.lower (h : Excludes α H C n) (ht : t ∈ H) :
    (4/3 : ℝ)^goodCount α C n t ≤ quarterTotal α H C n t := by
  have h1 := prod_le_prod₀ (s := range n)
    (fun i _ => pow_nonneg (by norm_num : (0 : ℝ) ≤ 4/3)
      (if StrongGood α t (C i) then 1 else 0 : ℕ))
    (fun _ hi => h.site (mem_range.mp hi) ht)
  rw [prod_pow_eq_pow_sum,← sum_filter,sum_const,smul_eq_mul,mul_one] at h1
  exact h1

theorem Excludes.bound (h : Excludes α H C n) (hc : Nested C n)
    (hL : 4*C 0*4 ∣ L) (hs : H ⊆ range L) (hg : ∀ t ∈ H, k ≤ goodCount α C n t) :
    (H.card : ℝ) * (4/3)^k ≤ (L : ℝ) := by
  calc
    _ = ∑ _t ∈ H, (4/3 : ℝ)^k := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ t ∈ H, quarterTotal α H C n t := sum_le_sum fun t ht =>
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4/3) (hg t ht)).trans (h.lower ht)
    _ ≤ ∑ t ∈ range L, quarterTotal α H C n t :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => quarter_nn_total _ _ _ _ _)
    _ ≤ _ := quarter_total α H hc hL le_rfl

end Erdos1183.Tree.Nest


