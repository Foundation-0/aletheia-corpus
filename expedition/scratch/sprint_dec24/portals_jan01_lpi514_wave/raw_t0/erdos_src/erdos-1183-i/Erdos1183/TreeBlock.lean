import Erdos1183.TreeSelect
import Mathlib.Algebra.Order.Ring.Pow

/-! Positive multiplier estimates on a nested sequence of integer partitions.
This is a finite counting argument, with no independence assumption. -/

namespace Erdos1183.Tree.Block
open Finset
open scoped BigOperators Classical

variable {d k j r t u v m n L : ℕ}

theorem blocks (f : ℕ → ℝ) (d k : ℕ) :
    (∑ t ∈ range (d*k), f t) = ∑ j ∈ range k, ∑ r ∈ range d, f (d*j+r) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]

theorem cell (hd : 0 < d) (hr : r < d) (j : ℕ) : (d*j+r)/d = j := by
  rw [Nat.mul_add_div hd,Nat.div_eq_of_lt hr,Nat.add_zero]

theorem cell_bounds (hd : 0 < d) (ht : t/d = j) : d*j ≤ t ∧ t < d*j+d := by
  have h1 := Nat.mod_add_div t d
  have h2 := Nat.mod_lt t hd
  rw [ht] at h1
  omega

theorem cell_diam (hd : 0 < d) (h : u/d = v/d) : u < v+d ∧ v < u+d := by
  obtain ⟨h1,h2⟩ := cell_bounds hd h
  obtain ⟨h3,h4⟩ := cell_bounds (t := v) hd rfl
  omega

theorem coarser (hd : d ∣ k) (h : u/d = v/d) : u/k = v/k := by
  obtain ⟨b,rfl⟩ := hd
  rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,h]

/-- A multiplier on each of 512 children of a parent, extended pointwise. -/
theorem local_sum (hd : 0 < d) (a : ℕ → ℝ)
    (ha : ∀ j, (∑ r ∈ range 512, a (512*j+r)) ≤ 512) (j : ℕ) :
    (∑ r ∈ range (d*512), a ((d*512*j+r)/d)) ≤ ((d*512 : ℕ) : ℝ) := by
  rw [blocks (fun r => a ((d*512*j+r)/d)) d 512]
  calc
    _ = ∑ i ∈ range 512, (d : ℝ) * a (512*j+i) := by
      apply sum_congr rfl
      intro i _
      rw [← nsmul_eq_mul,← card_range d,← sum_const,card_range]
      apply sum_congr rfl
      intro r hr
      rw [Nat.mul_assoc,← Nat.add_assoc,← Nat.mul_add,cell hd (mem_range.mp hr)]
    _ ≤ _ := by
      rw [← mul_sum,Nat.cast_mul,Nat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (ha j) (Nat.cast_nonneg _)

theorem grow {f g : ℕ → ℝ} (hd : 0 < d) (hL : d ∣ L)
    (hf : ∀ t, 0 ≤ f t) (hc : ∀ u v, u/d = v/d → f u = f v)
    (hg : ∀ j, (∑ r ∈ range d, g (d*j+r)) ≤ (d : ℝ)) :
    (∑ t ∈ range L, f t * g t) ≤ ∑ t ∈ range L, f t := by
  obtain ⟨k,rfl⟩ := hL
  rw [blocks (fun t => f t * g t),blocks f]
  apply sum_le_sum
  intro j _
  have he : ∀ r ∈ range d, f (d*j+r) = f (d*j) := by
    intro r hr
    exact hc _ _ ((cell hd (mem_range.mp hr) j).trans (Nat.mul_div_cancel_left j hd).symm)
  calc
    _ = f (d*j) * ∑ r ∈ range d, g (d*j+r) := by
      rw [mul_sum]
      exact sum_congr rfl fun r hr => congrArg (· * g (d*j+r)) (he r hr)
    _ ≤ f (d*j) * (d : ℝ) := mul_le_mul_of_nonneg_left (hg j) (hf _)
    _ = ∑ r ∈ range d, f (d*j+r) := by
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul,card_range,mul_comm]

structure Nested (C : ℕ → ℕ) (n : ℕ) : Prop where
  positive : ∀ i < n, 0 < C i
  divides : ∀ i j, i < j → j < n → C j * 512 ∣ C i

variable {C : ℕ → ℕ} {a : ℕ → ℕ → ℝ}

noncomputable def wealth (C : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (k t : ℕ) : ℝ :=
  ∏ i ∈ range k, a i (t/C i)

theorem wealth_nonneg (ha : ∀ i j, 0 ≤ a i j) (C : ℕ → ℕ) (k t : ℕ) :
    0 ≤ wealth C a k t := prod_nonneg fun _ _ => ha _ _

theorem Nested.total (h : Nested C n) (hL : C 0 * 512 ∣ L)
    (ha : ∀ i j, 0 ≤ a i j)
    (hl : ∀ i < n, ∀ j, (∑ r ∈ range 512, a i (512*j+r)) ≤ 512)
    (hk : k ≤ n) : (∑ t ∈ range L, wealth C a k t) ≤ (L : ℝ) := by
  induction k with
  | zero => simp [wealth]
  | succ k ih =>
    have hk' : k < n := hk
    have hd := h.positive k hk'
    have hp : C k * 512 ∣ L := by
      by_cases he : k = 0
      · rwa [he]
      exact (h.divides 0 k (by omega) hk').trans ((dvd_mul_right _ _).trans hL)
    have he : ∀ u v, u/(C k * 512) = v/(C k * 512) →
        wealth C a k u = wealth C a k v := by
      intro u v hu
      apply prod_congr rfl
      intro i hi
      exact congrArg (a i) (coarser (h.divides i k (mem_range.mp hi) hk') hu)
    have hs := grow (Nat.mul_pos hd (by decide : 0 < 512)) hp
      (wealth_nonneg ha C k) he (g := fun t => a k (t/C k))
      (local_sum hd (a k) (hl k hk'))
    simpa only [wealth,prod_range_succ] using hs.trans (ih (Nat.le_of_succ_le hk))


theorem Nested.exception (h : Nested C n) (hn : 0 < n)
    (ha : ∀ i j, 0 ≤ a i j)
    (hl : ∀ i < n, ∀ j, (∑ r ∈ range 512, a i (512*j+r)) ≤ 512)
    {X : Finset ℕ} (hx : X ⊆ range (m+1)) {w : ℝ} (hw : ∀ t ∈ X, w ≤ wealth C a n t) :
    (X.card : ℝ) * w ≤ ((m + C 0 * 512 : ℕ) : ℝ) := by
  let d := C 0 * 512
  let L := d * (m/d+1)
  have hd : 0 < d := Nat.mul_pos (h.positive 0 hn) (by decide)
  have h1 := cell_bounds (t := m) hd rfl
  have h2 : m+1 ≤ L := by unfold L; rw [Nat.mul_succ]; omega
  have h3 : L ≤ m + d := by unfold L; rw [Nat.mul_succ]; omega
  have hL : C 0 * 512 ∣ L := dvd_mul_right d _
  calc
    _ = ∑ _t ∈ X, w := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ t ∈ X, wealth C a n t := sum_le_sum hw
    _ ≤ ∑ t ∈ range L, wealth C a n t :=
      sum_le_sum_of_subset_of_nonneg (hx.trans (range_mono h2))
        (fun _ _ _ => wealth_nonneg ha _ _ _)
    _ ≤ L := h.total hL ha hl le_rfl
    _ ≤ _ := Nat.cast_le.mpr h3

noncomputable def q : ℝ := 1 + 1/1024

theorem q_gt : 1 < q := by norm_num [q]
theorem q_pos : 0 < q := zero_lt_one.trans q_gt

theorem q_pow : 2 ≤ q^1024 := by
  have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / 1024 by norm_num) 1024
  exact (show (2 : ℝ) ≤ 1 + (1024 : ℕ) * (1 / (1024 : ℝ)) by norm_num).trans h

end Erdos1183.Tree.Block

