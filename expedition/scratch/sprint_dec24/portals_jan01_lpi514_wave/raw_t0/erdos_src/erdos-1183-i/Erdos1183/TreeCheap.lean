import Erdos1183.TreeEnds

/-! Averaging rare cheap payments. Reset the positive multiplier at
the origin of the last payment, accounting for all intervening growth. -/

namespace Erdos1183.Tree.Nest
open Finset
open scoped Classical BigOperators

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
    {i j k t u p b d L : ℕ} {S : Finset α}

noncomputable def toll (h : ℕ) : ℝ := if 8 < h then 2^19 / 128^h else 0
noncomputable def reserve (h : ℕ) : ℝ := 2^20 / 128^(max h 8 + 1)
noncomputable def leak : ℝ := 1 / 2^40

theorem toll_nn (h : ℕ) : 0 ≤ toll h := by
  unfold toll
  split <;> positivity

theorem toll_step (h : ℕ) : toll (h+1) + reserve (h+1) ≤ reserve h := by
  by_cases hl : h < 8
  · have h1 : h+1 ≤ 8 := hl
    simp [toll,reserve,max_eq_right h1,max_eq_right hl.le,h1.not_gt]
  · have h1 : 8 ≤ h := Nat.le_of_not_gt hl
    have h2 : 8 < h+1 := by omega
    have hp : 0 < (128 : ℝ)^(h+1) := by positivity
    rw [toll,ite_eq_left h2,reserve,reserve,max_eq_left h2.le,max_eq_left h1,pow_succ _ (h+1)]
    rw [div_mul_eq_div_div_swap,← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hp.le

theorem toll_sum (k : ℕ) : (∑ j ∈ range k, toll (k-j)) ≤ leak := by
  have h1 : (∑ j ∈ range k, toll (k-j)) + reserve k ≤ reserve 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ',Nat.sub_zero]
      simp only [Nat.succ_sub_succ_eq_sub]
      linarith [toll_step k]
  have h2 : 0 ≤ reserve k := by unfold reserve; positivity
  have h3 : reserve 0 ≤ leak := by norm_num [reserve,leak]
  linarith

theorem block_indicator (P : ℕ → Prop) (d j : ℕ) :
    (∑ v ∈ range d, (if P (d*j+v) then (1 : ℝ) else 0)) =
      ((sites d j).filter P).card := by
  have he : (∑ t ∈ sites d j, if P t then (1 : ℝ) else 0) =
      ((sites d j).filter P).card := by simp
  rw [← he,sites,sum_image]
  intro u _ v _ h
  exact Nat.add_left_cancel h

/-- A blockwise relative bound remains true after multiplication by any
nonnegative quantity visible at the beginning of the block. -/
theorem block_weight {f : ℕ → ℝ} {P : ℕ → Prop} {c ρ : ℝ}
    (hd : 0 < d) (hL : d ∣ L) (hf : ∀ t, 0 ≤ f t)
    (hc : ∀ u v, u/d = v/d → f u = f v)
    (hb : ∀ p, c * ((sites d p).filter P).card ≤ ρ * d) :
    (∑ t ∈ range L, if P t then c * f t else 0) ≤ ρ * ∑ t ∈ range L, f t := by
  obtain ⟨k,rfl⟩ := hL
  rw [Block.blocks (fun t => if P t then c * f t else 0),Block.blocks f,mul_sum]
  apply sum_le_sum
  intro j _
  have he : ∀ r ∈ range d, f (d*j+r) = f (d*j) := by
    intro r hr
    exact hc _ _ ((Block.cell hd (mem_range.mp hr) j).trans (Nat.mul_div_cancel_left j hd).symm)
  have hs : (∑ r ∈ range d, if P (d*j+r) then c * f (d*j+r) else 0) =
      c * ((sites d j).filter P).card * f (d*j) := by
    rw [← block_indicator,mul_sum,sum_mul]
    apply sum_congr rfl
    intro r hr
    rw [he r hr]
    split <;> simp
  rw [hs,sum_congr rfl he,sum_const,nsmul_eq_mul,card_range,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hb _) (hf _)


namespace Rows

variable (r : Rows)

noncomputable def tally (S : Finset α) (b k t : ℕ) : ℕ :=
  count (fun i => b ≤ i ∧ r.Cheap S i t) k

noncomputable def roll (S : Finset α) (b k t : ℕ) : ℝ :=
  2 ^ r.tally S b k t

theorem roll_nn (S : Finset α) (b k t : ℕ) : 0 ≤ r.roll S b k t := by
  unfold roll
  positivity

theorem roll_mono (S : Finset α) (b t : ℕ) (h : j ≤ k) :
    r.roll S b j t ≤ r.roll S b k t :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (count_mono _ h)

theorem roll_gap (S : Finset α) (b t : ℕ) (h : j ≤ k) :
    r.roll S b k t ≤ 2^(k-j) * r.roll S b j t := by
  rw [roll,roll,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) ((count_gap _ h).trans (Nat.add_comm _ _).le)

theorem roll_congr (S : Finset α) (b : ℕ) (hk : k ≤ r.N)
    (h : t/r.D k = u/r.D k) : r.roll S b k t = r.roll S b k u := by
  apply congrArg ((2 : ℝ) ^ ·)
  unfold tally count
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have he := r.cheap_congr S (hi'.trans_le hk) (Block.coarser (r.divides hi' hk) h)
  by_cases hc : r.Cheap S i u <;> simp [he,hc]

theorem roll_initial (S : Finset α) (b t : ℕ) : r.roll S b b t = 1 := by
  have h0 : r.tally S b b t = 0 := by
    unfold tally count
    apply sum_eq_zero
    intro i hi
    exact ite_eq_right (fun h => (mem_range.mp hi).not_ge h.1)
  rw [roll,h0,pow_zero]

noncomputable def due (S : Finset α) (b i j t : ℕ) : ℝ :=
  if r.Happens S i j t then 2^(i+1-j) * r.roll S b j t else 0

theorem due_nn (S : Finset α) (b i j t : ℕ) : 0 ≤ r.due S b i j t := by
  unfold due
  split
  · exact mul_nonneg (by positivity) (r.roll_nn _ _ _ _)
  · exact le_rfl

theorem roll_step (hi : i < r.N) (hroot : Fintype.card α ≤ r.D 0)
    (ht : t < r.D 0) (S : Finset α) (b : ℕ) :
    r.roll S b (i+1) t ≤ r.roll S b i t + ∑ j ∈ range (i+1), r.due S b i j t := by
  by_cases he : b ≤ i ∧ r.Cheap S i t
  · obtain ⟨j,hj,x,hx⟩ := r.cheap_origin hi hroot ht he.2
    have hm : j ∈ range (i+1) := mem_range.mpr (Nat.lt_succ_iff.mpr hj)
    refine le_trans ?_ (le_add_of_nonneg_left (r.roll_nn _ _ _ _))
    refine (r.roll_gap S b t (show j ≤ i+1 by omega)).trans ?_
    have h1 := single_le_sum (f := fun j => r.due S b i j t)
      (fun _ _ => r.due_nn _ _ _ _ _) hm
    rw [due,ite_eq_left (show r.Happens S i j t from ⟨x,hx⟩)] at h1
    exact h1
  · have h1 : r.roll S b (i+1) t = r.roll S b i t := by
      simp only [roll,tally,count_step,he,↓reduceIte,Nat.add_zero]
    rw [h1]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => r.due_nn _ _ _ _ _)

theorem origin_cost (hi : i < r.N) (hj : j ≤ i) (S : Finset α) (p : ℕ) :
    (2 : ℝ)^(i+1-j) * ((sites (r.D j) p).filter (r.Happens S i j)).card ≤
      toll (i+1-j) * r.D j := by
  unfold toll
  split
  · have h1 : (128:ℝ)^(i+1-j) *
        (2^(i+1-j) * ((sites (r.D j) p).filter (r.Happens S i j)).card) ≤
        2^19 * r.D j := by exact_mod_cast origin_gain hi hj S p
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm]
    exact h1
  · rename_i hn
    have he : (sites (r.D j) p).filter (r.Happens S i j) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro t ht
      obtain ⟨_,x,hx⟩ := mem_filter.mp ht
      have := hx.far
      omega
    simp [he]

theorem due_sum (hi : i < r.N) (hj : j ≤ i) (S : Finset α) (b : ℕ) :
    (∑ t ∈ range (r.D 0), r.due S b i j t) ≤
      toll (i+1-j) * ∑ t ∈ range (r.D 0), r.roll S b i t := by
  have hj' := hj.trans hi.le
  refine le_trans (block_weight (f := r.roll S b j) (P := r.Happens S i j)
    (r.pos _ hj') (r.divides (Nat.zero_le _) hj') (r.roll_nn S b j)
    (fun _ _ => r.roll_congr S b hj') (r.origin_cost hi hj S)) ?_
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => r.roll_mono S b t hj) (toll_nn _)



theorem mean_step (hi : i < r.N) (hroot : Fintype.card α ≤ r.D 0)
    (S : Finset α) (b : ℕ) :
    (∑ t ∈ range (r.D 0), r.roll S b (i+1) t) ≤
      (1 + leak) * ∑ t ∈ range (r.D 0), r.roll S b i t := by
  refine le_trans (sum_le_sum (fun t ht => r.roll_step hi hroot (mem_range.mp ht) S b)) ?_
  rw [sum_add_distrib,sum_comm (s := range (r.D 0)) (t := range (i+1)),add_mul,one_mul]
  apply add_le_add_right
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (toll_sum (i+1))
    (sum_nonneg (fun _ _ => r.roll_nn _ _ _ _)))
  rw [sum_mul]
  exact sum_le_sum fun _ hj => r.due_sum hi (Nat.lt_succ_iff.mp (mem_range.mp hj)) S b

theorem total (hk : b+k ≤ r.N) (hroot : Fintype.card α ≤ r.D 0) (S : Finset α) :
    (∑ t ∈ range (r.D 0), r.roll S b (b+k) t) ≤ (1 + leak)^k * r.D 0 := by
  induction k with
  | zero => simp [r.roll_initial]
  | succ k ih =>
    rw [Nat.add_succ,pow_succ',mul_assoc]
    refine le_trans (r.mean_step (show b+k < r.N by omega) hroot _ _) ?_
    exact mul_le_mul_of_nonneg_left (ih (by omega)) (by unfold leak; positivity)

end Rows

noncomputable def gainBase : ℝ := 1 + 1 / 2^20

theorem gainBase_gt : 1 < gainBase := by norm_num [gainBase]

theorem factor_bound (n : ℕ) (a z : ℝ) (hn : 0 ≤ a) (hz : 0 ≤ 1 + (-z))
    (hb : a * (1 + (-z)) ≤ 1) (hs : (1:ℝ)/2 ≤ 1 + n*(-z)) : a ^ n ≤ 2 := by
  have ha : (1:ℝ)/2 ≤ (1+(-z))^n :=
    hs.trans (one_add_mul_le_pow (show (-2:ℝ) ≤ -z by linarith) n)
  have hc := mul_le_mul_of_nonneg_left ha (pow_nonneg hn n)
  rw [← mul_pow] at hc
  have h1 := pow_le_one₀ (mul_nonneg hn hz) hb (n := n)
  linarith only [hc,h1]

/-- Even a very sparse linear count of cheap events dominates the leakage. -/
theorem gain_factor : ((1+leak)*gainBase) ^ 16384 ≤ 2 := by
  apply factor_bound 16384 _ (1 / 2^18) <;> norm_num [leak,gainBase]

theorem gain_enough (h : k ≤ 16384*i) : ((1+leak)*gainBase)^k ≤ (2:ℝ)^i := by
  have hb : 1 ≤ (1+leak)*gainBase := by norm_num [leak,gainBase]
  refine le_trans (pow_le_pow_right₀ hb h) ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans hb) _) gain_factor _

namespace Rows
variable (r : Rows)

theorem cheap_exception (hk : b+k ≤ r.N) (hroot : Fintype.card α ≤ r.D 0)
    {X : Finset ℕ} (hx : X ⊆ range (r.D 0))
    (hh : ∀ t ∈ X, k ≤ 16384 * r.tally S b (b+k) t) :
    X.card * gainBase ^ k ≤ (r.D 0 : ℝ) := by
  have hp : 0 < (1 + leak)^k := by unfold leak; positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ∑ _t ∈ X, ((1+leak)*gainBase)^k := by rw [sum_const,nsmul_eq_mul,mul_pow]; ring
    _ ≤ ∑ t ∈ X, r.roll S b (b+k) t := sum_le_sum fun t ht => gain_enough (hh t ht)
    _ ≤ ∑ t ∈ range (r.D 0), r.roll S b (b+k) t :=
      sum_le_sum_of_subset_of_nonneg hx (fun _ _ _ => r.roll_nn _ _ _ _)
    _ ≤ _ := r.total hk hroot S

end Rows
end Erdos1183.Tree.Nest



