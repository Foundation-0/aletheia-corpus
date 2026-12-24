/- Reading edition
Develops tail sums of weight vectors, slot compression indicators, interlacing
decompositions, and a symmetric bilinear triple form computing paired interpolation
weights, with explicit values and quadratic bounds.
-/

module

public import P.Auxiliary.P.PatchWeightsForDyadicScaleSchemesPart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels.ElementaryShear
open PrimeCoordinates Finset

variable {n : ℕ}

theorem filtration_add (a b : Fin n → ℝ≥0) (m : ℕ) : level2 (fun j => a j + b j) m = level2 a m + level2 b m := by
  unfold level2; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem nonneg_scalar_mul (t : ℝ≥0) (a : Fin n → ℝ≥0) (m : ℕ) : level2 (fun j => t * a j) m = t * level2 a m := by
  unfold level2; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem tail_sum_finset_sum {ι : Type} (S : Finset ι) (a : ι → Fin n → ℝ≥0) (m : ℕ) :
    level2 (fun j => ∑ i ∈ S, a i j) m = ∑ i ∈ S, level2 (a i) m := by
  unfold level2; rw [sum_comm (s := S)]; refine sum_congr rfl fun j _ => ?_; by_cases h : m ≤ (j : ℕ) <;> simp [h]

theorem tailSum_eq_add (a : Fin n → ℝ≥0) (j : Fin n) : level2 a j = a j + level2 a (j + 1) := by
  have split : ∀ i : Fin n, (if (j : ℕ) ≤ i then a i else 0) =
      (if i = j then a i else 0) + if (j : ℕ) + 1 ≤ i then a i else 0 := by
    intro i; by_cases hij : i = j
    · subst hij; simp
    · have hSuccLeIff : (j : ℕ) + 1 ≤ i ↔ (j : ℕ) ≤ i := by have := Fin.val_ne_of_ne hij; omega
      simp [hij, hSuccLeIff]
  unfold level2; rw [sum_congr rfl fun i _ => split i, sum_add_distrib]; simp

theorem eq_zero_of_le_index (a : Fin n → ℝ≥0) {m : ℕ} (h : n ≤ m) : level2 a m = 0 := by
  unfold level2; exact sum_eq_zero fun j _ => by have := j.2; simp only [ite_eq_right_iff]; intro; omega

def slotCompression (n m : ℕ) (j : Fin n) : ℝ≥0 := if (j : ℕ) + 1 = m then 1 else 0

theorem sum_unit_slot_mul_shift_eq {m : ℕ} (hm : m ≤ n) (f : ℕ → ℝ) (h0 : f 0 = 0) :
    ∑ j : Fin n, (slotCompression n m j : ℝ) * f (j + 1) = f m := by
  cases m with
  | zero => simp [slotCompression, h0]
  | succ k =>
    rw [sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [slotCompression]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [slotCompression, this]

theorem tail_sum_unit_slot {m : ℕ} (hm : m ≤ n) (i : ℕ) : level2 (slotCompression n m) i = if i < m then 1 else 0 := by
  cases m with
  | zero => simp [level2, slotCompression]
  | succ k =>
    rw [level2, sum_eq_single_of_mem (⟨k, hm⟩ : Fin n) (mem_univ _)]
    · simp [slotCompression]
    · intro j _ hj; have : (j : ℕ) ≠ k := fun e => hj (Fin.ext e); simp [slotCompression, this]

theorem exists_slot_decomposition_of_interlace {a a' : Fin n → ℝ≥0} (h : InterlacingTails a a') : ∃ b c : Fin n → ℝ≥0, (∀ j, c j ≤ 1) ∧
    (∀ i, a i = b i + ∑ j, c j * slotCompression n (j + 1) i) ∧ ∀ i, a' i = b i + ∑ j, c j * slotCompression n j i := by
  have hi : ∀ i : Fin n, ∑ j : Fin n, (level2 a j - level2 a' j) * slotCompression n (j + 1) i = level2 a i - level2 a' i := by
    intro i; rw [sum_eq_single_of_mem i (mem_univ _)]
    · simp [slotCompression]
    · intro j _ hj; have : (i : ℕ) ≠ j := fun e => hj (Fin.ext e.symm); simp [slotCompression, this]
  have hi' : ∀ i : Fin n, ∑ j : Fin n, (level2 a j - level2 a' j) * slotCompression n j i = level2 a (i + 1) - level2 a' (i + 1) := by
    intro i; by_cases hn : (i : ℕ) + 1 < n
    · rw [sum_eq_single_of_mem (⟨i + 1, hn⟩ : Fin n) (mem_univ _)]
      · simp [slotCompression]
      · intro j _ hj; have : (i : ℕ) + 1 ≠ j := fun e => hj (Fin.ext e.symm); simp [slotCompression, this]
    · rw [eq_zero_of_le_index a (by omega), eq_zero_of_le_index a' (by omega), tsub_self]
      exact sum_eq_zero fun j _ => by have := j.2; simp [slotCompression, show (i : ℕ) + 1 ≠ j by omega]
  refine ⟨fun j => level2 a' j - level2 a (j + 1), fun j => level2 a j - level2 a' j,
    fun j => tsub_le_iff_left.2 (h j).2.1, fun i => ?_, fun i => ?_⟩
  · rw [hi, add_comm (level2 a' (i : ℕ) - level2 a ((i : ℕ) + 1)), tsub_add_tsub_cancel (h i).1 (h i).2.2, tailSum_eq_add a i, add_tsub_cancel_right]
  · rw [hi', tsub_add_tsub_cancel (h i).2.2 (h (i + 1)).1, tailSum_eq_add a' i, add_tsub_cancel_right]

theorem mass_sub_of_slot_decomposition {a a' b c : Fin n → ℝ≥0} (h : ∀ i, a i = b i + ∑ j, c j * slotCompression n (j + 1) i)
    (h' : ∀ i, a' i = b i + ∑ j, c j * slotCompression n j i) (κ : ℝ) : mass2 n κ a - mass2 n κ a' = (∑ j, c j : ℝ) * κ := by
  have row : ∀ j : Fin n, ∑ i : Fin n, ((slotCompression n (j + 1) i : ℝ) - slotCompression n j i) * ((i : ℕ) + 1) = 1 := fun j => by
    have up := sum_unit_slot_mul_shift_eq (m := j + 1) j.2 (fun k => (k : ℝ)) (by simp)
    have down := sum_unit_slot_mul_shift_eq (m := j) j.2.le (fun k => (k : ℝ)) (by simp)
    push_cast at up down; simp only [sub_mul, sum_sub_distrib, up, down]; ring
  have diff : ∀ i, (a i : ℝ) - a' i = ∑ j, (c j : ℝ) * ((slotCompression n (j + 1) i : ℝ) - slotCompression n j i) := fun i => by
    rw [h i, h' i]; push_cast; simp only [mul_sub, sum_sub_distrib]; ring
  calc mass2 n κ a - mass2 n κ a' = ∑ i : Fin n, ((a i : ℝ) - a' i) * ((i : ℕ) + 1) * κ := by
        rw [mass2, mass2, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ j, (c j : ℝ) * (∑ i : Fin n, ((slotCompression n (j + 1) i : ℝ) - slotCompression n j i) * ((i : ℕ) + 1)) * κ := by
        simp only [diff, sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
    _ = (∑ j, c j : ℝ) * κ := by simp only [row, mul_one, ← sum_mul]

variable {σ : Type} [DecidableEq σ] {Λ : Finset ℝ} {α γ : σ}

open Classical in
def gen (δ : σ) (l : Λ) (m : ℕ) (q : σ × Λ × Fin n) : ℝ≥0 := if q.1 = δ ∧ q.2.1 = l then slotCompression n m q.2.2 else 0
def squareInterp (α γ : σ) (l : Λ) (j : Fin n) : σ × Λ × Fin n → ℝ≥0 := gen α l (j + 1) + gen γ l j

theorem pair_weight_swap (l : Λ) (j : Fin n) : (fun q => squareInterp α γ l j (Equiv.swap α γ q.1, q.2)) = squareInterp γ α l j := by
  funext ⟨δ, q⟩
  simp only [squareInterp, gen, Pi.add_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem pair_weight_apply_left (hNonzero : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    squareInterp α γ l j (α, l', i) = if l' = l then slotCompression n (j + 1) i else 0 := by
  simp [squareInterp, gen, hNonzero]

theorem pair_weight_apply_right (hNonzero : α ≠ γ) (l l' : Λ) (j i : Fin n) :
    squareInterp α γ l j (γ, l', i) = if l' = l then slotCompression n j i else 0 := by
  simp [squareInterp, gen, hNonzero.symm]

theorem pair_weight_apply_other {δ : σ} (h : δ ≠ α) (h' : δ ≠ γ) (l l' : Λ) (j i : Fin n) : squareInterp α γ l j (δ, l', i) = 0 := by
  simp [squareInterp, gen, h, h']

def levelDifference (α γ : σ) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) : ℝ :=
  (level2 (fun j => w (α, l, j)) m : ℝ) - level2 (fun j => w (γ, l, j)) m

omit [DecidableEq σ] in
theorem tail_diff_add (w w' : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    levelDifference α γ (w + w') l m = levelDifference α γ w l m + levelDifference α γ w' l m := by
  unfold levelDifference; simp only [Pi.add_apply, filtration_add, NNReal.coe_add]; ring

omit [DecidableEq σ] in
theorem tail_diff_smul (t : ℝ≥0) (w : σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    levelDifference α γ (t • w) l m = t * levelDifference α γ w l m := by
  unfold levelDifference; simp only [Pi.smul_apply, smul_eq_mul, nonneg_scalar_mul, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem tail_diff_finset_sum {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (l : Λ) (m : ℕ) :
    levelDifference α γ (∑ i ∈ S, w i) l m = ∑ i ∈ S, levelDifference α γ (w i) l m := by
  unfold levelDifference; simp only [Finset.sum_apply, tail_sum_finset_sum, NNReal.coe_sum, sum_sub_distrib]

omit [DecidableEq σ] in
theorem tail_diff_nonneg_iff {w : σ × Λ × Fin n → ℝ≥0} {l : Λ} {m : ℕ} :
    0 ≤ levelDifference α γ w l m ↔ level2 (fun j => w (γ, l, j)) m ≤ level2 (fun j => w (α, l, j)) m := by
  rw [levelDifference, sub_nonneg, NNReal.coe_le_coe]

theorem tail_diff_pair_weight (hNonzero : α ≠ γ) (l l' : Λ) (j : Fin n) (m : ℕ) :
    levelDifference α γ (squareInterp α γ l j) l' m = if l' = l ∧ m = j then 1 else 0 := by
  by_cases hl : l' = l
  · subst hl; simp only [levelDifference, pair_weight_apply_left hNonzero, pair_weight_apply_right hNonzero, ite_true, true_and]
    rw [tail_sum_unit_slot (m := j + 1) j.2, tail_sum_unit_slot j.2.le]; rcases lt_trichotomy m j with h | h | h
    · simp [h, show m < (j : ℕ) + 1 by omega, show m ≠ (j : ℕ) by omega]
    · simp [h]
    · simp [show ¬ m < (j : ℕ) + 1 by omega, show ¬ m < (j : ℕ) by omega, show m ≠ (j : ℕ) by omega]
  · simp [levelDifference, pair_weight_apply_left hNonzero, pair_weight_apply_right hNonzero, hl, level2]

variable [Fintype σ] {η : ℝ}

def tripleForm (η : ℝ) (w w' : σ × Λ × Fin n → ℝ≥0) : ℝ :=
  ∑ α, ∑ l, ∑ j, ∑ j', (w (α, l, j) * w' (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η

omit [DecidableEq σ] in
theorem triple_form_add_left (w w' u : σ × Λ × Fin n → ℝ≥0) : tripleForm η (w + w') u = tripleForm η w u + tripleForm η w' u := by
  unfold tripleForm; simp only [Pi.add_apply, NNReal.coe_add, add_mul, sum_add_distrib]

omit [DecidableEq σ] in
theorem triple_form_smul_left (t : ℝ≥0) (w u : σ × Λ × Fin n → ℝ≥0) : tripleForm η (t • w) u = t * tripleForm η w u := by
  unfold tripleForm; simp only [mul_sum]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]; ring

omit [DecidableEq σ] in
theorem triple_form_comm (w u : σ × Λ × Fin n → ℝ≥0) : tripleForm η w u = tripleForm η u w := by
  unfold tripleForm; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun j' _ => ?_; rw [min_comm]; ring

omit [DecidableEq σ] in
theorem triple_form_finset_sum_left {ι : Type} (S : Finset ι) (w : ι → σ × Λ × Fin n → ℝ≥0) (u : σ × Λ × Fin n → ℝ≥0) :
    tripleForm η (∑ i ∈ S, w i) u = ∑ i ∈ S, tripleForm η (w i) u := by
  induction S using Finset.cons_induction with
  | empty => simp [tripleForm]
  | cons i S hi ih => rw [sum_cons, sum_cons, triple_form_add_left, ih]

theorem triple_form_gen_left (δ : σ) (l : Λ) {m : ℕ} (hm : m ≤ n) (u : σ × Λ × Fin n → ℝ≥0) :
    tripleForm η (gen δ l m) u = ∑ j : Fin n, (u (δ, l, j) : ℝ) * (min m (j + 1) : ℕ) * dyadicScale η := by
  unfold tripleForm; rw [Fintype.sum_eq_single δ fun β hβ => by simp [gen, hβ],
    Fintype.sum_eq_single l fun l' hl => by simp [gen, hl], sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_unit_slot_mul_shift_eq hm (fun k => (u (δ, l, j) : ℝ) * (min k (j + 1) : ℕ) * dyadicScale η) (by simp)]
  refine sum_congr rfl fun i _ => ?_; simp only [gen, and_self, ite_true, Nat.succ_min_succ]; push_cast; ring

theorem triple_form_pair_swap (l : Λ) (j : Fin n) (u : σ × Λ × Fin n → ℝ≥0) :
    tripleForm η (squareInterp γ α l j) u = tripleForm η (squareInterp α γ l j) u - levelDifference α γ u l j * dyadicScale η := by
  have step : ∀ δ, tripleForm η (gen δ l (j + 1)) u = tripleForm η (gen δ l j) u + level2 (fun i => u (δ, l, i)) j * dyadicScale η := by
    intro δ; rw [triple_form_gen_left δ l (m := j + 1) j.2, triple_form_gen_left δ l j.2.le, level2, NNReal.coe_sum, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_; by_cases h : (j : ℕ) ≤ i
    · simp only [h, ↓reduceIte]; rw [min_eq_left (by omega), min_eq_left (by omega)]
      push_cast; ring
    · simp only [h, ↓reduceIte]; rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp
  rw [squareInterp, squareInterp, triple_form_add_left, triple_form_add_left, step, step, levelDifference]; ring

theorem triple_form_pair_self (hNonzero : α ≠ γ) (l : Λ) (j : Fin n) :
    tripleForm η (squareInterp α γ l j) (squareInterp α γ l j) = (2 * j + 1) * dyadicScale η := by
  have up := sum_unit_slot_mul_shift_eq (m := j + 1) j.2 (fun k => (min ((j : ℕ) + 1) k : ℕ) * dyadicScale η) (by simp)
  have down := sum_unit_slot_mul_shift_eq (m := j) j.2.le (fun k => (min (j : ℕ) k : ℕ) * dyadicScale η) (by simp)
  nth_rw 1 [squareInterp]; rw [triple_form_add_left, triple_form_gen_left α l (m := j + 1) j.2, triple_form_gen_left γ l j.2.le]
  simp only [pair_weight_apply_left hNonzero, pair_weight_apply_right hNonzero, ite_true, mul_assoc, up, down, min_self]; push_cast; ring

omit [DecidableEq σ] in
theorem triple_form_self_le (h0 : 0 ≤ dyadicScale η) (h1 : dyadicScale η ≤ 1) (w : σ × Λ × Fin n → ℝ≥0) :
    tripleForm η w w ≤ (n * ∑ q, (w q : ℝ)) ^ 2 := by
  have hSumProd : ∑ q, (w q : ℝ) = ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) := by simp only [Fintype.sum_prod_type]
  have part : ∀ α (l : Λ), ∑ j : Fin n, (w (α, l, j) : ℝ) ≤ ∑ q, (w q : ℝ) := fun α l => by
    rw [hSumProd]; refine le_trans ?_ (single_le_sum (f := fun β => ∑ l' : Λ, ∑ j : Fin n, (w (β, l', j) : ℝ))
      (fun _ _ => by positivity) (mem_univ α))
    exact single_le_sum (f := fun l' : Λ => ∑ j : Fin n, (w (α, l', j) : ℝ)) (fun _ _ => by positivity) (mem_univ l)
  have term : ∀ α l (j j' : Fin n), (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η ≤
      w (α, l, j) * (n * w (α, l, j')) := fun α l j j' => by
    have hMinSuccLe : ((min (j : ℕ) j' : ℕ) : ℝ) + 1 ≤ n := by
      have : min (j : ℕ) j' + 1 ≤ n := by have := j.2; omega
      exact_mod_cast this
    calc (w (α, l, j) * w (α, l, j') : ℝ) * (min (j : ℕ) j' + 1) * dyadicScale η ≤ (w (α, l, j) * w (α, l, j') : ℝ) * n * 1 := by
          gcongr
      _ = _ := by ring
  calc tripleForm η w w ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * ∑ j' : Fin n, (w (α, l, j') : ℝ)) := by
        unfold tripleForm; refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        rw [mul_sum, mul_sum]; exact sum_le_sum fun j' _ => term α l j j'
    _ ≤ ∑ α, ∑ l : Λ, ∑ j : Fin n, (w (α, l, j) : ℝ) * (n * (n * ∑ q, (w q : ℝ))) := by
        refine sum_le_sum fun α _ => sum_le_sum fun l _ => sum_le_sum fun j _ => ?_
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_of_lt j.2
        have hS : (0 : ℝ) ≤ ∑ q, (w q : ℝ) := by positivity
        gcongr; exact (part α l).trans (le_mul_of_one_le_left hS hn)
    _ = (n * ∑ q, (w q : ℝ)) ^ 2 := by
        simp only [← sum_mul, ← hSumProd]; ring

theorem pair_weight_total_le_two (l : Λ) (j : Fin n) : ∑ q, (squareInterp α γ l j q : ℝ) ≤ 2 := by
  have one : ∀ (δ : σ) (m : ℕ), m ≤ n → ∑ q : σ × Λ × Fin n, (gen δ l m q : ℝ) ≤ 1 := by
    intro δ m hm; have key := sum_unit_slot_mul_shift_eq hm (fun k => if k = 0 then (0 : ℝ) else 1) (by simp)
    simp only [Nat.add_one_ne_zero, ite_false, mul_one] at key
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single δ fun β h => by simp [gen, h], Fintype.sum_prod_type,
      Fintype.sum_eq_single l fun l' h => by simp [gen, h]]
    simp only [gen, and_self, ite_true]; rw [key]; split_ifs <;> norm_num
  simp only [squareInterp, Pi.add_apply, NNReal.coe_add, sum_add_distrib]; linarith [one α (j + 1) j.2, one γ j j.2.le]

omit [Fintype σ] in
theorem exists_pair_decomposition_of_interlace (hNonzero : α ≠ γ) {a : σ × Fin n → ℝ≥0}
    (ha : InterlacingTails (fun j => a (α, j)) fun j => a (γ, j)) : ∃ (b : σ × Fin n → ℝ≥0) (c : Fin n → ℝ≥0),
    (∀ j, c j ≤ 1) ∧ (∀ j, b (α, j) = b (γ, j)) ∧
    (∀ κ, mass2 n κ (fun j => a (α, j)) - mass2 n κ (fun j => a (γ, j)) = (∑ j, c j : ℝ) * κ) ∧
    ∀ (η : ℝ) (Λ : Finset ℝ), patchState η Λ a =
      patchState η Λ b + ∑ x : Λ × Fin n, c x.2 • (lo η x.1).toNNReal • squareInterp α γ x.1 x.2 := by
  obtain ⟨b, c, hc, hb, hb'⟩ := exists_slot_decomposition_of_interlace ha
  refine ⟨fun q => if q.1 = α ∨ q.1 = γ then b q.2 else a q, c, hc, fun j => by simp, mass_sub_of_slot_decomposition hb hb',
    fun η Λ => ?_⟩
  have hSumIte : ∀ (l : Λ) (d : Fin n → ℝ≥0), ∑ l' : Λ, ∑ j, c j * ((lo η l').toNNReal * if l = l' then d j else 0) =
      (∑ j, c j * d j) * (lo η l).toNNReal := fun l d => by
    rw [Fintype.sum_eq_single l fun l' h => by simp [Ne.symm h], sum_mul]
    exact sum_congr rfl fun j _ => by simp only [ite_true]; ring
  funext ⟨δ, l, i⟩
  simp only [patchState, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  by_cases hα : δ = α
  · subst hα
    simp only [pair_weight_apply_left hNonzero, hSumIte, true_or, ite_true, hb, add_mul]
  by_cases hγ : δ = γ
  · subst hγ
    simp only [pair_weight_apply_right hNonzero, hSumIte, or_true, ite_true, hb', add_mul]
  simp [pair_weight_apply_other hα hγ, hα, hγ]

end AuxiliaryTheory.GrowthScaleModels.ElementaryShear
