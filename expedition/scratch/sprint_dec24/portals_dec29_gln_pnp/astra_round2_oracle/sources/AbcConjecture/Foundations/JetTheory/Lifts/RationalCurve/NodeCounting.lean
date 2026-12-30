module

public import AbcConjecture.Foundations.JetTheory.Lifts.LeaveOneOut.Collisions

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Step
open Finset LeaveOne

variable {ι K : Type} [Fintype ι] {ν : ι → K} {π : ℝ}

theorem spread_of_injective [Nonempty ι] (h : Function.Injective ν) : Spread ν (1 / Fintype.card ι) := fun c => by
  classical
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [one_div, inv_mul_cancel₀ pos.ne', Nat.cast_le_one]
  exact card_le_one.2 fun i hi j hj => h ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)

theorem spread_mod [Field K] (p : ℕ) [CharP K p] (hp : 0 < p) {N : ℕ} (hN : p ≤ N) :
    Spread (fun i : Fin N => (((i : ℕ) + 1 : ℕ) : K)) (2 / p) := fun c => by
  classical
  have quot : (univ.filter fun i : Fin N => (((i : ℕ) + 1 : ℕ) : K) = c).card ≤ (range (N / p + 1)).card := by
    refine card_le_card_of_injOn (fun i => (i : ℕ) / p) (fun i _ => ?_) fun i hi j hj e => ?_
    · exact mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2.le)))
    · have hc := (mem_filter.1 (mem_coe.1 hi)).2.trans (mem_filter.1 (mem_coe.1 hj)).2.symm
      have hm : (i : ℕ) % p = j % p := Nat.ModEq.add_right_cancel' 1 ((CharP.natCast_eq_natCast K p).1 hc)
      exact Fin.ext (Nat.ext_div_mod e hm)
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have one : (1 : ℝ) ≤ N / p := (one_le_div pos).2 (Nat.cast_le.2 hN)
  have div : ((N / p : ℕ) : ℝ) ≤ N / p := Nat.cast_div_le
  rw [card_range] at quot
  have quot' : (_ : ℝ) ≤ _ := Nat.cast_le.2 quot
  rw [Fintype.card_fin, div_mul_eq_mul_div, mul_div_assoc]
  push_cast at quot' ⊢
  linarith

open Classical in
def worse [Zero K] (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ :=
  if Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 then 0 else 1

omit [Fintype ι] in
theorem worse_nonneg [Zero K] {k : ℕ} (σ : Fin k → ι) : 0 ≤ worse ν σ := by
  unfold worse
  split_ifs <;> norm_num

omit [Fintype ι] in
theorem good_of_worse_lt [Zero K] {k : ℕ} {σ : Fin k → ι} (h : worse ν σ < 1) :
    Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 := by
  by_contra hn
  simp only [worse, hn, ite_false, lt_self_iff_false] at h

theorem expect_worse [Nonempty ι] [Zero K] (hν : Spread ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, worse ν σ) ≤ (k ^ 2 / 2 + k) * π := by
  classical
  have point : ∀ σ : Fin k → ι, worse ν σ ≤ (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) +
      ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := fun σ => by
    have h₀ : (0 : ℝ) ≤ ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := sum_nonneg fun _ _ => by positivity
    by_cases h : Function.Injective (ν ∘ σ)
    swap
    · simp only [worse, h, false_and, ite_false]
      linarith
    by_cases h' : ∀ v, ν (σ v) ≠ 0
    · simp [worse, h, h']
    obtain ⟨v, hv⟩ : ∃ v, ν (σ v) = 0 := by simpa using h'
    have := single_le_sum (f := fun v => if ν (σ v) = 0 then (1 : ℝ) else 0) (fun _ _ => by positivity) (mem_univ v)
    simpa only [worse, h, h', hv, and_false, ite_true, ite_false, zero_add] using this
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [expect_add_distrib, expect_sum_comm, add_mul]
  refine add_le_add (expect_collide hν k) ?_
  have := sum_le_card_nsmul univ _ π fun (v : Fin k) _ =>
    (expect_eval (fun i => if ν i = 0 then (1 : ℝ) else 0) v).trans_le (expect_indicator_eq_le_of_spread hν 0)
  simpa only [card_fin, nsmul_eq_mul] using this

open Classical in
theorem card_filter_node_le_of_spread (hν : Spread ν π) {k : ℕ} (c : Fin k → K) :
    ((univ.filter fun i => ∃ v, ν i = c v).card : ℝ) ≤ k * π * Fintype.card ι := by
  have sub : (univ.filter fun i => ∃ v, ν i = c v) = univ.biUnion fun v => univ.filter fun i => ν i = c v := by
    ext i
    simp
  have : (_ : ℝ) ≤ _ := Nat.cast_le.2 (card_biUnion_le (s := univ) (t := fun v => univ.filter fun i => ν i = c v))
  rw [sub]
  refine this.trans ?_
  rw [Nat.cast_sum, mul_assoc]
  simpa only [card_fin, nsmul_eq_mul] using sum_le_card_nsmul univ _ _ fun (v : Fin k) _ => hν (c v)

theorem exists_pair {N p : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) (bad : Finset (Fin N))
    (h : 2 * (bad.card + p) ≤ N) : ∃ i i' : Fin N, i ∉ bad ∧ (i' : ℕ) = i + p ∧ f i + f i' ≤ 4 * 𝔼 i, f i := by
  classical
  let low : Fin (N - p) → Fin N := fun i => ⟨i, by omega⟩
  let high : Fin (N - p) → Fin N := fun i => ⟨i + p, by omega⟩
  have hlow : Function.Injective low := fun i j e => Fin.ext (by simpa [low] using e)
  have hhigh : Function.Injective high := fun i j e => Fin.ext (by simpa [high] using e)
  let T : Finset (Fin (N - p)) := univ.filter fun i => low i ∉ bad
  have part : ∀ e : Fin (N - p) → Fin N, Function.Injective e → ∑ i ∈ T, f (e i) ≤ ∑ i, f i := fun e he => by
    rw [← sum_image he.injOn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i
  have big : N ≤ 2 * T.card := by
    have h₁ : (univ.filter fun i => low i ∈ bad).card ≤ bad.card :=
      card_le_card_of_injOn low (fun i hi => (mem_filter.1 (mem_coe.1 hi)).2) hlow.injOn
    have h₂ := card_filter_add_card_filter_not (s := univ) fun i => low i ∈ bad
    rw [card_fin] at h₂
    simp only [T]
    omega
  have pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have mean : (𝔼 i, f i) * N = ∑ i, f i := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_mul_cancel₀ _ pos.ne']
  have nonneg : 0 ≤ 𝔼 i, f i := expect_nonneg fun i _ => hf i
  have total : ∑ i ∈ T, (f (low i) + f (high i)) ≤ ∑ _i ∈ T, 4 * 𝔼 i, f i := by
    have big' : (N : ℝ) ≤ 2 * T.card := by exact_mod_cast big
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    nlinarith [part low hlow, part high hhigh, mul_le_mul_of_nonneg_left big' nonneg]
  obtain ⟨i, hi, le⟩ := exists_le_of_sum_le (card_pos.1 (by omega)) total
  exact ⟨low i, high i, (mem_filter.1 hi).2, rfl, le⟩

theorem exists_pair_off [Field K] (p : ℕ) [CharP K p] (hp : 0 < p) {N k : ℕ} (hk : 8 * k ≤ p) (hN : 4 * p ≤ N)
    (c : Fin k → K) (f : Fin N → ℝ) : ∃ i i' : Fin N, (∀ v, (((i : ℕ) + 1 : ℕ) : K) ≠ c v) ∧ (i' : ℕ) = i + p ∧
      f i + f i' ≤ 3 * √(𝔼 i, f i ^ 2) := by
  classical
  have pos : (0 : ℝ) < p := Nat.cast_pos.2 hp
  have share : (k : ℝ) * (2 / p) ≤ 1 / 4 := by
    have : (8 * k : ℝ) ≤ p := by exact_mod_cast hk
    rw [← mul_div_assoc, div_le_iff₀ pos]
    linarith
  have few := (card_filter_node_le_of_spread (spread_mod (K := K) p hp (N := N) (by omega)) c).trans
    (mul_le_mul_of_nonneg_right share (Nat.cast_nonneg _))
  rw [Fintype.card_fin, one_div, inv_mul_eq_div, le_div_iff₀ (by norm_num)] at few
  have few' : (univ.filter fun i : Fin N => ∃ v, (((i : ℕ) + 1 : ℕ) : K) = c v).card * 4 ≤ N := by exact_mod_cast few
  obtain ⟨i, i', hi, e, le⟩ := exists_pair (by omega) (p := p) (fun i => f i ^ 2) (fun _ => sq_nonneg _)
    (univ.filter fun i : Fin N => ∃ v, (((i : ℕ) + 1 : ℕ) : K) = c v) (by omega)
  have mean : 0 ≤ 𝔼 i, f i ^ 2 := expect_nonneg fun _ _ => sq_nonneg _
  refine ⟨i, i', fun v hv => hi (mem_filter.2 ⟨mem_univ i, v, hv⟩), e, (abs_le_of_sq_le_sq' ?_ (by positivity)).2⟩
  rw [mul_pow, Real.sq_sqrt mean]
  linarith [sq_nonneg (f i - f i')]

end AbcFoundations.JetTheory.Step
