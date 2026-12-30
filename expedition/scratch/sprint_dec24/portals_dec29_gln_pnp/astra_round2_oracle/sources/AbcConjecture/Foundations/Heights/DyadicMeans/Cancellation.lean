module

public import AbcConjecture.Foundations.Heights.Cones

@[expose] public section

open scoped NNReal BigOperators

namespace AbcFoundations.Heights.DyadicMeans

theorem dist_mean_le {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [Hadamard B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = Hadamard.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = Hadamard.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : ℕ → E)
    (w' : ℕ → E') (h : ∀ l < 2 ^ j, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w l))
      (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l ∈ Finset.range (2 ^ j), w' l)) ≤ e := by
  induction j generalizing w w' with
  | zero => simpa using h 0 Nat.one_pos
  | succ j ih =>
    have low := ih w w' fun l hl => h l (by omega)
    have high := ih (fun l => w (2 ^ j + l)) (fun l => w' (2 ^ j + l)) fun l hl => h _ (by omega)
    rw [show 2 ^ (j + 1) = 2 ^ j + 2 ^ j by omega, Finset.sum_range_add, Finset.sum_range_add, pow_succ', mul_smul,
      mul_smul, smul_add ((1 / 2 : ℝ≥0) ^ j), smul_add ((1 / 2 : ℝ≥0) ^ j), hf, hf']
    refine (Hadamard.dist_geo_geo _ _ _ _ (by norm_num)).trans ?_
    linarith

theorem dist_mean_le_fin {E E' B : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [AddCommMonoid E'] [Module ℝ≥0 E']
    [MetricSpace B] [Hadamard B] {f : E → B} {f' : E' → B}
    (hf : ∀ a b, f ((1 / 2 : ℝ≥0) • (a + b)) = Hadamard.mid (f a) (f b))
    (hf' : ∀ a b, f' ((1 / 2 : ℝ≥0) • (a + b)) = Hadamard.mid (f' a) (f' b)) {e : ℝ} (j : ℕ) (w : Fin (2 ^ j) → E)
    (w' : Fin (2 ^ j) → E') (h : ∀ l, dist (f (w l)) (f' (w' l)) ≤ e) :
    dist (f ((1 / 2 : ℝ≥0) ^ j • ∑ l, w l)) (f' ((1 / 2 : ℝ≥0) ^ j • ∑ l, w' l)) ≤ e := by
  have main := dist_mean_le hf hf' j (fun l => if hl : l < 2 ^ j then w ⟨l, hl⟩ else 0)
    (fun l => if hl : l < 2 ^ j then w' ⟨l, hl⟩ else 0) fun l hl => by simpa only [dite_eq_left hl] using h ⟨l, hl⟩
  simpa only [Finset.sum_range, Fin.is_lt, dite_eq_left, Fin.eta] using main

variable {X : Type*} [BoxCone X] {ι : Type*} [Fintype ι] {Γ : ι → ι → ℝ} (c : FlatChart X ι Γ)

theorem nrm_comb_sum_sq {κ : Type*} [Fintype κ] (b : κ → ι → ℝ≥0)
    (orth : Pairwise fun k l => ip (c.comb (b k)) (c.comb (b l)) = 0) :
    nrm (c.comb (∑ k, b k)) ^ 2 = ∑ k, nrm (c.comb (b k)) ^ 2 := by
  have lin : ∀ a, ip (c.comb (∑ k, b k)) (c.comb a) = ∑ k, ip (c.comb (b k)) (c.comb a) := fun a => by
    simpa using c.inner_comb_sum 1 b a
  rw [BoxCone.nrm_sq, lin]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [BoxCone.ip_comm, lin, BoxCone.nrm_sq]
  exact Finset.sum_eq_single k (fun l _ hl => orth hl) fun hk => absurd (Finset.mem_univ k) hk

theorem dist_mean_box_le (j : ℕ) (a : ι → ℝ≥0) (b : Fin (2 ^ j) → ι → ℝ≥0) {N : ℝ}
    (hN : ∀ l, nrm (c.comb (b l)) ≤ N) (orth : Pairwise fun k l => ip (c.comb (b k)) (c.comb (b l)) = 0) :
    dist (c.comb a) (c.comb ((1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l))) ≤ √((1 / 2) ^ j * N ^ 2) := by
  have one : (1 / 2 : ℝ≥0) ^ j * ((2 ^ j : ℕ) : ℝ≥0) = 1 := by
    rw [Nat.cast_pow, ← mul_pow]
    norm_num
  have split : (1 / 2 : ℝ≥0) ^ j • ∑ l, (a + b l) = a + (1 / 2 : ℝ≥0) ^ j • ∑ l, b l := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ≥0, ← mul_smul, one, one_smul]
  have sum : nrm (c.comb (∑ l, b l)) ^ 2 ≤ 2 ^ j * N ^ 2 := by
    rw [nrm_comb_sum_sq c b orth]
    refine (Finset.sum_le_sum fun l _ => pow_le_pow_left₀ dist_nonneg (hN l) 2).trans_eq ?_
    simp
  rw [split, c.comb_add, c.comb_smul]
  refine (BoxCone.dist_box_le _ _).trans (Real.le_sqrt_of_sq_le ?_)
  rw [BoxCone.nrm_smul, mul_pow]
  refine (mul_le_mul_of_nonneg_left sum (sq_nonneg _)).trans_eq ?_
  push_cast
  rw [one_div, inv_pow]
  field_simp

end AbcFoundations.Heights.DyadicMeans
