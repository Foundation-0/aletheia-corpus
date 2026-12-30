module

public import AbcConjecture.Foundations.JetTheory.Bands.ExchangeableSequences
import AbcConjecture.Foundations.Preliminaries.ConeSums.FourPointSums

@[expose] public section

open Filter Topology
open scoped NNReal
namespace AbcFoundations.JetTheory.FrameMeans
open HCone Hadamard
variable {X : Type*} [MetricSpace X] [HCone X] [Hadamard X] {n n' : X} {x : ℕ → X}

theorem par_iteratedBox (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, Par n n' (x i)) : Par n n' (iteratedBox x k) := by
  induction k with
  | zero => exact par_zero n n'
  | succ k ih => exact Par.box o (ih fun i hi => h i (by omega)) (h k (by omega))

theorem inner_boxN_eq_zero (o : n ⊞₂ n' = 0) {k : ℕ} (h : ∀ i < k, Par n n' (x i)) (h0 : ∀ i < k, ip n (x i) = 0) :
    ip n (iteratedBox x k) = 0 := by
  induction k with
  | zero => exact coneInner_zero_right n
  | succ k ih =>
    rw [iteratedBox, Par.inner_box_left_of_parallel o (par_iteratedBox o fun i hi => h i (by omega)) (h k (by omega)),
      ih (fun i hi => h i (by omega)) fun i hi => h0 i (by omega), h0 k (by omega), add_zero]

theorem norm_iteratedBox_sq_of_orthogonal {x' : ℕ → X} {r : ℝ} (o : ∀ i, x i ⊞₂ x' i = 0) (hr : ∀ i, nrm (x i) = r)
    (h : ∀ i k, i < k → Par (x k) (x' k) (x i) ∧ ip (x k) (x i) = 0) (k : ℕ) : nrm (iteratedBox x k) ^ 2 = r ^ 2 * k := by
  induction k with
  | zero => simp [iteratedBox]
  | succ k ih =>
    rw [iteratedBox, nrm_box_sq, ih, hr, coneInner_comm,
      inner_boxN_eq_zero (o k) (fun i hi => (h i k hi).1) fun i hi => (h i k hi).2]
    push_cast
    ring

theorem iteratedBox_box_const (o : n ⊞₂ n' = 0) (h : ∀ i, Par n n' (x i)) (k : ℕ) :
    iteratedBox (fun i => x i ⊞₂ n) k = iteratedBox x k ⊞₂ (k : ℝ≥0) • n := by
  induction k with
  | zero => simp [iteratedBox]
  | succ k ih =>
    have kept := par_iteratedBox o fun i (_ : i < k) => h i
    rw [iteratedBox, iteratedBox, ih, Par.box_box_comm (opp_smul o k) o (kept.smul_left k) ((h k).smul_left k) kept (h k)
      ((par_self o).smul k), Nat.cast_succ, ← smul_box_smul, one_smul]

theorem smul_indMean (c : ℝ≥0) (x : ℕ → X) (k : ℕ) : indMean (fun i => c • x i) k = c • indMean x k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [indMean, indMean, ih, HCone.smul_geo _ _ _ ⟨by positivity, by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]⟩]

theorem tendsto_indMean_box (o : n ⊞₂ n' = 0) (h : ∀ i, Par n n' (x i)) {C : ℝ}
    (hC : ∀ k, nrm (iteratedBox x k) ^ 2 = C * k) (c : ℝ≥0) :
    Tendsto (indMean fun i => c • (x i ⊞₂ n)) atTop (𝓝 (c • n)) := by
  have mean : ∀ k, indMean (fun i => x i ⊞₂ n) k = n ⊞₂ indMean x k := fun k => by
    rw [indMean_eq, indMean_eq, ← iteratedBox_eq_boxSum, ← iteratedBox_eq_boxSum, iteratedBox_box_const o h, smul_box, box_comm, smul_smul,
      Nat.cast_succ, inv_mul_cancel₀ (by positivity), one_smul]
  have rate : ∀ k, nrm (indMean x k) = √(C * (1 / (k + 1))) := fun k => by
    have := hC (k + 1)
    rw [iteratedBox_succ_eq, nrm_smul] at this
    push_cast at this
    refine ((Real.sqrt_eq_iff_eq_sq ?_ (nrm_nonneg _)).2 ?_).symm
    · have : 0 ≤ C := by simpa using (sq_nonneg _).trans_eq (hC 1)
      positivity
    · field_simp
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have lim : Tendsto (indMean fun i => x i ⊞₂ n) atTop (𝓝 n) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [mean, dist_comm _ n, dist_box_self, rate]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul C).sqrt
  simp only [funext (smul_indMean c _)]
  exact (HCone.continuous_smul.tendsto (c, n)).comp (tendsto_const_nhds.prodMk_nhds lim)

end AbcFoundations.JetTheory.FrameMeans
