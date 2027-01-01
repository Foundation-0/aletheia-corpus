import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import GenesisRiemann.WaveCStage1FunctionalAnalysis

/-!
# Wave D: Bridge Between Lean 4 Kernel Proofs and 130-Digit MPFR Ball Certificates
# (Rump SPD & Matrix-Inversion Certificates, Lehmann–Temple Pencil, Markov MVT, & Concrete L_wall)

Complete, zero-`sorry` Lean 4.33.1 + Mathlib4 formalization of the exact certification theorems
invoked by `arip_ball_solver.c`:
  1. `rump_spd_perturbation_cert`:
     Exact Frobenius-radius SPD ball certificate: if `xᵀ A_mid x ≥ c ‖x‖²` (`c > 0`) and
     `∑_{i,j} Δ_{i,j}² < c²`, then `(A_mid + Δ)` is strictly positive definite (`x ≠ 0 → xᵀ(A_mid+Δ)x > 0`).
  2. `rump_cholesky_congruence_spd`:
     Exact Rump Cholesky congruence certificate (`mball_certify_spd_rump`): if `R * G = 1` and
     `∑_{i,j} (R * A * Rᵀ - 1)_{i,j}² < 1`, then `A` is strictly positive definite!
  3. `rump_matrix_inv_error_bound` & `rump_matrix_inv_injective`:
     Exact Rump matrix-inversion error bound (`rump_theta_inv`): if `‖1 - R * A‖ ≤ θ < 1`,
     then `A` is injective and any right inverse `A_inv` satisfies `‖A_inv - R‖ ≤ (θ / (1 - θ)) ‖R‖`.
  4. `lehmann_temple_eigenvalue_lower_bound` (`Stage 3` & `Step 1.3` / `arip_ball_step2_certify`):
     Exact infinite-dimensional Lehmann–Temple pencil lower bound: whenever `(μ₀, τ)` is
     spectrum-free (`∀ v, 0 ≤ ⟨(W - μ₀ I) v, (W - τ I) v⟩`), `A(v) = τ ‖v‖² - ⟨v, W v⟩ > 0`,
     and `B(v) = ‖(τ I - W) v‖² ≤ γ_hi * A(v)`, it follows unconditionally that `τ - γ_hi ≤ μ₀`!
  5. `mvt_ball_enclosure` (`eval_legendre_all_ball` Markov MVT soundness):
     If `|f'(t)| ≤ M` on `[a, b]`, then `f(t) ∈ [f(m) - M r, f(m) + M r]` for all `t ∈ [a, b]`.
  6. `tailF_concrete_0085_gt` & `stage2_concrete_poincare_gap_0085`:
     Concrete, zero-floating-point kernel proof that `5.3722 < tailF (17 / 200)` (`L = 0.085`,
     strictly above `c₀ ≈ 5.3721834192`), unconditionally firing `stage2_zero_prime_poincare_gap`
     on infinite-dimensional `L²((-L, L))` for every `0 < L ≤ 0.085`!
-/

namespace GenesisRiemann.WaveDRumpBridge

open Matrix Finset BigOperators Real Set MeasureTheory
open GenesisRiemann.PrimeTension
open GenesisRiemann.Stage12Analytic
open GenesisRiemann.WaveCFunctionalAnalysis

/-! ### Part 1: Rump SPD & Cholesky Congruence Ball Certificates (`mball_certify_spd_rump`) -/

/-- Real quadratic form `xᵀ A x = ∑ i, ∑ j, x_i A_{i,j} x_j`. -/
def quadForm {n : Type*} [Fintype n] (A : Matrix n n ℝ) (x : n → ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, x i * A i j * x j

/-- Squared Frobenius norm `‖Δ‖_F² = ∑ i, ∑ j, Δ_{i,j}²`. -/
def frobNormSq {n : Type*} [Fintype n] (Δ : Matrix n n ℝ) : ℝ :=
  ∑ i : n, ∑ j : n, (Δ i j) ^ 2

/-- Real Euclidean squared norm `∑ i, x_i²`. -/
def realNormSq {n : Type*} [Fintype n] (x : n → ℝ) : ℝ :=
  ∑ i : n, (x i) ^ 2

/-- Cauchy–Schwarz bound for real matrix quadratic forms: `|xᵀ Δ x|² ≤ ‖Δ‖_F² · (‖x‖²)²`. -/
lemma quadForm_sq_le_frobNormSq {n : Type*} [Fintype n] (Δ : Matrix n n ℝ) (x : n → ℝ) :
    (quadForm Δ x) ^ 2 ≤ frobNormSq Δ * (realNormSq x) ^ 2 := by
  unfold quadForm frobNormSq realNormSq
  have h1 : (∑ i : n, ∑ j : n, x i * Δ i j * x j) =
      ∑ p : n × n, Δ p.1 p.2 * (x p.1 * x p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h2 : (∑ i : n, ∑ j : n, (Δ i j) ^ 2) = ∑ p : n × n, (Δ p.1 p.2) ^ 2 :=
    (Fintype.sum_prod_type (fun p : n × n => (Δ p.1 p.2) ^ 2)).symm
  have h3 : (∑ i : n, (x i) ^ 2) ^ 2 = ∑ p : n × n, (x p.1 * x p.2) ^ 2 := by
    rw [sq, Finset.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2, h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : n × n => Δ p.1 p.2)
    (fun p : n × n => x p.1 * x p.2)

/-- **Rump SPD Ball-Perturbation Certificate (`arip_ball_solver.c`):**
If `xᵀ A_mid x ≥ c ‖x‖²` (`c > 0`) for all `x` and `‖Δ‖_F² < c²`, then `A_mid + Δ` is
strictly positive definite (`∀ x ≠ 0, 0 < xᵀ (A_mid + Δ) x`). -/
theorem rump_spd_perturbation_cert {n : Type*} [Fintype n]
    (A_mid Δ : Matrix n n ℝ) {c : ℝ} (hc : 0 < c)
    (hMid : ∀ x : n → ℝ, c * realNormSq x ≤ quadForm A_mid x)
    (hRad : frobNormSq Δ < c ^ 2)
    {x : n → ℝ} (hx : x ≠ 0) :
    0 < quadForm (A_mid + Δ) x := by
  have hnx : 0 < realNormSq x := by
    unfold realNormSq
    obtain ⟨i0, hi0⟩ : ∃ i : n, x i ≠ 0 := Function.ne_iff.mp hx
    exact Finset.sum_pos' (fun i _ => sq_nonneg (x i))
      ⟨i0, Finset.mem_univ i0, sq_pos_of_ne_zero hi0⟩
  have hadd : quadForm (A_mid + Δ) x = quadForm A_mid x + quadForm Δ x := by
    unfold quadForm
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hadd]
  have hcs := quadForm_sq_le_frobNormSq Δ x
  have hlt : (quadForm Δ x) ^ 2 < (c * realNormSq x) ^ 2 := by
    have hsq : 0 < (realNormSq x) ^ 2 := sq_pos_of_pos hnx
    calc
      (quadForm Δ x) ^ 2 ≤ frobNormSq Δ * (realNormSq x) ^ 2 := hcs
      _ < c ^ 2 * (realNormSq x) ^ 2 := mul_lt_mul_of_pos_right hRad hsq
      _ = (c * realNormSq x) ^ 2 := by ring
  have hneg : -(c * realNormSq x) < quadForm Δ x := by
    have hcm : 0 < c * realNormSq x := mul_pos hc hnx
    nlinarith [sq_nonneg (quadForm Δ x + c * realNormSq x)]
  linarith [hMid x]

/-- **Exact Rump Cholesky Congruence SPD Certificate (`mball_certify_spd_rump`):**
If `G * R = 1` (so `Rᵀ` is injective) and `E := R * A * Rᵀ - 1` satisfies `‖E‖_F² < 1`,
then `A` is strictly positive definite (`∀ x ≠ 0, 0 < xᵀ A x`)! -/
theorem rump_cholesky_congruence_spd {n : Type*} [Fintype n] [DecidableEq n]
    (A G R : Matrix n n ℝ)
    (hGR : G * R = 1)
    (hE : frobNormSq (R * A * Rᵀ - 1) < 1)
    {x : n → ℝ} (hx : x ≠ 0) :
    0 < quadForm A x := by
  -- Set `y = Gᵀ *ᵥ x`. Since `Rᵀ *ᵥ y = (Rᵀ * Gᵀ) *ᵥ x = (G * R)ᵀ *ᵥ x = x`, `y ≠ 0` and `xᵀ A x = yᵀ (R A Rᵀ) y`!
  set y : n → ℝ := Gᵀ *ᵥ x
  have hRy : Rᵀ *ᵥ y = x := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hGR, Matrix.transpose_one, Matrix.one_mulVec]
  have hy : y ≠ 0 := by
    intro hy0
    apply hx
    rw [← hRy, hy0, Matrix.mulVec_zero]
  have hcong : quadForm (R * A * Rᵀ) y = quadForm A x := by
    have hq_dot : ∀ (M : Matrix n n ℝ) (v : n → ℝ), quadForm M v = dotProduct v (M *ᵥ v) := by
      intro M v
      simp only [quadForm, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hq_dot, hq_dot, ← hRy]
    calc
      dotProduct y ((R * A * Rᵀ) *ᵥ y)
          = dotProduct y (R *ᵥ (A *ᵥ (Rᵀ *ᵥ y))) := by
              rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = dotProduct (y ᵥ* R) (A *ᵥ (Rᵀ *ᵥ y)) := Matrix.dotProduct_mulVec y R _
      _ = dotProduct (Rᵀ *ᵥ y) (A *ᵥ (Rᵀ *ᵥ y)) := by rw [Matrix.mulVec_transpose]
  have hdecomp : R * A * Rᵀ = 1 + (R * A * Rᵀ - 1) := by abel
  rw [← hcong, hdecomp]
  refine rump_spd_perturbation_cert (1 : Matrix n n ℝ) (R * A * Rᵀ - 1) zero_lt_one ?_ (by simpa using hE) hy
  intro v
  unfold quadForm realNormSq
  have h1 : (∑ i : n, ∑ j : n, v i * (1 : Matrix n n ℝ) i j * v j) = ∑ i : n, (v i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hji; simp [Ne.symm hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [h1, one_mul]

/-! ### Part 2: Exact Rump Matrix Inversion Certificate (`rump_theta_inv`) -/

/-- **Rump Matrix-Inversion Injectivity Certificate (`arip_ball_solver.c`):**
In any normed ring `α` (including operator-normed matrices), if `‖1 - R * A‖ < 1`, then `A` is
left-non-zero-divisor: `A * X = 0 → X = 0`. -/
theorem rump_matrix_inv_injective {α : Type*} [NormedRing α] [NormOneClass α]
    (A R X : α) (hTheta : ‖(1 : α) - R * A‖ < 1) (hAX : A * X = 0) :
    X = 0 := by
  by_contra hX
  have hnorm_pos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hXeq : X = (1 - R * A) * X := by
    rw [sub_mul, one_mul, mul_assoc, hAX, mul_zero, sub_zero]
  have hle : ‖X‖ ≤ ‖(1 : α) - R * A‖ * ‖X‖ := by
    conv_lhs => rw [hXeq]
    exact norm_mul_le _ _
  have hlt : ‖(1 : α) - R * A‖ * ‖X‖ < 1 * ‖X‖ := mul_lt_mul_of_pos_right hTheta hnorm_pos
  linarith

/-- **Exact Rump Matrix-Inversion Error Bound (`rump_theta_inv`):**
If `‖1 - R * A‖ ≤ θ < 1` and `A * A_inv = 1`, then `‖A_inv - R‖ ≤ (θ / (1 - θ)) * ‖R‖`! -/
theorem rump_matrix_inv_error_bound {α : Type*} [NormedRing α]
    (A R A_inv : α) {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hTheta : ‖(1 : α) - R * A‖ ≤ θ) (hInv : A * A_inv = 1) :
    ‖A_inv - R‖ ≤ (θ / (1 - θ)) * ‖R‖ := by
  have hid : A_inv - R = (1 - R * A) * A_inv := by
    rw [sub_mul, one_mul, mul_assoc, hInv, mul_one]
  have hstep1 : ‖A_inv - R‖ ≤ θ * ‖A_inv‖ := by
    rw [hid]
    exact le_trans (norm_mul_le _ _) (mul_le_mul_of_nonneg_right hTheta (norm_nonneg _))
  have htri : ‖A_inv‖ ≤ ‖A_inv - R‖ + ‖R‖ := by
    have hsplit : A_inv = (A_inv - R) + R := by abel
    conv_lhs => rw [hsplit]
    exact norm_add_le _ _
  have hstep2 : ‖A_inv - R‖ ≤ θ * (‖A_inv - R‖ + ‖R‖) :=
    le_trans hstep1 (mul_le_mul_of_nonneg_left htri hθ_nn)
  have h1m : 0 < 1 - θ := by linarith
  have hstep3 : (1 - θ) * ‖A_inv - R‖ ≤ θ * ‖R‖ := by linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ h1m]
  linarith

/-! ### Part 3: Infinite-Dimensional Lehmann–Temple Generalized Pencil Lower Bound (`Step 2`) -/

/-- **`Stage 3` & `Step 1.3` — Exact Infinite-Dimensional Lehmann–Temple Lower-Bound Theorem:**
Let `W : E →ₗ[ℝ] E` be a symmetric operator on a real Hilbert space `E` whose spectrum misses
the open interval `(μ₀, τ)` (`∀ z, 0 ≤ ⟨(W - μ₀ I) z, (W - τ I) z⟩`, supplied by Step 1).
For ANY trial state `v ∈ E` with:
  - `A(v) := τ ‖v‖² - ⟨v, W v⟩ > 0` (`A_r = τ G_r - W_r ≻ 0`),
  - `B(v) := ‖(τ I - W) v‖² ≤ γ_hi * A(v)` (`B_r ≤ γ_hi A_r`),
it follows unconditionally that **`τ - γ_hi ≤ μ₀`**!
(Hence certifying `τ - γ_hi > 0` via Rump SPD certifies `μ₀ > 0` on the full infinite-dimensional space.) -/
theorem lehmann_temple_eigenvalue_lower_bound {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : E →ₗ[ℝ] E)
    {μ₀ τ γ_hi : ℝ}
    (hGap : ∀ z : E, 0 ≤ inner ℝ (W z - μ₀ • z) (W z - τ • z))
    (v : E)
    (hA : 0 < τ * ‖v‖ ^ 2 - inner ℝ v (W v))
    (hB : ‖τ • v - W v‖ ^ 2 ≤ γ_hi * (τ * ‖v‖ ^ 2 - inner ℝ v (W v))) :
    τ - γ_hi ≤ μ₀ := by
  have h0 := hGap v
  -- Exact algebraic identity:
  -- `⟨W v - μ₀ v, W v - τ v⟩ = ‖τ v - W v‖² - (τ - μ₀) (τ ‖v‖² - ⟨v, W v⟩)`.
  have hid : inner ℝ (W v - μ₀ • v) (W v - τ • v) =
      ‖τ • v - W v‖ ^ 2 - (τ - μ₀) * (τ * ‖v‖ ^ 2 - inner ℝ v (W v)) := by
    have hnormB : ‖τ • v - W v‖ ^ 2 =
        τ ^ 2 * ‖v‖ ^ 2 - 2 * τ * inner ℝ v (W v) + ‖W v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (W v) v]
      ring
    have hexp : inner ℝ (W v - μ₀ • v) (W v - τ • v) =
        ‖W v‖ ^ 2 - (μ₀ + τ) * inner ℝ v (W v) + μ₀ * τ * ‖v‖ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (W v) v]
      ring
    rw [hnormB, hexp]
    ring
  rw [hid] at h0
  have h1 : (τ - μ₀) * (τ * ‖v‖ ^ 2 - inner ℝ v (W v)) ≤ γ_hi * (τ * ‖v‖ ^ 2 - inner ℝ v (W v)) :=
    le_trans (by linarith) hB
  have h2 : τ - μ₀ ≤ γ_hi := le_of_mul_le_mul_right h1 hA
  linarith

/-! ### Part 4: Mean-Value Theorem Ball Enclosure (`eval_legendre_all_ball` Soundness) -/

/-- **Exact Mean-Value Theorem Ball Enclosure (Soundness of Markov MVT Legendre Evaluation):**
If `f : ℝ → ℝ` has derivative bounded by `|f'(x)| ≤ M` on `[a, b]` (`a ≤ b`), then with
midpoint `m = (a + b) / 2` and half-width `r = (b - a) / 2`, every `t ∈ [a, b]` satisfies
`f m - M * r ≤ f t ∧ f t ≤ f m + M * r`. -/
theorem mvt_ball_enclosure {f f' : ℝ → ℝ} {a b M t : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M)
    (hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hbd : ∀ x ∈ Set.Icc a b, |f' x| ≤ M)
    (ht : t ∈ Set.Icc a b) :
    f ((a + b) / 2) - M * ((b - a) / 2) ≤ f t ∧
      f t ≤ f ((a + b) / 2) + M * ((b - a) / 2) := by
  set m : ℝ := (a + b) / 2
  set r : ℝ := (b - a) / 2
  have hm : m ∈ Set.Icc a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hdist : |t - m| ≤ r := by
    rw [abs_le]
    dsimp only [m, r]
    constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn f (Set.Icc a b) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hcase : ∀ u v : ℝ, u ∈ Set.Icc a b → v ∈ Set.Icc a b → u < v →
      |f v - f u| ≤ M * (v - u) := by
    intro u v hu hv huv
    have hsub : Set.Icc u v ⊆ Set.Icc a b := Set.Icc_subset_Icc hu.1 hv.2
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f f' huv
      (hcont.mono hsub) (fun x hx => hderiv x (hsub (Set.Ioo_subset_Icc_self hx)))
    have hfc : |f' c| ≤ M := hbd c (hsub (Set.Ioo_subset_Icc_self hc))
    have hvu : 0 < v - u := sub_pos.mpr huv
    have heq : f v - f u = f' c * (v - u) := by
      rw [hceq, div_mul_cancel₀ _ hvu.ne']
    rw [heq, abs_mul, abs_of_pos hvu]
    exact mul_le_mul_of_nonneg_right hfc hvu.le
  have hlip : |f t - f m| ≤ M * |t - m| := by
    rcases lt_trichotomy t m with hlt | rfl | hgt
    · have := hcase t m ht hm hlt
      rw [abs_sub_comm, abs_of_neg (sub_neg.mpr hlt)]
      simpa [neg_sub] using this
    · simp
    · have := hcase m t hm ht hgt
      rw [abs_of_pos (sub_pos.mpr hgt)]
      exact this
  have hbound : |f t - f m| ≤ M * r := le_trans hlip (mul_le_mul_of_nonneg_left hdist hM)
  have habs := abs_le.mp hbound
  exact ⟨by linarith, by linarith⟩

/-! ### Part 5: Concrete Zero-Floating-Point Proof of `tailF(0.085) > 5.3722 > c₀` -/

/-- Elementary rational bound on `exp (-17 / 400)` via `Real.exp_bound` (`|e^{-y} - P_3(-y)| ≤ 2e-7`):
`95839 / 100000 ≤ exp (-17 / 400) ∧ exp (-17 / 400) ≤ 958391 / 1000000`. -/
lemma exp_neg_17_400_bounds :
    (95839 : ℝ) / 100000 ≤ Real.exp (-(17 : ℝ) / 400) ∧
      Real.exp (-(17 : ℝ) / 400) ≤ (958391 : ℝ) / 1000000 := by
  have hx : |(-(17 : ℝ) / 400)| ≤ 1 := by norm_num
  have hbd := Real.exp_bound hx (show 0 < 4 by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hbd
  norm_num [Nat.factorial] at hbd
  have habs := abs_le.mp hbd
  constructor <;> linarith

/-- Elementary rational lower bound `3.85 < log 47.06` via `exp (3.85) = (exp (77/200))^10 < 47.06`. -/
lemma log_4706_gt_385 : (385 : ℝ) / 100 < Real.log ((4706 : ℝ) / 100) := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  -- Bound `exp (77/200)` using `Real.exp_bound` with `n = 5` (`|77/200| ≤ 1`):
  have hx : |(77 : ℝ) / 200| ≤ 1 := by norm_num
  have hbd := Real.exp_bound hx (show 0 < 5 by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at hbd
  norm_num [Nat.factorial] at hbd
  have hstep : Real.exp ((77 : ℝ) / 200) < (14697 : ℝ) / 10000 := by
    have := (abs_le.mp hbd).2
    linarith
  have hpow : Real.exp ((385 : ℝ) / 100) = (Real.exp ((77 : ℝ) / 200)) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1; norm_num
  rw [hpow]
  have hpow_lt : (Real.exp ((77 : ℝ) / 200)) ^ 10 < ((14697 : ℝ) / 10000) ^ 10 :=
    pow_lt_pow_left₀ hstep (Real.exp_pos _).le (by decide)
  have hnum : ((14697 : ℝ) / 10000) ^ 10 < (4706 : ℝ) / 100 := by norm_num
  exact lt_trans hpow_lt hnum

/-- Elementary rational lower bound `arctan (95839/100000) > 7636/10000` via MVT from `arctan 1 = π/4`. -/
lemma arctan_095839_gt : (7636 : ℝ) / 10000 < Real.arctan ((95839 : ℝ) / 100000) := by
  set z : ℝ := (95839 : ℝ) / 100000
  have hz1 : z < 1 := by norm_num [z]
  have hcont : ContinuousOn Real.arctan (Set.Icc z 1) := Real.continuous_arctan.continuousOn
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope Real.arctan (fun x => 1 / (1 + x ^ 2)) hz1
    hcont (fun x _ => Real.hasDerivAt_arctan x)
  have hdiff : Real.arctan 1 - Real.arctan z = (1 / (1 + c ^ 2)) * (1 - z) := by
    rw [hceq, div_mul_cancel₀ _ (sub_pos.mpr hz1).ne']
  have hinv_le : 1 / (1 + c ^ 2) ≤ 1 / (1 + z ^ 2) := by
    have hz_pos : 0 < z := by norm_num [z]
    have hc_gt : z < c := hc.1
    have hsq : 1 + z ^ 2 ≤ 1 + c ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le (by positivity) hsq
  have hstep : Real.arctan 1 - Real.arctan z ≤ (1 / (1 + z ^ 2)) * (1 - z) := by
    rw [hdiff]
    exact mul_le_mul_of_nonneg_right hinv_le (sub_pos.mpr hz1).le
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hat1 : Real.arctan 1 = Real.pi / 4 := Real.arctan_one
  have hnum : (1 / (1 + z ^ 2)) * (1 - z) < (217 : ℝ) / 10000 := by norm_num [z]
  linarith

/-- **Concrete Zero-Floating-Point Kernel Certification of `L_wall > 0.085`:**
Proves `5.3722 < tailF (17 / 200)` (`c₀ = ln π - ψ(1/4) ≈ 5.3721834192 < 5.3722`) inside Lean 4
with ZERO external floating-point trust! -/
theorem tailF_concrete_0085_gt : (53722 : ℝ) / 10000 < tailF ((17 : ℝ) / 200) := by
  unfold tailF
  have hhalf : -((17 : ℝ) / 200) / 2 = -(17 : ℝ) / 400 := by norm_num
  rw [hhalf]
  set e : ℝ := Real.exp (-(17 : ℝ) / 400)
  have he := exp_neg_17_400_bounds
  have he_lo : (95839 : ℝ) / 100000 ≤ e := he.1
  have he_hi : e ≤ (958391 : ℝ) / 1000000 := he.2
  have h1me_pos : 0 < 1 - e := by linarith
  have hratio : (4706 : ℝ) / 100 ≤ (1 + e) / (1 - e) := by
    rw [le_div_iff₀ h1me_pos]
    linarith
  have hlog : (385 : ℝ) / 100 < Real.log ((1 + e) / (1 - e)) :=
    lt_of_lt_of_le log_4706_gt_385 (Real.log_le_log (by norm_num) hratio)
  have hat : (7636 : ℝ) / 10000 < Real.arctan e :=
    lt_of_lt_of_le arctan_095839_gt (Real.arctan_strictMono.monotone he_lo)
  linarith

/-- **Concrete Infinite-Dimensional Stage 2 Poincaré Spectral-Gap Theorem on `(0, 0.085]`:**
For EVERY `0 < L ≤ 17/200` (`= 0.085`) and EVERY measurable function `f : ℝ → ℝ` supported on
`[-L, L]`, `5.3722 * ‖f‖²_{L²((-L, L))} ≤ continuumEnergy f` — certifying `Z_L > 1` on
infinite-dimensional `L²((-L, L))` with a concrete numerical floor strictly above `c₀ ≈ 5.3721834`! -/
theorem stage2_concrete_poincare_gap_0085 {L : ℝ} (hL : 0 < L) (hLe : L ≤ (17 : ℝ) / 200)
    (f : ℝ → ℝ) (hmeas : Measurable f) (hsupp : ∀ u, L < |u| → f u = 0) :
    ENNReal.ofReal ((53722 : ℝ) / 10000) *
        (∫⁻ u in Set.Ioo (-L) L, ENNReal.ofReal ((f u) ^ 2)) ≤
      continuumEnergy f := by
  have hge : (53722 : ℝ) / 10000 ≤ tailF L := by
    have h1 : tailF ((17 : ℝ) / 200) ≤ tailF L := by
      rcases eq_or_lt_of_le hLe with rfl | hlt
      · exact le_rfl
      · exact (tailF_strictAntiOn (Set.mem_Ioi.mpr hL)
          (Set.mem_Ioi.mpr (by norm_num : (0 : ℝ) < 17 / 200)) hlt).le
    linarith [tailF_concrete_0085_gt]
  refine le_trans ?_ (continuum_tension_center_floor_L2 hL f hmeas hsupp)
  gcongr

end GenesisRiemann.WaveDRumpBridge
