import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Trace inequalities for real symmetric matrices

Matrices are handled through an orthogonal diagonalisation.  The one inequality needed is that
`tr(D A^j D B^{n-j})` is at most a weighted average of `tr(D² Aⁿ)` and `tr(D² Bⁿ)`.
-/

namespace RandomCayleyIndependence

open Finset Matrix

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `A = U diag(l) Uᵀ` with `U` orthogonal. -/
structure Diag (U : Matrix V V ℝ) (l : V → ℝ) (A : Matrix V V ℝ) : Prop where
  orth : Uᵀ * U = 1
  eq : A = U * diagonal l * Uᵀ

lemma exists_diag {A : Matrix V V ℝ} (hA : Aᵀ = A) : ∃ U l, Diag U l A := by
  have h : A.IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact hA
  refine ⟨h.eigenvectorUnitary, h.eigenvalues, ?_, ?_⟩
  · have := Unitary.coe_star_mul_self h.eigenvectorUnitary
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  · have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using this

namespace Diag

variable {U W : Matrix V V ℝ} {l m : V → ℝ} {A B D : Matrix V V ℝ}

lemma orth' (h : Diag U l A) : U * Uᵀ = 1 := mul_eq_one_comm.1 h.orth

lemma pow (h : Diag U l A) (k : ℕ) : Diag U (fun i => l i ^ k) (A ^ k) := by
  refine ⟨h.orth, ?_⟩
  induction k with
  | zero => simp [h.orth']
  | succ k ih =>
    rw [pow_succ, ih]
    conv_lhs => rw [h.eq]
    have e : diagonal (fun i => l i ^ (k + 1)) = diagonal (fun i => l i ^ k) * diagonal l := by
      rw [diagonal_mul_diagonal]; simp [pow_succ]
    rw [e]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, h.orth, Matrix.one_mul]

lemma symm (h : Diag U l A) : Aᵀ = A := by
  rw [h.eq, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose,
    Matrix.mul_assoc]

/-- The matrix of `D` in two eigenbases. -/
def coef (U D W : Matrix V V ℝ) : Matrix V V ℝ := Uᵀ * D * W

lemma trace_mul (h : Diag U l A) (D : Matrix V V ℝ) :
    trace (D * A) = ∑ i, coef U D U i i * l i := by
  rw [h.eq]
  have e : trace (D * (U * diagonal l * Uᵀ)) = trace (coef U D U * diagonal l) := by
    unfold coef
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  rw [e]
  exact sum_congr rfl fun i _ => by rw [diag_apply, mul_diagonal]

lemma trace_eq (h : Diag U l A) : trace A = ∑ i, l i := by
  have := h.trace_mul (1 : Matrix V V ℝ)
  rw [Matrix.one_mul] at this
  rw [this]
  exact sum_congr rfl fun i _ => by simp [coef, h.orth]

/-- The two-basis expansion of `tr(D A D B)`. -/
lemma trace_cross (hA : Diag U l A) (hB : Diag W m B) (hD : Dᵀ = D) :
    trace (D * A * D * B) = ∑ i, ∑ k, coef U D W i k ^ 2 * (l i * m k) := by
  have e : trace (D * A * D * B)
      = trace (diagonal l * coef U D W * diagonal m * (coef U D W)ᵀ) := by
    rw [hA.eq, hB.eq]
    unfold coef
    rw [transpose_mul, transpose_mul, transpose_transpose, hD]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm D]
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [e]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_diagonal, diagonal_mul, transpose_apply]
  ring

end Diag

lemma exchange_scalar {x y : ℝ} {n j : ℕ} (hn : 0 < n) (hj : j ≤ n)
    (h : Even n ∨ (0 ≤ x ∧ 0 ≤ y)) :
    x ^ j * y ^ (n - j) ≤ (j / n : ℝ) * x ^ n + ((n - j : ℕ) / n : ℝ) * y ^ n := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have key : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      a ^ j * b ^ (n - j) ≤ (j / n : ℝ) * a ^ n + ((n - j : ℕ) / n : ℝ) * b ^ n := by
    intro a b ha hb
    have hw : (j / n : ℝ) + ((n - j : ℕ) / n : ℝ) = 1 := by
      rw [← add_div, Nat.cast_sub hj]
      field_simp
      ring
    have := Real.geom_mean_le_arith_mean2_weighted (w₁ := (j / n : ℝ))
      (w₂ := ((n - j : ℕ) / n : ℝ)) (p₁ := a ^ n) (p₂ := b ^ n) (by positivity) (by positivity)
      (by positivity) (by positivity) hw
    have pw : ∀ (c : ℝ), 0 ≤ c → ∀ k : ℕ, (c ^ n) ^ (k / n : ℝ) = c ^ k := by
      intro c hc k
      rw [← Real.rpow_natCast c n, ← Real.rpow_mul hc, ← Real.rpow_natCast c k]
      congr 1
      field_simp
    rwa [pw a ha, pw b hb] at this
  rcases h with h | ⟨hx, hy⟩
  · refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_pow, abs_pow]
    have := key |x| |y| (abs_nonneg _) (abs_nonneg _)
    rwa [h.pow_abs, h.pow_abs] at this
  · exact key x y hx hy

/-- Exchange inequality for `tr(D A^j D B^{n-j})`. -/
lemma trace_exchange {U W : Matrix V V ℝ} {l m : V → ℝ} {A B D : Matrix V V ℝ}
    (hA : Diag U l A) (hB : Diag W m B) (hD : Dᵀ = D) {n j : ℕ} (hn : 0 < n) (hj : j ≤ n)
    (h : Even n ∨ ((∀ i, 0 ≤ l i) ∧ (∀ i, 0 ≤ m i))) :
    trace (D * A ^ j * D * B ^ (n - j))
      ≤ (j / n : ℝ) * trace (D * D * A ^ n) + ((n - j : ℕ) / n : ℝ) * trace (D * D * B ^ n) := by
  have e1 : trace (D * D * A ^ n) = trace (D * A ^ n * D * B ^ 0) := by
    rw [pow_zero, Matrix.mul_one, trace_mul_comm (D * A ^ n), Matrix.mul_assoc]
  have e2 : trace (D * D * B ^ n) = trace (D * A ^ 0 * D * B ^ n) := by
    rw [pow_zero, Matrix.mul_one]
  rw [e1, e2, (hA.pow j).trace_cross (hB.pow (n - j)) hD, (hA.pow n).trace_cross (hB.pow 0) hD,
    (hA.pow 0).trace_cross (hB.pow n) hD, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have hs : Even n ∨ (0 ≤ l i ∧ 0 ≤ m k) := h.imp id fun hh => ⟨hh.1 i, hh.2 k⟩
  have := mul_le_mul_of_nonneg_left (exchange_scalar hn hj hs) (sq_nonneg (Diag.coef U D W i k))
  refine this.trans (le_of_eq ?_)
  simp only [pow_zero, mul_one, one_mul]
  ring

/-- Sum of the exchange inequality over all splittings. -/
lemma sum_trace_exchange {U W : Matrix V V ℝ} {l m : V → ℝ} {A B D : Matrix V V ℝ}
    (hA : Diag U l A) (hB : Diag W m B) (hD : Dᵀ = D) (n : ℕ)
    (h : Even n ∨ ((∀ i, 0 ≤ l i) ∧ (∀ i, 0 ≤ m i))) :
    ∑ j ∈ range (n + 1), trace (D * A ^ j * D * B ^ (n - j))
      ≤ (n + 1) / 2 * (trace (D * D * A ^ n) + trace (D * D * B ^ n)) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    simp only [zero_add, range_one, sum_singleton, Nat.sub_self, pow_zero, Matrix.mul_one,
      Nat.cast_zero]
    linarith
  refine (sum_le_sum fun j hj => trace_exchange hA hB hD hn
    (Nat.lt_succ_iff.1 (mem_range.1 hj)) h).trans (le_of_eq ?_)
  have hsum : ∑ j ∈ range (n + 1), (j : ℝ) / n = (n + 1) / 2 := by
    have := congrArg (Nat.cast (R := ℝ)) (sum_range_id_mul_two (n + 1))
    push_cast at this
    rw [← sum_div, div_eq_div_iff (by positivity) two_ne_zero, this]
  have hsum' : ∑ j ∈ range (n + 1), ((n - j : ℕ) : ℝ) / n = (n + 1) / 2 := by
    rw [← hsum, ← sum_range_reflect (fun j => (j : ℝ) / n) (n + 1)]
    exact sum_congr rfl fun j hj => by
      rw [show n + 1 - 1 - j = n - j by omega]
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, hsum, hsum', mul_add]

/-- The quadratic form of a matrix. -/
def qf (M : Matrix V V ℝ) (x : V → ℝ) : ℝ := x ⬝ᵥ (M *ᵥ x)

lemma qf_sq {M : Matrix V V ℝ} (hM : Mᵀ = M) (x : V → ℝ) :
    qf (M * M) x = (M *ᵥ x) ⬝ᵥ (M *ᵥ x) := by
  unfold qf
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hM]

/-- `tr(M B²) ≤ v tr(B²)` when the quadratic form of `M` is at most `v`. -/
lemma trace_mul_sq_le {M B : Matrix V V ℝ} {v : ℝ} (hB : Bᵀ = B)
    (hM : ∀ x, qf M x ≤ v * (x ⬝ᵥ x)) : trace (M * (B * B)) ≤ v * trace (B * B) := by
  have e : trace (M * (B * B)) = ∑ i, qf M (B i) := by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_assoc]
    unfold qf
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    rw [Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    congr 1
    conv_lhs => rw [← hB]
    rfl
  have e2 : trace (B * B) = ∑ i, B i ⬝ᵥ B i := by
    refine sum_congr rfl fun i _ => ?_
    rw [diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    congr 1
    conv_lhs => rw [← hB]
    rfl
  rw [e, e2, mul_sum]
  exact sum_le_sum fun i _ => hM _

/-- Jensen's inequality for the quadratic form at a unit vector. -/
lemma convex_qf_le {U : Matrix V V ℝ} {l : V → ℝ} {A : Matrix V V ℝ} (hA : Diag U l A)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (hf0 : ∀ x, 0 ≤ f x) {x : V → ℝ}
    (hx : x ⬝ᵥ x = 1) : f (qf A x) ≤ ∑ i, f (l i) := by
  set c : V → ℝ := Uᵀ *ᵥ x with hc
  have hq : qf A x = ∑ i, c i ^ 2 * l i := by
    unfold qf
    conv_lhs => rw [hA.eq]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, ← hc]
    exact sum_congr rfl fun i _ => by rw [mulVec_diagonal]; ring
  have h1 : ∑ i, c i ^ 2 = 1 := by
    have : c ⬝ᵥ c = 1 := by
      conv_lhs => arg 1; rw [hc]
      rw [mulVec_transpose, ← dotProduct_mulVec, hc, mulVec_mulVec, hA.orth', one_mulVec, hx]
    simpa [dotProduct, sq] using this
  rw [hq]
  have := hf.map_sum_le (t := (univ : Finset V)) (w := fun i => c i ^ 2) (p := l)
    (fun i _ => sq_nonneg _) h1 (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at this
  refine this.trans (sum_le_sum fun i _ => ?_)
  have hci : c i ^ 2 ≤ 1 := h1 ▸ single_le_sum (f := fun i => c i ^ 2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  exact (mul_le_mul_of_nonneg_right hci (hf0 _)).trans_eq (one_mul _)

/-! ### The exponential potential -/

open Polynomial in
/-- A polynomial with `p'' ≤ p` on `[0, u]` is dominated by the solution of `p'' = p`. -/
lemma le_cosh_sinh (p : ℝ[X]) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ t ∈ Set.Icc 0 u, (derivative (derivative p)).eval t ≤ p.eval t) :
    p.eval u ≤ p.eval 0 * Real.cosh u + (derivative p).eval 0 * Real.sinh u := by
  set a := p.eval 0
  set b := (derivative p).eval 0
  let f : ℝ → ℝ := fun t => p.eval t - (a * Real.cosh t + b * Real.sinh t)
  let f1 : ℝ → ℝ := fun t => (derivative p).eval t - (a * Real.sinh t + b * Real.cosh t)
  let f2 : ℝ → ℝ := fun t => (derivative (derivative p)).eval t
    - (a * Real.cosh t + b * Real.sinh t)
  have hf : ∀ t, HasDerivAt f (f1 t) t := fun t =>
    (p.hasDerivAt t).sub (((Real.hasDerivAt_cosh t).const_mul a).add
      ((Real.hasDerivAt_sinh t).const_mul b))
  have hf1 : ∀ t, HasDerivAt f1 (f2 t) t := fun t =>
    ((derivative p).hasDerivAt t).sub (((Real.hasDerivAt_sinh t).const_mul a).add
      ((Real.hasDerivAt_cosh t).const_mul b))
  let g : ℝ → ℝ := fun t => (f1 t + f t) * Real.exp (-t)
  have hg : ∀ t, HasDerivAt g ((f2 t - f t) * Real.exp (-t)) t := by
    intro t
    have := ((hf1 t).add (hf t)).mul ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
    refine this.congr_deriv ?_
    simp only [Function.comp_apply, Pi.add_apply]
    ring
  have hg0 : g 0 = 0 := by simp [g, f, f1, a, b]
  have hganti : AntitoneOn g (Set.Icc 0 u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    rw [(hg t).deriv]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ (Real.exp_pos _).le
    have := h t (interior_subset ht)
    simp only [f2, f]
    linarith
  have h1 : ∀ t ∈ Set.Icc 0 u, f1 t + f t ≤ 0 := by
    intro t ht
    have := hganti (Set.left_mem_Icc.2 hu) ht ht.1
    rw [hg0] at this
    exact nonpos_of_mul_nonpos_left this (Real.exp_pos _)
  let k : ℝ → ℝ := fun t => f t * Real.exp t
  have hk : ∀ t, HasDerivAt k ((f1 t + f t) * Real.exp t) t := by
    intro t
    refine ((hf t).mul (Real.hasDerivAt_exp t)).congr_deriv ?_
    ring
  have hkanti : AntitoneOn k (Set.Icc 0 u) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (hk t).continuousAt.continuousWithinAt)
      (fun t _ => (hk t).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    rw [(hk t).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (h1 t (interior_subset ht)) (Real.exp_pos _).le
  have hk0 : k 0 = 0 := by simp [k, f, a]
  have := hkanti (Set.left_mem_Icc.2 hu) (Set.right_mem_Icc.2 hu) hu
  rw [hk0] at this
  have := nonpos_of_mul_nonpos_left this (Real.exp_pos _)
  simp only [f] at this
  linarith

open Polynomial

/-- Entrywise derivative of a polynomial matrix. -/
noncomputable def dM (M : Matrix V V ℝ[X]) : Matrix V V ℝ[X] := M.map derivative

lemma dM_mul (M N : Matrix V V ℝ[X]) : dM (M * N) = dM M * N + M * dM N := by
  ext i j
  simp only [dM, map_apply, Matrix.add_apply, Matrix.mul_apply, derivative_sum, derivative_mul]
  rw [sum_add_distrib]

lemma derivative_trace (M : Matrix V V ℝ[X]) : derivative (trace M) = trace (dM M) := by
  simp [trace, dM]

lemma trace_dM_pow (C P : Matrix V V ℝ[X]) (n : ℕ) :
    trace (C * dM (P ^ n)) = ∑ j ∈ range n, trace (C * P ^ j * dM P * P ^ (n - 1 - j)) := by
  induction n generalizing C with
  | zero =>
    have : dM (1 : Matrix V V ℝ[X]) = 0 := by
      refine Matrix.ext fun i j => ?_
      rw [dM, map_apply, one_apply, Matrix.zero_apply]
      split
      · exact derivative_one
      · exact derivative_zero
    rw [pow_zero, this, Matrix.mul_zero, trace_zero, range_zero, sum_empty]
  | succ n ih =>
    rw [pow_succ', dM_mul, Matrix.mul_add, trace_add, ← Matrix.mul_assoc C P, ih,
      sum_range_succ']
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [show n + 1 - 1 - (j + 1) = n - 1 - j by omega, pow_succ' P j,
        ← Matrix.mul_assoc C P]
    · rw [show n + 1 - 1 - 0 = n by omega, pow_zero, Matrix.mul_one, Matrix.mul_assoc]

/-- The polynomial matrix `Y + tD`. -/
noncomputable def line (Y D : Matrix V V ℝ) : Matrix V V ℝ[X] :=
  Y.map C + (X : ℝ[X]) • D.map C

lemma eval_mapMatrix_line (Y D : Matrix V V ℝ) (t : ℝ) :
    (evalRingHom t).mapMatrix (line Y D) = Y + t • D := by
  ext i j
  simp [line]
  exact mul_comm _ _

lemma eval_mapMatrix_C (D : Matrix V V ℝ) (t : ℝ) :
    (evalRingHom t).mapMatrix (D.map C) = D := by
  ext i j; simp

lemma eval_trace' (M : Matrix V V ℝ[X]) (t : ℝ) :
    (trace M).eval t = trace ((evalRingHom t).mapMatrix M) := by
  simp [trace, eval_finsetSum]

lemma dM_line (Y D : Matrix V V ℝ) : dM (line Y D) = D.map C := by
  ext i j
  simp [line, dM]

lemma derivative_trace_pow (Y D : Matrix V V ℝ) (n : ℕ) :
    derivative (trace (line Y D ^ n)) = n * trace (D.map C * line Y D ^ (n - 1)) := by
  rw [derivative_trace, ← Matrix.one_mul (dM _), trace_dM_pow, dM_line]
  have : ∀ j ∈ range n, trace (1 * line Y D ^ j * D.map C * line Y D ^ (n - 1 - j))
      = trace (D.map C * line Y D ^ (n - 1)) := by
    intro j hj
    have := mem_range.1 hj
    rw [Matrix.one_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, ← pow_add]
    rw [show n - 1 - j + j = n - 1 by omega]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]

lemma derivative_trace_mul_pow (Y D : Matrix V V ℝ) (n : ℕ) :
    derivative (trace (D.map C * line Y D ^ n))
      = ∑ j ∈ range n, trace (D.map C * line Y D ^ j * D.map C * line Y D ^ (n - 1 - j)) := by
  have h0 : dM (D.map (C : ℝ →+* ℝ[X])) = 0 := by
    ext i j; simp [dM]
  rw [derivative_trace, dM_mul, h0, Matrix.zero_mul, zero_add, trace_dM_pow, dM_line]

/-- Truncated exponential series of `tr exp(Y + tD)`. -/
noncomputable def gpoly (Y D : Matrix V V ℝ) (N : ℕ) : ℝ[X] :=
  ∑ n ∈ range N, C ((n.factorial : ℝ)⁻¹) * trace (line Y D ^ n)

lemma eval_gpoly (Y D : Matrix V V ℝ) (N : ℕ) (t : ℝ) :
    (gpoly Y D N).eval t = ∑ n ∈ range N, (n.factorial : ℝ)⁻¹ * trace ((Y + t • D) ^ n) := by
  unfold gpoly
  rw [eval_finsetSum]
  refine sum_congr rfl fun n _ => ?_
  rw [eval_mul, eval_C, eval_trace', map_pow, eval_mapMatrix_line]

lemma fact_inv_succ (n : ℕ) :
    ((n + 1).factorial : ℝ)⁻¹ * ((n + 1 : ℕ) : ℝ) = (n.factorial : ℝ)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
  have : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

lemma derivative_gpoly (Y D : Matrix V V ℝ) (N : ℕ) :
    derivative (gpoly Y D (N + 1))
      = ∑ n ∈ range N, C ((n.factorial : ℝ)⁻¹) * trace (D.map C * line Y D ^ n) := by
  unfold gpoly
  rw [derivative_sum, sum_range_succ']
  have h0 : derivative (C (((0:ℕ).factorial : ℝ)⁻¹) * trace (line Y D ^ 0)) = 0 := by
    rw [derivative_C_mul, derivative_trace_pow]
    simp
  rw [h0, add_zero]
  refine sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul, derivative_trace_pow, Nat.add_sub_cancel, ← C_eq_natCast,
    ← mul_assoc, ← C_mul, fact_inv_succ]

lemma eval_derivative_gpoly (Y D : Matrix V V ℝ) (N : ℕ) (t : ℝ) :
    (derivative (gpoly Y D (N + 1))).eval t
      = ∑ n ∈ range N, (n.factorial : ℝ)⁻¹ * trace (D * (Y + t • D) ^ n) := by
  rw [derivative_gpoly, eval_finsetSum]
  refine sum_congr rfl fun n _ => ?_
  rw [eval_mul, eval_C, eval_trace', map_mul, map_pow, eval_mapMatrix_line, eval_mapMatrix_C]

/-- A nonnegative matrix power has nonnegative trace against `1 - D²`. -/
lemma trace_sq_mul_pow_le {U : Matrix V V ℝ} {l : V → ℝ} {Z D : Matrix V V ℝ}
    (hZ : Diag U l Z) (hl : ∀ i, 0 ≤ l i)
    (hD2 : ∀ x, qf (D * D) x ≤ 1 * (x ⬝ᵥ x)) (m : ℕ) :
    trace (D * D * Z ^ m) ≤ trace (Z ^ m) := by
  have hR : Diag U (fun i => √(l i ^ m)) (U * diagonal (fun i => √(l i ^ m)) * Uᵀ) :=
    ⟨hZ.orth, rfl⟩
  set R := U * diagonal (fun i => √(l i ^ m)) * Uᵀ
  have e : Z ^ m = R * R := by
    have h2 := (hR.pow 2).eq
    rw [← pow_two, h2, (hZ.pow m).eq]
    congr 2
    exact congrArg _ (funext fun i => (Real.sq_sqrt (pow_nonneg (hl i) m)).symm)
  rw [e]
  simpa using trace_mul_sq_le hR.symm hD2

/-- The key one-step bound, for the positive semidefinite shift. -/
lemma sum_exp_line_le {U W : Matrix V V ℝ} {l m : V → ℝ} {Y D : Matrix V V ℝ}
    (hY : Diag U l Y) (hD : Dᵀ = D) (hD2 : ∀ x, qf (D * D) x ≤ 1 * (x ⬝ᵥ x))
    {u : ℝ} (hu : 0 ≤ u) (hW : Diag W m (Y + u • D))
    (hpos : ∀ t ∈ Set.Icc 0 u, ∀ (U' : Matrix V V ℝ) l', Diag U' l' (Y + t • D) → ∀ i, 0 ≤ l' i) :
    ∑ i, Real.exp (m i) ≤ Real.cosh u * ∑ i, Real.exp (l i)
      + Real.sinh u * ∑ i, Diag.coef U D U i i * Real.exp (l i) := by
  have hsymm : ∀ t : ℝ, (Y + t • D)ᵀ = Y + t • D := by
    intro t
    rw [transpose_add, transpose_smul, hY.symm, hD]
  have step : ∀ N, (gpoly Y D (N + 2)).eval u ≤ (gpoly Y D (N + 2)).eval 0 * Real.cosh u
      + (derivative (gpoly Y D (N + 2))).eval 0 * Real.sinh u := by
    intro N
    refine le_cosh_sinh _ hu fun t ht => ?_
    obtain ⟨U', l', h'⟩ := exists_diag (hsymm t)
    have hl' := hpos t ht U' l' h'
    have tr0 : ∀ k, 0 ≤ trace ((Y + t • D) ^ k) := by
      intro k
      rw [(h'.pow k).trace_eq]
      exact sum_nonneg fun i _ => pow_nonneg (hl' i) k
    have e : (derivative (derivative (gpoly Y D (N + 2)))).eval t
        = ∑ n ∈ range (N + 1), (n.factorial : ℝ)⁻¹ *
          ∑ j ∈ range n, trace (D * (Y + t • D) ^ j * D * (Y + t • D) ^ (n - 1 - j)) := by
      rw [derivative_gpoly, derivative_sum, eval_finsetSum]
      refine sum_congr rfl fun n _ => ?_
      rw [derivative_C_mul, derivative_trace_mul_pow, eval_mul, eval_C, eval_finsetSum]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      rw [eval_trace']
      simp only [map_mul, map_pow, eval_mapMatrix_line, eval_mapMatrix_C]
    rw [e, eval_gpoly, sum_range_succ']
    simp only [range_zero, sum_empty, mul_zero, add_zero]
    have le1 : ∀ n ∈ range N, ((n + 1).factorial : ℝ)⁻¹ *
          ∑ j ∈ range (n + 1), trace (D * (Y + t • D) ^ j * D * (Y + t • D) ^ (n + 1 - 1 - j))
        ≤ (n.factorial : ℝ)⁻¹ * trace ((Y + t • D) ^ n) := by
      intro n _
      have h1 := sum_trace_exchange h' h' hD n (Or.inr ⟨hl', hl'⟩)
      have h2 := trace_sq_mul_pow_le h' hl' hD2 n
      simp only [Nat.add_sub_cancel]
      have h3 : ∑ j ∈ range (n + 1), trace (D * (Y + t • D) ^ j * D * (Y + t • D) ^ (n - j))
          ≤ ((n + 1 : ℕ) : ℝ) * trace ((Y + t • D) ^ n) := by
        refine h1.trans ?_
        push_cast
        have : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left h2 this]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
      rw [← mul_assoc, fact_inv_succ]
    refine (sum_le_sum le1).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun k _ _ => mul_nonneg (by positivity) (tr0 k)
  have expsum : ∀ x : ℝ, Filter.Tendsto (fun N => ∑ n ∈ range N, (n.factorial : ℝ)⁻¹ * x ^ n)
      Filter.atTop (nhds (Real.exp x)) := by
    intro x
    have h := (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at h
    refine h.congr fun N => sum_congr rfl fun n _ => ?_
    rw [div_eq_inv_mul]
  have lim : ∀ (U' : Matrix V V ℝ) (l' : V → ℝ) (Z : Matrix V V ℝ), Diag U' l' Z →
      ∀ c : V → ℝ, Filter.Tendsto
        (fun N => ∑ n ∈ range N, (n.factorial : ℝ)⁻¹ * ∑ i, c i * l' i ^ n)
        Filter.atTop (nhds (∑ i, c i * Real.exp (l' i))) := by
    intro U' l' Z _ c
    have : (fun N => ∑ n ∈ range N, (n.factorial : ℝ)⁻¹ * ∑ i, c i * l' i ^ n)
        = fun N => ∑ i, c i * ∑ n ∈ range N, (n.factorial : ℝ)⁻¹ * l' i ^ n := by
      funext N
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun n _ => by ring
    rw [this]
    exact tendsto_finsetSum _ fun i _ => (expsum (l' i)).const_mul (c i)
  have trlim : ∀ (U' : Matrix V V ℝ) (l' : V → ℝ) (Z : Matrix V V ℝ), Diag U' l' Z →
      Filter.Tendsto (fun N => ∑ n ∈ range N, (n.factorial : ℝ)⁻¹ * trace (Z ^ n))
        Filter.atTop (nhds (∑ i, Real.exp (l' i))) := by
    intro U' l' Z h
    have := lim U' l' Z h (fun _ => 1)
    simp only [one_mul] at this
    refine this.congr fun N => sum_congr rfl fun n _ => ?_
    rw [(h.pow n).trace_eq]
  have t1 : Filter.Tendsto (fun N => (gpoly Y D (N + 2)).eval u) Filter.atTop
      (nhds (∑ i, Real.exp (m i))) := by
    simp_rw [eval_gpoly]
    exact (Filter.tendsto_add_atTop_iff_nat 2).2 (trlim W m _ hW)
  have t2 : Filter.Tendsto (fun N => (gpoly Y D (N + 2)).eval 0) Filter.atTop
      (nhds (∑ i, Real.exp (l i))) := by
    simp_rw [eval_gpoly, zero_smul, add_zero]
    exact (Filter.tendsto_add_atTop_iff_nat 2).2 (trlim U l Y hY)
  have t3 : Filter.Tendsto (fun N => (derivative (gpoly Y D (N + 2))).eval 0) Filter.atTop
      (nhds (∑ i, Diag.coef U D U i i * Real.exp (l i))) := by
    have : ∀ N, (derivative (gpoly Y D (N + 2))).eval 0
        = ∑ n ∈ range (N + 1), (n.factorial : ℝ)⁻¹ * ∑ i, Diag.coef U D U i i * l i ^ n := by
      intro N
      rw [eval_derivative_gpoly]
      refine sum_congr rfl fun n _ => ?_
      rw [zero_smul, add_zero, (hY.pow n).trace_mul]
    simp_rw [this]
    exact (Filter.tendsto_add_atTop_iff_nat 1).2 (lim U l Y hY _)
  have := le_of_tendsto_of_tendsto' t1 ((t2.mul_const (Real.cosh u)).add
    (t3.mul_const (Real.sinh u))) step
  linarith

lemma abs_qf_le (M : Matrix V V ℝ) (z : V → ℝ) :
    |qf M z| ≤ (∑ i, ∑ j, |M i j|) * (z ⬝ᵥ z) := by
  unfold qf dotProduct mulVec
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  unfold dotProduct
  rw [mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  rw [show z i * (M i j * z j) = M i j * (z i * z j) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hi : z i * z i ≤ ∑ k, z k * z k :=
    single_le_sum (f := fun k => z k * z k) (fun k _ => mul_self_nonneg _) (mem_univ i)
  have hj : z j * z j ≤ ∑ k, z k * z k :=
    single_le_sum (f := fun k => z k * z k) (fun k _ => mul_self_nonneg _) (mem_univ j)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (z i - z j), sq_nonneg (z i + z j)]

lemma eigen_nonneg {U : Matrix V V ℝ} {l : V → ℝ} {A : Matrix V V ℝ} (hA : Diag U l A)
    (h : ∀ x, 0 ≤ qf A x) (i : V) : 0 ≤ l i := by
  have : qf A (U *ᵥ Pi.single i 1) = l i := by
    unfold qf
    conv_lhs => arg 2; rw [hA.eq]
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hA.orth, Matrix.mul_one,
      ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hA.orth,
      one_mulVec, single_one_dotProduct, mulVec_single_one]
    simp
  rw [← this]; exact h _

/-- `tr exp(X + uD) ≤ cosh u · tr exp X + sinh u · tr(D exp X)`. -/
lemma sum_exp_add_le {U W : Matrix V V ℝ} {l m : V → ℝ} {A D : Matrix V V ℝ}
    (hA : Diag U l A) (hD : Dᵀ = D) (hD2 : ∀ x, qf (D * D) x ≤ 1 * (x ⬝ᵥ x))
    {u : ℝ} (hu : 0 ≤ u) (hW : Diag W m (A + u • D)) :
    ∑ i, Real.exp (m i) ≤ Real.cosh u * ∑ i, Real.exp (l i)
      + Real.sinh u * ∑ i, Diag.coef U D U i i * Real.exp (l i) := by
  set K : ℝ := (∑ i, ∑ j, |A i j|) + u * (∑ i, ∑ j, |D i j|)
  have shift : ∀ (U' : Matrix V V ℝ) (l' : V → ℝ) (Z : Matrix V V ℝ), Diag U' l' Z →
      Diag U' (fun i => l' i + K) (Z + K • 1) := by
    intro U' l' Z h
    refine ⟨h.orth, ?_⟩
    have e : diagonal (fun i => l' i + K) = diagonal l' + K • (1 : Matrix V V ℝ) := by
      rw [smul_one_eq_diagonal, diagonal_add]
    rw [e, Matrix.mul_add, Matrix.add_mul, ← h.eq, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, h.orth']
  have hpos : ∀ t ∈ Set.Icc 0 u, ∀ (U' : Matrix V V ℝ) l',
      Diag U' l' (A + K • 1 + t • D) → ∀ i, 0 ≤ l' i := by
    intro t ht U' l' h i
    refine eigen_nonneg h (fun x => ?_) i
    have e : qf (A + K • 1 + t • D) x = qf A x + K * (x ⬝ᵥ x) + t * qf D x := by
      simp only [qf, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    have a := (abs_le.1 (abs_qf_le A x)).1
    have d := (abs_le.1 (abs_qf_le D x)).1
    have xx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
    have sd : 0 ≤ (∑ i, ∑ j, |D i j|) * (x ⬝ᵥ x) :=
      mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) xx
    have h1 := mul_le_mul_of_nonneg_left d ht.1
    have h2 := mul_le_mul_of_nonneg_right ht.2 sd
    rw [e]
    simp only [K]
    nlinarith
  have hW' : Diag W (fun i => m i + K) (A + K • 1 + u • D) := by
    rw [add_right_comm]; exact shift _ _ _ hW
  have := sum_exp_line_le (shift _ _ _ hA) hD hD2 hu hW' hpos
  have e1 : ∀ f : V → ℝ, ∑ i, Real.exp (f i + K) = Real.exp K * ∑ i, Real.exp (f i) := by
    intro f
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [Real.exp_add, mul_comm]
  have e2 : ∑ i, Diag.coef U D U i i * Real.exp (l i + K)
      = Real.exp K * ∑ i, Diag.coef U D U i i * Real.exp (l i) := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [Real.exp_add]; ring
  rw [e1, e1, e2] at this
  refine le_of_mul_le_mul_left (this.trans_eq ?_) (Real.exp_pos K)
  ring

end RandomCayleyIndependence
