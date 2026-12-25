import Conjectures.BapatGurvitsStability.Pencil
import Mathlib.Analysis.Convex.DoublyStochasticMatrix
import Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# An exponential stability bound for Bapat's inequality on mixed discriminants

For `n ≥ 2` and positive semidefinite complex `n × n` matrices `A_1, …, A_n` of trace one with
`∑ A_i = I`, let `D` be the coefficient of `z_1 ⋯ z_n` in `det (∑ z_i A_i)`.  The theorem
`exponential_bound` says that `D` is real and

`D ≥ (n! / n^n) exp (∑_i ‖A_i - I / n‖_F² / 50)`.

The diagonal case is `permanent_bound`, for permanents of doubly stochastic matrices.

The proof follows `results/bapat-gurvits-stability/stability.md`: a capacity induction that
eliminates one variable at a time and carries the variance term with bounded constants, followed by
a comparison of the variance terms at the all-ones point and at an arbitrary positive point.  The
ternary determinantal representations used there are replaced by a proof that a sum of a convex
function over the roots of a hyperbolic family is convex (`Majorization`, `Roots`).

* `Line`, `Majorization`, `Stable`, `Roots`: stable forms, their real roots, convexity.
* `Local`, `Elimination`, `Step`: second-order data and the inequality for one elimination.
* `Capacity`: the induction on the number of variables.
* `Compare`, `Pencil`: determinants of positive definite tuples.
-/

namespace BapatGurvitsStability

/-- Complex `n × n` matrices. -/
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The mixed discriminant of `A_1, …, A_n`: the coefficient of `z_1 ⋯ z_n` in
`det (∑ z_i A_i)`. -/
noncomputable def mixed {n : ℕ} (A : Fin n → Mat n) : ℂ :=
  let M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) ℂ) :=
    Matrix.of fun j k => ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C (A i j k)
  M.det.coeff (∑ i : Fin n, Finsupp.single i 1)

/-- The squared Frobenius distance `∑_i ‖A_i - I / n‖_F²`. -/
noncomputable def varianceSum {n : ℕ} (A : Fin n → Mat n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ‖A i j k - (1 : Mat n) j k / (n : ℂ)‖ ^ 2

open scoped ComplexOrder

theorem mixed_eq {n : ℕ} (A : Fin n → Mat n) : mixed A = (pencil A).det.coeff (ones n) := rfl

theorem varianceSum_eq {n : ℕ} (hn : 0 < n) (A : Fin n → Mat n) (hs : ∑ i, A i = 1) :
    varianceSum A = ∑ i, ∑ j, ∑ k, ‖A i j k‖ ^ 2 - 1 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e : ∀ i j k, ‖A i j k - (1 : Mat n) j k / (n : ℂ)‖ ^ 2 =
      ‖A i j k‖ ^ 2 + if j = k then -(2 / n) * (A i j k).re + (1 / (n : ℝ)) ^ 2 else 0 := by
    intro i j k
    by_cases h : j = k
    · subst h
      rw [Matrix.one_apply_eq, ite_eq_left rfl, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      have h1 : (1 : ℂ) / (n : ℂ) = ((1 / n : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    · rw [Matrix.one_apply_ne h, ite_eq_right h, zero_div, sub_zero, add_zero]
  have s1 : ∑ i, ∑ j, (A i j j).re = n := by
    rw [Finset.sum_comm]
    have : ∀ j, ∑ i, (A i j j).re = 1 := by
      intro j
      have := congrFun (congrFun hs j) j
      rw [Matrix.sum_apply, Matrix.one_apply_eq] at this
      simpa using congrArg Complex.re this
    simp [this]
  unfold varianceSum
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.mul_sum, s1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- The segment from `A_i` to `I / n`. -/
noncomputable def perturb {n : ℕ} (A : Fin n → Mat n) (s : ℝ) (i : Fin n) : Mat n :=
  ((1 - s : ℝ) : ℂ) • A i + ((s / n : ℝ) : ℂ) • (1 : Mat n)

theorem continuous_mixed_perturb {n : ℕ} (A : Fin n → Mat n) :
    Continuous fun s : ℝ => mixed (perturb A s) := by
  let P : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (Polynomial ℂ)) :=
    Matrix.of fun j k => ∑ i : Fin n, MvPolynomial.X i * MvPolynomial.C
      ((1 - Polynomial.X) * Polynomial.C (A i j k) +
        Polynomial.X * Polynomial.C ((1 : Mat n) j k / n))
  have h : ∀ s : ℝ, mixed (perturb A s) = (P.det.coeff (ones n)).eval (s : ℂ) := by
    intro s
    have h1 : pencil (perturb A s) =
        (MvPolynomial.map (Polynomial.evalRingHom (s : ℂ))).mapMatrix P := by
      ext1 j k
      simp only [pencil, P, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_sum,
        map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 2
      simp [perturb]
      ring
    rw [mixed_eq, h1, ← RingHom.map_det, MvPolynomial.coeff_map]
    rfl
  simp_rw [h]
  exact (Polynomial.continuous _).comp Complex.continuous_ofReal

/-- **Exponential stability of Bapat's bound.**  For `n ≥ 2` and positive semidefinite `A_i` of
trace one with sum the identity, the mixed discriminant is real and at least
`(n! / n^n) exp (∑ ‖A_i - I / n‖_F² / 50)`. -/
theorem exponential_bound (n : ℕ) (hn : 2 ≤ n)
    (A : Fin n → Mat n) (hp : ∀ i, (A i).PosSemidef)
    (ht : ∀ i, (A i).trace = 1) (hs : ∑ i, A i = 1) :
    (mixed A).im = 0 ∧
      (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp (varianceSum A / 50) ≤ (mixed A).re := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have hn0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hsum : ∀ s : ℝ, ∑ i, perturb A s i = 1 := by
    intro s
    simp only [perturb]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul]
    have : ((1 - s : ℝ) : ℂ) + ((r + 1 : ℕ) : ℂ) * ((s / ((r + 1 : ℕ) : ℝ) : ℝ) : ℂ) = 1 := by
      have h1 : (1 - s) + ((r + 1 : ℕ) : ℝ) * (s / ((r + 1 : ℕ) : ℝ)) = 1 := by field_simp; ring
      exact_mod_cast h1
    rw [this, one_smul]
  have key : ∀ s ∈ Set.Ioo (0 : ℝ) 1, (mixed (perturb A s)).im = 0 ∧
      ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp (varianceSum (perturb A s) / 50) ≤ (mixed (perturb A s)).re := by
    intro s hs'
    have hpd : ∀ i, (perturb A s i).PosDef := fun i => by
      have h1 : (0 : ℝ) ≤ 1 - s := by linarith [hs'.2]
      have h2 : (0 : ℝ) < s / ((r + 1 : ℕ) : ℝ) := div_pos hs'.1 (by positivity)
      exact Matrix.PosDef.posSemidef_add ((hp i).smul (by exact_mod_cast h1))
        (Matrix.PosDef.one.smul (by exact_mod_cast h2))
    have htr : ∀ i, (perturb A s i).trace = 1 := fun i => by
      simp only [perturb]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, ht, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, smul_eq_mul]
      have h1 : (1 - s) * 1 + (s / ((r + 1 : ℕ) : ℝ)) * ((r + 1 : ℕ) : ℝ) = 1 := by
        field_simp; ring
      exact_mod_cast h1
    obtain ⟨a, ha, hb⟩ := posDef_bound (perturb A s) (by omega) hpd htr (hsum s)
    rw [mixed_eq, ha, varianceSum_eq (Nat.succ_pos r) _ (hsum s)]
    exact ⟨Complex.ofReal_im a, by rw [Complex.ofReal_re]; exact hb⟩
  have h0 : perturb A 0 = A := by funext i; simp [perturb]
  have hc := continuous_mixed_perturb A
  have hv : Continuous fun s : ℝ => varianceSum (perturb A s) := by
    unfold varianceSum perturb
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := Ioo_mem_nhdsGT zero_lt_one
  constructor
  · have h1 : Filter.Tendsto (fun s : ℝ => (mixed (perturb A s)).im) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (mixed (perturb A 0)).im) :=
      ((Complex.continuous_im.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [h0] at h1
    refine tendsto_nhds_unique (h1.congr' ?_) tendsto_const_nhds
    filter_upwards [hmem] with s hs' using (key s hs').1
  · have h1 : Filter.Tendsto (fun s : ℝ => (mixed (perturb A s)).re) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (mixed (perturb A 0)).re) :=
      ((Complex.continuous_re.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto (fun s : ℝ => ((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
        Real.exp (varianceSum (perturb A s) / 50)) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (((r + 1).factorial : ℝ) / ((r + 1 : ℕ) : ℝ) ^ (r + 1) *
          Real.exp (varianceSum (perturb A 0) / 50))) :=
      ((continuous_const.mul (Real.continuous_exp.comp (hv.div_const 50))).tendsto 0).mono_left
        nhdsWithin_le_nhds
    rw [h0] at h1 h2
    refine le_of_tendsto_of_tendsto h2 h1 ?_
    filter_upwards [hmem] with s hs' using (key s hs').2

theorem sum_single_eq_ones {n : ℕ} (f : Fin n → Fin n) :
    ∑ j, Finsupp.single (f j) 1 = ones n ↔ Function.Bijective f := by
  constructor
  · intro h
    refine Finite.surjective_iff_bijective.1 fun i => ?_
    by_contra hcon
    have h1 := DFunLike.congr_fun h i
    rw [ones_apply, Finsupp.finsetSum_apply, Finset.sum_eq_zero fun j _ =>
      Finsupp.single_eq_of_ne fun hj => hcon ⟨j, hj.symm⟩] at h1
    exact zero_ne_one h1
  · intro h
    exact (Equiv.ofBijective f h).sum_comp fun i => Finsupp.single i 1

/-- The mixed discriminant of the diagonal matrices with the rows of `A` on the diagonal is the
permanent of `A`. -/
theorem mixed_diagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    mixed (fun i => Matrix.diagonal (A i)) = A.permanent := by
  classical
  have h1 : pencil (fun i => Matrix.diagonal (A i)) =
      Matrix.diagonal fun j => ∑ i, MvPolynomial.X i * MvPolynomial.C (A i j) := by
    ext1 j k
    by_cases h : j = k
    · subst h; simp [pencil]
    · simp [pencil, h]
  have h2 : ∀ f : Fin n → Fin n,
      ∏ j, (MvPolynomial.X (f j) * MvPolynomial.C (A (f j) j) : MvPolynomial (Fin n) ℂ) =
        MvPolynomial.monomial (∑ j, Finsupp.single (f j) 1) (∏ j, A (f j) j) := by
    intro f
    rw [MvPolynomial.monomial_sum_prod]
    exact Finset.prod_congr rfl fun j _ => by
      rw [mul_comm, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  rw [mixed_eq, h1, Matrix.det_diagonal, Finset.prod_univ_sum, MvPolynomial.coeff_sum]
  simp_rw [h2, MvPolynomial.coeff_monomial, sum_single_eq_ones]
  rw [← Finset.sum_filter, Fintype.piFinset_univ, Matrix.permanent]
  symm
  refine Finset.sum_bij (fun σ _ => ⇑σ) (fun σ _ => ?_) (fun a _ b _ h => DFunLike.coe_injective h)
    (fun f hf => ?_) fun _ _ => rfl
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, σ.bijective⟩
  · exact ⟨Equiv.ofBijective f (Finset.mem_filter.1 hf).2, Finset.mem_univ _, rfl⟩

/-- The permanent case: for a doubly stochastic real matrix `A` of order `n ≥ 2`,
`per A ≥ (n! / n^n) exp (∑ (A_{ij} - 1 / n)² / 50)`. -/
theorem permanent_bound (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A ∈ doublyStochastic ℝ (Fin n)) :
    (n.factorial : ℝ) / (n : ℝ) ^ n * Real.exp ((∑ i, ∑ j, (A i j - 1 / n) ^ 2) / 50) ≤
      A.permanent := by
  obtain ⟨h0, hrow, hcol⟩ := mem_doublyStochastic_iff_sum.1 hA
  let B : Matrix (Fin n) (Fin n) ℂ := fun i j => (A i j : ℂ)
  have h := (exponential_bound n hn (fun i => Matrix.diagonal (B i))
    (fun i => Matrix.PosSemidef.diagonal fun j => by
      have := h0 i j
      simp only [B, Pi.zero_apply]
      exact_mod_cast this)
    (fun i => by
      rw [Matrix.trace_diagonal]
      simp only [B]
      exact_mod_cast hrow i)
    (by
      ext j k
      rw [Matrix.sum_apply]
      by_cases hjk : j = k
      · subst hjk
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, B]
        exact_mod_cast hcol j
      · simp [hjk])).2
  have hv : varianceSum (fun i => Matrix.diagonal (B i)) = ∑ i, ∑ j, (A i j - 1 / n) ^ 2 := by
    unfold varianceSum
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single j]
    · beta_reduce
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      have : B i j - 1 / (n : ℂ) = ((A i j - 1 / n : ℝ) : ℂ) := by simp [B]
      rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  have hp : B.permanent = ((A.permanent : ℝ) : ℂ) := by
    simp only [Matrix.permanent, B]; push_cast; rfl
  rwa [hv, mixed_diagonal, hp, Complex.ofReal_re] at h

end BapatGurvitsStability
