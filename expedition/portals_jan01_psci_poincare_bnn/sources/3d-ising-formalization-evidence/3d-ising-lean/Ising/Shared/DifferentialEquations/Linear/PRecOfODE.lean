import Ising.Shared.DifferentialEquations.Linear.PRecBasic
import Ising.Shared.Foundations.PressureSeries

/-!
# From a linear differential equation to a polynomial recurrence

If a formal power series `f = ∑ f_n y^n` over a field is annihilated by a non-zero linear
differential operator `∑_i a_i(y) (d/dy)^i` with polynomial coefficients, then its coefficient
sequence is P-recursive: extracting the coefficient of `y^{m + J}` gives
`∑_t P_t(m) f_{m + t} = 0` with
`P_t = ∑_{i, j : J - j + i = t} a_{i,j} (X + J - j + 1)(X + J - j + 2) ⋯ (X + J - j + i)`,
and some `P_t` is non-zero because the summands for distinct `i` have distinct degrees.
The last statement connects this with the library's predicate `IsDFinite` over `ℂ`.
-/

noncomputable section

open scoped Polynomial PowerSeries

namespace Ising3D

variable {K : Type*} [Field K]

/-- The coefficient of `X^(m + J)` in the product of a polynomial `c` of degree at most `J` with
a power series `g` is `∑_{j ≤ J} c_j g_{m + J - j}`. -/
theorem prec_ode_coeff_mul (c : K[X]) (g : K⟦X⟧) (J m : ℕ) (hc : c.natDegree ≤ J) :
    PowerSeries.coeff (m + J) ((c : K⟦X⟧) * g) =
      ∑ j ∈ Finset.range (J + 1), c.coeff j * PowerSeries.coeff (m + J - j) g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [Polynomial.coeff_coe]
  symm
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j _ hj ↦ ?_)
  · simp only [Finset.mem_range] at hj ⊢
    omega
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, zero_mul]
    simp only [Finset.mem_range] at hj
    omega

/-- The shifted rising factorial polynomial `(X + r)(X + r + 1) ⋯ (X + r + i - 1)`. -/
def prec_ode_shift (K : Type*) [Field K] (i r : ℕ) : K[X] :=
  (ascPochhammer K i).comp (Polynomial.X + Polynomial.C (r : K))

/-- The value of the shifted rising factorial polynomial at a natural number `m` is the rising
factorial `(m + r)(m + r + 1) ⋯ (m + r + i - 1)`. -/
theorem prec_ode_shift_eval (i r m : ℕ) :
    (prec_ode_shift K i r).eval (m : K) = ((m + r).ascFactorial i : K) := by
  rw [prec_ode_shift, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, ← Nat.cast_add, ascPochhammer_nat_eq_natCast_ascFactorial]

/-- The shifted rising factorial polynomial with `i` factors has degree `i`. -/
theorem prec_ode_shift_natDegree (i r : ℕ) : (prec_ode_shift K i r).natDegree = i := by
  rw [prec_ode_shift, Polynomial.natDegree_comp, ascPochhammer_natDegree,
    Polynomial.natDegree_X_add_C, mul_one]

/-- The shifted rising factorial polynomial with `i` factors has `X^i`-coefficient `1`. -/
theorem prec_ode_shift_coeff (i r : ℕ) : (prec_ode_shift K i r).coeff i = 1 := by
  have h : (prec_ode_shift K i r).Monic := (monic_ascPochhammer K i).comp_X_add_C _
  simpa [prec_ode_shift_natDegree] using h.coeff_natDegree

/-- The coefficient polynomial `P_t = ∑_{i, j ≤ J : J - j + i = t} a_{i,j} (X + J - j + 1) ⋯
(X + J - j + i)` of the recurrence attached to the differential operator `∑_i a_i(y) (d/dy)^i`,
where `J` bounds the degrees of the `a_i`. -/
def prec_ode_poly (a : ℕ →₀ K[X]) (J t : ℕ) : K[X] :=
  ∑ i ∈ a.support, ∑ j ∈ Finset.range (J + 1),
    if J - j + i = t then Polynomial.C ((a i).coeff j) * prec_ode_shift K i (J - j + 1) else 0

/-- **The recurrence.** If `f` is annihilated by `∑_i a_i(y) (d/dy)^i`, all `a_i` have degree at
most `J` and `d` bounds `J + i` on the support of `a`, then `∑_{t ≤ d} P_t(m) f_{m + t} = 0` for
all `m`. -/
theorem prec_ode_rec (f : K⟦X⟧) (a : ℕ →₀ K[X]) (J d : ℕ)
    (hJ : ∀ i ∈ a.support, (a i).natDegree ≤ J) (hd : ∀ i ∈ a.support, J + i ≤ d)
    (h : (a.sum fun i c ↦ (c : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[i] f) = 0)
    (m : ℕ) :
    ∑ t ∈ Finset.range (d + 1),
      (prec_ode_poly a J t).eval (m : K) * PowerSeries.coeff (m + t) f = 0 := by
  have h0 := congrArg (PowerSeries.coeff (m + J)) h
  rw [Finsupp.sum, map_sum, map_zero] at h0
  rw [← h0]
  simp only [prec_ode_poly, Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [prec_ode_coeff_mul _ _ J m (hJ i hi), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [Finset.sum_eq_single (J - j + i)]
  · rw [PowerSeries.coeff_iterate_derivative]
    simp only [↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, prec_ode_shift_eval]
    have e1 : m + (J - j + 1) = m + J - j + 1 := by omega
    have e2 : m + (J - j + i) = m + J - j + i := by omega
    rw [e1, e2, mul_assoc]
  · intro t _ ht
    simp only [Ne.symm ht, ↓reduceIte, Polynomial.eval_zero, zero_mul]
  · intro hn
    have := hd i hi
    exact absurd (Finset.mem_range.mpr (by omega)) hn

/-- **Non-vanishing.** If `i₀` is the largest index of the support of `a` and `j₀ ≤ J`, then the
`X^{i₀}`-coefficient of `P_{J - j₀ + i₀}` is the coefficient `a_{i₀,j₀}`. -/
theorem prec_ode_poly_coeff (a : ℕ →₀ K[X]) (J i₀ j₀ : ℕ) (hmem : i₀ ∈ a.support)
    (hi₀ : ∀ i ∈ a.support, i ≤ i₀) (hj₀ : j₀ ≤ J) :
    (prec_ode_poly a J (J - j₀ + i₀)).coeff i₀ = (a i₀).coeff j₀ := by
  simp only [prec_ode_poly, Polynomial.finsetSum_coeff]
  rw [Finset.sum_eq_single i₀]
  · rw [Finset.sum_eq_single j₀]
    · simp only [↓reduceIte, Polynomial.coeff_C_mul, prec_ode_shift_coeff, mul_one]
    · intro j hj hne
      have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne' : ¬ J - j + i₀ = J - j₀ + i₀ := by omega
      simp only [hne', ↓reduceIte, Polynomial.coeff_zero]
    · intro hn
      exact absurd (Finset.mem_range.mpr (by omega)) hn
  · intro i hi hne
    have hlt : i < i₀ := lt_of_le_of_ne (hi₀ i hi) hne
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs
    · have hdeg : (prec_ode_shift K i (J - j + 1)).natDegree < i₀ := by
        rw [prec_ode_shift_natDegree]
        exact hlt
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, mul_zero]
    · exact Polynomial.coeff_zero _
  · intro hn
    exact absurd hmem hn

/-- **ODE → recurrence.** A power series annihilated by a non-zero differential operator
`∑_i a_i(y) (d/dy)^i` with polynomial coefficients has a P-recursive coefficient sequence. -/
theorem isPRecursive_of_ode (f : K⟦X⟧) (a : ℕ →₀ K[X]) (ha : a ≠ 0)
    (h : (a.sum fun i c ↦ (c : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[i] f) = 0) :
    IsPRecursive fun n ↦ PowerSeries.coeff n f := by
  have hne : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr ha
  have hJ : ∀ i ∈ a.support, (a i).natDegree ≤ a.support.sup fun i ↦ (a i).natDegree :=
    fun i hi ↦ Finset.le_sup (f := fun i ↦ (a i).natDegree) hi
  have hI : ∀ i ∈ a.support, i ≤ a.support.max' hne := fun i hi ↦ Finset.le_max' _ i hi
  have hmem : a.support.max' hne ∈ a.support := Finset.max'_mem _ _
  generalize a.support.sup (fun i ↦ (a i).natDegree) = J at hJ
  generalize a.support.max' hne = i₀ at hI hmem
  have hj₀ : (a i₀).natDegree ≤ J := hJ i₀ hmem
  refine ⟨J + i₀, fun t ↦ prec_ode_poly a J t, fun hc ↦ ?_, fun m ↦ ?_⟩
  · have ht : J - (a i₀).natDegree + i₀ < J + i₀ + 1 := by omega
    have h1 := prec_ode_poly_coeff a J i₀ (a i₀).natDegree hmem hI hj₀
    have h2 : prec_ode_poly a J (J - (a i₀).natDegree + i₀) = 0 :=
      congrFun hc ⟨J - (a i₀).natDegree + i₀, ht⟩
    rw [h2, Polynomial.coeff_zero] at h1
    exact Polynomial.leadingCoeff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem) h1.symm
  · rw [Fin.sum_univ_eq_sum_range
      (fun t ↦ (prec_ode_poly a J t).eval (m : K) * PowerSeries.coeff (m + t) f) (J + i₀ + 1)]
    exact prec_ode_rec f a J (J + i₀) hJ (fun i hi ↦ Nat.add_le_add_left (hI i hi) J) h m

/-- The coefficient sequence of a D-finite power series over `ℂ` (in the sense of
`Ising3D.IsDFinite`) is P-recursive. -/
theorem isPRecursive_of_isDFinite (G : ℂ⟦X⟧) (h : IsDFinite G) :
    IsPRecursive fun n ↦ PowerSeries.coeff n G := by
  obtain ⟨a, ha, h⟩ := h
  refine isPRecursive_of_ode G a ha ?_
  rw [← h]
  refine Finsupp.sum_congr fun i _ ↦ ?_
  rw [Algebra.smul_def]
  rfl

end Ising3D
