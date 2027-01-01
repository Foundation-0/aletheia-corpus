import Ising.Shared.DifferentialEquations.Linear.PRecBasic
import Ising.Shared.Foundations.PressureSeries

/-!
# From a polynomial recurrence to a linear differential equation

The converse of `isPRecursive_of_ode`: over a field of characteristic `0`, the generating
series `∑ a_n y^n` of a P-recursive sequence is annihilated by a non-zero linear differential
operator `∑_i q_i(y) (d/dy)^i` with polynomial coefficients.

Sketch: with `θ = y d/dy` (which multiplies the coefficient of `y^n` by `n`) and
`w = ∏_{j=1}^{d} (X + j)`, the recurrence `∑_{s ≤ d} c_s(n) a_{n+s} = 0` gives
`∑_s y^{d-s} ĉ_s(θ) f = 0` for `ĉ_s = (w c_s)(X - s)` (the factor `w` kills the finitely many
coefficients where the recurrence would be used at a negative index); `θ`-polynomials are
differential operators with polynomial coefficients, and the operator obtained is non-zero
because it does not kill all monomials `y^m`.
-/

noncomputable section

open scoped Polynomial PowerSeries

namespace Ising3D

variable {K : Type*} [Field K]

/-- `T : K⟦X⟧ → K⟦X⟧` is a *differential operator with polynomial coefficients*: there is a
finitely supported family `q` of polynomials with `T g = ∑_i q_i g^{(i)}` for all `g`. -/
def prec_dop_isOp (T : K⟦X⟧ → K⟦X⟧) : Prop :=
  ∃ q : ℕ →₀ K[X], ∀ g : K⟦X⟧,
    T g = q.sum fun i c ↦ (c : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[i] g

/-- The operator `g ↦ c g^{(i)}` is a differential operator. -/
theorem prec_dop_isOp_single (i : ℕ) (c : K[X]) :
    prec_dop_isOp fun g : K⟦X⟧ ↦ (c : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[i] g := by
  refine ⟨Finsupp.single i c, fun g ↦ ?_⟩
  rw [Finsupp.sum_single_index]
  rw [Polynomial.coe_zero, zero_mul]

/-- The pointwise sum of two differential operators is a differential operator. -/
theorem prec_dop_isOp_add {S T : K⟦X⟧ → K⟦X⟧} (hS : prec_dop_isOp S) (hT : prec_dop_isOp T) :
    prec_dop_isOp fun g ↦ S g + T g := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨q, hq⟩ := hT
  refine ⟨p + q, fun g ↦ ?_⟩
  change S g + T g = _
  rw [hp, hq, Finsupp.sum_add_index']
  · intro i
    rw [Polynomial.coe_zero, zero_mul]
  · intro i b c
    rw [Polynomial.coe_add, add_mul]

/-- A finite pointwise sum of differential operators is a differential operator. -/
theorem prec_dop_isOp_sum {ι : Type*} (s : Finset ι) (T : ι → K⟦X⟧ → K⟦X⟧)
    (h : ∀ i ∈ s, prec_dop_isOp (T i)) : prec_dop_isOp fun g ↦ ∑ i ∈ s, T i g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun g ↦ by simp only [Finset.sum_empty, Finsupp.sum_zero_index]⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact prec_dop_isOp_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Composition on the left with an additive map `L` preserves differential operators as soon
as `g ↦ L (c g^{(i)})` is a differential operator for every polynomial `c` and every `i`. -/
theorem prec_dop_isOp_comp (L : K⟦X⟧ →+ K⟦X⟧)
    (hL : ∀ (i : ℕ) (c : K[X]), prec_dop_isOp fun g : K⟦X⟧ ↦
      L ((c : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[i] g))
    {T : K⟦X⟧ → K⟦X⟧} (hT : prec_dop_isOp T) : prec_dop_isOp fun g ↦ L (T g) := by
  obtain ⟨q, hq⟩ := hT
  have h : (fun g ↦ L (T g)) = fun g ↦ ∑ i ∈ q.support,
      L ((q i : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[i] g) := by
    funext g
    rw [hq, Finsupp.sum, map_sum]
  rw [h]
  exact prec_dop_isOp_sum _ _ fun i _ ↦ hL i (q i)

/-- Multiplying a differential operator on the left by a polynomial gives a differential
operator. -/
theorem prec_dop_isOp_mul (r : K[X]) {T : K⟦X⟧ → K⟦X⟧} (hT : prec_dop_isOp T) :
    prec_dop_isOp fun g ↦ (r : K⟦X⟧) * T g := by
  refine prec_dop_isOp_comp (AddMonoidHom.mulLeft (r : K⟦X⟧)) (fun i c ↦ ?_) hT
  have h : (fun g : K⟦X⟧ ↦ AddMonoidHom.mulLeft (r : K⟦X⟧)
      ((c : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[i] g)) =
      fun g ↦ ((r * c : K[X]) : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[i] g := by
    funext g
    rw [AddMonoidHom.coe_mulLeft, Polynomial.coe_mul, mul_assoc]
  rw [h]
  exact prec_dop_isOp_single i (r * c)

/-- Differentiating a differential operator gives a differential operator (Leibniz rule). -/
theorem prec_dop_isOp_deriv {T : K⟦X⟧ → K⟦X⟧} (hT : prec_dop_isOp T) :
    prec_dop_isOp fun g ↦ PowerSeries.derivative (R := K) (T g) := by
  refine prec_dop_isOp_comp
    ((PowerSeries.derivative (R := K) : K⟦X⟧ →ₗ[K] K⟦X⟧) : K⟦X⟧ →+ K⟦X⟧) (fun i c ↦ ?_) hT
  have h : (fun g : K⟦X⟧ ↦ ((PowerSeries.derivative (R := K) : K⟦X⟧ →ₗ[K] K⟦X⟧) : K⟦X⟧ →+ K⟦X⟧)
      ((c : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[i] g)) =
      fun g ↦ (c : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[i + 1] g +
        ((Polynomial.derivative c : K[X]) : K⟦X⟧) *
          (⇑(PowerSeries.derivative (R := K)))^[i] g := by
    funext g
    rw [Function.iterate_succ_apply', ← PowerSeries.derivative_coe]
    change PowerSeries.derivative (R := K) _ = _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      mul_comm ((⇑(PowerSeries.derivative (R := K)))^[i] g)]
  rw [h]
  exact prec_dop_isOp_add (prec_dop_isOp_single (i + 1) c) (prec_dop_isOp_single i _)

/-- The operator `p(θ)`, `θ = y d/dy`: it multiplies the coefficient of `y^n` by `p(n)`. -/
def prec_dop_theta (p : K[X]) (g : K⟦X⟧) : K⟦X⟧ :=
  PowerSeries.mk fun n ↦ p.eval (n : K) * PowerSeries.coeff n g

/-- `(X p)(θ) = y d/dy ∘ p(θ)`. -/
theorem prec_dop_theta_X_mul (p : K[X]) (g : K⟦X⟧) :
    prec_dop_theta (Polynomial.X * p) g =
      ((Polynomial.X : K[X]) : K⟦X⟧) * PowerSeries.derivative (R := K) (prec_dop_theta p g) := by
  ext n
  cases n with
  | zero => simp [prec_dop_theta]
  | succ n =>
    rw [Polynomial.coe_X, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [prec_dop_theta, PowerSeries.coeff_mk, Polynomial.eval_mul, Polynomial.eval_X,
      Nat.cast_add, Nat.cast_one]
    ring

/-- `p(θ)` is a differential operator with polynomial coefficients. -/
theorem prec_dop_theta_isOp (p : K[X]) : prec_dop_isOp (prec_dop_theta p) := by
  induction p using Polynomial.induction_on with
  | C a =>
    have h : prec_dop_theta (Polynomial.C a) = fun g : K⟦X⟧ ↦
        ((Polynomial.C a : K[X]) : K⟦X⟧) * (⇑(PowerSeries.derivative (R := K)))^[0] g := by
      funext g
      ext n
      simp [prec_dop_theta]
    rw [h]
    exact prec_dop_isOp_single 0 _
  | add p q hp hq =>
    have h : prec_dop_theta (p + q) = fun g ↦ prec_dop_theta p g + prec_dop_theta q g := by
      funext g
      ext n
      simp [prec_dop_theta, add_mul]
    rw [h]
    exact prec_dop_isOp_add hp hq
  | monomial n a ih =>
    have h : prec_dop_theta (Polynomial.C a * Polynomial.X ^ (n + 1)) = fun g ↦
        ((Polynomial.X : K[X]) : K⟦X⟧) * PowerSeries.derivative (R := K)
          (prec_dop_theta (Polynomial.C a * Polynomial.X ^ n) g) := by
      funext g
      have e : Polynomial.C a * Polynomial.X ^ (n + 1) =
          Polynomial.X * (Polynomial.C a * Polynomial.X ^ n) := by ring
      rw [e, prec_dop_theta_X_mul]
    rw [h]
    exact prec_dop_isOp_mul _ (prec_dop_isOp_deriv ih)

/-- The operator `∑_{s ≤ d} y^{d - s} e_s(θ)` attached to a family `e` of polynomials. -/
def prec_dop_op (d : ℕ) (e : Fin (d + 1) → K[X]) (g : K⟦X⟧) : K⟦X⟧ :=
  ∑ s : Fin (d + 1),
    ((Polynomial.X ^ (d - (s : ℕ)) : K[X]) : K⟦X⟧) * prec_dop_theta (e s) g

/-- `∑_{s ≤ d} y^{d - s} e_s(θ)` is a differential operator with polynomial coefficients. -/
theorem prec_dop_op_isOp (d : ℕ) (e : Fin (d + 1) → K[X]) : prec_dop_isOp (prec_dop_op d e) :=
  prec_dop_isOp_sum _ _ fun s _ ↦ prec_dop_isOp_mul _ (prec_dop_theta_isOp (e s))

/-- The coefficient of `y^m` in `∑_{s ≤ d} y^{d - s} e_s(θ) g` is
`∑_{s : d - s ≤ m} e_s(m - (d - s)) g_{m - (d - s)}`. -/
theorem prec_dop_op_coeff (d : ℕ) (e : Fin (d + 1) → K[X]) (g : K⟦X⟧) (m : ℕ) :
    PowerSeries.coeff m (prec_dop_op d e g) = ∑ s : Fin (d + 1),
      if d - (s : ℕ) ≤ m then
        (e s).eval ((m - (d - (s : ℕ)) : ℕ) : K) * PowerSeries.coeff (m - (d - (s : ℕ))) g
      else 0 := by
  simp only [prec_dop_op, map_sum, Polynomial.coe_pow, Polynomial.coe_X,
    PowerSeries.coeff_X_pow_mul', prec_dop_theta, PowerSeries.coeff_mk]

/-- If some `e_{s₀}` is non-zero, the operator `∑_{s ≤ d} y^{d - s} e_s(θ)` does not kill all
monomials: `e_{s₀}(m) ≠ 0` for some natural number `m`, and then the coefficient of
`y^{m + d - s₀}` in the image of `y^m` is `e_{s₀}(m)`. -/
theorem prec_dop_op_ne_zero [CharZero K] (d : ℕ) (e : Fin (d + 1) → K[X]) (s₀ : Fin (d + 1))
    (h : e s₀ ≠ 0) : ∃ g : K⟦X⟧, prec_dop_op d e g ≠ 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (e s₀).eval (m : K) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine h (Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.infinite_range_of_injective Nat.cast_injective).mono ?_))
    rintro _ ⟨m, rfl⟩
    exact hcon m
  refine ⟨(PowerSeries.X : K⟦X⟧) ^ m, fun h0 ↦ hm ?_⟩
  have h1 := congrArg (PowerSeries.coeff (m + (d - (s₀ : ℕ)))) h0
  rw [prec_dop_op_coeff, map_zero, Finset.sum_eq_single s₀] at h1
  · have e1 : m + (d - (s₀ : ℕ)) - (d - (s₀ : ℕ)) = m := by omega
    have e2 : d - (s₀ : ℕ) ≤ m + (d - (s₀ : ℕ)) := by omega
    simpa only [e1, e2, ↓reduceIte, PowerSeries.coeff_X_pow, mul_one] using h1
  · intro s _ hs
    have hs' : (s : ℕ) ≠ (s₀ : ℕ) := fun hv ↦ hs (Fin.ext hv)
    have hsd : (s : ℕ) < d + 1 := s.isLt
    have hsd₀ : (s₀ : ℕ) < d + 1 := s₀.isLt
    split_ifs with hle
    · have e3 : m + (d - (s₀ : ℕ)) - (d - (s : ℕ)) ≠ m := by omega
      rw [PowerSeries.coeff_X_pow]
      simp only [e3, ↓reduceIte, mul_zero]
    · rfl
  · intro hn
    exact absurd (Finset.mem_univ s₀) hn

/-- The polynomial `w = ∏_{j=1}^{d} (X + j)`, which vanishes at `-1, …, -d`. -/
def prec_dop_w (K : Type*) [Field K] (d : ℕ) : K[X] :=
  ∏ j ∈ Finset.range d, (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : K))

/-- The polynomial `w = ∏_{j=1}^{d} (X + j)` is non-zero. -/
theorem prec_dop_w_ne_zero (d : ℕ) : prec_dop_w K d ≠ 0 := by
  rw [prec_dop_w, Finset.prod_ne_zero_iff]
  intro j _
  exact Polynomial.X_add_C_ne_zero _

/-- The polynomial `w = ∏_{j=1}^{d} (X + j)` vanishes at `m - d` for natural numbers `m < d`. -/
theorem prec_dop_w_eval (d m : ℕ) (hm : m < d) : (prec_dop_w K d).eval ((m : K) - d) = 0 := by
  rw [prec_dop_w, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : d - m - 1 < d)) ?_
  have e : d - m - 1 + 1 = d - m := by omega
  rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, e, Nat.cast_sub hm.le]
  ring

/-- **Vanishing.** If `∑_{s ≤ d} c_s(n) a_{n+s} = 0` for all `n`, then the operator
`∑_{s ≤ d} y^{d - s} ĉ_s(θ)` with `ĉ_s = (w c_s)(X - s)` kills the generating series of `a`. -/
theorem prec_dop_op_mk (a : ℕ → K) (d : ℕ) (c : Fin (d + 1) → K[X])
    (h : ∀ n : ℕ, ∑ i : Fin (d + 1), (c i).eval (n : K) * a (n + i) = 0) :
    prec_dop_op d (fun s ↦ (prec_dop_w K d * c s).comp
      (Polynomial.X - Polynomial.C ((s : ℕ) : K))) (PowerSeries.mk a) = 0 := by
  ext m
  rw [prec_dop_op_coeff, map_zero]
  have key : ∀ s : Fin (d + 1), d - (s : ℕ) ≤ m →
      ((prec_dop_w K d * c s).comp (Polynomial.X - Polynomial.C ((s : ℕ) : K))).eval
        ((m - (d - (s : ℕ)) : ℕ) : K) =
      (prec_dop_w K d).eval ((m : K) - d) * (c s).eval ((m : K) - d) := by
    intro s hle
    have hsd : (s : ℕ) ≤ d := Nat.lt_succ_iff.mp s.isLt
    have e : ((m - (d - (s : ℕ)) : ℕ) : K) - ((s : ℕ) : K) = (m : K) - d := by
      rw [Nat.cast_sub hle, Nat.cast_sub hsd]
      ring
    rw [Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, e,
      Polynomial.eval_mul]
  by_cases hm : d ≤ m
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have e : ((n + d : ℕ) : K) - d = n := by
      rw [Nat.cast_add]
      ring
    refine Eq.trans ?_ (congrArg (fun x ↦ (prec_dop_w K d).eval (n : K) * x) (h n)) |>.trans
      (mul_zero _)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hsd : (s : ℕ) ≤ d := Nat.lt_succ_iff.mp s.isLt
    have hle : d - (s : ℕ) ≤ n + d := by omega
    have e2 : n + d - (d - (s : ℕ)) = n + s := by omega
    simp only [hle, ↓reduceIte]
    rw [key s hle, e, e2, PowerSeries.coeff_mk, mul_assoc]
  · refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hle
    · rw [key s hle, prec_dop_w_eval d m (not_le.mp hm), zero_mul, zero_mul]
    · rfl

/-- **Recurrence → ODE.** The generating series of a P-recursive sequence over a field of
characteristic `0` is annihilated by a non-zero differential operator `∑_i q_i(y) (d/dy)^i`
with polynomial coefficients. -/
theorem ode_of_isPRecursive [CharZero K] (a : ℕ → K) (ha : IsPRecursive a) :
    ∃ q : ℕ →₀ K[X], q ≠ 0 ∧
      (q.sum fun i c ↦ (c : K⟦X⟧) *
        (⇑(PowerSeries.derivative (R := K)))^[i] (PowerSeries.mk a)) = 0 := by
  obtain ⟨d, c, hc, h⟩ := ha
  obtain ⟨s₀, hs₀⟩ := Function.ne_iff.mp hc
  obtain ⟨q, hq⟩ := prec_dop_op_isOp d
    fun s ↦ (prec_dop_w K d * c s).comp (Polynomial.X - Polynomial.C ((s : ℕ) : K))
  refine ⟨q, fun hq0 ↦ ?_, ?_⟩
  · obtain ⟨g, hg⟩ := prec_dop_op_ne_zero d
      (fun s ↦ (prec_dop_w K d * c s).comp (Polynomial.X - Polynomial.C ((s : ℕ) : K))) s₀
      (fun h0 ↦ by
        have h1 : (Polynomial.X - Polynomial.C ((s₀ : ℕ) : K)).natDegree ≠ 0 := by
          rw [Polynomial.natDegree_X_sub_C]
          exact one_ne_zero
        rcases mul_eq_zero.mp (prec_comp_eq_zero h1 h0) with h2 | h2
        · exact prec_dop_w_ne_zero d h2
        · exact hs₀ h2)
    apply hg
    rw [hq, hq0, Finsupp.sum_zero_index]
  · rw [← hq]
    exact prec_dop_op_mk a d c h

/-- The generating series of a P-recursive sequence over `ℂ` is D-finite (in the sense of
`Ising3D.IsDFinite`). -/
theorem isDFinite_of_isPRecursive (a : ℕ → ℂ) (ha : IsPRecursive a) :
    IsDFinite (PowerSeries.mk a) := by
  obtain ⟨q, hq, h⟩ := ode_of_isPRecursive a ha
  refine ⟨q, hq, Eq.trans (Finsupp.sum_congr fun i _ ↦ ?_) h⟩
  rw [Algebra.smul_def]
  rfl

end Ising3D
