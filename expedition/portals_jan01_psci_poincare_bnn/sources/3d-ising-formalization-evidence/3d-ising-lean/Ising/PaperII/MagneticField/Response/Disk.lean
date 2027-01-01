import Ising.PaperII.Arithmetic.FoldedAlgebra.Euler

/-!
# Stage P2H, part 2: thermal evolution and nonvanishing in the open unit polydisk

Section 5.1 of Paper II (`sections/05-zero-field.tex`, lines 25-120); audit entries S5.03, S5.06,
S5.07, with Lemma `lem:disk` stated once as a whole and the conclusion for `Q_V(𝐭, y)` obtained
by the paper's route.

Polynomials in the vertex fugacities `t_i`, `i ∈ σ`, with coefficients in a commutative ring `R`
are elements of `MvPolynomial σ R`.

* `p2H_theta R i = t_i ∂_{t_i}`, the Euler operator `θ_i` over `R`.
* `p2H_edgeOp v i j`, the operator `v^{(θ_i - θ_j)²}`: the `R`-linear map that multiplies the
  monomial `𝐭^m` by `v^{(m_i - m_j)²}`. It is the function `λ ↦ v^λ` of the diagonal operator
  `(θ_i - θ_j)²`: on an eigenvector with eigenvalue `λ` it is the multiplication by `v^λ`
  (`p2H_edgeOp_eigen`), and for real `v > 0` it is the exponential series of
  `(log v) (θ_i - θ_j)²` (`p2H_edgeOp_exp`).
* `p2H_evol E s t v = ∏_{e ∈ E} v_e^{(θ_{s e} - θ_{t e})²}` for a finite family `E` of edges with
  end points `s e`, `t e` and one parameter `v_e` per edge.
* `p2H_Qy L y`: the polynomial `Q_V(𝐭, y)` of (eq:vertex-fugacity) on the torus of side `L` at an
  element `y` of `R` (the image of stage P2C's `p2C_Qmv L`). Bonds are the `3V` pairs `(x, d)`.
-/

open MvPolynomial

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-! ### The operators -/

/-- The Euler operator `θ_i = t_i ∂/∂t_i` on polynomials in the fugacities with coefficients in
`R`. -/
def p2H_theta {σ : Type*} (R : Type*) [CommRing R] (i : σ) : Module.End R (MvPolynomial σ R) :=
  LinearMap.mulLeft R (X i) ∘ₗ (pderiv (R := R) i).toLinearMap

/-- `θ_i P = t_i ∂P/∂t_i`. -/
theorem p2H_theta_apply {σ R : Type*} [CommRing R] (i : σ) (P : MvPolynomial σ R) :
    p2H_theta R i P = X i * pderiv i P := rfl

/-- The diagonal operator that multiplies the monomial `𝐭^m` by `c m`. -/
def p2H_diag {σ R : Type*} [CommRing R] (c : (σ →₀ ℕ) → R) : Module.End R (MvPolynomial σ R) :=
  (basisMonomials σ R).constr R fun m ↦ monomial m (c m)

/-- The operator `v^{(θ_i - θ_j)²}` of one edge `{i, j}`, (eq:thermal-evolution): it multiplies
the monomial `𝐭^m` by `v^{(m_i - m_j)²}`. -/
def p2H_edgeOp {σ R : Type*} [CommRing R] (v : R) (i j : σ) : Module.End R (MvPolynomial σ R) :=
  p2H_diag fun m ↦ v ^ ((m i : ℤ) - m j).natAbs ^ 2

/-- A monomial is an eigenvector of `θ_i`, with eigenvalue its exponent of `t_i`. -/
theorem p2H_theta_monomial {σ R : Type*} [CommRing R] (i : σ) (m : σ →₀ ℕ) (a : R) :
    p2H_theta R i (monomial m a) = (m i : R) • monomial m a := by
  rw [p2H_theta, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  change X i * pderiv i (monomial m a) = _
  rw [X_mul_pderiv_monomial, Nat.cast_smul_eq_nsmul]

/-- The diagonal operator on a monomial. -/
theorem p2H_diag_monomial {σ R : Type*} [CommRing R] (c : (σ →₀ ℕ) → R) (m : σ →₀ ℕ) (a : R) :
    p2H_diag c (monomial m a) = c m • monomial m a := by
  have h1 : (monomial m a : MvPolynomial σ R) = a • basisMonomials σ R m := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  have h2 : p2H_diag c (basisMonomials σ R m) = monomial m (c m) :=
    (basisMonomials σ R).constr_basis R _ m
  rw [h1, map_smul, h2, coe_basisMonomials, smul_monomial, smul_monomial, smul_monomial]
  congr 1
  simp only [smul_eq_mul]
  ring

/-- The coefficients of the image under a diagonal operator. -/
theorem p2H_coeff_diag {σ R : Type*} [CommRing R] (c : (σ →₀ ℕ) → R) (P : MvPolynomial σ R)
    (m : σ →₀ ℕ) : (p2H_diag c P).coeff m = c m * P.coeff m := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial m' a =>
    rw [p2H_diag_monomial, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [mul_zero, mul_zero]
  | add P Q hP hQ => 
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      Finsupp.add_apply, hP, hQ, mul_add]

/-- Diagonal operators commute. -/
theorem p2H_diag_commute {σ R : Type*} [CommRing R] (c c' : (σ →₀ ℕ) → R) :
    Commute (p2H_diag c) (p2H_diag c') := by
  refine LinearMap.ext fun P ↦ MvPolynomial.ext _ _ fun m ↦ ?_
  change (p2H_diag c (p2H_diag c' P)).coeff m = (p2H_diag c' (p2H_diag c P)).coeff m
  rw [p2H_coeff_diag, p2H_coeff_diag, p2H_coeff_diag, p2H_coeff_diag]
  ring

/-- The operator `(θ_i - θ_j)²` is diagonal: it multiplies `𝐭^m` by `(m_i - m_j)²`. -/
theorem p2H_cut_eq_diag {σ R : Type*} [CommRing R] (i j : σ) :
    (p2H_theta R i - p2H_theta R j) ^ 2 = p2H_diag fun m ↦ ((m i : R) - m j) ^ 2 := by
  refine MvPolynomial.linearMap_ext fun m ↦ LinearMap.ext fun a ↦ ?_
  have h : (p2H_theta R i - p2H_theta R j) (monomial m a) =
      ((m i : R) - m j) • monomial m a := by
    rw [LinearMap.sub_apply, p2H_theta_monomial, p2H_theta_monomial, sub_smul]
  change ((p2H_theta R i - p2H_theta R j) ^ 2) (monomial m a) = p2H_diag _ (monomial m a)
  rw [p2H_diag_monomial, pow_two, mul_apply_eq_comp, h, map_smul, h, smul_smul, pow_two]

/-- A power of a diagonal operator. -/
theorem p2H_diag_pow {σ R : Type*} [CommRing R] (c : (σ →₀ ℕ) → R) (k : ℕ) :
    p2H_diag c ^ k = p2H_diag fun m ↦ c m ^ k := by
  refine MvPolynomial.linearMap_ext fun m ↦ LinearMap.ext fun a ↦ ?_
  change (p2H_diag c ^ k) (monomial m a) = p2H_diag _ (monomial m a)
  rw [p2H_diag_monomial]
  induction k with
  | zero => rw [pow_zero, pow_zero, one_smul, one_apply_eq_self]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, p2H_diag_monomial, smul_smul, ← pow_succ]

/-- The exponent `(m_i - m_j)²` as a natural number. -/
theorem p2H_natAbs_sq {R : Type*} [CommRing R] (a b : ℕ) :
    ((((a : ℤ) - b).natAbs ^ 2 : ℕ) : R) = ((a : R) - b) ^ 2 := by
  have h : ((((a : ℤ) - b).natAbs ^ 2 : ℕ) : ℤ) = ((a : ℤ) - b) ^ 2 := by
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]
  have h2 := congrArg (Int.cast : ℤ → R) h
  rw [Int.cast_natCast] at h2
  rw [h2]
  push_cast
  rfl

/-- **`v^{(θ_i - θ_j)²}` is the function `λ ↦ v^λ` of the operator `(θ_i - θ_j)²`**: if
`(θ_i - θ_j)² P = λ P` with `λ ∈ ℕ`, then `v^{(θ_i - θ_j)²} P = v^λ P`. (Coefficients in a domain
of characteristic zero.) -/
theorem p2H_edgeOp_eigen {σ R : Type*} [CommRing R] [IsDomain R] [CharZero R] (v : R) (i j : σ)
    (P : MvPolynomial σ R) (l : ℕ)
    (hP : ((p2H_theta R i - p2H_theta R j) ^ 2) P = (l : R) • P) :
    p2H_edgeOp v i j P = v ^ l • P := by
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  have h := congrArg (fun Q : MvPolynomial σ R ↦ Q.coeff m) hP
  simp only [p2H_cut_eq_diag, p2H_coeff_diag, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul,
    ← p2H_natAbs_sq] at h
  rw [p2H_edgeOp, p2H_coeff_diag, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
    smul_eq_mul]
  by_cases h0 : P.coeff m = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [Nat.cast_injective (mul_right_cancel₀ h0 h)]

/-- **`v^{(θ_i - θ_j)²} = exp((log v) (θ_i - θ_j)²)`** for real `v > 0`: every coefficient of the
image of a polynomial `P` is the sum of the exponential series. -/
theorem p2H_edgeOp_exp {σ : Type*} (v : ℝ) (hv : 0 < v) (i j : σ) (P : MvPolynomial σ ℝ)
    (m : σ →₀ ℕ) :
    HasSum (fun k : ℕ ↦ Real.log v ^ k / (k.factorial : ℝ) *
      ((((p2H_theta ℝ i - p2H_theta ℝ j) ^ 2) ^ k) P).coeff m)
      ((p2H_edgeOp v i j P).coeff m) := by
  have h1 : ∀ k : ℕ, ((((p2H_theta ℝ i - p2H_theta ℝ j) ^ 2) ^ k) P).coeff m =
      (((m i : ℝ) - m j) ^ 2) ^ k * P.coeff m := fun k ↦ by
    rw [p2H_cut_eq_diag, p2H_diag_pow, p2H_coeff_diag]
  have h2 : v ^ ((m i : ℤ) - m j).natAbs ^ 2 =
      Real.exp (Real.log v * ((m i : ℝ) - m j) ^ 2) := by
    rw [Real.exp_mul, Real.exp_log hv, ← p2H_natAbs_sq, Real.rpow_natCast]
  rw [p2H_edgeOp, p2H_coeff_diag, h2]
  have h3 := (NormedSpace.expSeries_div_hasSum_exp
    (Real.log v * ((m i : ℝ) - m j) ^ 2)).mul_right (P.coeff m)
  rw [← Real.exp_eq_exp_ℝ] at h3
  refine h3.congr_fun fun k ↦ ?_
  rw [h1, mul_pow]
  ring

/-- The operators of two edges commute. -/
theorem p2H_edgeOp_commute {σ R : Type*} [CommRing R] (v v' : R) (i j i' j' : σ) :
    Commute (p2H_edgeOp v i j) (p2H_edgeOp v' i' j') :=
  p2H_diag_commute _ _

/-- The evolution operator `∏_{e ∈ E} v_e^{(θ_{s e} - θ_{t e})²}` of a finite family `E` of edges
`{s e, t e}` with parameters `v_e`; the factors commute (`p2H_edgeOp_commute`). -/
def p2H_evol {σ R ι : Type*} [CommRing R] (E : Finset ι) (s t : ι → σ) (v : ι → R) :
    Module.End R (MvPolynomial σ R) :=
  E.noncommProd (fun e ↦ p2H_edgeOp (v e) (s e) (t e))
    fun _ _ _ _ _ ↦ p2H_edgeOp_commute _ _ _ _ _ _

/-- The evolution operator without edges is the identity. -/
theorem p2H_evol_empty {σ R ι : Type*} [CommRing R] (s t : ι → σ) (v : ι → R) :
    p2H_evol (∅ : Finset ι) s t v = 1 :=
  Finset.noncommProd_empty _ _

/-- Adding one edge multiplies the evolution operator by the operator of that edge. -/
theorem p2H_evol_insert {σ R ι : Type*} [CommRing R] [DecidableEq ι] (E : Finset ι) (s t : ι → σ)
    (v : ι → R) (e : ι) (he : e ∉ E) :
    p2H_evol (insert e E) s t v = p2H_edgeOp (v e) (s e) (t e) * p2H_evol E s t v :=
  Finset.noncommProd_insert_of_notMem _ _ _ _ he

/-- The polynomial `Q_V(𝐭, y) = Σ_S y^{3|S| - e(S)} ∏_{i ∈ S} t_i` of (eq:vertex-fugacity) on the
torus of side `L` at an element `y` of a commutative ring `R`: the image of `p2C_Qmv L` under the
substitution of `y` for the variable `none`. -/
def p2H_Qy {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (y : R) : MvPolynomial (InfraSite L) R :=
  aeval (fun o : Option (InfraSite L) ↦ o.elim (C y) X) (p2C_Qmv L)

/-- `Q_V(𝐭, y)` as an explicit sum over the sets `S` of minus spins. -/
theorem p2H_Qy_eq {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (y : R) :
    p2H_Qy L y = ∑ S : Finset (InfraSite L),
      C (y ^ (3 * S.card - (exAH_torusBonds L S).card)) * ∏ i ∈ S, X i := by
  rw [p2H_Qy, p2C_Qmv, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, map_pow, map_prod, aeval_X, C_pow]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ aeval_X _ _

/-! ### Audit S5.03: (eq:thermal-evolution) -/

/-- `∏_{k ∈ S} t_k` is the monomial with exponent vector the indicator of `S`. -/
theorem p2H_prod_X {σ R : Type*} [CommRing R] (S : Finset σ) :
    (∏ k ∈ S, X k : MvPolynomial σ R) = monomial (∑ k ∈ S, Finsupp.single k 1) 1 :=
  (monomial_sum_one S fun k ↦ Finsupp.single k 1).symm

/-- The exponent vector of `∏_{k ∈ S} t_k`. -/
theorem p2H_ind_apply {σ : Type*} [DecidableEq σ] (S : Finset σ) (i : σ) :
    (∑ k ∈ S, Finsupp.single k 1 : σ →₀ ℕ) i = if i ∈ S then 1 else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- The evolution operator multiplies the monomial `𝐭^m` by the product of the edge factors. -/
theorem p2H_evol_monomial {σ R ι : Type*} [CommRing R] (E : Finset ι) (s t : ι → σ) (v : ι → R)
    (m : σ →₀ ℕ) (a : R) :
    p2H_evol E s t v (monomial m a) =
      (∏ e ∈ E, v e ^ ((m (s e) : ℤ) - m (t e)).natAbs ^ 2) • monomial m a := by
  classical
  induction E using Finset.induction_on with
  | empty => rw [p2H_evol_empty, Finset.prod_empty, one_smul, one_apply_eq_self]
  | insert e E he ih =>
    rw [p2H_evol_insert E s t v e he, mul_apply_eq_comp, ih, map_smul,
      p2H_edgeOp, p2H_diag_monomial, smul_smul, Finset.prod_insert he, mul_comm]

/-- **Audit S5.03, the eigenvalues** (`05`, lines 42-47). On `∏_{k ∈ S} t_k` the eigenvalue of
`(θ_i - θ_j)²` is one if exactly one of `i`, `j` lies in `S` and zero otherwise, so the edge
`{i, j}` contributes the factor `v` if it joins opposite spins and the factor one otherwise. -/
theorem p2H_edge_eigenvalue {σ R : Type*} [DecidableEq σ] [CommRing R] (v : R) (i j : σ)
    (S : Finset σ) :
    ((p2H_theta R i - p2H_theta R j) ^ 2) (∏ k ∈ S, X k) =
        (if i ∈ S ↔ j ∈ S then (0 : R) else 1) • ∏ k ∈ S, X k ∧
      p2H_edgeOp v i j (∏ k ∈ S, X k) =
        (if i ∈ S ↔ j ∈ S then (1 : R) else v) • ∏ k ∈ S, X k := by
  rw [p2H_prod_X, p2H_cut_eq_diag, p2H_edgeOp, p2H_diag_monomial, p2H_diag_monomial,
    p2H_ind_apply, p2H_ind_apply]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj]

/-- **Audit S5.03, the product of the edge factors** (`05`, lines 45-47): on the torus, with one
parameter `v` for all bonds, `∏_{k ∈ S} t_k` is multiplied by `v^{|∂S|} = (v²)^{p(S)}`,
`p(S) = 3|S| - e(S)`. -/
theorem p2H_evol_on_set {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (v : R)
    (S : Finset (InfraSite L)) :
    p2H_evol Finset.univ (fun b : InfraSite L × Fin 3 ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2)
        (fun _ ↦ v) (∏ k ∈ S, X k) =
      v ^ ((Finset.univ : Finset (InfraSite L × Fin 3)).filter
        fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card • ∏ k ∈ S, X k ∧
    v ^ ((Finset.univ : Finset (InfraSite L × Fin 3)).filter
        fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card =
      (v ^ 2) ^ (3 * S.card - (exAH_torusBonds L S).card) := by
  have h1 := exAH_cut_card L S
  have h2 := exAH_torusBonds_card_le L S
  constructor
  · rw [p2H_prod_X, p2H_evol_monomial]
    congr 1
    rw [← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [p2H_ind_apply, p2H_ind_apply]
    by_cases hi : b.1 ∈ S <;> by_cases hj : b.1 + infraUnit L b.2 ∈ S <;> simp [hi, hj]
  · rw [← pow_mul]
    congr 1
    omega

/-- **Audit S5.03, (eq:thermal-evolution).** If `y = v²`, then
`Q_V(𝐭, y) = (∏_{{i,j} ∈ E_G} v^{(θ_i - θ_j)²}) ∏_i (1 + t_i)`, over every commutative ring and
for every side `L ≥ 1` (the product runs over the `3V` bonds `(x, d)`). -/
theorem p2H_thermal_evolution {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (v : R) :
    p2H_Qy L (v ^ 2) =
      p2H_evol Finset.univ (fun b : InfraSite L × Fin 3 ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2)
        (fun _ ↦ v) (∏ i : InfraSite L, (1 + X i)) := by
  rw [p2H_Qy_eq, Finset.prod_one_add, Finset.powerset_univ, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [(p2H_evol_on_set L v S).1, (p2H_evol_on_set L v S).2, smul_eq_C_mul]

/-- **(eq:thermal-evolution) at `y = e^{-4K}`, `v = √y = e^{-2K}`.** -/
theorem p2H_thermal_evolution_real (L : ℕ) [NeZero L] (K : ℝ) :
    Real.sqrt (exAE_y K) = Real.exp (-2 * K) ∧
    p2H_Qy L (exAE_y K) =
      p2H_evol Finset.univ (fun b : InfraSite L × Fin 3 ↦ b.1) (fun b ↦ b.1 + infraUnit L b.2)
        (fun _ ↦ Real.exp (-2 * K)) (∏ i : InfraSite L, (1 + X i)) := by
  have h : exAE_y K = Real.exp (-2 * K) ^ 2 := by
    rw [exAE_y, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [h, Real.sqrt_sq (Real.exp_pos _).le]
  · rw [h]
    exact p2H_thermal_evolution L _

/-! ### Audit S5.06: (eq:edge-inequalities) -/

/-- **Audit S5.06, first step** (`05`, lines 79-84). If `A + Ba + Cb + Dab` has no zero with
`|a|, |b| < 1`, then `A ≠ 0`, `A + Ba ≠ 0` for `|a| < 1` and `A + Cb ≠ 0` for `|b| < 1`. -/
theorem p2H_edge_nonzero {A B C D : ℂ}
    (h : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → A + B * a + C * b + D * a * b ≠ 0) :
    A ≠ 0 ∧ (∀ a : ℂ, ‖a‖ < 1 → A + B * a ≠ 0) ∧ ∀ b : ℂ, ‖b‖ < 1 → A + C * b ≠ 0 := by
  refine ⟨?_, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · simpa using h 0 0 (by simp) (by simp)
  · simpa using h a 0 ha (by simp)
  · simpa using h 0 b (by simp) hb

/-- If `α + γ b` has no zero in the open unit disk, then `|γ| ≤ |α|`: "otherwise the linear
polynomial in `b` would vanish at a point with `|b| < 1`". -/
theorem p2H_linear_bound {α γ : ℂ} (h : ∀ b : ℂ, ‖b‖ < 1 → α + γ * b ≠ 0) : ‖γ‖ ≤ ‖α‖ := by
  by_contra hlt
  push Not at hlt
  have hγ : γ ≠ 0 := norm_pos_iff.1 ((norm_nonneg α).trans_lt hlt)
  refine h (-α / γ) ?_ ?_
  · rw [norm_div, norm_neg, div_lt_one (norm_pos_iff.2 hγ)]
    exact hlt
  · field_simp
    ring

/-- Continuity up to the circle: a bound `|γ(a)| ≤ |α(a)|` between two affine functions on the
open disk extends to the closed disk. -/
theorem p2H_closure_bound {A B C D : ℂ}
    (h : ∀ a : ℂ, ‖a‖ < 1 → ‖C + D * a‖ ≤ ‖A + B * a‖) (a : ℂ) (ha : ‖a‖ ≤ 1) :
    ‖C + D * a‖ ≤ ‖A + B * a‖ := by
  have hcl : IsClosed {a : ℂ | ‖C + D * a‖ ≤ ‖A + B * a‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : Metric.ball (0 : ℂ) 1 ⊆ {a : ℂ | ‖C + D * a‖ ≤ ‖A + B * a‖} :=
    fun a ha ↦ h a (by simpa using ha)
  have h1 := hcl.closure_subset_iff.2 hsub
  rw [closure_ball (0 : ℂ) one_ne_zero] at h1
  exact h1 (by simpa using ha)

/-- **Audit S5.06, (eq:edge-inequalities).** If `A + Ba + Cb + Dab` has no zero with
`|a|, |b| < 1`, then `|C + Da| ≤ |A + Ba|` for `|a| ≤ 1` and `|B + Db| ≤ |A + Cb|` for
`|b| ≤ 1`; in particular `|B| ≤ |A|`. -/
theorem p2H_edge_inequalities {A B C D : ℂ}
    (h : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → A + B * a + C * b + D * a * b ≠ 0) :
    (∀ a : ℂ, ‖a‖ ≤ 1 → ‖C + D * a‖ ≤ ‖A + B * a‖) ∧
      (∀ b : ℂ, ‖b‖ ≤ 1 → ‖B + D * b‖ ≤ ‖A + C * b‖) ∧ ‖B‖ ≤ ‖A‖ := by
  have h1 : ∀ a : ℂ, ‖a‖ ≤ 1 → ‖C + D * a‖ ≤ ‖A + B * a‖ :=
    p2H_closure_bound fun a ha ↦ p2H_linear_bound fun b hb ↦ by
      have := h a b ha hb
      rwa [show A + B * a + (C + D * a) * b = A + B * a + C * b + D * a * b by ring]
  have h2 : ∀ b : ℂ, ‖b‖ ≤ 1 → ‖B + D * b‖ ≤ ‖A + C * b‖ :=
    p2H_closure_bound fun b hb ↦ p2H_linear_bound fun a ha ↦ by
      have := h a b ha hb
      rwa [show A + C * b + (B + D * b) * a = A + B * a + C * b + D * a * b by ring]
  refine ⟨h1, h2, ?_⟩
  simpa using h2 0 (by simp)

/-- Expansion of the square of an affine function: `|α + βa|² = |α|² + |β|²|a|² + 2 Re(ᾱ β a)`. -/
theorem p2H_norm_affine_sq (α β a : ℂ) :
    ‖α + β * a‖ ^ 2 = ‖α‖ ^ 2 + ‖β‖ ^ 2 * ‖a‖ ^ 2 + 2 * ((starRingEnd ℂ) α * β * a).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The average over the unit circle removes the linear term:
the average of `c + Re(γ a)` over `|a| = 1` is `c`. -/
theorem p2H_average_linear (c : ℝ) (γ : ℂ) :
    Real.circleAverage (fun a : ℂ ↦ c + (γ * a).re) 0 1 = c := by
  have h1 : ∀ θ : ℝ, (γ * circleMap 0 1 θ).re = γ.re * Real.cos θ - γ.im * Real.sin θ := by
    intro θ
    rw [circleMap, Complex.ofReal_one, one_mul, zero_add, Complex.mul_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have h2 : ∫ θ in (0 : ℝ)..2 * Real.pi, (c + (γ.re * Real.cos θ - γ.im * Real.sin θ)) =
      2 * Real.pi * c := by
    rw [intervalIntegral.integral_add (by simp) (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp
  rw [Real.circleAverage_def]
  simp only [h1]
  rw [h2, smul_eq_mul]
  have := Real.pi_pos
  field_simp

/-- **Audit S5.06, the averages over the unit circles** (`05`, lines 90-94). With
`X = |A|² - |D|²`, `Y = |B|² - |C|²`: averaging `|A + Ba|² - |C + Da|²` over `|a| = 1` gives
`X + Y`, averaging `|A + Cb|² - |B + Db|²` over `|b| = 1` gives `X - Y`. -/
theorem p2H_edge_averages (A B C D : ℂ) :
    Real.circleAverage (fun a : ℂ ↦ ‖A + B * a‖ ^ 2 - ‖C + D * a‖ ^ 2) 0 1 =
        (‖A‖ ^ 2 - ‖D‖ ^ 2) + (‖B‖ ^ 2 - ‖C‖ ^ 2) ∧
      Real.circleAverage (fun b : ℂ ↦ ‖A + C * b‖ ^ 2 - ‖B + D * b‖ ^ 2) 0 1 =
        (‖A‖ ^ 2 - ‖D‖ ^ 2) - (‖B‖ ^ 2 - ‖C‖ ^ 2) := by
  have key : ∀ A B C D : ℂ,
      Real.circleAverage (fun a : ℂ ↦ ‖A + B * a‖ ^ 2 - ‖C + D * a‖ ^ 2) 0 1 =
        (‖A‖ ^ 2 - ‖D‖ ^ 2) + (‖B‖ ^ 2 - ‖C‖ ^ 2) := by
    intro A B C D
    rw [← p2H_average_linear ((‖A‖ ^ 2 - ‖D‖ ^ 2) + (‖B‖ ^ 2 - ‖C‖ ^ 2))
      (2 * ((starRingEnd ℂ) A * B - (starRingEnd ℂ) C * D))]
    refine Real.circleAverage_congr_sphere fun a ha ↦ ?_
    have ha1 : ‖a‖ = 1 := by simpa using ha
    rw [p2H_norm_affine_sq, p2H_norm_affine_sq, ha1,
      show 2 * ((starRingEnd ℂ) A * B - (starRingEnd ℂ) C * D) * a =
        ((2 : ℝ) : ℂ) * ((starRingEnd ℂ) A * B * a - (starRingEnd ℂ) C * D * a) by
          push_cast; ring, Complex.re_ofReal_mul, Complex.sub_re]
    ring
  refine ⟨key A B C D, ?_⟩
  rw [key A C B D]
  ring

/-- **Audit S5.06, `X ≥ |Y|`** (`05`, lines 90-94): under the hypothesis of `lem:disk`,
`|A|² - |D|² ≥ | |B|² - |C|² |`. -/
theorem p2H_edge_XY {A B C D : ℂ}
    (h : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → A + B * a + C * b + D * a * b ≠ 0) :
    |‖B‖ ^ 2 - ‖C‖ ^ 2| ≤ ‖A‖ ^ 2 - ‖D‖ ^ 2 := by
  obtain ⟨h1, h2, -⟩ := p2H_edge_inequalities h
  obtain ⟨h3, h4⟩ := p2H_edge_averages A B C D
  have h5 : 0 ≤ Real.circleAverage (fun a : ℂ ↦ ‖A + B * a‖ ^ 2 - ‖C + D * a‖ ^ 2) 0 1 := by
    refine Real.circleAverage_nonneg_of_nonneg fun a ha ↦ ?_
    have ha1 : ‖a‖ = 1 := by simpa using ha
    exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (h1 a ha1.le) 2)
  have h6 : 0 ≤ Real.circleAverage (fun b : ℂ ↦ ‖A + C * b‖ ^ 2 - ‖B + D * b‖ ^ 2) 0 1 := by
    refine Real.circleAverage_nonneg_of_nonneg fun b hb ↦ ?_
    have hb1 : ‖b‖ = 1 := by simpa using hb
    exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) (h2 b hb1.le) 2)
  rw [h3] at h5
  rw [h4] at h6
  rw [abs_le]
  constructor <;> linarith

/-! ### Audit S5.07: the function `F_v` and the maximum modulus principle -/

/-- The function `F_v(a) = |A + vBa|² - |vC + Da|²` of the proof of `lem:disk`. -/
def p2H_F (A B C D : ℂ) (v : ℝ) (a : ℂ) : ℝ :=
  ‖A + v * B * a‖ ^ 2 - ‖v * C + D * a‖ ^ 2

/-- **Audit S5.07, the three expressions of `F_v`** (`05`, lines 96-103). On `|a| = 1`, with
`X = |A|² - |D|²`, `Y = |B|² - |C|²`:
`F_v(a) = X + v²Y + 2v Re[(Ā B - C̄ D) a] = v F_1(a) + (1 - v)(X - vY)`. -/
theorem p2H_F_eq (A B C D : ℂ) (v : ℝ) (a : ℂ) (ha : ‖a‖ = 1) :
    p2H_F A B C D v a = (‖A‖ ^ 2 - ‖D‖ ^ 2) + v ^ 2 * (‖B‖ ^ 2 - ‖C‖ ^ 2) +
        2 * v * (((starRingEnd ℂ) A * B - (starRingEnd ℂ) C * D) * a).re ∧
      p2H_F A B C D v a = v * p2H_F A B C D 1 a +
        (1 - v) * ((‖A‖ ^ 2 - ‖D‖ ^ 2) - v * (‖B‖ ^ 2 - ‖C‖ ^ 2)) := by
  have key : ∀ v : ℝ, p2H_F A B C D v a = (‖A‖ ^ 2 - ‖D‖ ^ 2) + v ^ 2 * (‖B‖ ^ 2 - ‖C‖ ^ 2) +
      2 * v * (((starRingEnd ℂ) A * B - (starRingEnd ℂ) C * D) * a).re := by
    intro v
    rw [p2H_F, p2H_norm_affine_sq, p2H_norm_affine_sq, ha, norm_mul, norm_mul, Complex.norm_real,
      mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, map_mul, Complex.conj_ofReal,
      show (starRingEnd ℂ) A * (v * B) * a = (v : ℂ) * ((starRingEnd ℂ) A * B * a) by ring,
      show (v : ℂ) * (starRingEnd ℂ) C * D * a = (v : ℂ) * ((starRingEnd ℂ) C * D * a) by ring,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, sub_mul, Complex.sub_re]
    ring
  refine ⟨key v, ?_⟩
  rw [key v, key 1]
  ring

/-- **Audit S5.07, positivity** (`05`, lines 104-105): under the hypothesis of `lem:disk`, for
`0 < v ≤ 1` and `|a| = 1`, `F_1(a) ≥ 0`, `X - vY ≥ 0`, hence `F_v(a) ≥ 0`. -/
theorem p2H_F_nonneg {A B C D : ℂ}
    (h : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → A + B * a + C * b + D * a * b ≠ 0)
    (v : ℝ) (hv0 : 0 < v) (hv1 : v ≤ 1) (a : ℂ) (ha : ‖a‖ = 1) :
    0 ≤ p2H_F A B C D 1 a ∧ 0 ≤ (‖A‖ ^ 2 - ‖D‖ ^ 2) - v * (‖B‖ ^ 2 - ‖C‖ ^ 2) ∧
      0 ≤ p2H_F A B C D v a := by
  have hF1 : 0 ≤ p2H_F A B C D 1 a := by
    have h1 := (p2H_edge_inequalities h).1 a ha.le
    rw [p2H_F, Complex.ofReal_one, one_mul, one_mul]
    exact sub_nonneg.2 (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  have hXY := abs_le.1 (p2H_edge_XY h)
  have hX : 0 ≤ (‖A‖ ^ 2 - ‖D‖ ^ 2) - v * (‖B‖ ^ 2 - ‖C‖ ^ 2) := by
    rcases le_total 0 (‖B‖ ^ 2 - ‖C‖ ^ 2) with hY | hY
    · nlinarith [hXY.2]
    · nlinarith [hXY.1]
  refine ⟨hF1, hX, ?_⟩
  rw [(p2H_F_eq A B C D v a ha).2]
  exact add_nonneg (mul_nonneg hv0.le hF1) (mul_nonneg (by linarith) hX)

/-- **Audit S5.07, the maximum modulus principle** (`05`, lines 105-112): under the hypothesis of
`lem:disk`, for `0 < v < 1`, `|vB| < |A|`, the denominator `A + vBa` has no zero in the closed
disk, and `|(vC + Da)/(A + vBa)| ≤ 1` for `|a| ≤ 1`. -/
theorem p2H_max_modulus {A B C D : ℂ}
    (h : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → A + B * a + C * b + D * a * b ≠ 0)
    (v : ℝ) (hv0 : 0 < v) (hv1 : v < 1) :
    ‖(v : ℂ) * B‖ < ‖A‖ ∧ ∀ a : ℂ, ‖a‖ ≤ 1 →
      A + v * B * a ≠ 0 ∧ ‖(v * C + D * a) / (A + v * B * a)‖ ≤ 1 := by
  have hA : 0 < ‖A‖ := norm_pos_iff.2 (p2H_edge_nonzero h).1
  have hBA := (p2H_edge_inequalities h).2.2
  have hvB : ‖(v : ℂ) * B‖ < ‖A‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv0]
    calc v * ‖B‖ ≤ v * ‖A‖ := mul_le_mul_of_nonneg_left hBA hv0.le
      _ < 1 * ‖A‖ := mul_lt_mul_of_pos_right hv1 hA
      _ = ‖A‖ := one_mul _
  have hden : ∀ a : ℂ, ‖a‖ ≤ 1 → A + v * B * a ≠ 0 := by
    intro a ha h0
    have h1 : ‖A‖ = ‖(v : ℂ) * B * a‖ := by
      rw [← norm_neg ((v : ℂ) * B * a)]
      congr 1
      linear_combination h0
    rw [norm_mul] at h1
    have h2 : ‖(v : ℂ) * B‖ * ‖a‖ ≤ ‖(v : ℂ) * B‖ := mul_le_of_le_one_right (norm_nonneg _) ha
    linarith
  refine ⟨hvB, fun a ha ↦ ⟨hden a ha, ?_⟩⟩
  have hd : DiffContOnCl ℂ (fun a : ℂ ↦ (v * C + D * a) / (A + v * B * a)) (Metric.ball 0 1) := by
    refine DifferentiableOn.diffContOnCl fun x hx ↦ ?_
    rw [closure_ball (0 : ℂ) one_ne_zero] at hx
    have hx1 : ‖x‖ ≤ 1 := by simpa using hx
    have h1 : DifferentiableAt ℂ (fun a : ℂ ↦ v * C + D * a) x := by fun_prop
    have h2 : DifferentiableAt ℂ (fun a : ℂ ↦ A + v * B * a) x := by fun_prop
    exact (h1.div h2 (hden x hx1)).differentiableWithinAt
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd (fun x hx ↦ ?_)
    (z := a) ?_
  · rw [frontier_ball (0 : ℂ) one_ne_zero] at hx
    have hx1 : ‖x‖ = 1 := by simpa using hx
    have hF := (p2H_F_nonneg h v hv0 hv1.le x hx1).2.2
    rw [p2H_F, sub_nonneg] at hF
    rw [norm_div, div_le_one (norm_pos_iff.2 (hden x hx1.le))]
    exact le_of_sq_le_sq hF (norm_nonneg _)
  · rw [closure_ball (0 : ℂ) one_ne_zero]
    simpa using ha

/-- **Audit S5.07, the conclusion** (`05`, lines 112-115): if `A + Ba + Cb + Dab` has no zero
with `|a|, |b| < 1`, then for `0 < v ≤ 1` neither has `A + vBa + vCb + Dab`. Proved along the
paper's argument. -/
theorem p2H_edge_step {A B C D : ℂ}
    (h : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → A + B * a + C * b + D * a * b ≠ 0)
    (v : ℝ) (hv0 : 0 < v) (hv1 : v ≤ 1) (a b : ℂ) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    A + v * B * a + v * C * b + D * a * b ≠ 0 := by
  rcases eq_or_lt_of_le hv1 with rfl | hv1
  · simpa using h a b ha hb
  obtain ⟨-, h1⟩ := p2H_max_modulus h v hv0 hv1
  obtain ⟨h2, h3⟩ := h1 a ha.le
  intro h0
  have h4 : (v * C + D * a) / (A + v * B * a) * b = -1 := by
    rw [div_mul_eq_mul_div, div_eq_iff h2]
    linear_combination h0
  have h5 : ‖(v * C + D * a) / (A + v * B * a) * b‖ < 1 := by
    rw [norm_mul]
    calc _ ≤ 1 * ‖b‖ := mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  rw [h4, norm_neg, norm_one] at h5
  exact lt_irrefl _ h5

/-! ### Lemma `lem:disk` as a whole, and the polydisk -/

/-- The substitution `t_i = t_j = 0`. -/
def p2H_zeroAt {σ R : Type*} [DecidableEq σ] [CommRing R] (i j : σ) :
    MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun k ↦ if k = i ∨ k = j then 0 else X k

/-- A polynomial in the fugacities is multiaffine: every monomial has degree at most one in each
`t_i`. -/
def p2H_Multiaffine {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) : Prop :=
  ∀ m ∈ P.support, ∀ i : σ, m i ≤ 1

/-- Evaluation after the substitution `t_i = t_j = 0`. -/
theorem p2H_eval_zeroAt {σ R : Type*} [DecidableEq σ] [CommRing R] (i j : σ) (z : σ → R)
    (Q : MvPolynomial σ R) :
    eval z (p2H_zeroAt i j Q) = eval (fun k ↦ if k = i ∨ k = j then 0 else z k) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [p2H_zeroAt]
  | add P Q hP hQ => rw [map_add, map_add, map_add, hP, hQ]
  | mul_X P k hP =>
    rw [map_mul, map_mul, map_mul, hP, eval_X, p2H_zeroAt, aeval_X]
    split_ifs <;> simp

/-- A monomial of degree at most one in `t_i` and in `t_j` is `M t_i^{m_i} t_j^{m_j}` with `M`
free of `t_i` and `t_j`. -/
theorem p2H_monomial_split {σ R : Type*} [DecidableEq σ] [CommRing R] (i j : σ) (hij : i ≠ j)
    (m : σ →₀ ℕ) (a : R) :
    ∃ M : MvPolynomial σ R, p2H_zeroAt i j M = M ∧ pderiv i M = 0 ∧ pderiv j M = 0 ∧
      monomial m a = M * X i ^ m i * X j ^ m j := by
  have hi : ((m.erase i).erase j) i = 0 := by
    rw [Finsupp.erase_ne hij, Finsupp.erase_same]
  have hj : ((m.erase i).erase j) j = 0 := Finsupp.erase_same
  refine ⟨monomial ((m.erase i).erase j) a, ?_, ?_, ?_, ?_⟩
  · rw [p2H_zeroAt, aeval_monomial, monomial_eq, algebraMap_eq]
    congr 1
    refine Finsupp.prod_congr fun k hk ↦ ?_
    have hk0 := Finsupp.mem_support_iff.1 hk
    have h : ¬(k = i ∨ k = j) := by
      rintro (rfl | rfl)
      · exact hk0 hi
      · exact hk0 hj
    simp only [h, ↓reduceIte]
  · rw [pderiv_monomial, hi, Nat.cast_zero, mul_zero, monomial_zero]
  · rw [pderiv_monomial, hj, Nat.cast_zero, mul_zero, monomial_zero]
  · have hm : m = (m.erase i).erase j + Finsupp.single i (m i) + Finsupp.single j (m j) := by
      ext k
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      rcases eq_or_ne k j with rfl | hkj
      · simp [hij]
      · rw [Finsupp.erase_ne hkj]
        rcases eq_or_ne k i with rfl | hki
        · simp [hkj.symm]
        · simp [Finsupp.erase_ne hki, hki.symm, hkj.symm]
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, monomial_mul_monomial,
      mul_one, mul_one, ← hm]

/-- The action of one edge on a polynomial that has degree at most one in `t_i` and `t_j`:
`v^{(θ_i - θ_j)²} P = A + vB t_i + vC t_j + D t_i t_j`, over every commutative ring. -/
theorem p2H_edge_form {σ R : Type*} [DecidableEq σ] [CommRing R] (v : R) (i j : σ) (hij : i ≠ j)
    (P : MvPolynomial σ R) (hP : ∀ m ∈ P.support, m i ≤ 1 ∧ m j ≤ 1) :
    p2H_edgeOp v i j P = p2H_zeroAt i j P + C v * p2H_zeroAt i j (pderiv i P) * X i +
      C v * p2H_zeroAt i j (pderiv j P) * X j +
      p2H_zeroAt i j (pderiv i (pderiv j P)) * X i * X j := by
  have key : ∀ (S : Finset (σ →₀ ℕ)) (c : (σ →₀ ℕ) → R), (∀ m ∈ S, m i ≤ 1 ∧ m j ≤ 1) →
      ∀ Q : MvPolynomial σ R, Q = ∑ m ∈ S, monomial m (c m) →
      p2H_edgeOp v i j Q = p2H_zeroAt i j Q + C v * p2H_zeroAt i j (pderiv i Q) * X i +
        C v * p2H_zeroAt i j (pderiv j Q) * X j +
        p2H_zeroAt i j (pderiv i (pderiv j Q)) * X i * X j := by
    rintro S c hS Q rfl
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    obtain ⟨h1, h2⟩ := hS m hm
    obtain ⟨M, hM, hMi, hMj, hmM⟩ := p2H_monomial_split i j hij m (c m)
    have hzi : p2H_zeroAt (R := R) i j (X i) = 0 := by simp [p2H_zeroAt]
    have hzj : p2H_zeroAt (R := R) i j (X j) = 0 := by simp [p2H_zeroAt]
    have hji : j ≠ i := hij.symm
    rw [p2H_edgeOp, p2H_diag_monomial, hmM, smul_eq_C_mul]
    have hc : (m i = 0 ∨ m i = 1) ∧ (m j = 0 ∨ m j = 1) := by omega
    rcases hc with ⟨hc1 | hc1, hc2 | hc2⟩
    · simp [hc1, hc2, hM, hMi, hMj]
    · simp [hc1, hc2, hM, hMi, hMj, hzj, pderiv_X_of_ne hji, mul_assoc]
    · simp [hc1, hc2, hM, hMi, hMj, hzi, pderiv_X_of_ne hij, mul_assoc]
    · simp [hc1, hc2, hM, hMi, hMj, hzi, hzj, pderiv_X_of_ne hij, pderiv_X_of_ne hji]
  exact key P.support P.coeff hP P (support_sum_monomial_coeff P).symm

/-- The operator of one edge at `v = 1` is the identity. -/
theorem p2H_edgeOp_one {σ R : Type*} [CommRing R] (i j : σ) (P : MvPolynomial σ R) :
    p2H_edgeOp 1 i j P = P := by
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  rw [p2H_edgeOp, p2H_coeff_diag, one_pow, one_mul]

/-- The operator of a loop is the identity. -/
theorem p2H_edgeOp_loop {σ R : Type*} [CommRing R] (v : R) (i : σ) (P : MvPolynomial σ R) :
    p2H_edgeOp v i i P = P := by
  refine MvPolynomial.ext _ _ fun m ↦ ?_
  rw [p2H_edgeOp, p2H_coeff_diag]
  simp

/-- The operator of one edge preserves multiaffine polynomials. -/
theorem p2H_edgeOp_multiaffine {σ R : Type*} [CommRing R] (v : R) (i j : σ)
    (P : MvPolynomial σ R) (hP : p2H_Multiaffine P) : p2H_Multiaffine (p2H_edgeOp v i j P) := by
  intro m hm
  refine hP m ?_
  rw [mem_support_iff] at hm ⊢
  intro h0
  rw [p2H_edgeOp, p2H_coeff_diag, h0, mul_zero] at hm
  exact hm rfl

/-- **Lemma `lem:disk` (nonvanishing under the addition of an edge), as a whole.** Let `P(𝐭)` be a
multiaffine polynomial with complex coefficients that does not vanish when `|t_k| < 1` for every
`k`, and let `i ≠ j`. With `A = P|_{a=b=0}`, `B = ∂_a P|_{a=b=0}`, `C = ∂_b P|_{a=b=0}`,
`D = ∂_a ∂_b P|_{a=b=0}`, `a = t_i`, `b = t_j`, one has `P = A + Ba + Cb + Dab`, and for every
`0 < v ≤ 1` the polynomial `v^{(θ_i - θ_j)²} P = A + vBa + vCb + Dab` is nonzero in the same
open polydisk. -/
theorem p2H_lem_disk {σ : Type*} [DecidableEq σ] (P : MvPolynomial σ ℂ) (hP : p2H_Multiaffine P)
    (hne : ∀ z : σ → ℂ, (∀ k, ‖z k‖ < 1) → eval z P ≠ 0) (i j : σ) (hij : i ≠ j) :
    P = p2H_zeroAt i j P + p2H_zeroAt i j (pderiv i P) * X i +
        p2H_zeroAt i j (pderiv j P) * X j +
        p2H_zeroAt i j (pderiv i (pderiv j P)) * X i * X j ∧
      ∀ v : ℝ, 0 < v → v ≤ 1 →
        p2H_edgeOp (v : ℂ) i j P = p2H_zeroAt i j P +
            C (v : ℂ) * p2H_zeroAt i j (pderiv i P) * X i +
            C (v : ℂ) * p2H_zeroAt i j (pderiv j P) * X j +
            p2H_zeroAt i j (pderiv i (pderiv j P)) * X i * X j ∧
          ∀ z : σ → ℂ, (∀ k, ‖z k‖ < 1) → eval z (p2H_edgeOp (v : ℂ) i j P) ≠ 0 := by
  have hP' : ∀ m ∈ P.support, m i ≤ 1 ∧ m j ≤ 1 := fun m hm ↦ ⟨hP m hm i, hP m hm j⟩
  have h1 : P = p2H_zeroAt i j P + p2H_zeroAt i j (pderiv i P) * X i +
      p2H_zeroAt i j (pderiv j P) * X j +
      p2H_zeroAt i j (pderiv i (pderiv j P)) * X i * X j := by
    have h := p2H_edge_form 1 i j hij P hP'
    rwa [p2H_edgeOp_one, C_1, one_mul, one_mul] at h
  refine ⟨h1, fun v hv0 hv1 ↦ ?_⟩
  have h2 := p2H_edge_form (v : ℂ) i j hij P hP'
  refine ⟨h2, fun z hz ↦ ?_⟩
  have hstep : ∀ a b : ℂ, ‖a‖ < 1 → ‖b‖ < 1 → eval z (p2H_zeroAt i j P) +
      eval z (p2H_zeroAt i j (pderiv i P)) * a + eval z (p2H_zeroAt i j (pderiv j P)) * b +
      eval z (p2H_zeroAt i j (pderiv i (pderiv j P))) * a * b ≠ 0 := by
    intro a b ha hb
    have hw := hne (Function.update (Function.update z i a) j b) fun k ↦ by
      rcases eq_or_ne k j with rfl | hkj
      · rwa [Function.update_self]
      · rw [Function.update_of_ne hkj]
        rcases eq_or_ne k i with rfl | hki
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hki]
          exact hz k
    have hzero : ∀ Q : MvPolynomial σ ℂ,
        eval (Function.update (Function.update z i a) j b) (p2H_zeroAt i j Q) =
          eval z (p2H_zeroAt i j Q) := by
      intro Q
      rw [p2H_eval_zeroAt, p2H_eval_zeroAt]
      congr 2
      funext k
      by_cases hk : k = i ∨ k = j
      · simp only [hk, ↓reduceIte]
      · simp only [hk, ↓reduceIte]
        rw [Function.update_of_ne (not_or.1 hk).2, Function.update_of_ne (not_or.1 hk).1]
    rw [h1] at hw
    simp only [map_add, map_mul, hzero, eval_X, Function.update_self,
      Function.update_of_ne hij] at hw
    exact hw
  have h3 := p2H_edge_step hstep v hv0 hv1 (z i) (z j) (hz i) (hz j)
  rw [h2]
  simpa only [map_add, map_mul, eval_X, eval_C] using h3

/-- **"Applying the lemma successively"** (`05`, lines 116-120), with a coupling that varies from
edge to edge: for a finite family `E` of edges with parameters `0 < v_e ≤ 1`, the polynomial
`(∏_{e ∈ E} v_e^{(θ_{s e} - θ_{t e})²}) ∏_i (1 + t_i)` is multiaffine and has no zero in the open
unit polydisk. -/
theorem p2H_evol_ne_zero {σ ι : Type*} [Fintype σ] [DecidableEq σ] (E : Finset ι) (s t : ι → σ)
    (v : ι → ℝ) (hv : ∀ e ∈ E, 0 < v e ∧ v e ≤ 1) :
    p2H_Multiaffine (p2H_evol E s t (fun e ↦ (v e : ℂ)) (∏ i : σ, (1 + X i))) ∧
      ∀ z : σ → ℂ, (∀ k, ‖z k‖ < 1) →
        eval z (p2H_evol E s t (fun e ↦ (v e : ℂ)) (∏ i : σ, (1 + X i))) ≠ 0 := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    rw [p2H_evol_empty, one_apply_eq_self]
    constructor
    · intro m hm i
      rw [Finset.prod_one_add, Finset.powerset_univ] at hm
      obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.1 (support_sum hm)
      rw [p2H_prod_X] at hS
      rw [Finset.mem_singleton.1 (support_monomial_subset hS), p2H_ind_apply]
      split_ifs <;> simp
    · intro z hz
      rw [map_prod, Finset.prod_ne_zero_iff]
      intro i _ h0
      rw [map_add, map_one, eval_X] at h0
      have h1 : z i = -1 := by linear_combination h0
      have h2 := hz i
      rw [h1, norm_neg, norm_one] at h2
      exact lt_irrefl _ h2
  | insert e E he ih =>
    obtain ⟨h1, h2⟩ := ih fun e' he' ↦ hv e' (Finset.mem_insert_of_mem he')
    obtain ⟨hv0, hv1⟩ := hv e (Finset.mem_insert_self e E)
    rw [p2H_evol_insert E s t _ e he, mul_apply_eq_comp]
    refine ⟨p2H_edgeOp_multiaffine _ _ _ _ h1, fun z hz ↦ ?_⟩
    by_cases hst : s e = t e
    · rw [hst, p2H_edgeOp_loop]
      exact h2 z hz
    · exact (((p2H_lem_disk _ h1 h2 (s e) (t e) hst).2 (v e) hv0 hv1).2) z hz

/-- **`Q_V(𝐭, y)` has no zero in the open unit polydisk** (`05`, lines 116-118), for
`0 < y ≤ 1` and every side `L ≥ 1`; proved from (eq:thermal-evolution) and `lem:disk`. -/
theorem p2H_polydisk (L : ℕ) [NeZero L] (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1)
    (z : InfraSite L → ℂ) (hz : ∀ k, ‖z k‖ < 1) : eval z (p2H_Qy L (y : ℂ)) ≠ 0 := by
  have h0 : 0 < Real.sqrt y := Real.sqrt_pos.2 hy0
  have h1 : Real.sqrt y ≤ 1 := Real.sqrt_le_one.2 hy1
  have h2 : (y : ℂ) = ((Real.sqrt y : ℝ) : ℂ) ^ 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hy0.le]
  rw [h2, p2H_thermal_evolution]
  exact (p2H_evol_ne_zero Finset.univ _ _ (fun _ ↦ Real.sqrt y) fun _ _ ↦ ⟨h0, h1⟩).2 z hz

end

end Ising3D
