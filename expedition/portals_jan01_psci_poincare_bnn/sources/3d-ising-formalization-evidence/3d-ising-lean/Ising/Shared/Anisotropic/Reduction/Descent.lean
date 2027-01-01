import Ising.Shared.Arithmetic.Integrality.DescentField
import Ising.Shared.Anisotropic.DifferentialEquations.Definitions

/-!
# Spreading out, part A: descent of algebraic differential equations along a field extension

Statements C27, C28 and C36 of `Challenge_full.lean` are deduced from C23 by "spreading out" a
transcendental parameter. This file contains the part of the argument that does not depend on the
series:

* `spread_iterDeriv`, `spread_iterTheta`: the iterated derivative `G^{(k)}` and the iterated
  Euler derivative `θ^k G`, `θ = X d/dX`, of a power series over an arbitrary commutative ring,
  with their behaviour under a change of the coefficient ring;
* `spread_descent` (**lemma A**): if a polynomial `P ≠ 0` with coefficients in `L[X]` vanishes
  on the base change to `L` of a family `J` of power series over a subfield `K`, then some
  `P₀ ≠ 0` with coefficients in `K[X]` vanishes on `J` (apply a `K`-linear functional `L → K` to
  the coefficients of `P`);
* `spread_clear_denominators`: a polynomial with coefficients in `K[X]`, `K` the fraction field
  of a domain `R`, becomes a polynomial with coefficients in `R[X]` after multiplication by a
  non-zero element of `R`.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

variable {A : Type*} [CommRing A]

/-- The `k`-th formal derivative `G^{(k)}` of a power series over a commutative ring (the
library's `iterDeriv` is the case of complex coefficients). -/
def spread_iterDeriv (k : ℕ) (G : A⟦X⟧) : A⟦X⟧ :=
  (fun H : A⟦X⟧ ↦ PowerSeries.derivative H)^[k] G

/-- Over `ℂ`, `spread_iterDeriv` is `iterDeriv`. -/
theorem spread_iterDeriv_complex (k : ℕ) (G : ℂ⟦X⟧) : spread_iterDeriv k G = iterDeriv k G :=
  rfl

/-- The `k`-th iterate `θ^k G` of the Euler derivative `θ = X d/dX`. -/
def spread_iterTheta (k : ℕ) (G : A⟦X⟧) : A⟦X⟧ :=
  (fun H : A⟦X⟧ ↦ PowerSeries.X * PowerSeries.derivative H)^[k] G

/-- One more derivative. -/
theorem spread_iterDeriv_succ (k : ℕ) (G : A⟦X⟧) :
    spread_iterDeriv (k + 1) G = PowerSeries.derivative (spread_iterDeriv k G) := by
  rw [spread_iterDeriv, Function.iterate_succ_apply', ← spread_iterDeriv]

/-- One more Euler derivative. -/
theorem spread_iterTheta_succ (k : ℕ) (G : A⟦X⟧) :
    spread_iterTheta (k + 1) G =
      PowerSeries.X * PowerSeries.derivative (spread_iterTheta k G) := by
  rw [spread_iterTheta, Function.iterate_succ_apply', ← spread_iterTheta]

/-- The Euler derivative multiplies the coefficient of `X^n` by `n`. -/
theorem spread_coeff_X_mul_derivative (n : ℕ) (G : A⟦X⟧) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative G) =
      (n : A) * PowerSeries.coeff n G := by
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- The coefficients of `θ^k G`. -/
theorem spread_coeff_iterTheta (k n : ℕ) (G : A⟦X⟧) :
    PowerSeries.coeff n (spread_iterTheta k G) = (n : A) ^ k * PowerSeries.coeff n G := by
  induction k with
  | zero => simp [spread_iterTheta]
  | succ k ih =>
    rw [spread_iterTheta_succ, spread_coeff_X_mul_derivative, ih, pow_succ]
    ring

/-- The structure map `A[X] → A⟦X⟧` is the coercion of polynomials to power series. -/
theorem spread_algebraMap_coe (p : A[X]) : algebraMap A[X] A⟦X⟧ p = (p : A⟦X⟧) := by
  rw [PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id]
  rfl

variable {B : Type*} [CommRing B]

/-- Differentiation commutes with a change of the coefficient ring. -/
theorem spread_iterDeriv_map (ψ : A →+* B) (k : ℕ) (G : A⟦X⟧) :
    spread_iterDeriv k (PowerSeries.map ψ G) = PowerSeries.map ψ (spread_iterDeriv k G) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [spread_iterDeriv_succ, spread_iterDeriv_succ, ih]
    ext n
    simp [PowerSeries.coeff_derivative]

/-- The Euler derivative commutes with a change of the coefficient ring. -/
theorem spread_iterTheta_map (ψ : A →+* B) (k : ℕ) (G : A⟦X⟧) :
    spread_iterTheta k (PowerSeries.map ψ G) = PowerSeries.map ψ (spread_iterTheta k G) := by
  ext n
  simp [spread_coeff_iterTheta]

open DescentGen in
/-- **Lemma A (functional descent for algebraic differential equations).** Let `L / K` be a
field extension and `J` a family of power series over `K`. If a non-zero polynomial with
coefficients in `L[X]` vanishes on the base change of `J` to `L`, then a non-zero polynomial with
coefficients in `K[X]` vanishes on `J`. -/
theorem spread_descent {K L : Type*} [Field K] [Field L] [Algebra K L]
    (J : ℕ → K⟦X⟧) (P : MvPolynomial ℕ L[X]) (hP : P ≠ 0)
    (h : MvPolynomial.aeval (fun k ↦ PowerSeries.map (algebraMap K L) (J k)) P = 0) :
    ∃ P₀ : MvPolynomial ℕ K[X], P₀ ≠ 0 ∧ MvPolynomial.aeval J P₀ = 0 := by
  classical
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.ne_zero_iff.mp hP
  obtain ⟨lam, hlam⟩ : ∃ lam : L →ₗ[K] K, polyFunctionalGen lam (P.coeff m₀) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hm₀ (eq_zero_of_forall_polyFunctionalGen _ hc)
  set P₀ : MvPolynomial ℕ K[X] :=
    ∑ m ∈ P.support, MvPolynomial.monomial m (polyFunctionalGen lam (P.coeff m)) with hP₀
  have hcoeff : ∀ m, P₀.coeff m = polyFunctionalGen lam (P.coeff m) := by
    intro m
    rw [hP₀, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hm
    · rfl
    · rw [MvPolynomial.notMem_support_iff.mp hm, polyFunctionalGen_zero]
  refine ⟨P₀, fun h0 ↦ hlam ?_, ?_⟩
  · rw [← hcoeff, h0]
    rfl
  have hL : MvPolynomial.aeval (fun k ↦ PowerSeries.map (algebraMap K L) (J k)) P =
      ∑ m ∈ P.support, P.coeff m • PowerSeries.map (algebraMap K L)
        (m.prod fun i k ↦ J i ^ k) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def, map_finsuppProd]
    simp only [map_pow]
  have hK : MvPolynomial.aeval J P₀ =
      ∑ m ∈ P.support, polyFunctionalGen lam (P.coeff m) • (m.prod fun i k ↦ J i ^ k) := by
    rw [hP₀, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
  ext n
  rw [hK, map_sum, map_zero]
  simp_rw [← lam_coeff_smul_map_gen]
  rw [← map_sum, ← map_sum, ← hL, h, map_zero, map_zero]

/-- **Clearing denominators.** Let `K` be the fraction field of the domain `R`. Every polynomial
`P₀` in the jet variables with coefficients in `K[X]` has a multiple `d • P₀`, `0 ≠ d ∈ R`, with
coefficients in `R[X]`. -/
theorem spread_clear_denominators {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (P₀ : MvPolynomial ℕ K[X]) :
    ∃ (d : R) (P₁ : MvPolynomial ℕ R[X]), d ≠ 0 ∧
      MvPolynomial.map (Polynomial.mapRingHom (algebraMap R K)) P₁ =
        MvPolynomial.C (Polynomial.C (algebraMap R K d)) * P₀ := by
  classical
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R)
    (P₀.support.biUnion fun m ↦ (P₀.coeff m).coeffs)
  have hmem : MvPolynomial.C (Polynomial.C (algebraMap R K (b : R))) * P₀ ∈
      Set.range (MvPolynomial.map (Polynomial.mapRingHom (algebraMap R K))) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    rw [Finset.mem_coe, MvPolynomial.mem_coeffs_iff] at hc
    obtain ⟨m, hm, rfl⟩ := hc
    rw [MvPolynomial.coeff_C_mul]
    change _ ∈ ((Polynomial.mapRingHom (algebraMap R K)).range : Set K[X])
    rw [SetLike.mem_coe, Polynomial.mem_map_range]
    intro e
    rw [Polynomial.coeff_C_mul]
    by_cases he : (P₀.coeff m).coeff e = 0
    · rw [he, mul_zero]
      exact zero_mem _
    · have hm' : m ∈ P₀.support := by
        rw [MvPolynomial.mem_support_iff] at hm ⊢
        intro h0
        rw [MvPolynomial.coeff_C_mul, h0, mul_zero] at hm
        exact hm rfl
      obtain ⟨r, hr⟩ := hb ((P₀.coeff m).coeff e) (Finset.mem_biUnion.mpr
        ⟨m, hm', Polynomial.coeff_mem_coeffs he⟩)
      exact ⟨r, by rw [hr, Algebra.smul_def]⟩
  obtain ⟨P₁, hP₁⟩ := hmem
  exact ⟨b, P₁, nonZeroDivisors.coe_ne_zero b, hP₁⟩

end

end Ising3D
