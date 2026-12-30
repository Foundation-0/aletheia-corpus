import PCurvature.Basic.Operations
import PCurvature.Units.WeightedDegree

noncomputable section
namespace PCurvatureTheory.Diag.Theta
open PowerSeries Matrix
variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι] {A Y Z : Matrix ι ι R⟦X⟧}
local notation "𝔡" => PowerSeries.derivative (R := R)

def taylor [Algebra ℚ R] (A : Matrix ι ι R⟦X⟧) : ℕ → Matrix ι ι R
  | 0 => 1
  | n + 1 => (n + 1 : ℚ)⁻¹ • ∑ i : Fin (n + 1), A.map (coeff i) * taylor A (n - i)

theorem isFund_iff [Algebra ℚ R] : IsFund A Y ↔ ∀ n, Y.map (coeff n) = taylor A n := by
  have key : Y.map 𝔡 = A * Y ↔ ∀ n : ℕ, Y.map (coeff (n + 1)) = (n + 1 : ℚ)⁻¹ • ∑ i : Fin (n + 1), A.map (coeff i) * Y.map (coeff (n - i)) := by
    have (n : ℕ) : Y.map (coeff (n + 1)) = (n + 1 : ℚ)⁻¹ • ∑ i : Fin (n + 1), A.map (coeff i) * Y.map (coeff (n - i)) ↔
        ∀ a b, coeff n (𝔡 (Y a b)) = coeff n ((A * Y) a b) := by
      rw [eq_inv_smul_iff₀ (by positivity), ← Matrix.ext_iff]
      refine forall₂_congr fun a b => Eq.congr ?_ ?_
      · rw [Matrix.smul_apply, coeff_derivative, Algebra.smul_def]; simp [mul_comm]
      · simp only [Matrix.sum_apply, mul_apply, map_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range, map_apply]
        exact Finset.sum_comm
    simp only [this]
    exact ⟨fun h n a b => by rw [← h]; rfl, fun h => by ext a b n; exact h n a b⟩
  refine ⟨fun h n => ?_, fun h => ⟨key.2 fun n => by simp only [h, taylor], by simpa [taylor] using h 0⟩⟩
  induction n using Nat.strong_induction_on with | _ n ih
  rcases n with _ | n
  · simpa [taylor] using h.initial
  · rw [key.1 h.deriv, taylor]; congr! 3 with i; exact ih _ (by omega)

theorem exists_isFund [Algebra ℚ R] (A : Matrix ι ι R⟦X⟧) : ∃ Y, IsFund A Y :=
  ⟨.of fun a b => mk fun n => taylor A n a b, isFund_iff.2 fun n => by ext; simp⟩

theorem unique [Algebra ℚ R] (hY : IsFund A Y) (hZ : IsFund A Z) : Y = Z := by
  ext a b n; exact congrFun₂ ((isFund_iff.1 hY n).trans (isFund_iff.1 hZ n).symm) a b

theorem deriv_map (f : R →+* S) (Y : Matrix ι ι R⟦X⟧) :
    (Y.map (PowerSeries.map f)).map (PowerSeries.derivative (R := S)) = (Y.map 𝔡).map (PowerSeries.map f) := by
  ext; simp [coeff_derivative]

theorem isFund_map (f : R →+* S) (h : IsFund A Y) : IsFund (A.map (PowerSeries.map f)) (Y.map (PowerSeries.map f)) :=
  ⟨by rw [deriv_map, h.deriv, Matrix.map_mul], by
    change (Y.map constantCoeff).map f = 1
    rw [h.initial]; simp⟩

theorem isUnit_det (h : IsFund A Y) : IsUnit Y.det := by
  rw [isUnit_iff_constantCoeff, RingHom.map_det, RingHom.mapMatrix_apply, h.initial]; simp

theorem deriv_mul (M N : Matrix ι ι R⟦X⟧) : (M * N).map 𝔡 = M.map 𝔡 * N + M * N.map 𝔡 := by
  ext a b : 2; simp [mul_apply, ← Finset.sum_add_distrib, add_comm, mul_comm]

theorem deriv_inv (h : IsFund A Y) : Y⁻¹.map 𝔡 = -(Y⁻¹ * A) := by
  have h1 : (1 : Matrix ι ι R⟦X⟧).map 𝔡 = 0 := by ext a b : 2; simp [one_apply, apply_ite]
  have := congrArg (· * Y⁻¹) (deriv_mul Y⁻¹ Y)
  simp only [nonsing_inv_mul _ (isUnit_det h), h1, h.deriv, add_mul, mul_assoc, mul_nonsing_inv _ (isUnit_det h), mul_one, zero_mul] at this
  exact eq_neg_of_add_eq_zero_left this.symm

variable (p : ℕ) [NeZero p]

def up : Matrix ι ι R⟦X⟧ →ₐ[R] Matrix ι ι R⟦X⟧ := (expand p (NeZero.ne p)).mapMatrix

def lin (g : Matrix ι ι R⟦X⟧) : Module.End R (Matrix ι ι R⟦X⟧) :=
  .mulLeft R g - ((p : R⟦X⟧) * X ^ (p - 1)) • (LinearMap.mulRight R g ∘ₗ (up p).toLinearMap)

theorem lin_apply (g : Matrix ι ι R⟦X⟧) : lin p g A = g * A - ((p : R⟦X⟧) * X ^ (p - 1)) • (up p A * g) := rfl

theorem lin_map (f : R →+* S) (g : Matrix ι ι R⟦X⟧) :
    lin p (g.map (PowerSeries.map f)) (A.map (PowerSeries.map f)) = (lin p g A).map (PowerSeries.map f) := by
  ext a b : 2; simp [lin_apply, mul_apply, up, PowerSeries.map_expand]

theorem deriv_theta (h : IsFund A Y) (g : Matrix ι ι R⟦X⟧) : (up p Y⁻¹ * g * Y).map 𝔡 = up p Y⁻¹ * (g.map 𝔡 + lin p g A) * Y := by
  have : (up p Y⁻¹).map 𝔡 = ((p : R⟦X⟧) * X ^ (p - 1)) • up p (Y⁻¹.map 𝔡) := by
    ext a b : 1; exact Fund.derivative_expand p (NeZero.ne p) (Y⁻¹ a b)
  simp only [deriv_mul, this, deriv_inv h, h.deriv, lin_apply, map_neg, _root_.map_mul, add_mul, mul_add, mul_sub, sub_mul, mul_assoc,
    smul_neg, neg_mul, Matrix.smul_mul, Matrix.mul_smul]
  abel

theorem horizontal (h : IsFund A Y) {g : Matrix ι ι R⟦X⟧} (hg : g * Y = up p Y * g.map fun f => C f.constantCoeff) :
    g.map 𝔡 + lin p g A = 0 := by
  have h1 : (g.map fun f => C f.constantCoeff).map 𝔡 = 0 := by ext a b : 2; simp
  have := deriv_theta p h g
  rw [mul_assoc, hg, ← mul_assoc, ← _root_.map_mul, nonsing_inv_mul _ (isUnit_det h), _root_.map_one, one_mul, h1, eq_comm] at this
  have u := (isUnit_iff_isUnit_det Y).2 (isUnit_det h)
  rwa [u.mul_left_eq_zero, ((isUnit_nonsing_inv_iff.2 u).map (up p)).mul_right_eq_zero] at this

variable {k : ℕ} (θ : Matrix (Fin k) (Fin k) R⟦X⟧)

theorem pair_monomial (e : Fin k →₀ ℕ) (c : R) :
    pair θ (MvPolynomial.monomial e c) = c * (of fun a b => ((e a).factorial : R) * coeff (e a) (θ a b)).det := by
  rw [show MvPolynomial.monomial e c = c • MvPolynomial.basisMonomials (Fin k) R e by simp [MvPolynomial.smul_monomial], _root_.map_smul, pair,
    Module.Basis.constr_basis, smul_eq_mul]

theorem pair_mul_X {c : ι → R} {v : ι → Fin k → R⟦X⟧} {a : Fin k} (h : ∀ b, 𝔡 (θ a b) = ∑ i, c i • v i b) (K : MvPolynomial (Fin k) R) :
    pair θ (K * .X a) = ∑ i, c i * pair (θ.updateRow a (v i)) K := by
  induction K using MvPolynomial.induction_on' with
  | add K L hK hL => simp [add_mul, mul_add, hK, hL, Finset.sum_add_distrib]
  | monomial e x =>
    set M := of fun a b => ((e a).factorial : R) * coeff (e a) (θ a b)
    let F : (Fin k → R) →ₗ[R] R := (detRowAlternating : (Fin k → R) [⋀^Fin k]→ₗ[R] R).toMultilinearMap.toLinearMap M a
    have hF (u) : F u = (M.updateRow a u).det := rfl
    have h1 (i) : pair (θ.updateRow a (v i)) (MvPolynomial.monomial e x) = x * F fun b => (e a).factorial * coeff (e a) (v i b) := by
      rw [pair_monomial, hF]; congr 2; ext r b; by_cases hr : r = a <;> simp [hr, M]
    simp only [h1, mul_left_comm _ x, ← Finset.mul_sum, ← smul_eq_mul (c _), ← _root_.map_smul, ← map_sum]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, pair_monomial, hF]
    congr 2; ext r b
    by_cases hr : r = a
    · have := congrArg (fun f => ((e a).factorial : R) * coeff (e a) f) (h b)
      simp only [coeff_derivative, map_sum, _root_.map_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm _ (c _)] at this
      simp [hr, ← this, Nat.factorial_succ]; ring
    · simp [hr, M]

theorem map_ell (f : R →+* S) (b : Fin k) : MvPolynomial.map f (ell R b) = ell S b := by simp [ell, MvPolynomial.map_esymm]

theorem isHomogeneous_ell (b : Fin k) : (ell R b).IsHomogeneous (b + 1) := by
  have : (MvPolynomial.esymm (Fin k) R (b + 1)).IsHomogeneous (b + 1) := .sum _ _ _ fun s hs => by
    simpa [(Finset.mem_powersetCard.1 hs).2] using MvPolynomial.IsHomogeneous.prod s _ (fun _ => 1) fun i _ => MvPolynomial.isHomogeneous_X R i
  simpa [ell] using this.C_mul ((-1) ^ (b : ℕ))

theorem exists_ell (b : Fin k) : ∃ K : Fin k → MvPolynomial (Fin k) R, ∑ a, K a * .X a = ell R b := by
  refine Ideal.mem_span_range_iff_exists_fun.1 (Ideal.mul_mem_left _ _ (sum_mem fun s hs => ?_))
  obtain ⟨a, ha⟩ := Finset.card_pos.1 ((Nat.succ_pos b).trans_eq (Finset.mem_powersetCard.1 hs).2.symm)
  exact Ideal.prod_mem _ ha (Ideal.subset_span ⟨a, rfl⟩)

end PCurvatureTheory.Diag.Theta
