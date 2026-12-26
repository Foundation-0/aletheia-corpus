/- Reading edition
Proves scaling behaviour of augmented coordinates and homogeneous components, cocycle
rules for contraction relations, and constructibility of tagged and normalized product
images with bounded complexity.
-/

import P.SpecialPoints.H.HomogeneousFiberModelStatements
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.P.PolynomialGrowthHolomorphicAlgebra
import P.MixedShimura.P.ProjectiveLociAndLieDomainTools

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ThetaEval.Reduction16
open PureShimura2 PureShimura2.Datum2 MvPolynomial K
open EntrywiseAnalyticAt.P (finite_coord_valuations_below_one arithmeticAction_mem_of_terms arithmeticAction_mul_apply action_mul6 base_point_mem_domain)
variable {κ μ ι : Type} {N k j e b : ℕ}

theorem coordinateSubmodule {P : MvPolynomial ι ℂ} {x : ι → ℂ} {a : ℂ} (h : ∀ s : ℂ, s ≠ 0 → eval (s • x) P = s ^ e * a) :
    eval x (homogeneousComponent e P) = a := by
  have q := congrArg (·.coeff e) (Polynomial.eq_of_infinite_eval_eq
    (∑ i ∈ Finset.range (P.totalDegree + 1), Polynomial.monomial i (eval x (homogeneousComponent i P))) (Polynomial.monomial e a)
    ((Set.finite_singleton 0).infinite_compl.mono fun s s0 => by
      rw [Set.mem_setOf, Polynomial.eval_monomial, mul_comm, ← h s s0, Polynomial.eval_finset_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans ((map_sum _ _ _).symm.trans (congrArg _ (sum_homogeneousComponent P)))
      rw [Polynomial.eval_monomial, MixedShimura2.toFiltration_smul2 (homogeneousComponent_isHomogeneous i P), mul_comm]))
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', if_true] at q
  split_ifs at q with m
  · exact q
  · rw [homogeneousComponent_eq_zero _ _ (by simpa using m), map_zero, q]
theorem augmentedCoords_smul (𝒯 : Finset (Finset κ)) (s : ℂ) (x : κ → ℂ) (v : μ → ℂ) : augmentedCoords 𝒯 j (s • x) (s ^ j • v) = s ^ (j + 1) • augmentedCoords 𝒯 j x v := by
  ext ⟨p, i | a⟩ <;> simp only [augmentedCoords, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] <;> ring
theorem ev_substitution (Ψ : MvPolynomial (κ ⊕ Option μ) ℂ) (f : κ → ι) (T : MvPolynomial ι ℂ) (t : μ → ℂ) (z : ι → ℂ) :
    eval z (aeval (Sum.elim (fun i => X (f i)) fun o => o.elim T fun a => C (t a)) Ψ) = ev Ψ (z ∘ f) (eval z T) t := by
  unfold ev
  induction Ψ using MvPolynomial.induction_on with
  | C c => simp
  | add p q u v => simp only [map_add, u, v]
  | mul_X p i u => simp only [map_mul, u]; rcases i with i | _ | i <;> simp
section
variable {D : Datum2} {u : Vec2 D.n ℝ → Fin N → μ → ℂ} {α β : IntGL D.n} {p q r : Fin N} (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (a : IsAut2 D.L D.y₀ β)
include cn a
theorem single_step_contraction_mul2 (h : SingleStepContraction D k u α p q) (h' : SingleStepContraction D k u β q r) : SingleStepContraction D k u (α * β) p r := fun y m => by
  rw [arithmeticAction_mul_apply, h _ (arithmeticAction_mem_of_terms a m), h' y m, action_mul6, (finite_coord_valuations_below_one cn a m).2.1, smul_smul, mul_pow]
theorem single_step_contraction_unique (i : Function.Injective (u D.y₀)) (h : SingleStepContraction D k u β p q) (h' : SingleStepContraction D k u β p r) : q = r :=
  i (smul_right_injective _ (pow_ne_zero k (finite_coord_valuations_below_one cn a base_point_mem_domain).1) ((h _ base_point_mem_domain).symm.trans (h' _ base_point_mem_domain)))
theorem single_step_contraction_of_inv (h : SingleStepContraction D k u β⁻¹ p q) : SingleStepContraction D k u β q p := fun y m => by
  have e := h _ (arithmeticAction_mem_of_terms a m)
  rw [← arithmeticAction_mul_apply, inv_mul_cancel, EntrywiseAnalyticAt.P.arithmeticAction_one_apply] at e
  rw [e, smul_smul, ← mul_pow, mul_comm, ← (finite_coord_valuations_below_one cn a m).2.1, ← action_mul6, inv_mul_cancel, show EntrywiseAnalyticAt.domainActionMatrix D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    EntrywiseAnalyticAt.P.matrixPointMap_one cn m, one_pow, one_smul]
omit a in
theorem single_step_contraction_one : SingleStepContraction D k u 1 p p := fun y m => by
  rw [EntrywiseAnalyticAt.P.arithmeticAction_one_apply, show EntrywiseAnalyticAt.domainActionMatrix D 1 = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, EntrywiseAnalyticAt.P.matrixPointMap_one cn m, one_pow, one_smul]
end
variable {r m : ℕ} (B : ScaleAtLeast65536 b) (l : r + j + N + m ≤ b) {Y : Set (Fin r → ℂ)} (d : coeffBound2 b (· ∈ Y))
include B l d
theorem tagged_image_constructible (𝒯 : Finset (Finset (Fin r))) {Φ : MvPolynomial (Fin r ⊕ Option (Fin m)) ℂ} (h : productCoeff b Φ) :
    coeffBound2 (A 1 b) fun z : {p // {p} ∈ 𝒯} × (Fin r ⊕ Fin m) → ℂ => ∃ (c : ℂ) (x : Fin r → ℂ) (v : Fin m → ℂ), c ≠ 0 ∧ x ∈ Y ∧
      (∀ w : Fin r ⊕ Option (Fin m) → ℂ, (∀ i, w (.inl i) = x i) → w (.inr none) = ∑ a, w (.inr (some a)) * v a → eval w Φ = 0) ∧
      ∀ p : {p // {p} ∈ 𝒯}, (∀ i, z (p, .inl i) = c * (x p ^ j * x i)) ∧ ∀ a, z (p, .inr a) = c * (x p * v a) := by
  have : levelPowerOperator (hFrame7 B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : levelPowerOperator (hFrame7 B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : levelPowerOperator (hFrame7 B) j 0 := ⟨by change _ ≤ b; omega⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) d).comp
  have := Place2.eval_poly (s := hFrame7 B) h
  exact predicate_bound_ack_six B
theorem normalized_product_constructible : coeffBound2 (A 1 b) fun c : polynomialGrowthLiftSubring (Fin r ⊕ Option (Fin m)) (N * (j + 1)) → ℂ => ∀ x : Fin r → ℂ, x ∈ Y → ∃ u : Fin N → Fin m → ℂ,
    (∀ p q, u p = u q → p = q) ∧ ∀ (s : ℂ) (w : Fin r ⊕ Option (Fin m) → ℂ), s ≠ 0 → (∀ i, w (.inl i) = s * x i) →
      eval w (normalize_permutation_endpoints c) = ∏ q, (w (.inr none) - ∑ a, w (.inr (some a)) * (s ^ j * u q a)) := by
  have : levelPowerOperator (hFrame7 B) r 0 := ⟨by change _ ≤ b; omega⟩
  have : levelPowerOperator (hFrame7 B) m 0 := ⟨by change _ ≤ b; omega⟩
  have : levelPowerOperator (hFrame7 B) j 0 := ⟨by change _ ≤ b; omega⟩
  have : levelPowerOperator (hFrame7 B) N 0 := ⟨by change _ ≤ b; omega⟩
  have := (IsBoundedDefinable.of_dist_le2 (s := hFrame7 B) d).comp
  exact predicate_bound_ack_six B
end PureShimuraBounds2.ThetaEval.Reduction16
