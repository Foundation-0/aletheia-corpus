/- Reading edition
Uses homogeneous evaluation, a vanishing product criterion and a degree cutoff to
establish bounded invariance of the projective closure from bounded sample values.
-/

import P.SpecialPoints.P.ProjectiveClosureAndFixedPointCriteria
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.A.AutomorphicFormsAndChartDerivations
import P.PureShimura.G.GradedAutomorphicFunctionAlgebra

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
open PureShimura2 PureShimuraBounds2.K Matrix MvPolynomial PureShimura2.ModelValuationsAndHeights.K PureShimura2.ModularFunctionBounds.GradedRelations
open SubdataAndModularForms (coefficientSpace)

theorem eval_smul_of_homogeneous10 {κ : Type} {P : MvPolynomial κ ℂ} {j : ℕ} (h : P.IsHomogeneous j) (t : ℂ) (x : κ → ℂ) : eval (t • x) P = t ^ j * eval x P :=
  W.estimates6.eval_scale_homogeneous (RingHom.id ℂ) h t x
theorem weightLevelSet : SchemeClassFromZeroBound := fun Y κ _ S s d R b n l h => by
  classical
  choose t t0 ta using fun y : S => (h y y.2).2
  obtain ⟨x, hx⟩ : ∃ x : S → κ → ℂ, ∀ y, x y = t y • s y := ⟨_, fun _ => rfl⟩
  have : levelPowerOperator (hFrame7 b) (Fintype.card κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 b) d 0 := ⟨l⟩
  have : ∀ y, smallCols ℂ (hFrame7 b) (x y) 0 := fun y => ⟨fun i => hx y ▸ ta y i.1⟩
  have k : coeffBound2 (A 1 R) fun p : κ → ℂ => ∀ j : ℕ, j ≤ d → ∀ c : polynomialGrowthLiftSubring κ d → ℂ, (∀ m, c m ≠ 0 → Finsupp.weight 1 (normExponent m) = j) →
      (∀ y, eval (x y) (normalize_permutation_endpoints c) = 0) → eval p (normalize_permutation_endpoints c) = 0 := predicate_bound_ack_six b
  intro _ p _ p' e H j hj P hP v
  have q := polynomial_of_coeffs_eq_self2 (hP.totalDegree_le.trans hj)
  refine q ▸ k () p () p' e (fun j hj c u v => ?_) j hj _ (fun m a => hP a) fun y => ?_
  · have hc : (normalize_permutation_endpoints c).IsHomogeneous j := fun μ a => by
      obtain ⟨m, rfl⟩ : μ ∈ Set.range (normExponent : polynomialGrowthLiftSubring κ d → _) := by_contra fun z => a (coeff_zero_outside_exponent_range c z)
      exact u m (coeff_polynomial_of_coeffs c m ▸ a)
    refine H j hj _ hc fun y hy => ?_
    have := v ⟨y, hy⟩
    rw [hx, eval_smul_of_homogeneous10 hc] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (t0 _))
  · rw [q, hx, eval_smul_of_homogeneous10 hP, v y y.2, mul_zero]

variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {k j : ℕ} {κ : Type} {s : Vec2 D.n ℝ → κ → ℂ}
theorem homogeneous_eval_mem_form_space (h : ∀ i, coefficientSpace D Γ 1 k (s · i)) {P : MvPolynomial κ ℂ} (hP : P.IsHomogeneous j) : coefficientSpace D Γ 1 (k * j) fun y => eval (s y) P := by
  refine mem_coefficientSpace_iff2.2 ⟨?_, fun γ hγ y hy => ?_⟩
  · clear hP
    induction P using MvPolynomial.induction_on with
    | C r => simpa using (show (fun _ => r) ∈ D.polynomialGrowthFunctions from (EntrywiseAnalyticAt.P.relMatrix D).algebraMap_mem _)
    | add p q hp hq => simp only [map_add]; exact (EntrywiseAnalyticAt.P.relMatrix D).add_mem hp hq
    | mul_X p o hp => simp only [map_mul, eval_X]; exact (EntrywiseAnalyticAt.P.relMatrix D).mul_mem hp (mem_coefficientSpace_iff2.1 (h o)).1
  · rw [show s (act2 γ y) = D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ^ k • s y from funext fun i => (mem_coefficientSpace_iff2.1 (h i)).2 γ hγ y hy, eval_smul_of_homogeneous10 hP, pow_mul]
theorem eq_zero_of_eventually_zero_convex (monoElt : ModelValuationsAndHeights.ModelChartReductionBridge) {f g : Vec2 D.n ℝ → ℂ} (h : D.IsHolomorphicAtIdentity f) (h' : D.IsHolomorphicAtIdentity g) (e : ∀ y ∈ D.X, f y * g y = 0) :
    (∀ y ∈ D.X, f y = 0) ∨ ∀ y ∈ D.X, g y = 0 := by
  obtain ⟨β, hβ⟩ := (monoElt D).1
  obtain ⟨cd, c⟩ := ModelValuationsAndHeights.K.ex monoElt hβ
  exact c.eq_zero_of_eventually_zero_convex h h' e
theorem bounded_projective_closure_reduction : ProjectiveClosureReduction := fun monoElt hReduce D Γ k κ _ s Δ d R S hSpec b n l hd fs hIndep ind ap hApply => by
  have H := hReduce (W.domainComplexDimension D) (Δ * (k + 1) ^ W.domainComplexDimension D) _ κ D.X s
    (fun j j' P P' a a' e => eq_zero_of_eventually_zero_convex monoElt (homogeneous_eval_mem_form_space fs a).1.1 (homogeneous_eval_mem_form_space fs a').1.1 fun y hy => (map_mul _ _ _).symm.trans (e y hy))
    (fun j m P a i => (hIndep (k * j) m (fun y i => eval (s y) (P i)) (fun i => homogeneous_eval_mem_form_space fs (a i)) i).trans (by
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) _))) ind
  intro _ p _ p' e z
  exact H p' fun j hj P hP v => weightLevelSet _ κ S s d R b n l ap () p () p' e
    (fun j hj P hP v => z j P hP (hApply j hj _ (homogeneous_eval_mem_form_space fs hP) v)) j (hj.trans hd) P hP fun y hy => v y (hSpec hy)

end PureShimuraBounds2.ThetaCoordinateBounds.ProjectiveImageBounds
