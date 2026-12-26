/- Reading edition
Shows that normalized theta quotients together with inverse denominators form a finite
family closed under differentiation with explicit degree bounds, using a heat equation
derivative formula for theta series.
-/

import P.SpecialSubvarieties.T.ThetaParametrizationAndCountingInputs
import P.SpecialSubvarieties.P.PolynomialClosureDegreeCalculus
import P.AdditionalResults.D.DirectionalDerivativeCalculus

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.C.ThetaDifferentialClosure
open Siegel2 GrowthBounds GrowthBounds.P Matrix Complex Filter Topology Finset
open Siegel2.AnalyticUniformization (Point3 archimedeanSum sym upperTriangularCoords heightSubmodule)
variable {g M : ℕ}

def segmentProfile (ν : (sameValueAt g → ℂ) → Point3 g → ℂ) (F : sameValueAt g → ℂ) (p : Point3 g × sameValueAt g) : ℂ := ν (fun u => F u * expDot p.2 u) p.1
def analyticDeriv (ν : (sameValueAt g → ℂ) → Point3 g → ℂ) : Prop := ∀ F (p : Point3 g × sameValueAt g), HasExpGrowthOnReals F → p.1 ∈ heightSubmodule g → AnalyticAt ℂ (segmentProfile ν F) p ∧
  ∀ ξ, fderiv ℂ (segmentProfile ν F) p ξ = ∑ q : Fin g × Fin g, Real.pi * I * sym ξ.1 q.1 q.2 * segmentProfile ν (fun u => F u * u q.1 * u q.2) p +
    ∑ k, ξ.2 k * segmentProfile ν (fun u => F u * u k) p
def zeroSecondProjection (g : ℕ) : Point3 g × sameValueAt g →L[ℂ] Point3 g × sameValueAt g := (ContinuousLinearMap.fst ℂ _ _).prod 0
def BinaryField (i j : Option (Fin g)) (u : sameValueAt g) : ℂ := optionalCoordinate i u * optionalCoordinate j u
def normalizedTheta (M : ℕ) (ν : (sameValueAt g → ℂ) → Point3 g → ℂ) (F : sameValueAt g → ℂ) (p : Point3 g × sameValueAt g) : ℂ := segmentProfile ν F p / zeroCharTheta M p.1
def den (M : ℕ) : (Option (Fin g) × Option (Fin g)) × LayeredIndex g M ⊕ Bool → Point3 g × sameValueAt g → ℂ
  | .inl k => fun p => normalizedTheta M (thetaChar M (hIdem4 k.1.1 + hIdem4 k.1.2) fun i => k.2 i) (BinaryField none none) (zeroSecondProjection g p)
  | .inr false => fun p => (of fun i j => normalizedTheta M (thetaChar M (hIdem4 (some i)) 0) (BinaryField (some j) none) (zeroSecondProjection g p)).det
  | .inr true => normalizedTheta M (thetaChar M 0 0) (BinaryField none none)
def normalizedThetaGenerators (g M : ℕ) : Set (Point3 g × sameValueAt g → ℂ) :=
  {f | (∃ c i j, f = fun p => normalizedTheta M (InputCodeIndex M c) (BinaryField i j) (zeroSecondProjection g p)) ∨ ∃ c i, f = normalizedTheta M (InputCodeIndex M c) (BinaryField i none)}
def hOneLe11 (g M : ℕ) : Set (Point3 g × sameValueAt g → ℂ) := normalizedThetaGenerators g M ∪ Set.range fun a p => (den M a p)⁻¹

theorem basis_none : BinaryField (g := g) none none = 1 := funext fun _ => one_mul _
theorem basis_some (j : Fin g) : BinaryField (some j) none = fun u => u j := funext fun _ => mul_one _
theorem weighted_monomial_eq_normalized_theta (a : ThetaMomentIndex g M) (p : Point3 g × sameValueAt g) : normExponent M a p = normalizedTheta M (InputCodeIndex M a.1) (BinaryField a.2.1 a.2.2) p := by
  unfold normExponent normalizedTheta segmentProfile BinaryField; rfl
theorem segmentProfile_zeroDomain (ν : (sameValueAt g → ℂ) → Point3 g → ℂ) (F : sameValueAt g → ℂ) (p : Point3 g × sameValueAt g) : segmentProfile ν F (zeroSecondProjection g p) = ν F p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [expDot, zeroSecondProjection])
theorem digitIndex_zeroDomain (ν : (sameValueAt g → ℂ) → Point3 g → ℂ) (F : sameValueAt g → ℂ) (p : Point3 g × sameValueAt g) : normalizedTheta M ν F (zeroSecondProjection g p) = ν F p.1 / zeroCharTheta M p.1 := by
  rw [normalizedTheta, segmentProfile_zeroDomain]; rfl
theorem eval_none (ν : (sameValueAt g → ℂ) → Point3 g → ℂ) (p : Point3 g × sameValueAt g) : segmentProfile ν (BinaryField none none) p = ν (expDot p.2) p.1 :=
  congrArg (ν · p.1) (funext fun u => by simp [basis_none])
theorem digitIndex_congr {ν : (sameValueAt g → ℂ) → Point3 g → ℂ} {F F' : sameValueAt g → ℂ} (h : ∀ u, F u = F' u) (p : Point3 g × sameValueAt g) :
    normalizedTheta M ν F p = normalizedTheta M ν F' p := by rw [funext h]
theorem theta_normalizer_ne_zero (auxInput5 : NormalizedThetaEstimates) (hM : BoxInputIndex g M) {v : Point3 g} (hWitness : v ∈ LevelFunction g) : zeroCharTheta M v ≠ 0 := theta_char_ne_zero auxInput5 hM hWitness 0
theorem baseTheta_eq_segmentProfile (p : Point3 g × sameValueAt g) : zeroCharTheta M p.1 = segmentProfile (thetaChar M 0 0) 1 (zeroSecondProjection g p) := (segmentProfile_zeroDomain (thetaChar M 0 0) 1 p).symm
theorem killing_self_eq_zero (i j : Fin g) : sym (0 : Point3 g) i j = 0 := by simp [sym]

section
variable (profileMoment : ThetaAnalyticFoundations)
include profileMoment

theorem optional_coordinate_admissible (i : Option (Fin g)) : HasExpGrowthOnReals (optionalCoordinate i) := by
  cases i
  exacts [exp_growth_one profileMoment, exp_growth_coord profileMoment _]

theorem scaledTheta_hasHeatDerivative (theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative) {Λ : ℕ} (hΛ : 0 < Λ) (a b : Fin g → ℝ) : analyticDeriv (scaleChain Λ a b) := fun F p hF hp => by
  have f : HeatEquationFunctional (scaleChain Λ a b) := (profileMoment g).2.2.2.2.2.2.1 _ _ _ hΛ
  have t1 := fun k => exp_growth_mul profileMoment (exp_growth_mul profileMoment hF (exp_growth_coord profileMoment k)) (exp_growth_associated_function profileMoment p.2)
  have t2 := fun q : Fin g × Fin g => exp_growth_mul profileMoment (exp_growth_mul profileMoment (exp_growth_mul profileMoment hF (exp_growth_coord profileMoment q.1)) (exp_growth_coord profileMoment q.2)) (exp_growth_associated_function profileMoment p.2)
  refine ⟨(theta_series_analytic_derivative g Λ a b F p hΛ hF hp).1, fun ξ => ((theta_series_analytic_derivative g Λ a b F p hΛ hF hp).2 ξ).trans ?_⟩
  simp only [segmentProfile]
  rw [← f.sum2 profileMoment hp _ _ t1, ← f.sum2 profileMoment hp _ _ t2, ← f.add' hp (exp_growth_sum profileMoment _ fun q => exp_growth_mul profileMoment (exp_growth_const profileMoment _) (t2 q))
    (exp_growth_sum profileMoment _ fun q => exp_growth_mul profileMoment (exp_growth_const profileMoment _) (t1 q))]
  refine congrArg (scaleChain Λ a b · p.1) (funext fun u => ?_)
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, mul_sum, sum_mul, add_mul]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring) (sum_congr rfl fun _ _ => by ring)

theorem charTheta_hasHeatDerivative (theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative) (c : LayeredIndex g M) : analyticDeriv (InputCodeIndex M c) := fun F p hF hp => by
  obtain ⟨a, b⟩ := scaledTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative one_pos (fun j => -((c (.inr j) : ℕ) : ℝ) / M) (fun j => ((c (.inl j) : ℕ) : ℝ) / M) F p hF hp
  refine ⟨analyticAt_const.mul a, fun ξ => (DFunLike.congr_fun (fderiv_const_mul a.differentiableAt _) ξ).trans ?_⟩
  rw [ContinuousLinearMap.smul_apply, b, smul_eq_mul, mul_add, mul_sum, mul_sum]
  exact congrArg₂ _ (sum_congr rfl fun _ _ => mul_left_comm _ _ _) (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem fderiv_segmentProfile_zDirection {ν : (sameValueAt g → ℂ) → Point3 g → ℂ} (h : analyticDeriv ν) {F : sameValueAt g → ℂ} (hF : HasExpGrowthOnReals F) {p : Point3 g × sameValueAt g} (hp : p.1 ∈ LevelFunction g) (k : Fin g)
    (ε : ℂ) : fderiv ℂ (segmentProfile ν F) p (0, ε • Pi.single k 1) = ε * segmentProfile ν (fun u => F u * u k) p := by
  rw [(h F p hF (mem_analytic_domain_of_mem_level_set profileMoment hp)).2]
  simp [killing_self_eq_zero, Pi.single_apply]

theorem baseTheta_hasHeatDerivative (theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative) (hM : BoxInputIndex g M) : analyticDeriv (thetaChar (g := g) M 0 0) :=
  scaledTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative (by have := Nat.le_of_dvd hM.scaled_adjoint_product_nonneg hM.2; omega) _ _

theorem special_closure_of_analytic_curve (i j : Option (Fin g)) : HasExpGrowthOnReals (BinaryField i j) := exp_growth_mul profileMoment (optional_coordinate_admissible profileMoment i) (optional_coordinate_admissible profileMoment j)

attribute [local irreducible] scaleChain InputCodeIndex thetaChar P.zeroCharTheta

theorem theta_moment_family_property {ν : (sameValueAt g → ℂ) → Point3 g → ℂ} (h : analyticDeriv ν) {v : Point3 g} (hWitness : v ∈ LevelFunction g) : AnalyticCoordinateData fun i j t => segmentProfile ν (BinaryField i j) (v, t) := by
  refine ⟨fun i => by simp only [show BinaryField none i = BinaryField i none from funext fun _ => mul_comm _ _], fun i j t ε => ?_⟩
  have hProfileAt := special_closure_of_analytic_curve profileMoment i none
  refine ((h _ (v, t) hProfileAt (mem_analytic_domain_of_mem_level_set profileMoment hWitness)).1.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const 0 v).prodMk
    ((((hasDerivAt_id' (0 : ℂ)).const_mul ε).smul_const (Pi.single j 1 : sameValueAt g)).const_add t)) (by simp)).congr_deriv ?_
  rw [mul_one, fderiv_segmentProfile_zDirection profileMoment h hProfileAt hWitness, show (fun u => BinaryField i none u * u j) = BinaryField i (some j) from funext fun u => by simp [BinaryField, optionalCoordinate]]

variable {G : Set (Point3 g × sameValueAt g → ℂ)} {b : ℕ}

theorem quadratic_limit_of_bounded_defect {ν : (sameValueAt g → ℂ) → Point3 g → ℂ} (h : analyticDeriv ν) {F : sameValueAt g → ℂ} (hF : HasExpGrowthOnReals F) (π : Point3 g × sameValueAt g → Point3 g × sameValueAt g)
    (hπ : ∀ p, (π p).1 = p.1) (η : Point3 g × sameValueAt g) (h1 : ∀ k, Q (thetaNonvanishingDomain g M) G b fun p => normalizedTheta M ν (fun u => F u * u k) (π p))
    (h2 : η.1 = 0 ∨ ∀ k l, Q (thetaNonvanishingDomain g M) G b fun p => normalizedTheta M ν (fun u => F u * u k * u l) (π p)) :
    Q (thetaNonvanishingDomain g M) G b fun p => fderiv ℂ (segmentProfile ν F) (π p) η / zeroCharTheta M p.1 := by
  refine ((Q.sum2 univ (F := fun (q : Fin g × Fin g) p => Real.pi * I * sym η.1 q.1 q.2 *
    normalizedTheta M ν (fun u => F u * u q.1 * u q.2) (π p)) fun q _ => ?_).add
      (Q.sum2 univ fun k _ => (h1 k).computable_nat_mul (η.2 k))).congr fun p hp => ?_
  · exact h2.elim (fun e => (Q.c b 0).congr fun _ _ => by rw [e, killing_self_eq_zero, mul_zero, zero_mul]) fun h => (h _ _).computable_nat_mul _
  · rw [(h F _ hF (mem_analytic_domain_of_mem_level_set profileMoment (hπ p ▸ hp.1))).2]
    simp only [add_div, sum_div, mul_div_assoc, normalizedTheta, hπ]

variable (thetaDecomposition_holds : ThetaDecomposition2) (auxInput5 : NormalizedThetaEstimates) (hM : BoxInputIndex g M)
include hM

include auxInput5 in
theorem quotient_analytic_fderiv (theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative) {ν : (sameValueAt g → ℂ) → Point3 g → ℂ} (h : analyticDeriv ν) {F : sameValueAt g → ℂ} (hF : HasExpGrowthOnReals F) (π : Point3 g × sameValueAt g →L[ℂ] Point3 g × sameValueAt g)
    (hπ : ∀ p, (π p).1 = p.1) {p : Point3 g × sameValueAt g} (hp : p ∈ thetaNonvanishingDomain g M) :
    AnalyticAt ℂ (fun p => normalizedTheta M ν F (π p)) p ∧ ∀ ξ, fderiv ℂ (fun p => normalizedTheta M ν F (π p)) p ξ =
      fderiv ℂ (segmentProfile ν F) (π p) (π ξ) / zeroCharTheta M p.1 -
        normalizedTheta M ν F (π p) * (fderiv ℂ (segmentProfile (thetaChar M 0 0) 1) (zeroSecondProjection g p) (zeroSecondProjection g ξ) / zeroCharTheta M p.1) := by
  have a1 := (h F (π p) hF (mem_analytic_domain_of_mem_level_set profileMoment (hπ p ▸ hp.1))).1
  have a2 := (baseTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative hM 1 (zeroSecondProjection g p) (exp_growth_one profileMoment) (mem_analytic_domain_of_mem_level_set profileMoment hp.1)).1
  have n : segmentProfile (thetaChar M 0 0) 1 (zeroSecondProjection g p) ≠ 0 := baseTheta_eq_segmentProfile (M := M) p ▸ theta_normalizer_ne_zero auxInput5 hM hp.1
  simp only [normalizedTheta, hπ]
  simp only [baseTheta_eq_segmentProfile]
  refine ⟨(a1.comp (π.analyticAt p)).div (a2.comp ((zeroSecondProjection g).analyticAt p)) n, fun ξ => ?_⟩
  simp only [div_eq_mul_inv]
  rw [HasFDerivAt.fderiv (f := fun p => segmentProfile ν F (π p) * (segmentProfile (thetaChar M 0 0) 1 (zeroSecondProjection g p))⁻¹)
    ((a1.differentiableAt.hasFDerivAt.comp p π.hasFDerivAt).mul ((hasDerivAt_inv n).comp_hasFDerivAt p
      (a2.differentiableAt.hasFDerivAt.comp p (zeroSecondProjection g).hasFDerivAt)))]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp]
  ring

omit profileMoment in
include auxInput5 in
theorem theta_factors_ne_zero_and_den_eq_prod_det {p : Point3 g × sameValueAt g} (hWitness : p.1 ∈ LevelFunction g) : (∀ i, normalizedTheta M (thetaChar M (hIdem4 (some i)) 0) (BinaryField none none) (zeroSecondProjection g p) ≠ 0) ∧
    den M (.inr false) p = (∏ i, normalizedTheta M (thetaChar M (hIdem4 (some i)) 0) (BinaryField none none) (zeroSecondProjection g p)) * (firstMomentMatrix M p.1).det := by
  have n : ∀ i, thetaChar M (hIdem4 (some i)) 0 1 p.1 ≠ 0 := fun i => by simpa [hIdem4] using ((auxInput5 g M hM).2.2 _ hWitness).1 (some i) none 0
  simp only [den, digitIndex_zeroDomain, basis_none, basis_some]
  refine ⟨fun i => div_ne_zero (n i) (theta_normalizer_ne_zero auxInput5 hM hWitness), ?_⟩
  rw [← det_diagonal, ← det_mul]
  refine congrArg det (Matrix.ext fun i j => ?_)
  rw [diagonal_mul, firstMomentMatrix, of_apply, of_apply, mul_comm, div_mul_div_cancel₀ (n i)]

omit profileMoment in
include auxInput5 in
theorem den_ne_zero5 (a) {p : Point3 g × sameValueAt g} (hp : p ∈ thetaNonvanishingDomain g M) : den M a p ≠ 0 := by
  have k := (auxInput5 g M hM).2.2 _ hp.1
  rcases a with k' | _ | _
  · simp only [den, digitIndex_zeroDomain, basis_none]
    exact div_ne_zero (k.1 _ _ _) (theta_normalizer_ne_zero auxInput5 hM hp.1)
  · rw [(theta_factors_ne_zero_and_den_eq_prod_det auxInput5 hM hp.1).2]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => (theta_factors_ne_zero_and_den_eq_prod_det auxInput5 hM hp.1).1 i) k.2.1
  · simp only [den, normalizedTheta, eval_none]
    exact div_ne_zero hp.2 (theta_normalizer_ne_zero auxInput5 hM hp.1)

theorem isOpen_nonvanishingDomain (theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative) : IsOpen (thetaNonvanishingDomain g M) :=
  isOpen_iff_mem_nhds.2 fun p hp => inter_mem (((profileMoment g).2.2.2.2.1.preimage continuous_fst).mem_nhds hp.1)
    (((baseTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative hM _ p (special_closure_of_analytic_curve profileMoment none none) (mem_analytic_domain_of_mem_level_set profileMoment hp.1)).1.continuousAt.eventually_ne
      ((eval_none (thetaChar M 0 0) p).trans_ne hp.2)).mono fun q h => (eval_none (thetaChar M 0 0) q).symm.trans_ne h)

include thetaDecomposition_holds
theorem exists_char_expansion (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ) : ∃ z : LayeredIndex g M → ℂ, ∀ F, HasExpGrowthOnReals F → ∀ p : Point3 g × sameValueAt g, p.1 ∈ LevelFunction g →
    normalizedTheta M (thetaChar M k c) F p = ∑ d, z d * normalizedTheta M (InputCodeIndex M d) F p := by
  obtain ⟨z, -, hz⟩ := thetaDecomposition_holds g M k c hM.scaled_adjoint_product_nonneg hM.abs_weighted_sum_le2
  refine ⟨z, fun F hF p hp => ?_⟩
  simp only [normalizedTheta, segmentProfile, hz _ (exp_growth_mul profileMoment hF (exp_growth_associated_function profileMoment p.2)) _ (mem_analytic_domain_of_mem_level_set profileMoment hp), sum_div, mul_div_assoc]

theorem closure_of_char_expansion (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ) {F : sameValueAt g → ℂ} (hF : HasExpGrowthOnReals F) (π : Point3 g × sameValueAt g → Point3 g × sameValueAt g)
    (hπ : ∀ p, (π p).1 = p.1) (h : ∀ d, Q (thetaNonvanishingDomain g M) G b fun p => normalizedTheta M (InputCodeIndex M d) F (π p)) :
    Q (thetaNonvanishingDomain g M) G b fun p => normalizedTheta M (thetaChar M k c) F (π p) := by
  obtain ⟨z, hz⟩ := exists_char_expansion profileMoment thetaDecomposition_holds hM k c
  exact (Q.sum2 univ fun d _ => (h d).computable_nat_mul (z d)).congr fun p hp => hz F hF _ (hπ p ▸ hp.1)

theorem closure_zeroProjection_deg_one (k : Fin g → ℤ) (c : SymplecticIndex g → ℕ) (i j : Option (Fin g)) :
    Q (thetaNonvanishingDomain g M) (normalizedThetaGenerators g M) 1 fun p => normalizedTheta M (thetaChar M k c) (BinaryField i j) (zeroSecondProjection g p) :=
  closure_of_char_expansion profileMoment thetaDecomposition_holds hM k c (special_closure_of_analytic_curve profileMoment i j) (zeroSecondProjection g) (fun _ => rfl) fun d => .gen (.inl ⟨d, i, j, rfl⟩)

theorem closure_baseNormalized_deg_one (i : Option (Fin g)) : Q (thetaNonvanishingDomain g M) (normalizedThetaGenerators g M) 1 (normalizedTheta M (thetaChar M 0 0) (BinaryField i none)) :=
  closure_of_char_expansion profileMoment thetaDecomposition_holds hM 0 0 (special_closure_of_analytic_curve profileMoment i none) (fun p => p) (fun _ => rfl) fun d => .gen (.inr ⟨d, i, rfl⟩)

attribute [local irreducible] normalizedTheta

theorem closure_denominator (a) : Q (thetaNonvanishingDomain g M) (normalizedThetaGenerators g M) (g + 1) (den M a) := by
  rcases a with k | _ | _
  · exact (closure_zeroProjection_deg_one profileMoment thetaDecomposition_holds hM _ _ none none).mono (by omega)
  · exact (Q.det (d := 1) (A := fun p => of fun i j => normalizedTheta M (thetaChar M (hIdem4 (some i)) 0) (BinaryField (some j) none) (zeroSecondProjection g p)) fun i j =>
      closure_zeroProjection_deg_one profileMoment thetaDecomposition_holds hM _ _ (some j) none).mono (by rw [Fintype.card_fin]; omega)
  · exact (closure_baseNormalized_deg_one profileMoment thetaDecomposition_holds hM none).mono (by omega)

include auxInput5
theorem closure_generatorSystem (a) : Q (thetaNonvanishingDomain g M) (hOneLe11 g M) (6 * g + 3) fun p => hCoeffZeroNe M a p.1 := by
  have up : ∀ {d f}, Q (thetaNonvanishingDomain g M) (normalizedThetaGenerators g M) d f → Q (thetaNonvanishingDomain g M) (hOneLe11 g M) d f := Q.le Set.subset_union_left
  have hGen18 : ∀ a, Q (thetaNonvanishingDomain g M) (hOneLe11 g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a0 : ∀ c i, Q (thetaNonvanishingDomain g M) (hOneLe11 g M) 1 fun p => normalizedTheta M (InputCodeIndex M c) (BinaryField i none) (zeroSecondProjection g p) := fun c i => up (.gen (.inl ⟨c, i, _, rfl⟩))
  have B : ∀ i j, Q (thetaNonvanishingDomain g M) (hOneLe11 g M) 2 fun p => firstMomentMatrix M p.1 i j := fun i j =>
    ((up (closure_zeroProjection_deg_one profileMoment thetaDecomposition_holds hM (hIdem4 (some i)) 0 (some j) none)).mul
      (hGen18 (.inl ((some i, none), fun _ => ⟨0, hM.scaled_adjoint_product_nonneg⟩)))).congr fun p hp => by
        show _ = _ * (normalizedTheta M (thetaChar M (hIdem4 (some i) + 0) 0) _ _)⁻¹
        rw [add_zero, digitIndex_zeroDomain, digitIndex_zeroDomain, basis_none, basis_some, ← div_eq_mul_inv, div_div_div_cancel_right₀ (theta_normalizer_ne_zero auxInput5 hM hp.1), firstMomentMatrix, of_apply]
  have D : ∀ i j, Q (thetaNonvanishingDomain g M) (hOneLe11 g M) (Fintype.card (Fin g) * 2) fun p => ((firstMomentMatrix M p.1).updateRow j (Pi.single i 1)).det :=
    fun i j => Q.det fun k l => by
      simp only [updateRow_apply]; split_ifs
      exacts [Q.c _ _, B k l]
  have A : ∀ i j, Q (thetaNonvanishingDomain g M) (hOneLe11 g M) (3 * g + 1) fun p => (firstMomentMatrix M p.1)⁻¹ i j := fun i j =>
    ((((hGen18 (.inr false)).mul (Q.abelianProd univ (k := fun _ => 1) fun i => up (closure_zeroProjection_deg_one profileMoment thetaDecomposition_holds hM (hIdem4 (some i)) 0 none none))).mul
      (D i j)).mono (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; omega)).congr fun p hp => by
      rw [inv_apply_eq_det_updateRow, (theta_factors_ne_zero_and_den_eq_prod_det auxInput5 hM hp.1).2, mul_inv, mul_right_comm _⁻¹,
        inv_mul_cancel₀ (prod_ne_zero_iff.2 fun i _ => (theta_factors_ne_zero_and_den_eq_prod_det auxInput5 hM hp.1).1 i), one_mul]
  rcases a with (c | ⟨c, i⟩ | k) | k | k <;> simp only [hCoeffZeroNe, twistedBlock, Sum.elim_inl, Sum.elim_inr]
  · exact ((a0 c none).mono (by omega)).congr fun p _ => by rw [digitIndex_zeroDomain, basis_none]
  · refine ((Q.sum2 univ fun j _ => (A j i).mul (a0 c (some j))).mono (by omega)).congr fun p hp => ?_
    simp only [digitIndex_zeroDomain, basis_some, ← mul_div_assoc, ← sum_div]
    rw [← (theta_moment_properties profileMoment M c).sum2 profileMoment (mem_analytic_domain_of_mem_level_set profileMoment hp.1) _ _ (exp_growth_coord profileMoment)]
    exact congrArg (InputCodeIndex M c · p.1 / _) (funext fun u => by simp [hLt2, vecMul, dotProduct, mul_comm])
  · exact ((hGen18 (.inl k)).mono (by omega)).congr fun p _ => by simp only [den, digitIndex_zeroDomain, basis_none, inv_div]
  · exact (B _ _).mono (by omega)
  · refine ((Q.sum2 univ fun l _ => (Q.sum2 univ fun m _ => (A m k.1).mul
      (up (closure_zeroProjection_deg_one profileMoment thetaDecomposition_holds hM 0 0 (some m) (some l)))).mul (A l k.2)).mono (by omega)).congr fun p _ => ?_
    simp only [logHeight2, mul_supported, Matrix.mul_apply, transpose_apply, of_apply, digitIndex_zeroDomain]
    rfl

theorem closure_normalized_charTheta (theta_quartic_addition_holds : ThetaQuarticAdditionFormula) (theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative) (c i j) : Q (thetaNonvanishingDomain g M) (hOneLe11 g M) 8 (normalizedTheta M (InputCodeIndex M c) (BinaryField i j)) := by
  have up : ∀ {d f}, Q (thetaNonvanishingDomain g M) (normalizedThetaGenerators g M) d f → Q (thetaNonvanishingDomain g M) (hOneLe11 g M) d f := Q.le Set.subset_union_left
  have hGen18 : ∀ a, Q (thetaNonvanishingDomain g M) (hOneLe11 g M) 1 fun p => (den M a p)⁻¹ := fun a => .gen (.inr ⟨a, rfl⟩)
  have a1 : ∀ c i, Q (thetaNonvanishingDomain g M) (hOneLe11 g M) 1 (normalizedTheta M (InputCodeIndex M c) (BinaryField i none)) := fun c i => up (.gen (.inr ⟨c, i, rfl⟩))
  have a0 : ∀ c i j, Q (thetaNonvanishingDomain g M) (hOneLe11 g M) 1 fun p => normalizedTheta M (InputCodeIndex M c) (BinaryField i j) (zeroSecondProjection g p) :=
    fun c i j => up (.gen (.inl ⟨c, i, j, rfl⟩))
  rcases j with _ | j
  · exact (a1 c i).mono (by omega)
  rcases i with _ | i
  · exact ((a1 c j).mono (by omega)).congr fun p _ => digitIndex_congr (fun _ => mul_comm _ _) p
  have hUpperBounds := fun k => up (closure_baseNormalized_deg_one profileMoment thetaDecomposition_holds hM k)
  have H : ∀ c, Q (thetaNonvanishingDomain g M) (hOneLe11 g M) 5 fun p => normalizedTheta M (InputCodeIndex M c) (BinaryField i j) p * normalizedTheta M (thetaChar M 0 0) (BinaryField none none) p -
      normalizedTheta M (InputCodeIndex M c) (BinaryField i none) p * normalizedTheta M (thetaChar M 0 0) (BinaryField j none) p - normalizedTheta M (InputCodeIndex M c) (BinaryField j none) p * normalizedTheta M (thetaChar M 0 0) (BinaryField i none) p +
      normalizedTheta M (InputCodeIndex M c) (BinaryField none none) p * normalizedTheta M (thetaChar M 0 0) (BinaryField i j) p := fun c => by
    obtain ⟨z, hz⟩ := quartic_product_expansion profileMoment thetaDecomposition_holds theta_quartic_addition_holds hM c
    refine ((hGen18 (.inl ((none, none), c))).mul (Q.sum2 univ fun d _ => (((a1 (d.2 0) none).mul (a1 (d.2 1) none)).computable_nat_mul (z d)).mul
      (((((a0 (d.2 2) i j).mul (a0 (d.2 3) none none)).add ((a0 (d.2 2) i none).mul (a0 (d.2 3) j none))).add
        ((a0 (d.2 2) j none).mul (a0 (d.2 3) i none))).add ((a0 (d.2 2) none none).mul (a0 (d.2 3) i j))))).congr fun p hp => ?_
    have := second_order_addition_identity (theta_moment_family_property profileMoment (charTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative c) hp.1) (theta_moment_family_property profileMoment (baseTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative hM) hp.1)
      (fun d : (LayeredIndex g M × LayeredIndex g M × LayeredIndex g M) × (Fin 4 → LayeredIndex g M) => theta_moment_family_property profileMoment (charTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative (d.2 2)) hp.1)
      (fun d => theta_moment_family_property profileMoment (charTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative (d.2 3)) hp.1)
      (z := fun d => z d * (segmentProfile (InputCodeIndex M (d.2 0)) (BinaryField none none) p * segmentProfile (InputCodeIndex M (d.2 1)) (BinaryField none none) p))
      (K := thetaChar M 0 (fun i => c i) 1 p.1 * zeroCharTheta M p.1) (s := p.2)
      (fun t => by
        have := hz _ (mem_analytic_domain_of_mem_level_set profileMoment hp.1) (p.2 + t) (p.2 - t)
        rw [show (1 / 2 : ℂ) • (p.2 + t + (p.2 - t)) = p.2 by module,
          show (1 / 2 : ℂ) • (p.2 + t - (p.2 - t)) = t by module] at this
        simp only [eval_none, ← mul_assoc] at this ⊢
        exact this) i j
    have n1 := theta_normalizer_ne_zero auxInput5 hM hp.1
    have e := congrArg (· / zeroCharTheta M p.1 ^ 4) this
    simp only [sum_div, Prod.mk.eta] at e
    rw [eq_inv_mul_iff_mul_eq₀ (den_ne_zero5 auxInput5 hM _ hp)]
    refine Eq.trans ?_ (e.trans (sum_congr rfl fun d _ => ?_))
    · show normalizedTheta M (thetaChar M (0 + 0) _) _ _ * _ = _
      rw [add_zero, digitIndex_zeroDomain, congrArg (thetaChar M 0 _ · p.1) basis_none]
      simp only [normalizedTheta]; field_simp
    · simp only [normalizedTheta, show zeroSecondProjection g p = (p.1, 0) from rfl]; ring
  obtain ⟨z, hz⟩ := exists_char_expansion profileMoment thetaDecomposition_holds hM 0 0
  have hDigitProdSix : Q (thetaNonvanishingDomain g M) (hOneLe11 g M) 6 (normalizedTheta M (thetaChar M 0 0) (BinaryField i j)) := ((hGen18 (.inr true)).mul
    (((Q.sum2 univ fun d _ => (H d).computable_nat_mul (z d)).computable_nat_mul (1 / 2)).add (((hUpperBounds i).mul (hUpperBounds j)).mono (by omega)))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (den_ne_zero5 auxInput5 hM _ hp), den]
      simp only [mul_add (z _), mul_sub (z _), ← mul_assoc (z _), sum_add_distrib, sum_sub_distrib, ← sum_mul,
        ← hz _ (special_closure_of_analytic_curve profileMoment _ _) p hp.1]
      ring
  exact ((hGen18 (.inr true)).mul (((((H c).mono (by omega)).add (((a1 c i).mul (hUpperBounds j)).mono (by omega))).add
    (((a1 c j).mul (hUpperBounds i)).mono (by omega))).sub2 ((a1 c none).mul hDigitProdSix))).congr fun p hp => by
      rw [eq_inv_mul_iff_mul_eq₀ (den_ne_zero5 auxInput5 hM _ hp), den]; ring

theorem extended_group_law_consequences (theta_quartic_addition_holds : ThetaQuarticAdditionFormula) (quartic_theta_moment_degree_bound : QuarticThetaMomentDegreeBound) (theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative) (ξ : Point3 g × sameValueAt g) (hb : 100 * (6 * g + 3) ≤ b)
    (h3 : ξ.1 = 0 ∨ ∀ c i k l, Q (thetaNonvanishingDomain g M) (hOneLe11 g M) b fun p => normalizedTheta M (InputCodeIndex M c) (fun u => BinaryField i none u * u k * u l) p) :
    ∀ f ∈ hOneLe11 g M, AnalyticOnNhd ℂ f (thetaNonvanishingDomain g M) ∧ Q (thetaNonvanishingDomain g M) (hOneLe11 g M) (g + 4 + b) fun p => fderiv ℂ f p ξ := by
  have u4 : ∀ c i j k l F, (∀ u, F u = optionalCoordinate i u * optionalCoordinate j u * optionalCoordinate k u * optionalCoordinate l u) →
      Q (thetaNonvanishingDomain g M) (hOneLe11 g M) b fun p => normalizedTheta M (InputCodeIndex M c) F (zeroSecondProjection g p) := fun c i j k l F e => by
    obtain ⟨P, p1, p2⟩ := quartic_theta_moment_degree_bound g M hM c i j k l
    exact ((Q.eval (closure_generatorSystem profileMoment thetaDecomposition_holds auxInput5 hM) p1).mono hb).congr fun p hp => by rw [digitIndex_zeroDomain, funext e]; exact p2 _ hp.1
  have d0 : Q (thetaNonvanishingDomain g M) (hOneLe11 g M) b fun p => fderiv ℂ (segmentProfile (thetaChar M 0 0) 1) (zeroSecondProjection g p) (zeroSecondProjection g ξ) / zeroCharTheta M p.1 :=
    quadratic_limit_of_bounded_defect profileMoment (baseTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative hM) (exp_growth_one profileMoment) (zeroSecondProjection g) (fun _ => rfl) _
      (fun k => closure_of_char_expansion profileMoment thetaDecomposition_holds hM 0 0 (exp_growth_mul profileMoment (exp_growth_one profileMoment) (exp_growth_coord profileMoment k)) (zeroSecondProjection g) (fun _ => rfl) fun d =>
        u4 d none k none none _ fun u => by simp [optionalCoordinate])
      (.inr fun k l => closure_of_char_expansion profileMoment thetaDecomposition_holds hM 0 0 (exp_growth_mul profileMoment (exp_growth_mul profileMoment (exp_growth_one profileMoment) (exp_growth_coord profileMoment k)) (exp_growth_coord profileMoment l)) (zeroSecondProjection g) (fun _ => rfl)
        fun d => u4 d none k l none _ fun u => by simp [optionalCoordinate])
  have hDerivAnalytic : ∀ f ∈ normalizedThetaGenerators g M, AnalyticOnNhd ℂ f (thetaNonvanishingDomain g M) ∧ Q (thetaNonvanishingDomain g M) (hOneLe11 g M) (1 + b) fun p => fderiv ℂ f p ξ := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    · have d := fun p => quotient_analytic_fderiv profileMoment auxInput5 hM theta_series_analytic_derivative (charTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative c) (special_closure_of_analytic_curve profileMoment i j) (zeroSecondProjection g) (fun _ => rfl) (p := p)
      exact ⟨fun p hp => (d p hp).1, (((quadratic_limit_of_bounded_defect profileMoment (charTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative c) (special_closure_of_analytic_curve profileMoment i j) (zeroSecondProjection g) (fun _ => rfl) (zeroSecondProjection g ξ) (fun k =>
        u4 c i j k none _ fun u => (mul_one _).symm) (.inr fun k l => u4 c i j k l _ fun u => rfl)).mono
          (by omega)).sub2 ((Q.gen (.inl (.inl ⟨c, i, j, rfl⟩))).mul d0)).congr fun p hp => (d p hp).2 ξ⟩
    · have d := fun p => quotient_analytic_fderiv profileMoment auxInput5 hM theta_series_analytic_derivative (charTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative c) (special_closure_of_analytic_curve profileMoment i none) (.id ℂ _) (fun _ => rfl) (p := p)
      simp only [ContinuousLinearMap.id_apply] at d
      exact ⟨fun p hp => (d p hp).1, (((quadratic_limit_of_bounded_defect profileMoment (charTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative c) (special_closure_of_analytic_curve profileMoment i none) (fun p => p) (fun _ => rfl) ξ (fun k =>
        ((closure_normalized_charTheta profileMoment thetaDecomposition_holds auxInput5 hM theta_quartic_addition_holds theta_series_analytic_derivative c i k).mono (by omega)).congr fun p _ => digitIndex_congr (fun u => by simp [BinaryField, optionalCoordinate]) p)
          (h3.imp id fun h => h c i)).mono (by omega)).sub2 ((Q.gen (.inl (.inr ⟨c, i, rfl⟩))).mul d0)).congr
            fun p hp => (d p hp).2 ξ⟩
  rintro f (h | ⟨a, rfl⟩)
  · exact (hDerivAnalytic f h).imp id fun h => h.mono (by omega)
  · exact (Q.inv2 (Q.analyticOnNhd_and_fderiv (isOpen_nonvanishingDomain profileMoment hM theta_series_analytic_derivative) Set.subset_union_left ξ hDerivAnalytic (closure_denominator profileMoment thetaDecomposition_holds hM a)) (fun _ => den_ne_zero5 auxInput5 hM a)
      (.inr ⟨a, rfl⟩)).imp id fun h => h.mono (by omega)

theorem finiteForm_derivative_closure (theta_quartic_addition_holds : ThetaQuarticAdditionFormula) (quartic_theta_moment_degree_bound : QuarticThetaMomentDegreeBound) (theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative) (ξ : Point3 g × sameValueAt g) : ∀ f ∈ hOneLe11 g M, AnalyticOnNhd ℂ f (thetaNonvanishingDomain g M) ∧
    Q (thetaNonvanishingDomain g M) (hOneLe11 g M) (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) fun p => fderiv ℂ f p ξ := by
  refine extended_group_law_consequences profileMoment thetaDecomposition_holds auxInput5 hM theta_quartic_addition_holds quartic_theta_moment_degree_bound theta_series_analytic_derivative ξ (by omega) (.inr fun c i k l => (Q.analyticOnNhd_and_fderiv (isOpen_nonvanishingDomain profileMoment hM theta_series_analytic_derivative) subset_rfl _
    (extended_group_law_consequences profileMoment thetaDecomposition_holds auxInput5 hM theta_quartic_addition_holds quartic_theta_moment_degree_bound theta_series_analytic_derivative (0, (1 : ℂ) • Pi.single l 1) le_rfl (.inl rfl))
      (closure_normalized_charTheta profileMoment thetaDecomposition_holds auxInput5 hM theta_quartic_addition_holds theta_series_analytic_derivative c i k)).2.congr fun p hp => ?_)
  have d := (quotient_analytic_fderiv profileMoment auxInput5 hM theta_series_analytic_derivative (charTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative c) (special_closure_of_analytic_curve profileMoment i k) (.id ℂ _) (fun _ => rfl) hp).2 (0, (1 : ℂ) • Pi.single l 1)
  simp only [ContinuousLinearMap.id_apply] at d
  rw [show zeroSecondProjection g (0, (1 : ℂ) • Pi.single l 1) = 0 from rfl, map_zero, zero_div, mul_zero, sub_zero,
    fderiv_segmentProfile_zDirection profileMoment (charTheta_hasHeatDerivative profileMoment theta_series_analytic_derivative c) (special_closure_of_analytic_curve profileMoment i k) hp.1, one_mul, ← normalizedTheta] at d
  exact (digitIndex_congr (fun u => by simp [BinaryField, optionalCoordinate]) p).trans d.symm
end

theorem thetaDifferentialClosure_proof (profileMoment : ThetaAnalyticFoundations) (thetaDecomposition_holds : ThetaDecomposition2) (theta_quartic_addition_holds : ThetaQuarticAdditionFormula) (auxInput5 : NormalizedThetaEstimates) (quartic_theta_moment_degree_bound : QuarticThetaMomentDegreeBound) (theta_series_analytic_derivative : ThetaSeriesAnalyticDerivative) : C.ThetaDifferentialClosure := fun g M hM => by
  have s0 : normalizedThetaGenerators g M ⊆ Set.range (thetaMomentWithZeroSlice M) := by
    rintro _ (⟨c, i, j, rfl⟩ | ⟨c, i, rfl⟩)
    exacts [⟨.inl (c, i, j), funext fun p => weighted_monomial_eq_normalized_theta (c, i, j) (zeroSecondProjection g p)⟩, ⟨.inr (c, i, none), funext (weighted_monomial_eq_normalized_theta (c, i, none))⟩]
  have hb : 4096 * (g + 1) ≤ M := by
    have h1 : g < 2 ^ g := Nat.lt_two_pow_self
    have h2 : 2 ^ (12 + g) ≤ slotDegree 2 (g + 8) := Nat.pow_le_pow_right two_pos (by show _ ≤ 2 ^ (g + 8); rw [pow_add]; omega)
    have h3 := (tower_mono_height (show 2 ≤ 3 by norm_num) (g + 8)).trans hM.1
    rw [pow_add] at h2
    omega
  have hb' : 8 + (g + 4 + (8 + (g + 4 + 100 * (6 * g + 3)))) ≤ M := by linarith
  refine ⟨_, inferInstance, den M, by simp [sq, two_mul], fun a => ⟨((closure_denominator profileMoment thetaDecomposition_holds hM a).le s0).doubleCoverPoly, fun _ => den_ne_zero5 auxInput5 hM a⟩,
    fun a => ?_⟩
  have q : Q (thetaNonvanishingDomain g M) (hOneLe11 g M) 8 (Sum.elim (thetaMomentWithZeroSlice M) (fun a p => (den M a p)⁻¹) a) := by
    rcases a with (a | a) | a
    · exact ((Q.gen (.inl (.inl ⟨a.1, a.2.1, a.2.2, rfl⟩))).mono (by omega)).congr fun p _ => weighted_monomial_eq_normalized_theta a (zeroSecondProjection g p)
    · exact (closure_normalized_charTheta profileMoment thetaDecomposition_holds auxInput5 hM theta_quartic_addition_holds theta_series_analytic_derivative _ _ _).congr fun p _ => weighted_monomial_eq_normalized_theta a p
    · exact (Q.gen (.inr ⟨a, rfl⟩)).mono (by omega)
  have k := fun ξ => Q.analyticOnNhd_and_fderiv (isOpen_nonvanishingDomain profileMoment hM theta_series_analytic_derivative) subset_rfl ξ (finiteForm_derivative_closure profileMoment thetaDecomposition_holds auxInput5 hM theta_quartic_addition_holds quartic_theta_moment_degree_bound theta_series_analytic_derivative ξ) q
  refine ⟨(k 0).1, fun ξ => (((k ξ).2.mono hb').le ?_).doubleCoverPoly⟩
  rintro f (h | ⟨a, rfl⟩)
  · obtain ⟨a, rfl⟩ := s0 h
    exact ⟨.inl a, rfl⟩
  · exact ⟨.inr a, rfl⟩

end ZilberPink3.C.ThetaDifferentialClosure
