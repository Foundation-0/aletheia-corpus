/- Reading edition
Defines a correction matrix and an associated holomorphic slice map using the Killing
adjoint, proves analyticity where the determinant is nonzero, and computes its derivative
at the identity.
-/

import P.PureShimura.A.AnalyticMatricesAndEigenprojections

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N.HolomorphicSliceChart
open Matrix Complex Filter Topology PureShimura2.Datum2 HermitianTransfer.B PureShimura2.N.ComplexStructureProjections
variable {D : Datum2}

theorem e2_mul_projector_of_fixed {y : Vec2 D.n ℝ} (h : y ∈ D.X) {ξ : Vec2 D.n ℂ} (e : D.pm y *ᵥ ξ = ξ) :
    D.e2 ξ * D.pm y = D.pm y ∧ D.e2 ξ *ᵥ permutationTags y = permutationTags y + I • ξ := by
  have a : ad D.L ℂ ξ * D.pm y = 0 := ad_mul_minusProj_eq_zero (ResidueVector h) e
  have b : ad D.L ℂ ξ *ᵥ permutationTags y = I • ξ := by rw [ad_mul_vec_antisymm, mulVec_eq_neg_I_of_minusProj_fixed (ResidueVector h) e, neg_smul, neg_neg]
  constructor
  · rw [e2, add_mul, add_mul, one_mul, smul_mul_assoc, pow_two, mul_assoc, a, mul_zero, smul_zero, add_zero, add_zero]
  · rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, ad_mulVec_self, smul_zero,
      smul_zero, add_zero]

variable (y₀ y₁ : Vec2 D.n ℝ)
def logHeight2 (g : SquareMatrix D.n ℂ) : SquareMatrix D.n ℂ := (killingMatrix2 D.L ℂ)⁻¹ * gᵀ * killingMatrix2 D.L ℂ
def M (g : SquareMatrix D.n ℂ) : SquareMatrix D.n ℂ := D.pm y₁ * logHeight2 g * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)
def Φ (g : SquareMatrix D.n ℂ) : Vec2 D.n ℂ := I • ((M y₀ y₁ g)⁻¹ *ᵥ ((D.pm y₁ * logHeight2 g) *ᵥ permutationTags y₀))
theorem killing_inv_mul : (killingMatrix2 D.L ℂ)⁻¹ * killingMatrix2 D.L ℂ = 1 := nonsing_inv_mul _ (killing_det_ne_zero (R := ℂ) D.mem).isUnit
theorem killingAdjoint_one : logHeight2 (1 : SquareMatrix D.n ℂ) = 1 := by rw [logHeight2, transpose_one, mul_one, killing_inv_mul]
theorem mul_adjoint_eq_one {g : SquareMatrix D.n ℂ} (a : isAutomorphismMatrix D g) : g * logHeight2 g = 1 := mul_eq_one_comm.1 (by
  rw [logHeight2, mul_assoc, mul_assoc, ← mul_assoc gᵀ, killing_invariant_of_automorphism a, killing_inv_mul])
theorem ht (t : ℂ) (Z : Vec2 D.n ℂ) : logHeight2 (1 + t • ad D.L ℂ Z) = 1 - t • ad D.L ℂ Z := by
  rw [logHeight2, transpose_add, transpose_one, transpose_smul, mul_assoc, add_mul, one_mul, smul_mul_assoc,
    eq_neg_of_add_eq_zero_left (ad_skew_killing Z), mul_add, mul_smul_comm, mul_neg, ← mul_assoc, killing_inv_mul, one_mul, smul_neg,
    sub_eq_add_neg]
theorem boundedNormalizedHeight (x : hasGraphSizeBound D.n) : BoundedEntries (analyticAtSubalgebra x) fun g : hasGraphSizeBound D.n => D.pm y₁ * logHeight2 g :=
  (BoundedEntries.const _).mul (((BoundedEntries.const _).mul (BoundedEntries.translateWitt (A := fun g : hasGraphSizeBound D.n => g) fun i j =>
    HermitianTransfer.DomainAnalyticity.partitionEntropy (Φ := fun g : hasGraphSizeBound D.n => g) analyticAt_id i j)).mul (BoundedEntries.const _))
theorem analytic_correctionMatrix (x : hasGraphSizeBound D.n) : BoundedEntries (analyticAtSubalgebra x) fun g : hasGraphSizeBound D.n => M y₀ y₁ g := ((boundedNormalizedHeight y₁ x).mul (BoundedEntries.const _)).add (BoundedEntries.const _)
variable {y₀ y₁}
theorem boundedEntries_inv {x : hasGraphSizeBound D.n} (d : (M y₀ y₁ x).det ≠ 0) : BoundedEntries (analyticAtSubalgebra x) fun g : hasGraphSizeBound D.n => (M y₀ y₁ g)⁻¹ :=
  fun i j => HermitianTransfer.DomainAnalyticity.analytic_at_inv_entry (F := fun g : hasGraphSizeBound D.n => M y₀ y₁ g) (analytic_correctionMatrix y₀ y₁ x) d i j
theorem analyticAt_chart {x : hasGraphSizeBound D.n} (d : (M y₀ y₁ x).det ≠ 0) : AnalyticAt ℂ (E := hasGraphSizeBound D.n) (Φ y₀ y₁) x :=
  vector_mem_analyticAt_iff.1 (((boundedEntries_inv d).modularAction ((boundedNormalizedHeight y₁ x).modularAction (HasPolynomialCoordinates.const _))).smul I)

variable (h₀ : y₀ ∈ D.X)
include h₀
theorem hSqLeCube : M y₀ y₀ 1 = 1 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := minusProj_idempotent (ResidueVector h₀)
  rw [M, killingAdjoint_one]
  linear_combination (norm := noncomm_ring) s₀ + s₀
theorem slicePoint_one_add_smul (t : ℂ) (Z : Vec2 D.n ℂ) :
    Φ y₀ y₀ (1 + t • ad D.L ℂ Z) = 0 + t • (M y₀ y₀ (1 + t • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z := by
  have p : D.pm y₀ * ad D.L ℂ (permutationTags y₀) = -I • D.pm y₀ := ratEmbed_mul (ResidueVector h₀)
  have p' : D.pm y₀ *ᵥ permutationTags y₀ = 0 := minusProj_mulVec_of_mulVec_zero (ad_mulVec_self _)
  have := I_mul_I
  rw [Φ, ht, ← mulVec_mulVec, sub_mulVec, one_mulVec, smul_mulVec, ad_mul_vec_antisymm Z, mulVec_sub, p', mulVec_smul, mulVec_neg,
    mulVec_mulVec Z, p, smul_mulVec, zero_sub, smul_neg, neg_neg, mulVec_smul, mulVec_smul]
  match_scalars
  grind
theorem fderiv_chart_one (Z : Vec2 D.n ℂ) : fderiv ℂ (E := hasGraphSizeBound D.n) (Φ y₀ y₀) (1 : SquareMatrix D.n ℂ) (ad D.L ℂ Z) = D.pm y₀ *ᵥ Z := by
  have d : (M y₀ y₀ 1).det ≠ 0 := by rw [hSqLeCube h₀, det_one]; exact one_ne_zero
  have l : ∀ A B : hasGraphSizeBound D.n, (M y₀ y₀ A).det ≠ 0 →
      DifferentiableAt ℂ (fun t : ℂ => (M y₀ y₀ (A + t • B))⁻¹ *ᵥ D.pm y₀ *ᵥ Z) 0 := fun A B d =>
    DifferentiableAt.comp 0 (g := fun g : hasGraphSizeBound D.n => (M y₀ y₀ g)⁻¹ *ᵥ D.pm y₀ *ᵥ Z) (f := fun t : ℂ => A + t • B) (by
      rw [zero_smul, add_zero]
      exact (vector_mem_analyticAt_iff.1 ((boundedEntries_inv d).modularAction (HasPolynomialCoordinates.const _))).differentiableAt) (by fun_prop)
  refine (coordinateTransformDerivatives (analyticAt_chart d).differentiableAt (l (1 : SquareMatrix D.n ℂ) (ad D.L ℂ Z) d) fun t => slicePoint_one_add_smul h₀ t Z).trans ?_
  change (M y₀ y₀ (1 + (0 : ℂ) • ad D.L ℂ Z))⁻¹ *ᵥ D.pm y₀ *ᵥ Z = _
  rw [zero_smul, add_zero, hSqLeCube h₀, inv_one, one_mulVec]
theorem change_support_weight_bound (h₁ : y₁ ∈ D.X) {g : SquareMatrix D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) :
    D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g ∧ D.pm y₁ *ᵥ logHeight2 g *ᵥ (permutationTags y₀ + I • Φ y₀ y₁ g) = 0 := by
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := minusProj_idempotent (ResidueVector h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := minusProj_idempotent (ResidueVector h₁)
  have e : M y₀ y₁ g *ᵥ Φ y₀ y₁ g = I • D.pm y₁ *ᵥ logHeight2 g *ᵥ permutationTags y₀ := by
    rw [Φ, mulVec_smul, mulVec_mulVec, mul_nonsing_inv _ d.isUnit, one_mulVec, mulVec_mulVec]
  have c : M y₀ y₁ g * D.pm y₀ = D.pm y₁ * M y₀ y₁ g := by
    rw [M]
    linear_combination (norm := noncomm_ring) (D.pm y₁ * logHeight2 g - (1 - D.pm y₁)) * s₀ - s₁ * (logHeight2 g * D.pm y₀ - (1 - D.pm y₀))
  have a : D.pm y₀ *ᵥ Φ y₀ y₁ g = Φ y₀ y₁ g := sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero d (by
    rw [mulVec_sub, mulVec_mulVec, c, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, s₁, sub_self]))
  refine ⟨a, ?_⟩
  rw [M, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y₀), a, one_mulVec, sub_self,
    mulVec_zero, add_zero] at e
  rw [mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, e, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
theorem modularAction (idealUnit : domainAutomorphismProperties) (h₁ : y₁ ∈ D.X) {g : SquareMatrix D.n ℂ} (d : (M y₀ y₁ g).det ≠ 0) (a : isAutomorphismMatrix D g) {y : Vec2 D.n ℝ}
    (t : D.IsAdjointDomainShift (Φ y₀ y₁ g) y₀ y) : movesTo D g y₁ y := by
  obtain ⟨hAdjoint, hKAddTwo⟩ := change_support_weight_bound h₀ h₁ d
  obtain ⟨m1, hm1⟩ := e2_mul_projector_of_fixed h₀ hAdjoint
  obtain ⟨-, n, -, c⟩ := (idealUnit D).2.2 y₀ h₀
  have b := mul_mem12 (isAutomorphismMatrix_inv a (mul_adjoint_eq_one a)) ((idealUnit D).1 _ (n _ hAdjoint))
  refine ((c _ _ b (transport6 h₀ h₁ b (by rw [mul_assoc, mul_assoc, m1, ← mul_assoc]; exact d)
    (by rwa [← mulVec_mulVec, hm1]))).2.1 g y a).2 ?_
  rw [← mul_assoc, mul_adjoint_eq_one a, one_mul]
  exact t

omit h₀
theorem relfinrank_bounds_of_orbit_card : ChartAnalyticityImplication := fun ch idealUnit D y₀ h₀ y₁ h₁ => by
  obtain ⟨-, -, d1, op⟩ := ((ch D).1 y₀ h₀).2 y₁ h₁
  have d : (M y₀ y₁ 1).det ≠ 0 := by rwa [M, killingAdjoint_one, mul_one]
  refine ⟨Φ y₀ y₁, analyticAt_chart d, fun Z e => e ▸ fderiv_chart_one h₀ Z, fun O hO => ?_⟩
  have ev : ∀ᶠ g in 𝓝 (1 : SquareMatrix D.n ℂ), (M y₀ y₁ g).det ≠ 0 :=
    (HermitianTransfer.DomainAnalyticity.analytic_at_det_of_entries (F := fun g : hasGraphSizeBound D.n => M y₀ y₁ g) (analytic_correctionMatrix y₀ y₁ (1 : SquareMatrix D.n ℂ))).continuousAt.eventually_ne d
  have e1 : Φ y₀ y₁ 1 = D.co y₀ y₁ := by rw [Φ, M, killingAdjoint_one, mul_one, co]
  have T : Tendsto (Φ y₀ y₁) (𝓝 1) (𝓝[{ξ | D.pm y₀ *ᵥ ξ = ξ}] D.co y₀ y₁) :=
    tendsto_nhdsWithin_iff.2 ⟨by rw [← e1]; exact (analyticAt_chart d).continuousAt, ev.mono fun g d => (change_support_weight_bound h₀ h₁ d).1⟩
  filter_upwards [ev, T (op _ (inter_mem hO self_mem_nhdsWithin))] with g d m a
  obtain ⟨y, ⟨o, hy⟩, e⟩ := m
  exact ⟨y, o, modularAction h₀ idealUnit h₁ d a (e ▸ (((ch D).1 y₀ h₀).2 y hy).2.1), e⟩

end PureShimura2.N.HolomorphicSliceChart
