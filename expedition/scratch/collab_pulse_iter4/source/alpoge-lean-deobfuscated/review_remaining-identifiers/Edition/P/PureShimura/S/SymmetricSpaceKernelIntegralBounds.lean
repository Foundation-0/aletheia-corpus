/- Reading edition
Develops eigenprojections for operators with A³ = −A, base-point normalizations, and
measure growth of displacement balls in the group, then bounds a tail integral of √(normᵏ)
to establish the kernel integral estimate.
-/

import Mathlib
import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms
set_option autoImplicit false

noncomputable section
namespace PureShimura2.SubdataAndModularForms
open Matrix Complex
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation
open EntrywiseAnalyticAt (Control domainActionMatrix hasFamilySizeWithAdvice blockMinGram tensor2)
open MeasureTheory Metric

theorem ad_ad_mulVec_eq_bracket {n : ℕ} (L : LieLattice2 n) (R : Type) [CommRing R] (x y : Fin n → R) :
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have hj : ∀ i j a b, (∑ l, ((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) -
      ∑ l, ((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R) = ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i j a b
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => ((M a b : ℤ) : R)) (L.jac i j)
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
    push_cast at h
    exact h
  ext a b
  simp only [ad, Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  have e1 : ∀ l, (∑ i, x i * ((L.c i a l : ℤ) : R)) * (∑ j, y j * ((L.c j l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ l, (∑ j, y j * ((L.c j a l : ℤ) : R)) * (∑ i, x i * ((L.c i l b : ℤ) : R)) =
      ∑ i, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) := by
    intro l; rw [Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp only [e1, e2]
  rw [Finset.sum_comm (f := fun l i => ∑ j, x i * y j * _), Finset.sum_comm (f := fun l i => ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)))]
  rw [← Finset.sum_sub_distrib]
  have hDiagEq2 : ∀ i, (∑ l, ∑ j, x i * y j * (((L.c i a l : ℤ) : R) * ((L.c j l b : ℤ) : R))) -
      ∑ l, ∑ j, x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R)) =
      ∑ j, x i * y j * ∑ k, ((L.c i k j : ℤ) : R) * ((L.c k a b : ℤ) : R) := by
    intro i
    rw [Finset.sum_comm, Finset.sum_comm (f := fun l j => x i * y j * (((L.c j a l : ℤ) : R) * ((L.c i l b : ℤ) : R))),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, hj]
  simp only [hDiagEq2]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc (∑ k, ∑ j, ∑ i, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R))
      = ∑ k, ∑ i, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun k _ => Finset.sum_comm
    _ = ∑ i, ∑ k, ∑ j, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, x i * ((L.c i k j : ℤ) : R) * y j * ((L.c k a b : ℤ) : R) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring

section Torsion3
variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)

theorem projector_plus_is_I_eigen (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) = I • ((-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_neg, mulVec_smul, mulVec_add, h3,
    Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem projector_minus_is_neg_I_eigen (hA : A ^ 3 = -A) (v : Fin n → ℂ) :
    A *ᵥ (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) = -I • (((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v) := by
  have h3 : A *ᵥ (A *ᵥ (A *ᵥ v)) = -(A *ᵥ v) := by
    rw [mulVec_mulVec, mulVec_mulVec, ← neg_mulVec, ← hA, pow_succ, pow_two]
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_sub, mulVec_smul, h3,
    Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_smul]
  linear_combination ((A *ᵥ v) j / 2) * I_sq

theorem projector_plus_fixes_I_eigen (v : Fin n → ℂ) (h : A *ᵥ v = I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  linear_combination (-v j) * I_sq

theorem projector_minus_fixes_neg_I_eigen (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : ((2 : ℂ)⁻¹ • (I • A - A ^ 2)) *ᵥ v = v := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.neg_apply]
  linear_combination (-v j) * I_sq

theorem projector_plus_kills_kernel (v : Fin n → ℂ) (h : A *ᵥ v = 0) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  simp [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h]

theorem projector_plus_kills_neg_I_eigen (v : Fin n → ℂ) (h : A *ᵥ v = -I • v) : (-((2 : ℂ)⁻¹ • (I • A + A ^ 2))) *ᵥ v = 0 := by
  have h2 : A *ᵥ (A *ᵥ v) = (I * I) • v := by rw [h, mulVec_smul, h, smul_smul]; ring_nf
  ext j
  simp only [neg_mulVec, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_smul, mulVec_neg, h, Pi.neg_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, neg_smul, Pi.zero_apply]
  ring

end Torsion3

section MatrixAction
variable (D : Datum2)

theorem complex_ad_eq_map_real_ad (y : Vec2 D.n ℝ) : ad D.L ℂ (permutationTags y) = Complex.ofRealHom.mapMatrix (ad D.L ℝ y) := by
  ext a b
  simp [ad, Matrix.sum_apply, permutationTags]

theorem complex_adjoint_cube_eq_neg {y : Vec2 D.n ℝ} (hy : y ∈ periodPoints2 D.L) : D.complexAdjoint y ^ 3 = -D.complexAdjoint y := by
  have h : ad D.L ℝ y ^ 3 = -ad D.L ℝ y := hy.1
  show ad D.L ℂ (permutationTags y) ^ 3 = -ad D.L ℂ (permutationTags y)
  rw [complex_ad_eq_map_real_ad, ← map_pow, h, map_neg]

theorem ad_complex_smul {n : ℕ} (L : LieLattice2 n) (c : ℂ) (x : Fin n → ℂ) : ad L ℂ (c • x) = c • ad L ℂ x := by
  simp [ad, Finset.smul_sum, smul_smul]

theorem ad_mulVec_self_eq_zero {n : ℕ} (L : LieLattice2 n) (x : Fin n → ℂ) : ad L ℂ x *ᵥ x = 0 := by
  ext k
  simp only [ad, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Pi.zero_apply]
  have e : ∑ j, (∑ i, x i * ((L.c i k j : ℤ) : ℂ)) * x j = ∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  have hS : (∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ)) = -∑ j, ∑ i, x i * x j * ((L.c i k j : ℤ) : ℂ) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [L.alt j i k]; push_cast; ring
  linear_combination hS / 2

theorem pm_idempotent {y : Vec2 D.n ℝ} (hy : y ∈ periodPoints2 D.L) (v : Vec2 D.n ℂ) :
    D.pm y *ᵥ (D.pm y *ᵥ v) = D.pm y *ᵥ v :=
  projector_minus_fixes_neg_I_eigen (D.complexAdjoint y) _ (projector_minus_is_neg_I_eigen (D.complexAdjoint y) (complex_adjoint_cube_eq_neg D hy) v)

theorem pm_fixes_coordinates {x : Vec2 D.n ℝ} (hx : x ∈ periodPoints2 D.L) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := by
  have i0 := pm_idempotent D D.mem
  have hPmSpec := pm_idempotent D hx
  set pmBase := D.pm D.y₀ with hQNonneg
  set projX := D.pm x with hQx
  set T := projX * pmBase + (1 - projX) * (1 - pmBase) with hT
  set c := permutationTags D.y₀
  set u := T⁻¹ *ᵥ (projX *ᵥ c) with hu
  suffices hu' : pmBase *ᵥ u = u by
    show pmBase *ᵥ (I • u) = I • u
    rw [mulVec_smul, hu']
  by_cases hDetUnit10 : IsUnit T.det
  · have hTMulVecU : T *ᵥ u = projX *ᵥ c := by
      rw [hu, mulVec_mulVec, mul_nonsing_inv _ hDetUnit10, one_mulVec]
    set a := pmBase *ᵥ u with ha
    set w := u - a with hw
    have hMulVecEq : projX *ᵥ a + (w - projX *ᵥ w) = projX *ᵥ c := by
      rw [← hTMulVecU, hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]
    have hQa : projX *ᵥ a = projX *ᵥ c := by
      have := congrArg (projX *ᵥ ·) hMulVecEq
      simp only [mulVec_add, mulVec_sub, hPmSpec] at this
      simpa using this
    have h1 : w - projX *ᵥ w = 0 := by
      have := hMulVecEq; rw [hQa] at this; simpa using this
    have hProjMulVecWZero : pmBase *ᵥ w = 0 := by rw [hw, mulVec_sub, ha, i0, sub_self]
    have hTMulVecWZero : T *ᵥ w = 0 := by
      rw [hT, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec, hProjMulVecWZero,
        mulVec_zero, zero_add, sub_zero, h1]
    have hw0 : w = 0 := by
      have := congrArg (T⁻¹ *ᵥ ·) hTMulVecWZero
      simpa [mulVec_mulVec, nonsing_inv_mul _ hDetUnit10] using this
    exact (sub_eq_zero.1 hw0).symm
  · rw [hu, nonsing_inv_apply_not_isUnit _ hDetUnit10, zero_mulVec, mulVec_zero]

theorem base_adjoint_acts_by_neg_I {x : Vec2 D.n ℝ} (hx : x ∈ periodPoints2 D.L) :
    D.complexAdjoint D.y₀ *ᵥ D.co D.y₀ x = -I • D.co D.y₀ x := by
  have h := projector_minus_is_neg_I_eigen (D.complexAdjoint D.y₀) (complex_adjoint_cube_eq_neg D D.mem) (D.co D.y₀ x)
  have hc := pm_fixes_coordinates D hx
  change D.complexAdjoint D.y₀ *ᵥ (D.pm D.y₀ *ᵥ D.co D.y₀ x) = -I • (D.pm D.y₀ *ᵥ D.co D.y₀ x) at h
  rwa [hc] at h

theorem projection_sandwich_eq {x : Vec2 D.n ℝ} (hx : x ∈ periodPoints2 D.L) :
    D.bracket2 D.y₀ * D.e2 (D.co D.y₀ x) * D.bracket2 D.y₀ = D.bracket2 D.y₀ := by
  set A := D.complexAdjoint D.y₀ with hA
  set Z := D.co D.y₀ x
  set P := D.bracket2 D.y₀ with hP
  have hASpec := complex_adjoint_cube_eq_neg D D.mem
  have hAEigenZ : A *ᵥ Z = -I • Z := base_adjoint_acts_by_neg_I D hx
  have hcomm : A * ad D.L ℂ Z = -I • ad D.L ℂ Z + ad D.L ℂ Z * A := by
    have hj := ad_ad_mulVec_eq_bracket D.L ℂ (permutationTags D.y₀) Z
    change ad D.L ℂ (A *ᵥ Z) = A * ad D.L ℂ Z - ad D.L ℂ Z * A at hj
    rw [hAEigenZ, ad_complex_smul] at hj
    rw [hj]; abel
  refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
  simp only [Matrix.toLin'_apply]
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  set u := P *ᵥ v with hu
  have hAEigenU : A *ᵥ u = I • u := projector_plus_is_I_eigen A hASpec v
  have hPFixesU : P *ᵥ u = u := projector_plus_fixes_I_eigen A u hAEigenU
  set t := ad D.L ℂ Z *ᵥ u with ht
  have hAMulVecTZero : A *ᵥ t = 0 := by
    rw [ht, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, hAEigenU, mulVec_smul]
    simp
  have hPMulVecTZero : P *ᵥ t = 0 := projector_plus_kills_kernel A t hAMulVecTZero
  set s := ad D.L ℂ Z *ᵥ t with hs
  have hAs : A *ᵥ s = -I • s := by
    rw [hs, mulVec_mulVec, hcomm, add_mulVec, smul_mulVec, ← mulVec_mulVec, hAMulVecTZero, mulVec_zero, add_zero]
  have hPs : P *ᵥ s = 0 := projector_plus_kills_neg_I_eigen A s hAs
  have hE : D.e2 Z *ᵥ u = u + t + (2 : ℂ)⁻¹ • s := by
    simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
    rfl
  rw [hE, mulVec_add, mulVec_add, mulVec_smul, hPFixesU, hPMulVecTZero, hPs, smul_zero, add_zero, add_zero]

theorem tensor_base_eq_one : tensor2 D D.y₀ = 1 := by
  have h0 : D.pm D.y₀ *ᵥ permutationTags D.y₀ = 0 := by
    simp only [Datum2.pm, Datum2.complexAdjoint, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, ad_mulVec_self_eq_zero, mulVec_zero,
      smul_zero, sub_zero]
  have hc : D.co D.y₀ D.y₀ = 0 := by
    simp only [Datum2.co, h0, mulVec_zero, smul_zero]
  simp only [EntrywiseAnalyticAt.tensor2, hc, star_zero, neg_zero, Datum2.e2]
  simp [ad]

theorem base_point_factor_eq_one {x : Vec2 D.n ℝ} (hx : x ∈ periodPoints2 D.L) : D.idx5 (tensor2 D D.y₀) x = 1 := by
  simp only [Datum2.idx5, tensor_base_eq_one, Matrix.mul_one, projection_sandwich_eq D hx, add_sub_cancel, det_one]

theorem gram_norm_base_eq_one : blockMinGram D D.y₀ = 1 := by
  simp only [EntrywiseAnalyticAt.blockMinGram, base_point_factor_eq_one D D.mem, norm_one]

theorem rho_to_base_eq_norm {x : Vec2 D.n ℝ} (hx : x ∈ periodPoints2 D.L) : rho2 D x D.y₀ = blockMinGram D x := by
  simp only [rho2, gram_norm_base_eq_one, base_point_factor_eq_one D hx, norm_one, one_pow, div_one, mul_one]

end MatrixAction

section Domain2
variable (D : Datum2)

theorem mem_period_points_of_mem_X {x : Vec2 D.n ℝ} (hx : x ∈ D.X) : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hx

theorem base_mem_X : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem framework_condition_of_mem {g : SquareMatrix D.n ℝ} (hg : g ∈ FrameworkConditions D) : hasFamilySizeWithAdvice D g :=
  connectedComponentIn_subset {g : SquareMatrix D.n ℝ | hasFamilySizeWithAdvice D g} 1 hg

theorem gram_norm_pos (numBounds : NumericalBounds) {x : Vec2 D.n ℝ} (hx : x ∈ D.X) : 0 < blockMinGram D x := by
  obtain ⟨c, -, h⟩ := numBounds D.n
  have := (h D le_rfl x hx D.y₀ (base_mem_X D)).1
  rwa [rho_to_base_eq_norm D (mem_period_points_of_mem_X D hx)] at this

theorem rho_invariant_under_action (modelDim : ModelDimensionFormula) (numBounds : NumericalBounds) {g : SquareMatrix D.n ℝ} (hg : hasFamilySizeWithAdvice D g) {x y : Vec2 D.n ℝ} (hx : x ∈ D.X)
    (hy : y ∈ D.X) : rho2 D (g *ᵥ x) (g *ᵥ y) = rho2 D x y := by
  have e1 := ((modelDim D y hy).2.2.1 x hx).2.2.2 g hg
  have e2 := ((modelDim D x hx).2.2.1 x hx).2.2.2 g hg
  have hGActionY := ((modelDim D y hy).2.2.1 y hy).2.2.2 g hg
  have hDiagEq2 := (modelDim D x hx).2.1
  have hYEq := (modelDim D y hy).2.1
  have hGXEq := (modelDim D (g *ᵥ x) (hg.2 x hx)).2.1
  have hGYEq := (modelDim D (g *ᵥ y) (hg.2 y hy)).2.1
  rw [hGXEq, hDiagEq2] at e2
  rw [hGYEq, hYEq] at hGActionY
  have hNormEq := congrArg (‖·‖) e2
  have hNormActionEq := congrArg (‖·‖) hGActionY
  have n1 := congrArg (‖·‖) e1
  simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs] at n1 hNormEq hNormActionEq
  have hGX := gram_norm_pos D numBounds hx
  have gy := gram_norm_pos D numBounds hy
  have hBoundX := (gram_norm_pos D numBounds (hg.2 x hx)).le
  have hBoundY := (gram_norm_pos D numBounds (hg.2 y hy)).le
  rw [abs_of_nonneg hBoundX, abs_of_pos hGX] at hNormEq
  rw [abs_of_nonneg hBoundY, abs_of_pos gy] at hNormActionEq
  set a := ‖realScaledPeriod D g x‖
  set b := ‖realScaledPeriod D g y‖
  have ha : a ≠ 0 := by rintro h; rw [h] at hNormEq; simp at hNormEq; linarith
  have hb : b ≠ 0 := by rintro h; rw [h] at hNormActionEq; simp at hNormActionEq; linarith
  simp only [rho2]
  rw [← hNormEq, ← hNormActionEq, ← n1]
  have hab : (a * b) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hb)
  rw [show blockMinGram D (g *ᵥ x) * a * a * (blockMinGram D (g *ᵥ y) * b * b) = blockMinGram D (g *ᵥ x) * blockMinGram D (g *ᵥ y) * (a * b) ^ 2 by ring,
    show (‖D.idx5 (tensor2 D (g *ᵥ y)) (g *ᵥ x)‖ * a * b) ^ 2 = ‖D.idx5 (tensor2 D (g *ᵥ y)) (g *ᵥ x)‖ ^ 2 * (a * b) ^ 2 by ring,
    mul_div_mul_right _ _ hab]

theorem one_add_pow_le_linear (m : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ m ≤ 1 + 2 ^ m * t := by
  have : (1 + t) ^ m ≤ 1 + (2 ^ m - 1) * t := by
    induction m with
    | zero => simp
    | succ k ih =>
      have h2 : (0 : ℝ) ≤ 2 ^ k - 1 := by have := one_le_pow₀ (M₀ := ℝ) (a := 2) (n := k) (by norm_num); linarith
      calc (1 + t) ^ (k + 1) = (1 + t) ^ k * (1 + t) := pow_succ _ _
        _ ≤ (1 + (2 ^ k - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ 1 + (2 ^ (k + 1) - 1) * t := by
          rw [pow_succ]; nlinarith [mul_nonneg h2 (mul_nonneg h0 (sub_nonneg.2 h1))]
  linarith

end Domain2

section GramBound
variable (D : Datum2)

def baseDisplacement (g : hasGraphSizeBound D.n) : ℝ := domainSeparation D D.y₀ (of g *ᵥ D.y₀)

theorem continuous_base_displacement : Continuous (baseDisplacement D) := by
  have hWitness : Continuous fun g : hasGraphSizeBound D.n => (of g *ᵥ D.y₀ - D.y₀) :=
    ((continuous_id (X := hasGraphSizeBound D.n)).matrix_mulVec continuous_const).sub continuous_const
  exact hWitness.dotProduct (continuous_const.matrix_mulVec hWitness)

theorem hodge_norm_nonneg_of_period {y : Vec2 D.n ℝ} (hy : y ∈ periodPoints2 D.L) (v : Vec2 D.n ℝ) : 0 ≤ hPolar D y v := by
  have h : (D.twistedKillingForm y).PosDef := hy.2
  have := h.posSemidef.dotProduct_mulVec_nonneg v
  simpa [hPolar] using this

noncomputable def comparisonExponent (numBounds : NumericalBounds) : ℕ := Classical.choose (numBounds D.n)

theorem comparison_exponent_pos (numBounds : NumericalBounds) : 0 < comparisonExponent D numBounds := (Classical.choose_spec (numBounds D.n)).1

theorem rho_pos (numBounds : NumericalBounds) {x y : Vec2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) : 0 < rho2 D x y :=
  ((Classical.choose_spec (numBounds D.n)).2 D le_rfl x hx y hy).1

theorem rho_mul_one_add_div_le_one (numBounds : NumericalBounds) {x y : Vec2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    rho2 D x y * (1 + domainSeparation D y x / comparisonExponent D numBounds) ≤ 1 :=
  ((Classical.choose_spec (numBounds D.n)).2 D le_rfl x hx y hy).2.1

theorem one_le_rho_mul_pow (numBounds : NumericalBounds) {x y : Vec2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) :
    1 ≤ rho2 D x y * (1 + domainSeparation D y x) ^ comparisonExponent D numBounds :=
  ((Classical.choose_spec (numBounds D.n)).2 D le_rfl x hx y hy).2.2.1

theorem hodge_norm_comparison (numBounds : NumericalBounds) {x y : Vec2 D.n ℝ} (hx : x ∈ D.X) (hy : y ∈ D.X) (v : Vec2 D.n ℝ) :
    hPolar D x v ≤ (1 + √(domainSeparation D y x)) ^ comparisonExponent D numBounds * hPolar D y v :=
  ((Classical.choose_spec (numBounds D.n)).2 D le_rfl x hx y hy).2.2.2.1 v

theorem ball_measure_doubling {ν : Measure (hasGraphSizeBound D.n)} (hH : isInvariantGroupMeasure D ν) (modelDim : ModelDimensionFormula) (quadBound2 : QuadraticFieldExtensionBound) (numBounds : NumericalBounds) (hInputAux5 : latticePointPackingBound)
    {r s : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hs : 0 ≤ s) :
    ν {g | baseDisplacement D g ≤ s} ≤ (⌊(2 * √s / √(r / (comparisonExponent D numBounds * 2 ^ comparisonExponent D numBounds *
      (1 + √s) ^ comparisonExponent D numBounds)) + 1) ^ D.n⌋₊ : ENNReal) * ν {g | baseDisplacement D g ≤ r} := by
  set c := comparisonExponent D numBounds with hcEq
  have hc : 0 < c := comparison_exponent_pos D numBounds
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK1 : 1 ≤ K := by
    have h2 : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
    have h3 : (1 : ℝ) ≤ (1 + √s) ^ c := one_le_pow₀ (by linarith [Real.sqrt_nonneg s])
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ K := by rw [hK]; gcongr
  have hpos : 0 < r / K := div_pos hr0 (by linarith)
  set δ := √(r / K) with hDeltaDef
  have hδ : 0 < δ := Real.sqrt_pos.2 hpos
  have hδ2 : δ ^ 2 = r / K := Real.sq_sqrt hpos.le
  set B := (2 * √s / δ + 1) ^ D.n with hB
  have hQ : (D.twistedKillingForm D.y₀).PosDef := D.mem.2
  have hy0 := base_mem_X D
  have hnq := hodge_norm_nonneg_of_period D D.mem
  have hPairNeg : ∀ v, hPolar D D.y₀ (-v) = hPolar D D.y₀ v := by intro v; simp [hPolar, Matrix.mulVec_neg]
  let O : Set (Vec2 D.n ℝ) := {x | (∃ h ∈ FrameworkConditions D, x = h *ᵥ D.y₀) ∧ hPolar D D.y₀ (x - D.y₀) ≤ s}
  let Sep : Finset (Vec2 D.n ℝ) → Prop := fun F =>
    (↑F ⊆ O) ∧ ∀ x ∈ F, ∀ x' ∈ F, x ≠ x' → δ ^ 2 ≤ hPolar D D.y₀ (x - x')
  have hbound : ∀ F, Sep F → (F.card : ℝ) ≤ B := by
    intro F hF
    have hP := hInputAux5 D.n ((δ ^ 2)⁻¹ • D.twistedKillingForm D.y₀) (√s / δ) (F.image (· - D.y₀))
      (hQ.smul (by positivity)) (by positivity) ?_
    · rw [Finset.card_image_of_injective _ (sub_left_injective)] at hP
      rw [hB, mul_div_assoc]; exact hP
    · intro v hWitness
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hWitness
      refine ⟨?_, ?_⟩
      · have h1 : hPolar D D.y₀ (x - D.y₀) ≤ s := (hF.1 hx).2
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul, div_pow, Real.sq_sqrt hs]
        rw [inv_mul_eq_div]
        exact div_le_div_of_nonneg_right h1 (by positivity)
      · intro w hw hvw
        obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hw
        have hxx : x ≠ x' := fun h => hvw (by rw [h])
        have h1 := hF.2 x hx x' hx' hxx
        rw [sub_sub_sub_cancel_right, smul_mulVec, dotProduct_smul, smul_eq_mul, inv_mul_eq_div,
          le_div_iff₀ (by positivity), one_mul]
        exact h1
  have hex : ∃ F, Sep F ∧ ∀ F', Sep F' → F'.card ≤ F.card := by
    let S : Set ℕ := {k | ∃ F, Sep F ∧ F.card = k}
    have hbdd : BddAbove S := ⟨⌊B⌋₊, fun k ⟨F, hF, hk⟩ => hk ▸ Nat.le_floor (hbound F hF)⟩
    have hNonzero : S.Nonempty := ⟨0, ∅, ⟨by simp, by simp⟩, rfl⟩
    obtain ⟨F, hF, hk⟩ := Nat.sSup_mem hNonzero hbdd
    exact ⟨F, hF, fun F' hF' => hk ▸ le_csSup hbdd ⟨F', hF', rfl⟩⟩
  obtain ⟨F, hF, hmax⟩ := hex
  have hFiniteApprox : ∀ x ∈ O, ∃ x' ∈ F, hPolar D D.y₀ (x - x') < δ ^ 2 := by
    intro x hx
    by_contra hcon
    push Not at hcon
    have hxF : x ∉ F := fun h => by
      have := hcon x h
      simp [hPolar] at this
      linarith [pow_pos hδ 2]
    have hsep : Sep (insert x F) := by
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.1 hz with h | h
        · rw [h]; exact hx
        · exact hF.1 h
      · intro z hz z' hz' hNonzero
        rcases Finset.mem_insert.1 hz with h | h <;> rcases Finset.mem_insert.1 hz' with h' | h'
        · exact absurd (h.trans h'.symm) hNonzero
        · rw [h]; exact hcon z' h'
        · rw [h', ← hPairNeg, neg_sub]; exact hcon z h
        · exact hF.2 z h z' h' hNonzero
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxF] at this
    omega
  have hOrbitRep : ∀ x' ∈ F, ∃ h ∈ FrameworkConditions D, x' = h *ᵥ D.y₀ := fun x' hx' => (hF.1 hx').1
  choose! hh hMemOrbit hhx using hOrbitRep
  have hsub : {g : hasGraphSizeBound D.n | baseDisplacement D g ≤ s} ⊆ (FrameworkConditions D : Set (hasGraphSizeBound D.n))ᶜ ∪
      ⋃ x' ∈ F, {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r} := by
    intro g hg
    by_cases hGMem13 : g ∈ (FrameworkConditions D : Set (hasGraphSizeBound D.n))
    · right
      set x := of g *ᵥ D.y₀ with hxDef
      have hXMemO : x ∈ O := ⟨⟨of g, hGMem13, rfl⟩, hg⟩
      obtain ⟨x', hXPrimeMemF, hlt⟩ := hFiniteApprox x hXMemO
      refine Set.mem_iUnion₂.2 ⟨x', hXPrimeMemF, ?_⟩
      set h := hh x' with hDef2
      have hHMem : h ∈ FrameworkConditions D := hMemOrbit x' hXPrimeMemF
      have hXPrimeEq : x' = h *ᵥ D.y₀ := hhx x' hXPrimeMemF
      have hHAction := framework_condition_of_mem D hHMem
      have hInvMem : h⁻¹ ∈ FrameworkConditions D := ((quadBound2 D).2.2.1 h hHMem).2.1
      have hInvAction := framework_condition_of_mem D hInvMem
      have hXMem : x ∈ D.X := (framework_condition_of_mem D hGMem13).2 D.y₀ hy0
      have hpX : x' ∈ D.X := hXPrimeEq ▸ hHAction.2 D.y₀ hy0
      have hix : h⁻¹ *ᵥ x ∈ D.X := hInvAction.2 x hXMem
      have hip : h⁻¹ *ᵥ x' = D.y₀ := by
        rw [hXPrimeEq, mulVec_mulVec, nonsing_inv_mul _ hHAction.1.1, one_mulVec]
      show domainSeparation D D.y₀ (of ((hh x')⁻¹ * of g) *ᵥ D.y₀) ≤ r
      have hInvActionEq : of ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x := by
        show ((hh x')⁻¹ * of g) *ᵥ D.y₀ = h⁻¹ *ᵥ x
        rw [← mulVec_mulVec]
      rw [hInvActionEq]
      have ha : domainSeparation D x' x ≤ (1 + √s) ^ c * δ ^ 2 := by
        have h4 := hodge_norm_comparison D numBounds hpX hy0 (x - x')
        have hs' : domainSeparation D D.y₀ x' ≤ s := (hF.1 hXPrimeMemF).2
        calc domainSeparation D x' x = hPolar D x' (x - x') := rfl
          _ ≤ (1 + √(domainSeparation D D.y₀ x')) ^ c * hPolar D D.y₀ (x - x') := h4
          _ ≤ (1 + √s) ^ c * δ ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) (by gcongr) c) hlt.le (hnq _) (by positivity)
      have hDeltaSqEq : (1 + √s) ^ c * δ ^ 2 = r / (c * 2 ^ c) := by
        rw [hδ2, hK]; field_simp
      have hDiffNonneg : 0 ≤ domainSeparation D x' x := hodge_norm_nonneg_of_period D (mem_period_points_of_mem_X D hpX) _
      have hDiffLeDiv : domainSeparation D x' x ≤ r / (c * 2 ^ c) := ha.trans hDeltaSqEq.le
      have hOneLeDenom : (1 : ℝ) ≤ c * 2 ^ c := by
        have : (1 : ℝ) ≤ 2 ^ c := one_le_pow₀ (by norm_num)
        nlinarith
      have hDiffLeOne : domainSeparation D x' x ≤ 1 := hDiffLeDiv.trans ((div_le_one (by linarith)).2 (hr1.trans hOneLeDenom))
      have hb1 := rho_mul_one_add_div_le_one D numBounds hix hy0
      rw [← hip, rho_invariant_under_action D modelDim numBounds hInvAction hXMem hpX] at hb1
      rw [hip] at hb1
      have hb2 := one_le_rho_mul_pow D numBounds hXMem hpX
      have hDiffComparison := rho_pos D numBounds hXMem hpX
      have hle : 1 + domainSeparation D D.y₀ (h⁻¹ *ᵥ x) / c ≤ (1 + domainSeparation D x' x) ^ c :=
        le_of_mul_le_mul_left (hb1.trans hb2) hDiffComparison
      have hbe := one_add_pow_le_linear c hDiffNonneg hDiffLeOne
      have hScaledDiffLe : (2 : ℝ) ^ c * domainSeparation D x' x ≤ r / c := by
        calc (2 : ℝ) ^ c * domainSeparation D x' x ≤ 2 ^ c * (r / (c * 2 ^ c)) := by gcongr
          _ = r / c := by field_simp
      have hfin : domainSeparation D D.y₀ (h⁻¹ *ᵥ x) / c ≤ r / c := by linarith
      have hcpos : (0 : ℝ) < c := by linarith
      exact (div_le_div_iff_of_pos_right hcpos).1 hfin
    · left; exact hGMem13
  have hqm : Measurable (baseDisplacement D) := (continuous_base_displacement D).measurable
  have hU : ∀ x' ∈ F, ν {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r} = ν {g | baseDisplacement D g ≤ r} := by
    intro x' hx'
    have hinv := ((quadBound2 D).2.2.1 _ (hMemOrbit x' hx')).2.1
    have hm : @Measure.map (hasGraphSizeBound D.n) (hasGraphSizeBound D.n) _ _ (fun g : hasGraphSizeBound D.n => ((hh x')⁻¹ * of g : SquareMatrix D.n ℝ)) ν = ν :=
      hH.2.1 _ hinv
    have hL : @Measurable (hasGraphSizeBound D.n) (hasGraphSizeBound D.n) _ _ fun g : hasGraphSizeBound D.n => ((hh x')⁻¹ * of g : SquareMatrix D.n ℝ) :=
      (continuous_const.matrix_mul (continuous_id (X := hasGraphSizeBound D.n))).measurable
    have hMeas10 : MeasurableSet {g : hasGraphSizeBound D.n | baseDisplacement D g ≤ r} := measurableSet_le hqm measurable_const
    calc ν {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r}
        = (@Measure.map (hasGraphSizeBound D.n) (hasGraphSizeBound D.n) _ _ (fun g : hasGraphSizeBound D.n => ((hh x')⁻¹ * of g : SquareMatrix D.n ℝ)) ν)
          {g | baseDisplacement D g ≤ r} := (Measure.map_apply hL hMeas10).symm
      _ = ν {g | baseDisplacement D g ≤ r} := by rw [hm]
  have hComplNull : ν (FrameworkConditions D : Set (hasGraphSizeBound D.n))ᶜ = 0 := hH.1
  calc ν {g | baseDisplacement D g ≤ s}
      ≤ ν ((FrameworkConditions D : Set (hasGraphSizeBound D.n))ᶜ ∪ ⋃ x' ∈ F, {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_mono hsub
    _ ≤ ν (FrameworkConditions D : Set (hasGraphSizeBound D.n))ᶜ + ν (⋃ x' ∈ F, {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r}) :=
        measure_union_le _ _
    _ ≤ 0 + ∑ x' ∈ F, ν {g : hasGraphSizeBound D.n | baseDisplacement D (of ((hh x')⁻¹ * of g)) ≤ r} :=
        add_le_add (le_of_eq hComplNull) (measure_biUnion_finset_le _ _)
    _ = F.card * ν {g | baseDisplacement D g ≤ r} := by
        rw [zero_add, Finset.sum_congr rfl hU, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (⌊B⌋₊ : ENNReal) * ν {g | baseDisplacement D g ≤ r} := by
        gcongr
        exact_mod_cast Nat.le_floor (hbound F hF)

end GramBound

section Integration
variable (D : Datum2)

theorem continuous_complex_ad {n : ℕ} (L : LieLattice2 n) : Continuous fun Z : Fin n → ℂ => ad L ℂ Z := by
  unfold ad
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).smul continuous_const

theorem measurable_gram_norm : Measurable (blockMinGram D) := by
  set P0 := D.bracket2 D.y₀
  set pmBase := D.pm D.y₀
  have hA : Continuous fun y : Vec2 D.n ℝ => D.complexAdjoint y :=
    (continuous_complex_ad D.L).comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have hPmContinuous : Continuous fun y : Vec2 D.n ℝ => D.pm y := by
    show Continuous fun y : Vec2 D.n ℝ => (2 : ℂ)⁻¹ • (I • D.complexAdjoint y - D.complexAdjoint y ^ 2)
    exact (continuous_const (y := (2 : ℂ)⁻¹)).smul (((continuous_const (y := I)).smul hA).sub (hA.pow 2))
  have hT : Continuous fun y : Vec2 D.n ℝ => D.pm y * pmBase + (1 - D.pm y) * (1 - pmBase) :=
    (hPmContinuous.mul continuous_const).add ((continuous_const.sub hPmContinuous).mul continuous_const)
  have hWitness : Continuous fun y : Vec2 D.n ℝ => D.pm y *ᵥ permutationTags D.y₀ := hPmContinuous.matrix_mulVec continuous_const
  have hInvDetMeasurable : Measurable fun y : Vec2 D.n ℝ => I * ((D.pm y * pmBase + (1 - D.pm y) * (1 - pmBase)).det)⁻¹ :=
    measurable_const.mul (hT.matrix_det.measurable.inv)
  have hadj : Continuous fun y : Vec2 D.n ℝ => (D.pm y * pmBase + (1 - D.pm y) * (1 - pmBase)).adjugate *ᵥ (D.pm y *ᵥ permutationTags D.y₀) :=
    hT.matrix_adjugate.matrix_mulVec hWitness
  have hCoMeasurable : Measurable fun y : Vec2 D.n ℝ => D.co D.y₀ y := by
    have e : (fun y : Vec2 D.n ℝ => D.co D.y₀ y) = fun y => fun i =>
        (I * ((D.pm y * pmBase + (1 - D.pm y) * (1 - pmBase)).det)⁻¹) *
          ((D.pm y * pmBase + (1 - D.pm y) * (1 - pmBase)).adjugate *ᵥ (D.pm y *ᵥ permutationTags D.y₀)) i := by
      funext y i
      simp only [Datum2.co, Matrix.inv_def, Ring.inverse_eq_inv, smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rfl
    rw [e]
    exact measurable_pi_iff.2 fun i => hInvDetMeasurable.mul ((continuous_apply i).comp hadj).measurable
  have hEContinuous : Continuous fun Z : Vec2 D.n ℂ => D.e2 Z := by
    unfold Datum2.e2
    exact (continuous_const.add (continuous_complex_ad D.L)).add
      ((continuous_const (y := (2 : ℂ)⁻¹)).smul ((continuous_complex_ad D.L).pow 2))
  have hH : Continuous fun Z : Vec2 D.n ℂ =>
      ‖(P0 * D.e2 (-star Z) * D.e2 Z * P0 + (1 - P0)).det‖ :=
    continuous_norm.comp (((((continuous_const.mul (hEContinuous.comp (continuous_star.neg))).mul hEContinuous).mul
      continuous_const).add continuous_const).matrix_det)
  exact hH.measurable.comp hCoMeasurable

end Integration

section Estimates19

theorem binomial_term_le_one_add_pow (N m : ℕ) (hm : m ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    ((N + 1 - m : ℕ) : ℝ) ^ m / m.factorial * u ^ m ≤ (1 + u) ^ N := by
  have h1 : (N.choose m : ℝ) * u ^ m ≤ (1 + u) ^ N := by
    rw [add_comm, add_pow]
    have := Finset.single_le_sum (f := fun i => u ^ i * 1 ^ (N - i) * (N.choose i : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hm))
    simpa [mul_comm] using this
  exact (mul_le_mul_of_nonneg_right (Nat.pow_le_choose m N) (by positivity)).trans h1

theorem exists_poly_le_pow_bound (c P : ℕ) (hc : 1 ≤ c) : ∃ A₁ : ℝ, 0 < A₁ ∧ ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
    (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (c * k)) ^ (k / 2) := by
  set m := P + 1
  refine ⟨3 ^ P * (8 * c) ^ m * m.factorial, by positivity, fun k hk X hX => ?_⟩
  set N := k / 2
  have hTwoMulMLeN : 2 * m ≤ N := by omega
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hKReal2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  set u := X / (c * k)
  have hu : 0 ≤ u := by positivity
  have hb := binomial_term_le_one_add_pow N m (by omega) hu
  have hN1 : (N : ℝ) / 2 ≤ ((N + 1 - m : ℕ) : ℝ) := by
    have : N / 2 ≤ N + 1 - m := by omega
    have h2 : ((N : ℝ) / 2) ≤ ((N / 2 : ℕ) : ℝ) + 1 / 2 := by
      have := Nat.div_add_mod N 2
      have hlt := Nat.mod_lt N (by norm_num : 0 < 2)
      rw [div_le_iff₀ (by norm_num)]
      have : (N : ℝ) = 2 * ((N / 2 : ℕ) : ℝ) + ((N % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have hModLe : ((N % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : N % 2 ≤ 1)
      linarith
    have h3 : ((N / 2 : ℕ) : ℝ) + 1 ≤ ((N + 1 - m : ℕ) : ℝ) := by exact_mod_cast (by omega : N / 2 + 1 ≤ N + 1 - m)
    linarith
  have hQuarterKLeN : (k : ℝ) / 4 ≤ N := by
    have := Nat.div_add_mod k 2
    have : (k : ℝ) = 2 * (N : ℝ) + ((k % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
    have hModLe : ((k % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : k % 2 ≤ 1)
    linarith
  have hScaleLe22 : X / (8 * c) ≤ ((N + 1 - m : ℕ) : ℝ) * u := by
    have hCKPos : (0 : ℝ) < c * k := by positivity
    calc X / (8 * c) = ((k : ℝ) / 4 / 2) * (X / (c * k)) := by field_simp; ring
      _ ≤ ((N : ℝ) / 2) * u := by gcongr
      _ ≤ _ := by gcongr
  have hFactorialTermLe : (X / (8 * c)) ^ m / m.factorial ≤ (1 + u) ^ N := by
    refine le_trans ?_ hb
    rw [div_mul_eq_mul_div, ← mul_pow]
    gcongr
  have hXPos6 : 0 < X := by linarith
  calc (1 + 2 * X) ^ P ≤ (3 * X) ^ P := by gcongr; linarith
    _ = 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial) := by
        have e1 : (8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m = X ^ m := by
          rw [← mul_pow, mul_div_cancel₀ _ (by positivity)]
        have hf : (m.factorial : ℝ) ≠ 0 := by positivity
        symm
        calc 3 ^ P * (8 * c) ^ m * m.factorial / X * ((X / (8 * c)) ^ m / m.factorial)
            = 3 ^ P * ((8 * (c : ℝ)) ^ m * (X / (8 * c)) ^ m) * ((m.factorial : ℝ) / m.factorial) / X := by ring
          _ = 3 ^ P * X ^ m / X := by rw [e1, div_self hf, mul_one]
          _ = (3 * X) ^ P := by
            rw [show m = P + 1 from rfl, pow_succ, mul_pow]; field_simp
    _ ≤ _ := by gcongr

end Estimates19

section Bounds12
variable (D : Datum2)

theorem ball_measure_polynomial_growth {ν : Measure (hasGraphSizeBound D.n)} (hH : isInvariantGroupMeasure D ν) (modelDim : ModelDimensionFormula) (quadBound2 : QuadraticFieldExtensionBound) (numBounds : NumericalBounds) (hInputAux5 : latticePointPackingBound) :
    ∃ A : ℝ, 0 < A ∧ ∃ P : ℕ, ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | baseDisplacement D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | baseDisplacement D g ≤ 1 / k} := by
  set c := comparisonExponent D numBounds
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast comparison_exponent_pos D numBounds
  refine ⟨2 ^ D.n * (4 * c * 4 ^ c + 1) ^ D.n, by positivity, (c + 1) * D.n, fun k hk s hs => ?_⟩
  have hKReal2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hr0 : (0 : ℝ) < 1 / k := by positivity
  have hr1 : (1 : ℝ) / k ≤ 1 := by rw [div_le_one (by linarith)]; exact hKReal2
  refine (ball_measure_doubling D hH modelDim quadBound2 numBounds hInputAux5 hr0 hr1 hs).trans ?_
  gcongr
  set K := (c : ℝ) * 2 ^ c * (1 + √s) ^ c with hK
  have hK0 : 0 < K := by positivity
  set Z := 2 * √s / √(1 / k / K) with hDataZ
  have hZNonneg : 0 ≤ Z := by positivity
  have hZ2 : Z ^ 2 = 4 * (k * s) * K := by
    rw [hDataZ, div_pow, mul_pow, Real.sq_sqrt hs, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hsq : √s ≤ 1 + k * s := by
    nlinarith [Real.sq_sqrt hs, Real.sqrt_nonneg s, sq_nonneg (√s - 1)]
  have h1s : 1 + √s ≤ 2 * (1 + k * s) := by nlinarith
  have hKBound : K ≤ c * 4 ^ c * (1 + k * s) ^ c := by
    have h2 : (1 + √s) ^ c ≤ 2 ^ c * (1 + k * s) ^ c := by
      rw [← mul_pow]; gcongr
    calc K = c * 2 ^ c * (1 + √s) ^ c := hK
      _ ≤ c * 2 ^ c * (2 ^ c * (1 + k * s) ^ c) := by gcongr
      _ = c * 4 ^ c * (1 + k * s) ^ c := by
        rw [show (4 : ℝ) ^ c = 2 ^ c * 2 ^ c by rw [← mul_pow]; norm_num]; ring
  have hKSNonneg : 0 ≤ k * s := by positivity
  have hZSqAddOneLe : Z ^ 2 + 1 ≤ (4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1) := by
    have h1 : (1 : ℝ) ≤ (1 + k * s) ^ (c + 1) := one_le_pow₀ (by linarith)
    have h2 : k * s * (1 + k * s) ^ c ≤ (1 + k * s) ^ (c + 1) := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ 1 + k * s) c]
    rw [hZ2]
    calc 4 * (k * s) * K + 1 ≤ 4 * (k * s) * (c * 4 ^ c * (1 + k * s) ^ c) + 1 := by gcongr
      _ = 4 * c * 4 ^ c * (k * s * (1 + k * s) ^ c) + 1 := by ring
      _ ≤ 4 * c * 4 ^ c * (1 + k * s) ^ (c + 1) + (1 + k * s) ^ (c + 1) := by gcongr
      _ = _ := by ring
  have hZAddOneLe : Z + 1 ≤ 2 * (Z ^ 2 + 1) := by nlinarith
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ((Nat.floor_le (by positivity)).trans ?_)
  calc (Z + 1) ^ D.n ≤ (2 * (Z ^ 2 + 1)) ^ D.n := by gcongr
    _ ≤ (2 * ((4 * c * 4 ^ c + 1) * (1 + k * s) ^ (c + 1))) ^ D.n := by gcongr
    _ = _ := by rw [mul_pow, mul_pow, ← pow_mul]; ring

end Bounds12

section Polynomial3
variable (D : Datum2)

theorem norm_bounds_along_orbit (numBounds : NumericalBounds) {g : hasGraphSizeBound D.n} (hg : g ∈ (FrameworkConditions D : Set (hasGraphSizeBound D.n))) :
    0 < blockMinGram D (of g *ᵥ D.y₀) ∧ blockMinGram D (of g *ᵥ D.y₀) * (1 + baseDisplacement D g / comparisonExponent D numBounds) ≤ 1 ∧
      1 ≤ blockMinGram D (of g *ᵥ D.y₀) * (1 + baseDisplacement D g) ^ comparisonExponent D numBounds ∧ 0 ≤ baseDisplacement D g := by
  have hy0 := base_mem_X D
  have hx : of g *ᵥ D.y₀ ∈ D.X := (framework_condition_of_mem D hg).2 D.y₀ hy0
  have hr := rho_to_base_eq_norm D (mem_period_points_of_mem_X D hx)
  refine ⟨?_, ?_, ?_, hodge_norm_nonneg_of_period D D.mem _⟩
  · rw [← hr]; exact rho_pos D numBounds hx hy0
  · rw [← hr]; exact rho_mul_one_add_div_le_one D numBounds hx hy0
  · rw [← hr]; exact one_le_rho_mul_pow D numBounds hx hy0

theorem sqrt_pow_le_pow_half {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) : √(a ^ k) ≤ a ^ (k / 2) := by
  have : a ^ k ≤ (a ^ (k / 2)) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_of_le_one h0 h1 (by omega)
  calc √(a ^ k) ≤ √((a ^ (k / 2)) ^ 2) := Real.sqrt_le_sqrt this
    _ = a ^ (k / 2) := Real.sqrt_sq (by positivity)

theorem ae_mem_framework {ν : Measure (hasGraphSizeBound D.n)} (hH : isInvariantGroupMeasure D ν) : ∀ᵐ g ∂ν, g ∈ (FrameworkConditions D : Set (hasGraphSizeBound D.n)) :=
  ae_iff.2 hH.1

theorem tail_integral_bound {ν : Measure (hasGraphSizeBound D.n)} (hH : isInvariantGroupMeasure D ν) (numBounds : NumericalBounds) {A A₁ : ℝ} (hA : 0 < A) (hA₁ : 0 < A₁)
    {P : ℕ} (hMeasBound2 : ∀ k : ℕ, 1 ≤ k → ∀ s : ℝ, 0 ≤ s →
      ν {g | baseDisplacement D g ≤ s} ≤ ENNReal.ofReal (A * (1 + k * s) ^ P) * ν {g | baseDisplacement D g ≤ 1 / k})
    (hScaleLe22 : ∀ k : ℕ, 4 * (P + 1) + 2 ≤ k → ∀ X : ℝ, 1 ≤ X →
      (1 + 2 * X) ^ P ≤ A₁ / X * (1 + X / (comparisonExponent D numBounds * k)) ^ (k / 2))
    {k : ℕ} (hk : 4 * (P + 1) + 2 ≤ k) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ g in {g | R ≤ k * baseDisplacement D g}, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      2 * ENNReal.ofReal (A * A₁ / R) * ν {g | baseDisplacement D g ≤ 1 / k} := by
  set c := comparisonExponent D numBounds
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast comparison_exponent_pos D numBounds
  have hOneLeK16 : 1 ≤ k := by omega
  have hKReal2 : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK16
  have hkReal : (0 : ℝ) < k := by linarith
  set ρ := R / k with hρ
  have hRhoPos : 0 < ρ := by positivity
  have hqm : Measurable (baseDisplacement D) := (continuous_base_displacement D).measurable
  set S : ℕ → Set (hasGraphSizeBound D.n) := fun j => {g | ρ * 2 ^ j ≤ baseDisplacement D g ∧ baseDisplacement D g ≤ ρ * 2 ^ (j + 1)}
  set m := ν {g | baseDisplacement D g ≤ 1 / k}
  have hsub : {g : hasGraphSizeBound D.n | R ≤ k * baseDisplacement D g} ⊆ ⋃ j, S j := by
    intro g hg
    have hRhoLe : ρ ≤ baseDisplacement D g := by
      rw [hρ, div_le_iff₀ hkReal, mul_comm]; exact hg
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (baseDisplacement D g / ρ) (by norm_num : (1 : ℝ) < 2)
    have hex : ∃ j, baseDisplacement D g ≤ ρ * 2 ^ (j + 1) := by
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ hRhoPos] at hn
      have : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    classical
    refine Set.mem_iUnion.2 ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0, pow_zero, mul_one]; exact hRhoLe
    · have h := Nat.find_min hex (Nat.sub_lt hpos one_pos)
      have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
      rw [e] at h
      exact (not_le.1 h).le
  have hG := ae_mem_framework D hH
  have hShellIntegralLe : ∀ j, ∫⁻ g in S j, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
    intro j
    set X := R * 2 ^ j with hX
    have hX1 : 1 ≤ X := by
      have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
      nlinarith
    have hXPos6 : 0 < X := by linarith
    set F := ((1 + ρ * 2 ^ j / c) ^ (k / 2))⁻¹ with hF
    have hScaledRhoEq : 1 + ρ * 2 ^ j / c = 1 + X / (c * k) := by rw [hρ, hX]; field_simp
    have hbase : 0 < 1 + ρ * 2 ^ j / c := by positivity
    have hShellMeasurable : MeasurableSet (S j) :=
      (measurableSet_le measurable_const hqm).inter (measurableSet_le hqm measurable_const)
    have hae : ∀ᵐ g ∂(ν.restrict (S j)), ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ≤ ENNReal.ofReal F := by
      filter_upwards [ae_restrict_mem hShellMeasurable, ae_restrict_of_ae hG] with g hMemS4 hGMem13
      obtain ⟨h0, h1, -, hFourth9⟩ := norm_bounds_along_orbit D numBounds hGMem13
      refine ENNReal.ofReal_le_ofReal ?_
      have hOneLeBase : 1 ≤ 1 + baseDisplacement D g / c := le_add_of_nonneg_right (by positivity)
      have hGramLeOne : blockMinGram D (of g *ᵥ D.y₀) ≤ 1 := by nlinarith
      have hgi : blockMinGram D (of g *ᵥ D.y₀) ≤ (1 + baseDisplacement D g / c)⁻¹ := by
        rw [← one_div, le_div_iff₀ (by linarith)]; exact h1
      calc √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ≤ blockMinGram D (of g *ᵥ D.y₀) ^ (k / 2) := sqrt_pow_le_pow_half h0.le hGramLeOne k
        _ ≤ ((1 + baseDisplacement D g / c)⁻¹) ^ (k / 2) := by gcongr
        _ = ((1 + baseDisplacement D g / c) ^ (k / 2))⁻¹ := inv_pow _ _
        _ ≤ F := by
          rw [hF]
          apply inv_anti₀ (by positivity)
          gcongr
          exact hMemS4.1
    calc ∫⁻ g in S j, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν
        ≤ ∫⁻ _ in S j, ENNReal.ofReal F ∂ν := lintegral_mono_ae hae
      _ = ENNReal.ofReal F * ν (S j) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal F * ν {g | baseDisplacement D g ≤ ρ * 2 ^ (j + 1)} := by
          gcongr; exact fun g hg => hg.2
      _ ≤ ENNReal.ofReal F * (ENNReal.ofReal (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P) * m) := by
          gcongr; exact hMeasBound2 k hOneLeK16 _ (by positivity)
      _ = ENNReal.ofReal (F * (A * (1 + k * (ρ * 2 ^ (j + 1))) ^ P)) * m := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := by
          gcongr ENNReal.ofReal ?_ * m
          have hNextScaleEq : k * (ρ * 2 ^ (j + 1)) = 2 * X := by rw [hρ, hX, pow_succ]; field_simp
          rw [hNextScaleEq]
          have hk' := hScaleLe22 k hk X hX1
          have hpos : 0 < (1 + X / (c * k)) ^ (k / 2) := by positivity
          calc F * (A * (1 + 2 * X) ^ P) ≤ F * (A * (A₁ / X * (1 + X / (c * k)) ^ (k / 2))) := by
                gcongr
            _ = A * A₁ / X := by
                rw [hF, hScaledRhoEq]; field_simp
            _ = A * A₁ / R * (2⁻¹) ^ j := by rw [hX, inv_pow]; field_simp
  have hGeometricSum : ∑' j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = 2 * ENNReal.ofReal (A * A₁ / R) := by
    have e : ∀ j : ℕ, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) = ENNReal.ofReal (A * A₁ / R) * (2⁻¹) ^ j := by
      intro j
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp only [e]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, mul_comm]
  calc ∫⁻ g in {g | R ≤ k * baseDisplacement D g}, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν
      ≤ ∫⁻ g in ⋃ j, S j, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_mono_set hsub
    _ ≤ ∑' j, ∫⁻ g in S j, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν := lintegral_iUnion_le _ _
    _ ≤ ∑' j, ENNReal.ofReal (A * A₁ / R * (2⁻¹) ^ j) * m := ENNReal.tsum_le_tsum hShellIntegralLe
    _ = 2 * ENNReal.ofReal (A * A₁ / R) * m := by rw [ENNReal.tsum_mul_right, hGeometricSum]

end Polynomial3

theorem kernel_integral_assembly_holds : kernelIntegralAssembly := by
  intro modelDim quadBound2 numBounds hInputAux5 D ν hH
  obtain ⟨A, hA, P, hMeasBound2⟩ := ball_measure_polynomial_growth D hH modelDim quadBound2 numBounds hInputAux5
  obtain ⟨A₁, hA₁, hScaleLe22⟩ := exists_poly_le_pow_bound (comparisonExponent D numBounds) P (comparison_exponent_pos D numBounds)
  set c := comparisonExponent D numBounds with hcEq
  have hc : (1 : ℝ) ≤ c := by exact_mod_cast comparison_exponent_pos D numBounds
  set E := Real.exp c with hE
  have hEPos : 0 < E := Real.exp_pos _
  refine ⟨(1 + 2 * (A * A₁)) * E, fun ε hε => ⟨2 * (A * A₁) * E / ε + 1, 4 * (P + 1) + 2, fun k hk => ?_⟩⟩
  dsimp only
  have hOneLeK16 : 1 ≤ k := by omega
  have hKReal2 : (1 : ℝ) ≤ k := by exact_mod_cast hOneLeK16
  have hkReal : (0 : ℝ) < k := by linarith
  set m := ν {g | baseDisplacement D g ≤ 1 / k} with hmDef
  have hm : 0 < m ∧ m < ⊤ := hH.2.2 (1 / k) (by positivity)
  have hG := ae_mem_framework D hH
  have hqm : Measurable (baseDisplacement D) := (continuous_base_displacement D).measurable
  have hcont : Continuous fun g : hasGraphSizeBound D.n => of g *ᵥ D.y₀ :=
    (continuous_id (X := hasGraphSizeBound D.n)).matrix_mulVec continuous_const
  have hgm : Measurable fun g : hasGraphSizeBound D.n => blockMinGram D (of g *ᵥ D.y₀) := (measurable_gram_norm D).comp hcont.measurable
  have hGramPowMeasurable : Measurable fun g : hasGraphSizeBound D.n => blockMinGram D (of g *ᵥ D.y₀) ^ k := hgm.pow_const k
  have hSqrtGramPowMeasurable : Measurable fun g : hasGraphSizeBound D.n => √(blockMinGram D (of g *ᵥ D.y₀) ^ k) := hGramPowMeasurable.sqrt
  have hPowLeExpOne : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    calc (1 + 1 / (k : ℝ)) ^ k ≤ (Real.exp (1 / k)) ^ k := by
          gcongr; linarith [Real.add_one_le_exp (1 / (k : ℝ))]
      _ = Real.exp 1 := by rw [← Real.exp_nat_mul]; field_simp
  have hAeGramBounds : ∀ᵐ g ∂ν, 0 ≤ blockMinGram D (of g *ᵥ D.y₀) ^ k ∧
      blockMinGram D (of g *ᵥ D.y₀) ^ k ≤ √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∧ √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ≤ 1 ∧
        (baseDisplacement D g ≤ 1 / k → E⁻¹ ≤ blockMinGram D (of g *ᵥ D.y₀) ^ k) := by
    filter_upwards [hG] with g hg
    obtain ⟨h0, h1, h2, hFourth9⟩ := norm_bounds_along_orbit D numBounds hg
    set a := blockMinGram D (of g *ᵥ D.y₀)
    have hALeOne : a ≤ 1 := by
      have : 1 ≤ 1 + baseDisplacement D g / c := le_add_of_nonneg_right (by positivity)
      nlinarith
    have hak : a ^ k ≤ 1 := pow_le_one₀ h0.le hALeOne
    have hAPowNonneg : 0 ≤ a ^ k := by positivity
    refine ⟨hAPowNonneg, ?_, ?_, ?_⟩
    · calc a ^ k = √((a ^ k) ^ 2) := (Real.sqrt_sq hAPowNonneg).symm
        _ ≤ √(a ^ k) := Real.sqrt_le_sqrt (by nlinarith)
    · calc √(a ^ k) ≤ √1 := Real.sqrt_le_sqrt hak
        _ = 1 := Real.sqrt_one
    · intro hq
      have hb : ((1 + baseDisplacement D g) ^ c)⁻¹ ≤ a := by
        rw [inv_le_comm₀ (by positivity) h0, ← one_div, div_le_iff₀ h0]; linarith [mul_comm a ((1 + baseDisplacement D g) ^ c)]
      have hb2 : ((1 + baseDisplacement D g) ^ c) ^ k ≤ E := by
        calc ((1 + baseDisplacement D g) ^ c) ^ k ≤ ((1 + 1 / (k : ℝ)) ^ c) ^ k := by gcongr
          _ = ((1 + 1 / (k : ℝ)) ^ k) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ ≤ (Real.exp 1) ^ c := by gcongr
          _ = E := by rw [hE, ← Real.exp_nat_mul, mul_one]
      calc E⁻¹ ≤ (((1 + baseDisplacement D g) ^ c) ^ k)⁻¹ := inv_anti₀ (by positivity) hb2
        _ = (((1 + baseDisplacement D g) ^ c)⁻¹) ^ k := (inv_pow _ _).symm
        _ ≤ a ^ k := by gcongr
  have hS : MeasurableSet {g : hasGraphSizeBound D.n | 1 ≤ k * baseDisplacement D g} :=
    measurableSet_le measurable_const (measurable_const.mul hqm)
  have hMeas10 : MeasurableSet {g : hasGraphSizeBound D.n | baseDisplacement D g ≤ 1 / k} := measurableSet_le hqm measurable_const
  have hTailAtOne := tail_integral_bound D hH numBounds hA hA₁ hMeasBound2 hScaleLe22 hk (le_refl (1 : ℝ))
  have hIs : ∫⁻ g, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
    rw [← lintegral_add_compl _ hS]
    have hInnerIntegralLe : ∫⁻ g in {g : hasGraphSizeBound D.n | 1 ≤ k * baseDisplacement D g}ᶜ, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤ m := by
      calc _ ≤ ∫⁻ _ in {g : hasGraphSizeBound D.n | 1 ≤ k * baseDisplacement D g}ᶜ, 1 ∂ν :=
            lintegral_mono_ae (ae_restrict_of_ae (hAeGramBounds.mono fun g h => ENNReal.ofReal_le_one.2 h.2.2.1))
        _ = ν {g : hasGraphSizeBound D.n | 1 ≤ k * baseDisplacement D g}ᶜ := by rw [setLIntegral_const, one_mul]
        _ ≤ m := by
          refine measure_mono fun g hg => ?_
          have h : k * baseDisplacement D g < 1 := not_le.1 hg
          show baseDisplacement D g ≤ 1 / k
          rw [le_div_iff₀ hkReal]; linarith [mul_comm (baseDisplacement D g) (k : ℝ)]
    calc _ ≤ 2 * ENNReal.ofReal (A * A₁ / 1) * m + m := add_le_add hTailAtOne hInnerIntegralLe
      _ = ENNReal.ofReal (1 + 2 * (A * A₁)) * m := by
        have e : ENNReal.ofReal (1 + 2 * (A * A₁)) = 1 + 2 * ENNReal.ofReal (A * A₁) := by
          rw [ENNReal.ofReal_add zero_le_one (mul_nonneg zero_le_two (mul_pos hA hA₁).le), ENNReal.ofReal_one,
            ENNReal.ofReal_mul (zero_le_two : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        rw [div_one, e]
        ring
  have hSqrtIntegralFinite : ∫⁻ g, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν < ⊤ :=
    hIs.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2)
  have hint : Integrable (fun g : hasGraphSizeBound D.n => √(blockMinGram D (of g *ᵥ D.y₀) ^ k)) ν :=
    ⟨hSqrtGramPowMeasurable.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun g => Real.sqrt_nonneg _)).2 hSqrtIntegralFinite⟩
  have hPowIntegralLe : ∫⁻ g, ENNReal.ofReal (blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ∫⁻ g, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν :=
    lintegral_mono_ae (hAeGramBounds.mono fun g h => ENNReal.ofReal_le_ofReal h.2.1)
  have hPowIntegralLower : ENNReal.ofReal E⁻¹ * m ≤ ∫⁻ g, ENNReal.ofReal (blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν := by
    calc ENNReal.ofReal E⁻¹ * m = ∫⁻ _ in {g : hasGraphSizeBound D.n | baseDisplacement D g ≤ 1 / k}, ENNReal.ofReal E⁻¹ ∂ν :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in {g : hasGraphSizeBound D.n | baseDisplacement D g ≤ 1 / k}, ENNReal.ofReal (blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem hMeas10, ae_restrict_of_ae hAeGramBounds] with g hg h
          exact ENNReal.ofReal_le_ofReal (h.2.2.2 hg)
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hW : ∫ g, blockMinGram D (of g *ᵥ D.y₀) ^ k ∂ν = (∫⁻ g, ENNReal.ofReal (blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (hAeGramBounds.mono fun g h => h.1) hGramPowMeasurable.aestronglyMeasurable
  have hSqrtIntegralEq : ∫ g, √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν = (∫⁻ g, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) hSqrtGramPowMeasurable.aestronglyMeasurable
  have hPowIntegralFinite := hPowIntegralLe.trans_lt hSqrtIntegralFinite
  have hMassToRealPos : 0 < m.toReal := ENNReal.toReal_pos hm.1.ne' hm.2.ne
  have hRealIntegralLower : E⁻¹ * m.toReal ≤ ∫ g, blockMinGram D (of g *ᵥ D.y₀) ^ k ∂ν := by
    rw [hW]
    have := ENNReal.toReal_mono hPowIntegralFinite.ne hPowIntegralLower
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at this
  refine ⟨hint, lt_of_lt_of_le (by positivity) hRealIntegralLower, ?_, ?_⟩
  · rw [hSqrtIntegralEq]
    have h1 := ENNReal.toReal_mono (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm.2).ne hIs
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    calc _ ≤ (1 + 2 * (A * A₁)) * m.toReal := h1
      _ = (1 + 2 * (A * A₁)) * E * (E⁻¹ * m.toReal) := by field_simp
      _ ≤ (1 + 2 * (A * A₁)) * E * ∫ g, blockMinGram D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr
  · set R := 2 * (A * A₁) * E / ε + 1 with hRDef
    have hR1 : 1 ≤ R := by have : 0 ≤ 2 * (A * A₁) * E / ε := by positivity
                           linarith
    have hRPos : 0 < R := by linarith
    have ht := tail_integral_bound D hH numBounds hA hA₁ hMeasBound2 hScaleLe22 hk hR1
    have hT : MeasurableSet {g : hasGraphSizeBound D.n | R ≤ k * baseDisplacement D g} :=
      measurableSet_le measurable_const (measurable_const.mul hqm)
    have hTailIntegralEq : ∫ g in {g : hasGraphSizeBound D.n | R ≤ k * baseDisplacement D g}, √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν =
        (∫⁻ g in {g : hasGraphSizeBound D.n | R ≤ k * baseDisplacement D g}, ENNReal.ofReal √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν).toReal :=
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => Real.sqrt_nonneg _) hSqrtGramPowMeasurable.aestronglyMeasurable
    show ∫ g in {g : hasGraphSizeBound D.n | R ≤ k * baseDisplacement D g}, √(blockMinGram D (of g *ᵥ D.y₀) ^ k) ∂ν ≤
      ε * ∫ g, blockMinGram D (of g *ᵥ D.y₀) ^ k ∂ν
    rw [hTailIntegralEq]
    have h1 := ENNReal.toReal_mono
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top ENNReal.ofReal_lt_top) hm.2).ne ht
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat] at h1
    have hTailCoeffLe : 2 * (A * A₁ / R) ≤ ε * E⁻¹ := by
      rw [← mul_div_assoc, div_le_iff₀ hRPos, hRDef]
      have : ε * E⁻¹ * (2 * (A * A₁) * E / ε + 1) = 2 * (A * A₁) + ε * E⁻¹ := by field_simp
      rw [this]
      have : 0 ≤ ε * E⁻¹ := by positivity
      linarith
    calc _ ≤ 2 * (A * A₁ / R) * m.toReal := h1
      _ ≤ ε * E⁻¹ * m.toReal := by gcongr
      _ = ε * (E⁻¹ * m.toReal) := by ring
      _ ≤ ε * ∫ g, blockMinGram D (of g *ᵥ D.y₀) ^ k ∂ν := by gcongr

end PureShimura2.SubdataAndModularForms
