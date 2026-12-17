/- Reading edition
Extends evaluation at points in general position, bounds evaluations of represented
polynomials and relates matrix entries to pairings and specialized polynomial
coefficients.
-/

import P.SpecialPoints.E.EffectiveChartAndFrameStatements
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.F.FrameRankAndDescentLemmas
import P.PureShimura.R.RegularSubringResidueAndDerivations

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds2.C.EffectiveBounds2
open Matrix MvPolynomial PureShimura2 PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P PureShimuraBounds2.K PureShimuraBounds2.AlgebraicHeight PureShimuraBounds2.K.P
open MatrixGroup (AuxiliaryBounds TorsionExponents AlgNumbers)
open normProduct (GradedPairingData ratMatrixToComplex)
open M (hCrossIntegral FrobeniusNorm AlgRelTransitivity SubFamily GeneralPosition2 PrimeAvoidanceFiniteness BoundedIntegralProps)
variable {T : AuxiliaryBounds} {m : T.termModel} {R R' : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
theorem model_bound_mono2 (h : FrobeniusNorm m R) (l : R ≤ R') : FrobeniusNorm m R' :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, predicate_bound_mono h.2.2.2.2.2 l⟩
theorem polynomial_representation_mono {f : T.R} (h : SubFamily m R f) (l : R ≤ R') : SubFamily m R' f := h.imp fun _ p => ⟨permutation_expansion_mono p.1 l, p.2⟩
theorem fourPermutations (h : GeneralPosition2 ξ) : ∃ ε, FrameworkConditions ξ ε := by
  have v : ∀ f : T.F, f ∈ regularSubring T ⊥ ξ := fun f => by
    obtain ⟨j, p, q, dp, dq, e⟩ := (T.mem_const_range_iff (T.φ f)).1 ⟨f, rfl⟩
    by_cases z : q = 0
    · rw [z, map_zero, div_zero, _root_.map_eq_zero] at e
      exact e ▸ zero_mem _
    have z' : T.ev ξ q ≠ 0 := fun e => z (h (e.trans (map_zero _).symm))
    exact ⟨T.ev ξ p / T.ev ξ q, j, p, mem_invariants_bot p, q, mem_invariants_bot q, dp, dq, z', by
      rw [e]; exact div_mul_cancel₀ _ fun e => z (iota_injective (e.trans (map_zero _).symm)), div_mul_cancel₀ _ z'⟩
  exact ⟨(residueMap11 T ⊥ ξ).comp ((RingHom.id _).codRestrict _ v), h, fun f => val_residueMap ⟨f, v f⟩⟩
theorem valuation_condition_algebraic_iff (h : FrameworkConditions ξ ε) {f : T.F} {u Φ : T.R} {e : ℕ} (q : T.φ f * T.ι u ^ e = T.ι Φ) : ε f * T.ev ξ u ^ e = T.ev ξ Φ := by
  obtain ⟨j, p, -, r, -, -, -, z, e1, e2⟩ := h.2 f
  have : Φ * r = p * u ^ e := iota_injective (by rw [map_mul, map_mul, map_pow, ← q, ← e1]; ring)
  have := congrArg (T.ev ξ) this
  rw [map_mul, map_mul, map_pow, ← e2] at this
  exact mul_right_cancel₀ z (by rw [this]; ring)
theorem value_bound_of_polynomial_rep (h : FrobeniusNorm m R) {f : T.R} (p : SubFamily m R f) (x : T.X) : firstRadius ℂ (A 1 R) (hCrossIntegral m x) (T.ev x f) := by
  classical
  obtain ⟨P, p, rfl⟩ := p
  refine bounded_dependence_of_quotient h.1 h.2.1 (P := MvPolynomial.map (algebraMap AlgNumbers ℂ) P) (Q := C ((1 : ℤ) : ℂ))
    ⟨(Finset.sup_mono (support_map_subset _ P)).trans p.1, fun i => by
      rw [MvPolynomial.coeff_map]; exact height_bound_map _ (p.2 i)⟩ (boundedPoly_C (of_int_cast_abs_le (by exact_mod_cast eq_zero_of_zsmul_eq_zero h.1 (k := 1)) (eq_zero_of_zsmul_eq_zero h.1))) (by simp) ?_
  rw [eval_C, Int.cast_one, mul_one, eval_map, ← aeval_def, ← AlgHom.comp_apply, comp_aeval]
  rfl
theorem coordinate_polynomial_representation (h : FrobeniusNorm m R) (i : m.κ) : SubFamily m R (m.z i) := ⟨X i, poly_bound_X (eq_zero_of_zsmul_eq_zero h.1) i, (aeval_X _ _).symm⟩
variable {D : Datum2} {K : scaleFactor5.LocalAlgebraicChart D} {μ : DifferentialFieldModel K} {n N : ℕ} (c : matrixSubring2.FiniteCoords μ n) {y : Vec2 D.n ℝ}
theorem blockMinGram_eq (w w' : Fin N → List (Fin n)) (b b' : Fin N → Fin n) (i j) : ((of fun i => c.row (w i) (b i)) * (killingMatrix2 D.L μ.M)⁻¹ *
    (of fun i => c.row (w' i) (b' i))ᵀ) i j = blockMinGram c (w i) (b i) (w' j) (b' j) := by
  rw [Matrix.mul_assoc]; rfl
theorem val_coeff_linear_substitution (hy : y ∈ D.X) {S : SquareMatrix N μ.M} {S'} (h : entrywiseSpecializes μ y S S') (Q : MvPolynomial (Fin N) ℤ) (e) :
    μ.val y ((hbStep (Int.castRingHom μ.M) S Q).coeff e) = (hbStep (Int.castRingHom ℂ) S' Q).coeff e := by
  obtain ⟨η, q⟩ := (μ.hom y hy).1
  obtain ⟨W, rfl, rfl⟩ := lift hy h q
  rw [RingHom.ext_int (Int.castRingHom μ.M) ((μ.O y).val.toRingHom.comp (Int.castRingHom _)),
    RingHom.ext_int (Int.castRingHom ℂ) (η.toRingHom.comp (Int.castRingHom _)), ← map_substPoly, ← map_substPoly, MvPolynomial.coeff_map,
    MvPolynomial.coeff_map]
  exact (q _).symm
end PureShimuraBounds2.C.EffectiveBounds2
