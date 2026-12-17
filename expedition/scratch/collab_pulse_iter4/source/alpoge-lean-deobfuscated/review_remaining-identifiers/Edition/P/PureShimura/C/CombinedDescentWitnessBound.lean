/- Reading edition
Combines bounded envelope, subspace triple, prime reduction, level bound, and transport
step witnesses for a pair of Lie domains to obtain an effective level-70 descent bound.
-/

import P.PureShimura.P.PrimeReductionStatementsAndAssembly
import P.PureShimura.A.AckermannUniformConstantTracking

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence B Filter Topology
open Transfer4 (RulePiece queryKey Lower2 logT ForwardStep)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix IsConjugateAtLevel DiscriminantBoundOfDefinition PolynomialBoundOfLogDescent)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open GeometricPointStabilizers.R (supported_on_mono integralSize_mono2 forwardStep_mono span_le_of_real_mem conj_mem_degreeBlock bracket_mem_complexSpan mem_degreeBlock2 complexMatrix_mulVec_ratToComplex map_mulVec2 complexMatrix_map_ringEquiv)
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open PureShimura2.LT (hLowBound3 ad_ratToComplex ratToComplex_ad_mulVec)
open SubdataAndModularForms (hMem8)
open scoped IntermediateField
theorem exists_combined_descent_witness_bound {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) {S : Scheme2} (hIndex2 : NumberFieldGaloisIndex) (mk : CompatibleSystemsExist) (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) (main_of_inputs5 : PrimePowerGaloisDescent.N.ZetaTheory S) {mm : ℕ} {D U₀ D' shiftedIndexPrime} (hMem54 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.envelopeConst S D c)
    (mf' : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.envelopeConst S D' c) (main_statement_of_inputs4 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.pairComparisonConst S D D' c) (assembled_statement_of_inputs : ∃ N ≤ bitBound, ∃ ζ, PureShimuraBounds2.flagWeightsSatisfy bitBound ζ ∧ ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.subspaceTripleConst S D U₀ c N ζ)
    (hTraceInput : ∃ N ≤ bitBound, ∃ ζ, PureShimuraBounds2.flagWeightsSatisfy bitBound ζ ∧ ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.subspaceTripleConst S D' shiftedIndexPrime c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ bitBound)
    (main_theorem8 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.primeReductionWitness S D U₀ mm c n₀) (evalRight : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.levelBoundWitness S D mm f c) (out : PureShimuraBounds2.Setup6.transportStepWitness S D D' mm 1) : ∃ c ≤ PureShimuraBounds2.A 70 bitBound, PureShimuraBounds2.Setup6.pairedTowerConst S D D' U₀ shiftedIndexPrime f c := by
  obtain ⟨a, _, n0, haSpec⟩ := main_theorem8
  obtain ⟨N₀, hN0Spec, hN0Bound, c, _, h⟩ := frobenius_prime_bound_uniform exists_model_with_given_periods hIndex2 mk projectiveNumerator hMem54 mf' main_statement_of_inputs4 assembled_statement_of_inputs hTraceInput (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods) ‹_› n0
  obtain ⟨_, st⟩ := main_of_inputs5 D
  obtain ⟨b, _, hbSpec⟩ := evalRight
  obtain ⟨o, _, hDescent⟩ : ∃ o ≤ bitBound, PureShimuraBounds2.Setup6.transportStepWitness S D D' mm o := ⟨1, le_trans (by decide) exists_model_with_given_periods, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ PureShimuraBounds2.A 46 bitBound := hg.trans_le (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  obtain ⟨e₀, _, de⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 60) (E.exists_trace_descent_constant (PureShimuraBounds2.Setup6.hundred_le_lam (j := 51) exists_model_with_given_periods) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ hFactorization lo F _ r hRCondition hLast
  obtain ⟨r₁, k₁, r1, monoElt, f1, hfSpec, u, pl⟩ := haSpec y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, hjSpec⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have hq := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have hLogAbsDiscrNonneg : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have hYGeTwo : 2 ≤ Y := by linarith
  have hStep : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, PrimePowerGaloisDescent.N.SchemeClass R U t e F N τ → ∃ (p : ℕ) (v : RulePiece p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ strongSegmentCondition mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ GaloisCompatibility D.L e (intervalProjection2 e 𝔱) F ∧ R'.AdmissibleFrame σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := weight_polynomial_matrix_bound (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, hDvdClosed, cn, n1, neg_one_zpow_mul_self3, bp⟩ := hjSpec N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos hLast cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast hfSpec) (mul_le_pow_add7 Z (natCast_le_pow_self3 Z a) (weight_polynomial_matrix_bound (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (log_mul_le Z r1 (mul_pos hLast cl.1) (monoElt.trans (pow_le_pow_mul5 X a))
          (log_mul_le Z hLast cl.1 (weight_polynomial_matrix_bound (by linarith)) (weight_polynomial_matrix_bound ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, selectByKeyOrder, hLocalRelation⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) hDvdClosed) (congruenceSubgroup_le_of_dvd hN0Bound G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => hDvdClosed ((a.mul_right _).mul_left _), selectByKeyOrder,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => hDvdClosed ((a.mul_left _).mul_left _)) cn selectByKeyOrder.to_combined_input, neg_one_zpow_mul_self3, le_trans (by linarith)
        (hg ▸ add_le_pow_succ_add Z bp (hLocalRelation.trans (pow_le_pow_mul5 (add_le_pow_succ_add Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, PrimePowerGaloisDescent.N.SchemeClass R U t e F N τ) Y hYGeTwo (st k' y R U t B j gp e F _ hFactorization.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (kernel_index_le R hN0Spec).1 (kernel_index_le R' hN0Spec).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, selectByKeyOrder, hExponent5, -, bp⟩ := hStep N τ m cl
    obtain ⟨N', hNPrimeCondition, bN⟩ := hbSpec k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ hFactorization.fac.1 hRCondition ev selectByKeyOrder hExponent5
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have hLogNNonneg := Real.log_natCast_nonneg N
    have hLogPAddENonneg := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have hLogLe : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have hLogSumLe := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, hNPrimeCondition⟩, bN.trans (pow_le_pow_mul5 (le_trans (by linarith) (add_le_pow_succ_add Z (weight_polynomial_matrix_bound le_rfl)
      (hLogSumLe.trans (mul_le_pow_add7 Z (natCast_le_pow_self3 Z g) (weight_polynomial_matrix_bound hLogLe) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, hDvdClosed, selectByKeyOrder, hExponent5, neg_one_zpow_mul_self3, bp⟩ := hStep N τ m cl
  have := i.2.1
  have := binaryEquiv k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((hIndex2 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (pow_le_pow_mul5 (add_le_pow_succ_add hYGeTwo (weight_polynomial_matrix_bound le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, hDvdClosed, ?_, hDescent k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex hFactorization ev selectByKeyOrder hExponent5 neg_one_zpow_mul_self3 m0
    fun l _ z => ?_⟩
  · push_cast
    exact add_le_pow_succ_add hYGeTwo ((le_add_of_nonneg_right (by positivity)).trans bp) (pow_le_pow_mul5 ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact intertwine_of_matches_activity (matchesActivity_rho R a) (matchesActivity_rho R' a') (lo _ γ γ' (mem_fixing_subgroup_iff2.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
end PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
