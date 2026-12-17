/- Reading edition
Tracks explicit Ackermann-type bounds on constants while combining component inputs,
yielding uniformly bounded versions of the level, Frobenius prime, height and pair
statements.
-/

import P.PureShimura.E.ExplicitConstantBookkeeping
import P.PureShimura.F.FieldCompositumAndIntertwining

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
variable {S : Scheme2}
theorem level_bound_of_prime_inputs {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) (hBaseInput15 : StripCentralizerStructure) (hFlatRep : FixedVectorCommutation) (log : LogarithmExistence) (hIndex2 : NumberFieldGaloisIndex) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) (ty : TorusDecompositionFacts) {D U₀}
    (gen : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.orbitConst D c) {r₀ : ℕ} [Fact r₀.Prime] (_ : r₀ ≤ bitBound) (r2 : 2 < r₀) (hundred_le_lam : ∀ y ∈ D.X, y ∈ project2 U₀ → SourceHypotheses.Condition D r₀ y)
    (hIgnore : ∃ c, ∃ c' ≤ bitBound, PureShimuraBounds2.Setup6.exceptionalPrimeFieldCondition S D r₀ c c') : ∃ c ≤ PureShimuraBounds2.A 9 bitBound, PureShimuraBounds2.Setup6.boundedRepPairConst S D U₀ c r₀ := by
  obtain ⟨c, c', _, -, hIgnore⟩ := hIgnore
  obtain ⟨b, _, hb⟩ := gen
  obtain ⟨w⟩ := (projectiveNumerator r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.map9.1).1
  obtain ⟨g1, ⟨N, n1, neg_one_zpow_mul_self3⟩, -⟩ := hb y U t B g m
  have n0 := neg_one_zpow_mul_self3.1
  obtain ⟨r, k₁, _, hrZeroCond, hModLoc, fieldInput2, chainDim, h⟩ := hIgnore y k η _ t ((B + 1) * N) (hundred_le_lam y i.1 hy) i o g1 (of_rational_approx (by positivity) (B + 1) (by simp) fun a =>
    (neg_one_zpow_mul_self3.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [matrixCentralizer], h⟩) fun j => (g.fix_advice.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have hFinite36 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  have scaled_C_zero_add_beta_le_C_zero_aux : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    pow_le_pow_mul5 (le_of_eq_of_le (by push_cast; ring) (add_le_pow_succ_add (scaled_C_zero_add_beta_le_C_zero_aux p q) (weight_polynomial_matrix_bound (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (mul_le_pow_add7 (scaled_C_zero_add_beta_le_C_zero_aux p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (pow_le_pow_mul5 (weight_polynomial_matrix_bound (a := B + 2) (by simp only [X]; linarith)) b))
        (weight_polynomial_matrix_bound (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := scaled_C_zero_add_beta_le_C_zero_aux 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, log_mul_le x0 hrZeroCond (by omega) (hModLoc.trans h0) (log_le_pow_self x0 _), inferInstance,
    fieldInput2.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (hIndex2 k₁).2 q O σ p fun e => n ((chainDim q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn hDegBound23 => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (haAux7 R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ mem_fixing_subgroup_iff2.1 σ.2 a (l j)) (e ▸ hγ)
    ((mem_kernel_iff_sameValueAt (by omega) hγ).1 cn) (hFlatRep D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (ad_embed_eq_zero_iff w.κ).1 (reg2 hBaseInput15 main_statement_of_component_inputs g m ((hDegBound23.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.map9.1)
        ((ad_embed_eq_zero_iff _).2 (ad_mulVec_eq_zero_of_fixed hA p)) ((ad_embed_eq_zero_iff _).2 (ad_mulVec_eq_zero_of_fixed hA q)) (embed_comp_ratVec w.κ (matrixCentralizer t) ▸ (ad_embed_eq_zero_iff _).2 p') (embed_comp_ratVec w.κ (matrixCentralizer t) ▸ (ad_embed_eq_zero_iff _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨lt_prime_of_factorial_dvd v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (scaled_C_zero_add_beta_le_C_zero_aux p p.cast_nonneg)) (by omega))⟩
end PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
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
theorem exists_small_field_extension_bound {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) {S : Scheme2} (hIndex2 : NumberFieldGaloisIndex) {D : Datum2} (hMem54 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.envelopeConst S D c) {ζ : ℂ} (az : PureShimuraBounds2.flagWeightsSatisfy bitBound ζ) : ∃ c ≤ PureShimuraBounds2.A 9 bitBound, ∀ {y k η}, (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
    ∃ (k₀ : ComplexSubfield) (r : ℕ), k₀ ≤ k ⊔ ℚ⟮ζ⟯ ∧ ζ ∈ k₀ ∧ (S.C D).Support2 k₀ y ∧ (S.C D).HasIntegralHeightBound k₀ y (finrank ℚ k * η) ∧ 0 < r ∧ IsFixedByInertia r (hgLe2 k₀) ∧
      Real.log r ≤ (finrank ℚ k + η + 2) ^ c := by
  obtain ⟨c, _, h⟩ := hMem54
  obtain ⟨a, -, r, hrZeroCond, u, hModLoc⟩ := PureShimuraBounds2.Setup6.algebraic_bounded_degree_discriminant az hIndex2
  have : bitBound ≤ bitBound := le_rfl
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  refine ⟨c + 2 * (bitBound * (bitBound * (bitBound * (bitBound + 1)) + bitBound)) + 1, by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods, fun {y k η} i o => ?_⟩
  obtain ⟨k₀, _, l, i', o', b⟩ := h y k η i o
  have d0 := Int.natAbs_pos.2 (discr_ne_zero k₀)
  exact ⟨k₀ ⊔ ℚ⟮ζ⟯, _, sup_le_sup_right l _, le_sup_right (a := k₀) (IntermediateField.mem_adjoin_simple_self ℚ ζ),
    supported_on_mono i' le_sup_left inferInstance, integralSize_mono2 o' le_sup_left le_rfl, mul_pos d0 hrZeroCond, fixedness_mul_sup (hIndex2 k₀).2 u,
    log_mul_le (scaled_C_zero_add_beta_le_C_zero_aux k o.1) d0 hrZeroCond (by rwa [Nat.cast_natAbs, Int.cast_abs]) (hModLoc.trans (natCast_le_pow_self3 (scaled_C_zero_add_beta_le_C_zero_aux k o.1) _))⟩
theorem frobenius_prime_bound_uniform {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) {S : Scheme2} (hIndex2 : NumberFieldGaloisIndex) (mk : CompatibleSystemsExist) (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) {D U₀ D' shiftedIndexPrime} (hMem54 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.envelopeConst S D c)
    (mf' : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.envelopeConst S D' c) (main_statement_of_inputs4 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.pairComparisonConst S D D' c) (assembled_statement_of_inputs : ∃ N ≤ bitBound, ∃ ζ, PureShimuraBounds2.flagWeightsSatisfy bitBound ζ ∧ ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.subspaceTripleConst S D U₀ c N ζ)
    (hTraceInput : ∃ N ≤ bitBound, ∃ ζ, PureShimuraBounds2.flagWeightsSatisfy bitBound ζ ∧ ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.subspaceTripleConst S D' shiftedIndexPrime c N ζ) {a : ℕ} (_ : a ≤ PureShimuraBounds2.A 3 bitBound) {n₀ : ℕ} (_ : n₀ ≤ bitBound) (n0 : 0 < n₀) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ n₀ ∣ N₀ ∧ ∃ c ≤ PureShimuraBounds2.A 40 bitBound, ∀ y ∈ project2 U₀, ∀ y' ∈ project2 shiftedIndexPrime, ∀ k η (k₁ : ComplexSubfield) (r₁ : ℕ), (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
    (S.C D').Support2 k y' → (S.C D').HasIntegralHeightBound k y' η → FiniteDimensional ℚ k₁ → IsFixedByInertia r₁ (hgLe2 k₁) →
    ∃ (k' : ComplexSubfield) (R : CompatibleLAdicSystem (S.C D) k' y) (R' : CompatibleLAdicSystem (S.C D') k' y'), k₁ ≤ k' ∧ (S.C D).Support2 k' y ∧ ∀ (N r : ℕ) (Y : ℝ),
      ∀ τ ∈ K R N₀ ⊓ K R' N₀, 0 < N → 0 < r → r₁ ∣ r → finrank ℚ k + η + 2 ≤ Y → finrank ℚ ↥(k ⊔ k₁) ≤ Y ^ a → N ≤ Y →
      Real.log r ≤ Y ^ a → ∃ (p : ℕ) (v : RulePiece p) (d d' : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, PadicFrobeniusLift.tailComplementSum v ∧ v.σ = σ ∧ ¬ p ∣ r ∧ R.natSmulCancels N σ τ ∧
        R.AdmissibleFrame σ p d ∧ R'.AdmissibleFrame σ p d' ∧ (p + (d + d') : ℝ) ≤ Y ^ c := by
  obtain ⟨N₁, _, ζ, z₁, c₁, _, n1, az, h₁⟩ := assembled_statement_of_inputs
  obtain ⟨N₂, _, ζ', z₂, c₂, _, neg_one_zpow_mul_self3, hZetaSpec, h₂⟩ := hTraceInput
  obtain ⟨b₁, _, g₁⟩ := exists_small_field_extension_bound exists_model_with_given_periods hIndex2 hMem54 z₁
  obtain ⟨b₂, _, g₂⟩ := exists_small_field_extension_bound exists_model_with_given_periods hIndex2 mf' z₂
  obtain ⟨c, _, h⟩ := main_statement_of_inputs4
  obtain ⟨w⟩ := (projectiveNumerator 3).1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  have := IntermediateField.adjoin.finiteDimensional hZetaSpec.isIntegral
  refine ⟨9 * n₀ * (N₁ * N₂), by positivity, (dvd_mul_left _ _).mul_right _, ?_⟩
  have := (IntermediateField.finrank_sup_le _ _).trans (PureShimuraBounds2.Setup6.segmentProfile (j := 0) exists_model_with_given_periods (PureShimuraBounds2.Setup6.algebraic_bounded_degree_discriminant z₁ hIndex2).2.1 (PureShimuraBounds2.Setup6.algebraic_bounded_degree_discriminant z₂ hIndex2).2.1)
  constructor
  constructor
  swap
  intro y hy y' hy' k η k₁ r₁ i o i' o' f u
  obtain ⟨k₀, t, l, z, j, q, t0, hTupleCondition, hTBound⟩ := g₁ i o
  obtain ⟨k₀', t', l', z', j', q', hTPrimeBase, hTuplePrimeCondition, bt'⟩ := g₂ i' o'
  obtain ⟨_, _, _⟩ := And.intro i.2.1 (And.intro j.2.1 j'.2.1)
  have m : k₀ ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_left.trans le_sup_left
  have m' : k₀' ≤ k₀ ⊔ k₀' ⊔ k₁ := le_sup_right.trans le_sup_left
  replace j := supported_on_mono j m inferInstance
  replace j' := supported_on_mono j' m' inferInstance
  replace q := integralSize_mono2 q m le_rfl
  replace q' := integralSize_mono2 q' m' le_rfl
  obtain ⟨R⟩ := mk _ _ _ _ j
  obtain ⟨R'⟩ := mk _ _ _ _ j'
  obtain ⟨r₂, hrZeroCond, monoElt, n⟩ := h₁ y hy _ _ R j q (m z)
  obtain ⟨r₂', hRPrimeCondition, br', n'⟩ := h₂ y' hy' _ _ R' j' q' (m' z')
  refine ⟨_, R, R', le_sup_right, j, fun N r Y τ g hPos13 r1 coordWeight x fieldInput2 bN hModLoc => ?_⟩
  obtain ⟨p, v, σ, cp, e, hDvdClosed, hLocalLeft, tp', cn, hPrimeCondition, bp⟩ := h y y' _ _ R R' w.κ (N * (9 * n₀ * (N₁ * N₂))) (t * t' * r * (r₂ * r₂')) τ j q j' q'
    (by positivity) (by positivity) (inertiaFixed_mono_dvd (fixedness_mul_sup (fixedness_mul_sup hTupleCondition hTuplePrimeCondition) u) ((mul_dvd_mul_left _ coordWeight).mul_right _))
    (congruenceSubgroup_le_of_dvd ((dvd_mul_right _ _).mul_right _) g.1) (congruenceSubgroup_le_of_dvd ((dvd_mul_right _ _).mul_right _) g.2)
  have G := congr_trans2 (rel_of_dvd cn (dvd_mul_left _ _)) g.1
  have G' := congr_trans2 (rel_of_dvd hPrimeCondition (dvd_mul_left _ _)) g.2
  obtain ⟨d, hDCondition, hDegBound23⟩ := n p v σ _ cp e (fun a => hDvdClosed ((a.mul_right _).mul_left _)) (rel_of_dvd G ((dvd_mul_right _ _).mul_left _)) hLocalLeft
  obtain ⟨d', hDPrimeCondition, hPrimeAux6⟩ := n' p v σ _ cp e (fun a => hDvdClosed ((a.mul_left _).mul_left _)) (rel_of_dvd G' ((dvd_mul_left _ _).mul_left _)) tp'
  refine ⟨p, v, d, d', σ, ⟨G, G'⟩, cp, e, fun a => hDvdClosed ((a.mul_left _).mul_right _), rel_of_dvd cn (dvd_mul_right _ _), hDegBound23, hPrimeAux6, ?_⟩
  have hFinite36 := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hTwoLe18 := (scaled_C_zero_add_beta_le_C_zero_aux k hFinite36).trans x
  have e1 := add_le_pow_succ_add hTwoLe18 (le_trans (a := (finrank ℚ ↥(k₀ ⊔ k₀' ⊔ k₁) : ℝ)) (by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (sup_le (sup_le (l.trans (sup_le_sup le_sup_left le_sup_left))
      (l'.trans (sup_le_sup le_sup_left le_sup_right))) (le_sup_right.trans le_sup_left))).trans (IntermediateField.finrank_sup_le _ _))
    (mul_le_pow_add7 hTwoLe18 fieldInput2 (natCast_le_pow_self3 hTwoLe18 (finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮ζ'⟯))))) (mul_le_pow_add7 hTwoLe18 (weight_polynomial_matrix_bound (a := finrank ℚ k) (by linarith)) (weight_polynomial_matrix_bound (a := η) (by linarith)))
  have e2 := add_le_pow_succ_add hTwoLe18 e1 (weight_polynomial_matrix_bound hTwoLe18)
  have hPrimeBound := bp.trans (pow_le_pow_mul5 (add_le_pow_succ_add hTwoLe18 (add_le_pow_succ_add hTwoLe18 (add_le_pow_succ_add hTwoLe18 e1 ((Nat.cast_mul _ _).trans_le (mul_le_pow_add7 hTwoLe18 (weight_polynomial_matrix_bound bN) (natCast_le_pow_self3 hTwoLe18 _)))) (log_mul_le hTwoLe18 (by positivity)
    (by positivity) (log_mul_le hTwoLe18 (by positivity) r1 (log_mul_le hTwoLe18 t0 hTPrimeBase (hTBound.trans (pow_le_pow_mul5 (weight_polynomial_matrix_bound x) _)) (bt'.trans (pow_le_pow_mul5 (weight_polynomial_matrix_bound x) _))) hModLoc)
      (log_mul_le hTwoLe18 hrZeroCond hRPrimeCondition (monoElt.trans (pow_le_pow_mul5 e2 _)) (br'.trans (pow_le_pow_mul5 e2 _))))) (weight_polynomial_matrix_bound hTwoLe18)) c)
  exact add_le_pow_succ_add hTwoLe18 hPrimeBound (add_le_pow_succ_add hTwoLe18 (le_trans (by exact_mod_cast hDCondition) (pow_le_pow_mul5 hPrimeBound c₁)) (le_trans (by exact_mod_cast hDPrimeCondition) (pow_le_pow_mul5 hPrimeBound c₂)))
  exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
theorem heights_bound_uniform {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) {S : Scheme2} (hIndex2 : NumberFieldGaloisIndex) (mk : CompatibleSystemsExist) (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) (main_statement_of_component_inputs : BoundedDiagonalTorsion) (log : LogarithmExistence) (overflow_le_bucket_capacity : F.SpecialLieStructure) (ty : TorusDecompositionFacts) {D U₀}
    (hMem54 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.envelopeConst S D c) (main_statement_of_inputs4 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.pairComparisonConst S D D c) (assembled_statement_of_inputs : ∃ N ≤ bitBound, ∃ ζ, PureShimuraBounds2.flagWeightsSatisfy bitBound ζ ∧ ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.subspaceTripleConst S D U₀ c N ζ)
    (consequence_of_common_and_shared : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.analyticConst D c) : ∃ c ≤ PureShimuraBounds2.A 60 bitBound, PureShimuraBounds2.Setup6.KillingProjectionExponent S D U₀ c := by
  obtain ⟨N₀, -, -, c, _, h⟩ := frobenius_prime_bound_uniform exists_model_with_given_periods hIndex2 mk projectiveNumerator hMem54 hMem54 main_statement_of_inputs4 assembled_statement_of_inputs assembled_statement_of_inputs (a := 1) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods) (le_trans (by decide) exists_model_with_given_periods) one_pos
  obtain ⟨b, _, hbSpec, pj⟩ := consequence_of_common_and_shared
  constructor
  constructor
  swap
  intro y hy k η U i o e
  obtain ⟨k', R, R', -, -, f⟩ := h y hy y hy k η ⊥ 1 i o i o inferInstance fun q O σ _ _ _ _ => mem_fixing_subgroup_iff2.2 fun a u => by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 u
    exact map_ratCast σ q
  have hFinite36 := o.1
  have x := scaled_C_zero_add_beta_le_C_zero_aux k hFinite36
  rw [sup_bot_eq] at f
  obtain ⟨p, v, d, d₁, σ, -, -, -, -, -, hDegBound23, -, bp⟩ := f 1 1 _ 1 (one_mem _) one_pos one_pos dvd_rfl le_rfl (weight_polynomial_matrix_bound (by linarith))
    (by push_cast; linarith) (log_le_pow_self x 1)
  have p0 : (0 : ℝ) ≤ p := p.cast_nonneg
  obtain ⟨p', v', d', d₂, σ', -, -, -, hDvdClosed, -, hPrimeAux6, -, bp'⟩ := f 1 p (finrank ℚ k + η + 2 + p) 1 (one_mem _) one_pos v.hp.1.pos (one_dvd _)
    (by linarith) (weight_polynomial_matrix_bound (by linarith)) (by push_cast; linarith) (weight_polynomial_matrix_bound ((Real.log_le_self p0).trans (by linarith)))
  have t := (main_statement_of_component_inputs D U y e.1).1
  obtain ⟨⟨N, hNWitness⟩, dp, -⟩ := overflow_le_bucket_capacity D _ y t.1
  obtain ⟨P, hP⟩ := (dp N).1 hNWitness
  have hPos13 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hNWitness.1.ne'
  have key : ∀ {p d : ℕ} (d' : ℕ) {σ} (l : ℕ) [Fact l.Prime], R.AdmissibleFrame σ p d → l ≠ p → RationalPeriodMap (padicVal l) ‖((N : ℚ) : ℚ_[l])‖
      ((((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • queryKey P).map (Rat.castHom _)) := fun {p d} d' σ l _ hDegBound23 a i j => by
    obtain ⟨w⟩ := (projectiveNumerator l).1
    obtain ⟨A, hA⟩ := (log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l σ)).1
    have := pj U y _ w.toVal d N P t (ty D U y e).1 ((hDegBound23.2 l w A a hA).2 U e) (hDegBound23.2 l w A a hA).1 hP i j
    rw [← map_natCast w.κ N, w.nm, Matrix.smul_apply, map_apply, ← map_natCast w.κ, ← map_intCast w.κ, smul_eq_mul, ← map_mul, w.nm] at this
    refine le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one ℚ_[l] (d' ^ 2))).trans
      (this.trans_eq (by simp)))
    rw [← norm_mul]
    change ‖(((b * d ^ 2 * d' ^ 2 : ℕ) * (P i j : ℚ) : ℚ) : ℚ_[l])‖ = _
    congr 1; push_cast; ring
  obtain ⟨A, hA⟩ := (padic_bounds_iff_int_scaled (A := ((b * d ^ 2 * d' ^ 2 : ℕ) : ℚ) • queryKey P) N hPos13 fun _ => rfl).1 fun l => by
    by_cases a : l.1 = p
    · exact mul_right_comm b (d' ^ 2) _ ▸ key d l hPrimeAux6 fun a' => hDvdClosed (a' ▸ a ▸ dvd_rfl)
    · exact key d' l hDegBound23 a
  have := hDegBound23.1
  have := hPrimeAux6.1
  refine ⟨b * d ^ 2 * d' ^ 2, of_rational_approx (by positivity) (_ / N) (div_mul_cancel₀ _ hPos13) fun a => ⟨_, A *ᵥ a, ?_, hP.2 a⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, eq_inv_smul_iff₀ hPos13, PrimeFiltrationFamily.int_cast_mulVec_rat, PrimeFiltrationFamily.int_cast_mulVec_rat, ← smul_mulVec, ← smul_mulVec, hA]; rfl
  have u : ∀ a b c : ℕ, (a : ℝ) ≤ a + (b + c) ∧ (b : ℝ) ≤ a + (b + c) := fun a b c => by
    exact_mod_cast (by omega : a ≤ a + (b + c) ∧ b ≤ a + (b + c))
  push_cast
  exact mul_le_pow_add7 x (mul_le_pow_add7 x (natCast_le_pow_self3 x b) (pow_le_pow_mul5 ((u ..).2.trans bp) 2)) (pow_le_pow_mul5 (((u ..).2.trans bp').trans (pow_le_pow_mul5 (add_le_pow_succ_add x (weight_polynomial_matrix_bound le_rfl) ((u ..).1.trans bp)) c)) 2)
  exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
theorem pair_bound_uniform {bitBound : ℕ} (exists_model_with_given_periods : PureShimuraBounds2.ScaleAtLeast65536 bitBound) {S : Scheme2} (hIndex2 : NumberFieldGaloisIndex) (mk : CompatibleSystemsExist) (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) (main_of_inputs5 : ZetaTheory S) {D U₀ D' shiftedIndexPrime} (hMem54 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.envelopeConst S D c)
    (mf' : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.envelopeConst S D' c) (main_statement_of_inputs4 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.pairComparisonConst S D D' c) (assembled_statement_of_inputs : ∃ N ≤ bitBound, ∃ ζ, PureShimuraBounds2.flagWeightsSatisfy bitBound ζ ∧ ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.subspaceTripleConst S D U₀ c N ζ)
    (hTraceInput : ∃ N ≤ bitBound, ∃ ζ, PureShimuraBounds2.flagWeightsSatisfy bitBound ζ ∧ ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.subspaceTripleConst S D' shiftedIndexPrime c N ζ) {f n₀ : ℕ} (_ : n₀ ≤ bitBound)
    (main_theorem8 : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.boundedRepPairConst S D U₀ c n₀) (evalRight : ∃ c ≤ bitBound, PureShimuraBounds2.Setup6.valuationFieldConst S D f c) (out : PureShimuraBounds2.Setup6.transferConst S D D' 1) : ∃ c ≤ PureShimuraBounds2.A 70 bitBound, PureShimuraBounds2.Setup6.pairedTowerConst S D D' U₀ shiftedIndexPrime f c := by
  obtain ⟨a, _, n0, hIgnore⟩ := main_theorem8
  obtain ⟨N₀, hPos13, coordWeight, c, _, h⟩ := frobenius_prime_bound_uniform exists_model_with_given_periods hIndex2 mk projectiveNumerator hMem54 mf' main_statement_of_inputs4 assembled_statement_of_inputs hTraceInput (a := 1 * a + (1 + 1 + 1) + 1) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods) ‹_› n0
  obtain ⟨_, st⟩ := main_of_inputs5 D
  obtain ⟨b, _, hbSpec2⟩ := evalRight
  obtain ⟨o, _, ho⟩ : ∃ o ≤ bitBound, PureShimuraBounds2.Setup6.transferConst S D D' o := ⟨1, le_trans (by decide) exists_model_with_given_periods, out⟩
  obtain ⟨g, hg⟩ : ∃ g, g = c + (1 + c + 1) * a + 1 := ⟨_, rfl⟩
  have : g ≤ PureShimuraBounds2.A 46 bitBound := hg.trans_le (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods)
  obtain ⟨e₀, _, de⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 60) (E.exists_trace_descent_constant (PureShimuraBounds2.Setup6.hundred_le_lam (j := 51) exists_model_with_given_periods) (c := (1 + (g + 1) + 1) * b) (by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods))
  constructor
  constructor
  swap
  intro y hy y' hy' k η U U' t B β e e' ψ i q i' q' gp ex _ hFactorization lo F _ r hRCondition hrZeroCond
  obtain ⟨r₁, k₁, r1, monoElt, f1, fieldInput2, u, pl⟩ := hIgnore y hy k η U t B i q gp
  obtain ⟨k', R, R', l, j, hDegBound23⟩ := h y hy y' hy' k η k₁ r₁ i q i' q' f1 u
  have hFinite36 := q.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  have l1 := Real.log_natCast_nonneg r
  have hLogAbsDiscrNonneg : 0 ≤ Real.log |(discr F : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  generalize hY : finrank ℚ k + η + B + 2 + Real.log |(discr F : ℝ)| + Real.log r = Y
  have hTwoLe18 : 2 ≤ Y := by linarith
  have hExistsLocalData : ∀ N, ∀ τ ∈ K R N₀ ⊓ K R' N₀, SchemeClass R U t e F N τ → ∃ (p : ℕ) (v : RulePiece p) (d E : ℕ), ∃ σ ∈ K R N₀ ⊓ K R' N₀, ∃ x w 𝔱 δ₀,
      v.σ = σ ∧ ¬ p ∣ r ∧ HasPrimeLocalData (S.C D) y U t v E x w 𝔱 δ₀ ∧ GaloisCompatibility D.L e (intervalProjection2 e 𝔱) F ∧ R'.AdmissibleFrame σ p d ∧
        (p + (E + d) : ℝ) ≤ (Y + N) ^ g := fun N τ m cl => by
    have n : (0 : ℝ) ≤ N := N.cast_nonneg
    have Z : 2 ≤ Y + N := by linarith
    have X : finrank ℚ k + η + B + 2 ≤ (Y + N) ^ 1 := weight_polynomial_matrix_bound (by linarith)
    obtain ⟨p, v, d, d', σ, G, cp, e, hDvdClosed, cn, n1, neg_one_zpow_mul_self3, bp⟩ := hDegBound23 N (r₁ * (r * N)) (Y + N) τ m cl.1 (mul_pos r1 (mul_pos hrZeroCond cl.1))
      (dvd_mul_right _ _) (by linarith) ((le_trans (by exact_mod_cast fieldInput2) (mul_le_pow_add7 Z (natCast_le_pow_self3 Z a) (weight_polynomial_matrix_bound (a := finrank ℚ k) (by linarith)))).trans
        (pow_le_pow_right₀ (one_le_two.trans Z) (by omega))) (by linarith) (log_mul_le Z r1 (mul_pos hrZeroCond cl.1) (monoElt.trans (pow_le_pow_mul5 X a))
          (log_mul_le Z hrZeroCond cl.1 (weight_polynomial_matrix_bound (by linarith)) (weight_polynomial_matrix_bound ((Real.log_le_self n).trans (by linarith)))))
    obtain ⟨E, x, w, 𝔱, δ₀, selectByKeyOrder, hLocalRelation⟩ := pl k' R p v σ d l cp e (mt (·.mul_right _) hDvdClosed) (congruenceSubgroup_le_of_dvd coordWeight G.1) n1
    have : (0 : ℝ) ≤ d := d.cast_nonneg
    exact ⟨p, v, d', E, σ, G, x, w, 𝔱, δ₀, e, fun a => hDvdClosed ((a.mul_right _).mul_left _), selectByKeyOrder,
      cl.2 p v σ E x w 𝔱 δ₀ e (fun a => hDvdClosed ((a.mul_left _).mul_left _)) cn selectByKeyOrder, neg_one_zpow_mul_self3, le_trans (by linarith)
        (hg ▸ add_le_pow_succ_add Z bp (hLocalRelation.trans (pow_le_pow_mul5 (add_le_pow_succ_add Z X ((le_add_of_nonneg_right (by positivity)).trans bp)) a)))⟩
  obtain ⟨N, ⟨τ, m, cl⟩, bN⟩ := de (fun N => ∃ τ ∈ K R N₀ ⊓ K R' N₀, SchemeClass R U t e F N τ) Y hTwoLe18 (st k' y R U t B j gp e F _ hFactorization.fac.1
    inferInstance (Subgroup.index_inf_ne_zero (kernel_index_le R hPos13).1 (kernel_index_le R' hPos13).1)) fun N ⟨τ, m, cl⟩ => by
    obtain ⟨p, v, d, E, σ, G, x, w, 𝔱, δ₀, ev, -, selectByKeyOrder, hExponent5, -, bp⟩ := hExistsLocalData N τ m cl
    obtain ⟨N', hNPrimeCondition, bN⟩ := hbSpec2 k' y R U t B j gp e F p v σ E x w 𝔱 δ₀ hFactorization.fac.1 hRCondition ev selectByKeyOrder hExponent5
    have n : (1 : ℝ) ≤ N := by exact_mod_cast cl.1
    have hLogNNonneg := Real.log_natCast_nonneg N
    have hLogPAddENonneg := Nat.cast_add (R := ℝ) p E ▸ Real.log_natCast_nonneg (p + E)
    have Z : 2 ≤ Y + Real.log N := by linarith
    have p0 := v.hp.1.pos
    have overflow_le_bucket_capacity : Real.log (Y + N) ≤ Y + Real.log N := (Real.log_le_log (by linarith) (by nlinarith : _ ≤ (Y + 1) * N)).trans (by
      rw [Real.log_mul (by linarith) (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Y + 1)])
    have hLogSumLe := (Real.log_le_log (by positivity) ((add_le_add_right (le_add_of_nonneg_right d.cast_nonneg) _).trans bp)).trans_eq (Real.log_pow _ _)
    exact ⟨N', ⟨σ, G, hNPrimeCondition⟩, bN.trans (pow_le_pow_mul5 (le_trans (by linarith) (add_le_pow_succ_add Z (weight_polynomial_matrix_bound le_rfl)
      (hLogSumLe.trans (mul_le_pow_add7 Z (natCast_le_pow_self3 Z g) (weight_polynomial_matrix_bound overflow_le_bucket_capacity) (Real.log_nonneg (by linarith)))))) b)⟩
  obtain ⟨p, v, d, E, σ, -, x, w, 𝔱, δ₀, ev, hDvdClosed, selectByKeyOrder, hExponent5, neg_one_zpow_mul_self3, bp⟩ := hExistsLocalData N τ m cl
  have := i.2.1
  have := binaryEquiv k
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero ((hIndex2 k).1.trans_ne finrank_pos.ne') σ.1
  replace bp := bp.trans (pow_le_pow_mul5 (add_le_pow_succ_add hTwoLe18 (weight_polynomial_matrix_bound le_rfl) bN) g)
  refine ⟨p, v, (E + d) ^ o, minpoly ℚ δ₀, hDvdClosed, ?_, ho k' y R U t B j gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ₀ ex hFactorization ev selectByKeyOrder hExponent5 neg_one_zpow_mul_self3 m0
    fun l _ z => ?_⟩
  · push_cast
    exact add_le_pow_succ_add hTwoLe18 ((le_add_of_nonneg_right (by positivity)).trans bp) (pow_le_pow_mul5 ((le_add_of_nonneg_left p.cast_nonneg).trans bp) o)
  obtain ⟨⟨γ, a⟩, γ', a'⟩ := And.intro (R.ex (σ ^ (m * z))) (R'.ex (σ ^ (m * z)))
  rw [← map_pow, ← map_pow]
  exact intertwine_of_matches_activity (matchesActivity_rho R a) (matchesActivity_rho R' a') (lo _ γ γ' (mem_fixing_subgroup_iff2.1 (by rw [pow_mul]; exact pow_mem hm z)) a a')
  exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift exists_model_with_given_periods (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.segmentProfile exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.scale2 exists_model_with_given_periods | apply PureShimuraBounds2.Setup6.toPoint2 exists_model_with_given_periods
end PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
