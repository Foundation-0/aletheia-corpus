/- Reading edition
Restates projector and embedding statements in weighted form and chains height bounds for
commuting endomorphisms and isogenies into the main reduction statement.
-/

import P.PureShimura.B.BoundedAlgebraicMatrixHeights
import P.SpecialPoints.C.CommutedLinearApproachInstances
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.W.WeightedApproximableFamilyBounds
import P.PureShimura.T.ThetaHeightAndGradedFamilyStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R.H
open Matrix Complex IntermediateField
open FurtherProperties.P hiding det star
section
variable {T : ℝ} {k k' : ℕ} {x y : ℂ} {a b c : Type}
variable (t : 2 ≤ T)
include t
end
end PureShimura2.SubdataAndModularForms.R.H
namespace PureShimura2.SubdataAndModularForms.R.H
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 intMatrixToReal_inv_mul toR_intCast2 up)
open EntrywiseAnalyticAt.P (base_point_mem_domain det_lift_mul_gram degree4 E liftToGenericFiber)
open HasLocalProductExpansion (parameterFiber)
open W (SubFamily)
open PureShimura2.SubdataAndModularForms.T (doubleCoverPoly)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y v : Vec2 D.n ℝ} {ξ : Vec2 D.n ℂ}
  {σ : CoordinateFamily g} {T : ℝ} {B₀ : Frame2 D.L D.y₀}
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end
theorem complex_structure_bound_of_adic (sp : PureShimura2.FurtherProperties.complexStructureEntryHeightBound) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 13) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
    (P P' : Matrix ι ι ℤ) (T : ℝ), Fintype.card ι ≤ n → 2 ≤ T → P * P' = 1 → Q.PosDef → A ^ 3 = -A → A ∈ Submodule.span ℝ (intMatrixToReal2 '' U) →
    (∀ u ∈ U, (∀ i j, |((P' * u * P) i j : ℝ)| ≤ T) ∧ (∀ u' ∈ U, u * u' = u' * u) ∧ (intMatrixToReal2 u)ᵀ * Q = -(Q * intMatrixToReal2 u)) →
    Condition (T ^ c) P P' (I • local_rules A) := by
  obtain ⟨c₀, sp⟩ := PureShimuraBounds2.WeightedTensor.exists_uniform_bound_up_to sp n
  refine ⟨3 * c₀ + 3, fun ι _ _ Q A U P P' T n1 t e hQ hA hs hU => ?_⟩
  obtain ⟨c, c1, sp⟩ := sp _ n1
  let ε := (Fintype.equivFin ι).symm
  have e' : intMatrixToReal2 P * intMatrixToReal2 P' = 1 := by rw [← intMatrixToReal_mul3, e]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  have k : ∀ u : Matrix ι ι ℤ, intMatrixToReal2 ((P' * u * P).submatrix ε ε) = (intMatrixToReal2 P' * intMatrixToReal2 u * intMatrixToReal2 P).submatrix ε ε := fun u => by
    rw [← intMatrixToReal_mul3, ← intMatrixToReal_mul3]; rfl
  have hSubmatrixNeg : ∀ {X Y : Matrix ι ι ℝ}, X = -Y → X.submatrix ε ε = -Y.submatrix ε ε := fun h => h ▸ rfl
  have T1 := (Nat.floor_le (zero_le_two.trans t)).trans_eq (pow_one T).symm
  obtain ⟨d, d0, d1, d2⟩ := sp (((intMatrixToReal2 P)ᴴ * Q * intMatrixToReal2 P).submatrix ε ε) ((intMatrixToReal2 P' * A * intMatrixToReal2 P).submatrix ε ε)
    ((fun u => (P' * u * P).submatrix ε ε) '' U) ⌊T⌋₊ ((hQ.conjTranspose_mul_mul_same (mulVec_injective_iff_isUnit.2
      (IsUnit.of_mul_eq_one _ e'))).submatrix ε.injective) (by
      rw [pow_three, submatrix_mul_equiv, submatrix_mul_equiv]
      refine hSubmatrixNeg ?_
      linear_combination (norm := noncomm_ring) intMatrixToReal2 P' * (hA + A * e' * A * intMatrixToReal2 P * intMatrixToReal2 P' * A + A * A * e' * A) * intMatrixToReal2 P)
    (Submodule.mem_comap (f := (reindexLinearEquiv ℝ ℝ ε.symm ε.symm).toLinearMap ∘ₗ LinearMap.mulRight ℝ (intMatrixToReal2 P) ∘ₗ
      LinearMap.mulLeft ℝ (intMatrixToReal2 P')).1 (Submodule.span_le.2 (by
        rintro _ ⟨u, m, rfl⟩
        exact Submodule.subset_span ⟨_, ⟨u, m, rfl⟩, k u⟩) hs)) (by
      rintro _ ⟨u, m, rfl⟩
      refine ⟨fun i j => ?_, ?_, ?_⟩
      · rw [Int.natCast_floor_eq_floor (zero_le_two.trans t), Int.le_floor, Int.cast_abs]
        exact (hU u m).1 _ _
      · rintro _ ⟨u', m', rfl⟩
        rw [submatrix_mul_equiv, submatrix_mul_equiv]
        congr 1
        linear_combination (norm := noncomm_ring) P' * ((hU u m).2.1 u' m' + u * e * u' - u' * e * u) * P
      · have e2 := congrArg transpose e'
        rw [transpose_mul, transpose_one] at e2
        rw [k, transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, conjTranspose_eq_transpose_of_trivial, transpose_mul,
          transpose_mul]
        refine hSubmatrixNeg ?_
        linear_combination (norm := noncomm_ring) (intMatrixToReal2 P)ᵀ * ((hU u m).2.2 + (intMatrixToReal2 u)ᵀ * e2 * Q + Q * e' * intMatrixToReal2 u) * intMatrixToReal2 P)
  have hEntryEq : ∀ i j, (intToComplex P' * I • local_rules A * intToComplex P) i j = I * (intMatrixToReal2 P' * A * intMatrixToReal2 P).submatrix ε ε (ε.symm i) (ε.symm j) := fun i j => by
    rw [submatrix_apply, ε.apply_symm_apply, ε.apply_symm_apply, mul_smul_comm, smul_mul_assoc, ← Siegel2.GaloisActionOnDomainPoints.ofReal_realMatrix, ← Siegel2.GaloisActionOnDomainPoints.ofReal_realMatrix,
      ← map_mul, ← map_mul]
    rfl
  refine ⟨?_, d, d0, le_trans (by exact_mod_cast d1) ((up t (Nat.cast_nonneg _) T1 c).trans (pow_le_pow_of_le6 t (by omega))), fun i j => ?_⟩
  · convert ((intToComplex_entries_mem _ P).mul (show IsSeparatelyHolomorphic genericFiberMap.toSubring _ from fun i j => (hEntryEq i j).symm ▸ mem_conjStable_of_re_zero (d2 _ _).2)).mul (intToComplex_entries_mem _ P') using 1
    rw [← mul_assoc, ← mul_assoc, mul_assoc _ (intToComplex P), ← map_mul, e, map_one, one_mul, mul_one]
  · rw [Matrix.smul_apply, hEntryEq, pow_one]
    exact FurtherProperties.P.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((doubleCoverPoly _ _ t).trans (pow_le_pow_of_le6 t (by omega))))
theorem main_theorem10 (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (nu : NumericalDomainBounds) (hRate3 : ReductionTheoryBounds) (periodInput2 : IntegralKernelBasisBounds) (sp : PureShimura2.FurtherProperties.complexStructureEntryHeightBound) : forAllApproximableFamilies (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 14)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c q D _ l r τ B => ∃ m V R, residualTerm2 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), SubFamily D Z y → ∃ P δ, ReducedPositionData D τ y T P δ ∧
      Condition T P.1 P⁻¹.1 (iSmulAd D.L (permutationTags y)) ∧ Condition T δ⁻¹.1 δ.1 (I • local_rules (hcLe2 (τ y))) := fun n g q => by
  obtain ⟨c, approximable_families_have_structure⟩ := approximable_families_have_structure gatherAt hRate3 n g q
  obtain ⟨c', tr⟩ := torsion_bound_weighted nu periodInput2 n
  obtain ⟨c₁, sp⟩ := complex_structure_bound_of_adic sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 k1_2 h => ?_⟩
  obtain ⟨m, V, R, z, approximable_families_have_structure⟩ := approximable_families_have_structure D l r τ B n1 s1 k1_2 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, hEstimate13, hTBound⟩, approximable_families_have_structure⟩ := approximable_families_have_structure Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have routing_lower_bound := (pow_mul _ _ _).ge.trans ((pow_le_pow_of_le6 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have hMatrixBound : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, Condition ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      Condition T' P P' H := fun ⟨a, d, b1, b2, first_index_card_le_two_pow_T⟩ => ⟨a, d, b1, b2.trans routing_lower_bound, fun i j => FurtherProperties.P.mono (first_index_card_le_two_pow_T i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, hTBound.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, approximable_families_have_structure⟩ := approximable_families_have_structure y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 hEstimate13 approximable_families_have_structure.hP
  obtain ⟨U', u1, hLeMul3⟩ := exists_commuting_span_bounded_height h z hy u t t2 hTBound
  obtain ⟨tauWitness, -, hTauWitnessSpec, -⟩ := (complex_structure_properties g).1 _ (signMatrix h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, approximable_families_have_structure.mono (by linarith) l1, ?_, hMatrixBound (sp _ _ _ U' _ _ _ (by simp) t' (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ) hTauWitnessSpec
    (by rw [pow_three, tauWitness, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (hLeMul3 A a).2.2.2, ?_⟩)⟩
  · rw [iSmulAd, ad_complexify]
    refine hMatrixBound (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (hodgeMetric_posDef2 (mem_periods_of_mem_domain hy.1)) (mem_periods_of_mem_domain hy.1).1
      (Submodule.mem_comap (f := adLinear D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (ad_cast2 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, hMulLeftLe⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (projective_chart_result_of_embedding hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (approximable_families_have_structure.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (pow_le_pow_of_le6 t (by nlinarith))
      rw [castVec_mulVec2, show (ad D.L ℤ a).map _ = _ from (ad_cast2 a).symm]
      exact (cs _ _).1.trans (mul_le_pow_add8 t a3 ((approximable_families_have_structure.hP j).trans_eq (pow_one T).symm) (domainPairMatrix_nonneg2 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact intCast_matrix_injective (by rw [intMatrixToReal_mul3, intMatrixToReal_mul3, ← ad_cast2, ← ad_cast2, ← sub_eq_zero, ← ad_bracket_eq_commutator, hMulLeftLe a' m', ad_zero])
    · have := ad_bracket_eq_commutator (L := D.L) y (frameZeroSet a)
      rw [a2, ad_zero] at this
      rw [← ad_cast2, PureShimura2.L.extendModuli, twistMatrix]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (killingMatrix2 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        ad_transpose_killing (L := D.L) (frameZeroSet a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := approximable_families_have_structure.hA _ (hLeMul3 A a).1 i j
    rw [← intMatrixToReal_mul3, ← intMatrixToReal_mul3, trace_form_eq_int_of_commute (signMatrix h hy) (hLeMul3 A a).1 (hLeMul3 A a).2.1] at this
    exact abs_le_pow_of_sq_le t (this.trans ((mul_le_mul_of_nonneg_left (hLeMul3 A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (pow_le_pow_of_le6 t (by omega)))))
  · have : _ = _ := (hLeMul3 A a).1
    rw [Siegel2.extendModuli]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * hcLe2 (τ y) - J (Fin g) ℝ * (hLeMul3 A a).2.1
end PureShimura2.SubdataAndModularForms.R.H
namespace PureShimura2.SubdataAndModularForms.R.H
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open HasLocalProductExpansion (parameterFiber)
open W (SubFamily)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 intMatrixToReal_inv_mul)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y : Vec2 D.n ℝ} {B₀ : Frame2 D.L D.y₀}
  {T : ℝ} {σ : CoordinateFamily g}
section
variable {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {P P' : Matrix ι ι ℤ} {H : Matrix ι ι ℂ}
end
theorem weighted_main_assembly (k : ModelDimensionFormula) (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) : NumericalDomainBounds → ReductionTheoryBounds → IntegralKernelBasisBounds → SmallPointNearFixedLocus → SmallFixedPointApprox → PureShimura2.FurtherProperties.complexStructureEntryHeightBound → periodMapLocalStructure → PureShimura2.FurtherProperties.thetaCharScaledColumnBound := fun nu hRate3 periodInput2 hStrong hkLe3 sp _ p b n g q => by
  obtain ⟨c₁, sc⟩ := main_theorem10 gatherAt nu hRate3 periodInput2 sp n g q
  obtain ⟨c₂, st⟩ := approximable_families_spread_bound hStrong hkLe3 n g q
  obtain ⟨_, -, nu⟩ := nu n
  obtain ⟨c, e1, e2, e3⟩ := PureShimuraBounds2.WeightedTensor.of_exists <| show ∃ c, (c₂ + 1 + 1) * c₁ ≤ c ∧ c₁ ≤ c ∧ n + (g + g) + p + b + (g + g) ^ g + 23 ≤ c from
    ⟨_, Nat.le_add_right _ (c₁ + (n + (g + g) + p + b + (g + g) ^ g + 23)), by omega, by omega⟩
  refine ⟨c, fun D l r τ B n1 s1 k1_2 h 𝒥 B₀ hB ⟨⟨a, _⟩, ⟨C, C0, e⟩, _⟩ => ?_⟩
  obtain e | ⟨x, hx⟩ := (IsTrivialOn D (realSquareMatrix l)).eq_empty_or_nonempty
  · exact ⟨1, one_ne_zero, fun T y f s => (e.le ⟨s.1.1, f⟩).elim⟩
  obtain ⟨C, P⟩ := exists_compatible_forms_of_norm_identity h hB k a C0 e
  obtain ⟨x, hx, Z, hZCond, hZSpec⟩ := st D l r τ B n1 s1 k1_2 h x hx
  obtain ⟨m, V, R, z, sc⟩ := sc D l r τ B n1 s1 k1_2 h
  have g2 := fun y hy => quotient_mul_inclusion3 (conjugateTauMatrix (τ y)) (τ y) ▸ det_sub_conj_ne_zero (signMatrix h hy)
  obtain ⟨P', δ', k', s1', s2'⟩ := (sc Z _ le_rfl).2 x hx hZSpec
  obtain ⟨U', hUPrimeDetNeZero, hUPrimeSupplement, hUPrimeSpec⟩ := exists_basis_change_traced_height (gram_det_ne_zero_and_projection_eq hB hx.1).1 ((upperProj_eq D x).symm.trans (gram_det_ne_zero_and_projection_eq hB hx.1).2) s1' P'.mul_inv
  obtain ⟨W', hWPrimeDetNeZero, hWPrimeSupplement, hWPrimeSpec⟩ := exists_basis_change_traced_height (g2 x hx) (complex_structure_eq_period_projection (signMatrix h hx)) s2' (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ')
  have c0 : ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ∀ {u w : ℂ}, u ≠ 0 → w ≠ 0 → 𝒥 y * w ^ b / u ^ p ≠ 0 := fun y hy u w u0 w0 => by
    simp [(P.2 y hy).1, u0, w0]
  refine ⟨(𝒥 x * W'.det ^ b / U'.det ^ p)⁻¹, inv_ne_zero (c0 x hx hUPrimeDetNeZero hWPrimeDetNeZero), fun T₀ y f s T₁ l1 => ?_⟩
  have hy : y ∈ IsTrivialOn D (realSquareMatrix l) := ⟨s.1.1, f⟩
  have routing_lower_bound : ((B : ℝ) + Z + 2) ^ c₁ ≤ T₁ := by
    have := Nat.le_self_pow (Nat.add_one_ne_zero c₂) (B + 2)
    have := Nat.pow_le_pow_left (show B + Z + 2 ≤ (B + 2) ^ (c₂ + 1 + 1) by
      have := hZCond.trans (Nat.pow_le_pow_right (by omega) (c₂.le_add_right 1)); rw [pow_succ, mul_add]; omega) c₁
    exact_mod_cast this.trans ((pow_mul _ _ _).ge.trans ((Nat.pow_le_pow_left (by omega) _).trans
      ((Nat.pow_le_pow_right (by omega) e1).trans l1)))
  have hCastKLeT : ∀ k : ℕ, k ≤ c → (k : ℝ) ≤ T₁ := fun k l => Nat.cast_le.2 (l.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left (by omega) c).trans l1)))
  obtain ⟨⟨t, t2, hEstimate13⟩, sc⟩ := sc T₀ T₁ (by exact_mod_cast (Nat.pow_le_pow_right (by omega) e2).trans l1)
  obtain ⟨P₁, δ, k₁, s1, s2⟩ := sc y hy s
  obtain ⟨U, u0, u1, hLeMul3⟩ := exists_basis_change_traced_height (gram_det_ne_zero_and_projection_eq hB hy.1).1 ((upperProj_eq D y).symm.trans (gram_det_ne_zero_and_projection_eq hB hy.1).2) s1 P₁.mul_inv
  obtain ⟨W, w0, hWidthBound, hRest⟩ := exists_basis_change_traced_height (g2 y hy) (complex_structure_eq_period_projection (signMatrix h hy)) s2 (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ)
  have d1 := hCastKLeT (Fintype.card (Fin D.n)) (by simp; omega)
  have d2 := hCastKLeT (Fintype.card (SymplecticIndex g)) (by simp; omega)
  have d3 := hCastKLeT (complexDimension2 D.L D.y₀) ((Nat.div_le_self _ _).trans ((rank_le_width _).trans (by omega)))
  have hRoutingCountLe := hCastKLeT g (by omega)
  replace hLeMul3 := hLeMul3 _ le_rfl t d1
  replace hUPrimeSpec := hUPrimeSpec _ routing_lower_bound t d1
  replace hRest := hRest _ le_rfl t d2
  replace hWPrimeSpec := hWPrimeSpec _ routing_lower_bound t d2
  replace k' := k'.mono (by positivity) routing_lower_bound
  obtain ⟨Ξ, x1, scaled_C_zero_add_beta_le_C_zero_aux, hInvProj⟩ := exists_kernel_basis h z hx k' ⟨s1'.1, s1'.2.imp fun d ⟨b1, b2, first_index_card_le_two_pow_T⟩ => ⟨b1, b2.trans routing_lower_bound, fun i j =>
    FurtherProperties.P.mono (first_index_card_le_two_pow_T i j) (by rwa [pow_one, pow_one])⟩⟩ t (hCastKLeT _ (by omega)) t2 hEstimate13
  have hFixedVector : ∀ x ∈ IsTrivialOn D (realSquareMatrix l), ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ∀ ξ, padded_tensor_map_iff l *ᵥ ξ = ξ ∧ D.pm x *ᵥ ξ = ξ → ∀ (U : SquareMatrix (complexDimension2 D.L D.y₀) ℂ) (W : CoordinateFamily g)
      (U' : SquareMatrix (complexDimension2 D.L D.y₀) ℂ) (W' : CoordinateFamily g), U.det ≠ 0 → U'.det ≠ 0 → 𝒥 x * W'.det ^ b / U'.det ^ p * star (𝒥 y * W.det ^ b / U.det ^ p) *
        ((parameterFiber D B₀ y * U)ᴴ * intToComplex (killingMatrix2 D.L ℤ) * (D.e2 ξ * (parameterFiber D B₀ x * U'))).det ^ p =
      C * ((periodGraphInclusion (τ y) * W)ᴴ * intToComplex (J (Fin g) ℤ) * ((1 + coordinateLinearMap r ξ) * (periodGraphInclusion (τ x) * W'))).det ^ b := fun x hx y hy ξ f U W U' W' u u' => by
    have := star_ne_zero.2 u
    rw [det_conj_mul_eq, det_conj_mul_eq, intToComplex_J, killing_matrix_cast_complex, (periodGraph_adjoint_relations (signMatrix h hy).1).1, star_div₀, star_mul', star_pow, star_pow, mul_pow, mul_pow]
    field_simp
    linear_combination W'.det ^ b * star W.det ^ b * P.ext h hB hx hy f.1 f.2
  have e0 : D.e2 0 = 1 := by simp [Datum2.e2, ad_zero]
  have p0 := fun y hy => hFixedVector y hy y hy 0 ⟨mulVec_zero _, mulVec_zero _⟩
  simp only [e0, map_zero, add_zero, Matrix.one_mul] at p0
  have hIntegerMatrixAction : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {G G' : Matrix ι d ℂ} (K : Matrix ι ι ℤ), IsSeparatelyHolomorphic genericFiberMap.toSubring G →
    IsSeparatelyHolomorphic genericFiberMap.toSubring G' → (Gᴴ * intToComplex K * G').det ∈ genericFiberMap := fun K a b => IsSeparatelyHolomorphic.det ((IsSeparatelyHolomorphic.mul (fun i j => star_mem_conjStable (a j i)) (intToComplex_entries_mem _ K)).mul b)
  have hMatrixTransform : ∀ {ι d : Type} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d] {F F' : Matrix ι d ℂ} {K : Matrix ι ι ℂ} {U U' : Matrix d d ℂ},
      (Fᴴ * K * F').det ≠ 0 → U.det ≠ 0 → U'.det ≠ 0 → ((F * U)ᴴ * K * (F' * U')).det ≠ 0 := fun {_ _ _ _ _ _ F F' K U U'} a b c => by
    have := det_conj_mul_eq F F' K 1 U U'
    rw [Matrix.one_mul, Matrix.one_mul] at this
    exact this ▸ mul_ne_zero (mul_ne_zero (star_ne_zero.2 b) a) c
  have hkLe3 : ∀ x ∈ IsTrivialOn D (realSquareMatrix l), ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ((periodGraphInclusion (τ y))ᴴ * intToComplex (J (Fin g) ℤ) * periodGraphInclusion (τ x)).det ≠ 0 := fun x hx y hy => by
    rw [intToComplex_J, (periodGraph_adjoint_relations (signMatrix h hy).1).1, quotient_mul_inclusion3]; exact det_sub_conj_pair_ne_zero h hx hy
  have hAbsPairingLe : ∀ y ∈ D.X, ∀ u v, hPolar D y (frameZeroSet u) ≤ T₁ → hPolar D y (frameZeroSet v) ≤ T₁ → |((u ⬝ᵥ killingMatrix2 D.L ℤ *ᵥ v : ℤ) : ℝ)| ≤ T₁ ^ 1 := fun y hy u v a b =>
    abs_le_pow_of_sq_le t ((killing_pairing_intCast u v ▸ ((nu D n1 y hy y hy).2.2.2.2.2.2.2 _ _).2 :).trans (mul_le_pow_add8 t (a.trans_eq (pow_one _).symm)
      (b.trans_eq (pow_one _).symm) (domainPairMatrix_nonneg2 hy _)))
  have hAbsConjJEntryLe : ∀ δ : Siegel2.SubFamily g, ∀ i j, |((δ.1ᵀ * (J (Fin g) ℤ * δ.1)) i j : ℝ)| ≤ T₁ ^ 1 := fun δ i j => by
    rw [← mul_assoc, SymplecticGroup.mem_iff'.1 δ.2, pow_one]
    refine le_trans ?_ (one_le_two.trans t)
    rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
  have hConjugatedSumEq : ∀ a, intToComplex δ'.1 * (periodGraphInclusion (τ x) * W') + ∑ k, a k • (intToComplex δ'.1 * coordinateLinearMap r (Ξᵀ k) * intToComplex δ'⁻¹.1 * (intToComplex δ'.1 * (periodGraphInclusion (τ x) * W'))) =
      intToComplex δ'.1 * ((1 + coordinateLinearMap r (Ξ *ᵥ a)) * (periodGraphInclusion (τ x) * W')) := fun a => by
    rw [show Ξ *ᵥ a = ∑ k, a k • Ξᵀ k from funext fun i => by simp [mulVec, dotProduct, mul_comm], map_sum, Matrix.add_mul,
      Matrix.one_mul, Matrix.mul_add, Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.mul_assoc, intToComplex_mul_cancel (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ'), map_smul, Matrix.smul_mul, Matrix.mul_smul]
  obtain ⟨d, d0, hDCond, hDSpec⟩ := exists_denominator_bound t (hCastKLeT _ (by simp; omega)) (k := 15) (x := assemble_differential_row_bounds (intToComplex δ'.1 * (periodGraphInclusion (τ y) * W)))
    (v := fun a : Fin D.n → Fin (Fintype.card (Fin g) + 1) => assemble_differential_row_bounds (intToComplex δ'.1 * ((1 + coordinateLinearMap r (Ξ *ᵥ fun i => (a i : ℕ))) * (periodGraphInclusion (τ x) * W'))))
    (fun a I => matrixTracedHeight.det t hRoutingCountLe fun i j => by
      rw [← hConjugatedSumEq, submatrix_apply, Matrix.add_apply, Matrix.sum_apply]
      exact isBoundedAlgebraic_add t (hInd2 t (hWPrimeSpec _ _)) (isBoundedAlgebraic_sum t d1 fun k => isBoundedAlgebraic_mul t (hInd2 t (hint (k := 1) (a k : ℕ) (by
        simpa using hCastKLeT (a k) (by have := (a k).2; simp at this; omega)))) ((hInvProj k).mul t d2 (hWPrimeSpec.up t) _ _))) (by
      obtain ⟨a, ha⟩ := (x1 _).1 (coordinates_fixed h hy hx)
      obtain ⟨Y, hYProp, y2⟩ := sigma_equivariant h hy hx
      have hDetYWPrimeNeZero : (Y * W').det ≠ 0 := det_mul Y W' ▸ mul_ne_zero (right_ne_zero_of_mul (by rw [← det_mul, y2]; exact det_sub_conj_ne_zero (signMatrix h hx))) hWPrimeDetNeZero
      rw [← mul_nonsing_inv_cancel_left _ W hDetYWPrimeNeZero.isUnit, ← Matrix.mul_assoc (periodGraphInclusion _), ← Matrix.mul_assoc (periodGraphInclusion _), ← hYProp, ← ha,
        Matrix.mul_assoc (1 + _), ← Matrix.mul_assoc (intToComplex _), minors_mul_eq_det_smul]
      simp only [← hConjugatedSumEq]
      exact Submodule.smul_mem _ _ (exists_bounded_coeffs_det_ne_zero _ _ _))
    fun I => IsSeparatelyHolomorphic.det (S := algebraicIntegers) fun i j => (intToComplex_entries_mem _ _).mul (hRest.algebraicIntegers (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ)) _ _
  obtain ⟨E, hECond, hEProperty, E2⟩ := exists_bounded_algebraic_mul_ratio t (hCastKLeT p (by omega)) (hCastKLeT b (by omega)) (0 : Fin D.n → Fin (Fintype.card (Fin g) + 1))
    (c0 y hy u0 w0) (c0 x hx hUPrimeDetNeZero hWPrimeDetNeZero)
    ⟨admissibility_along_disc t d1 d3 P₁.mul_inv hLeMul3 fun i j => hAbsPairingLe y hy.1 _ _ (k₁.hP i) (k₁.hP j), hMatrixTransform (gram_det_ne_zero_and_projection_eq hB hy.1).1 u0 u0, hIntegerMatrixAction _ u1 u1⟩
    ⟨admissibility_along_disc t d2 hRoutingCountLe (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ) hRest (hAbsConjJEntryLe _), hIntegerMatrixAction _ hWidthBound hWidthBound⟩
    (admissibility_along_disc t d1 d3 P'.mul_inv hUPrimeSpec fun i j => hAbsPairingLe x hx.1 _ _ (k'.hP i) (k'.hP j))
    ⟨admissibility_along_disc t d2 hRoutingCountLe (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ') hWPrimeSpec (hAbsConjJEntryLe _), hMatrixTransform (hkLe3 x hx x hx) hWPrimeDetNeZero hWPrimeDetNeZero⟩ ⟨hDCond, d0⟩ (p0 y hy U W U W u0 u0) (p0 x hx U' W' U' W' hUPrimeDetNeZero hUPrimeDetNeZero)
    (fun a => ⟨hFixedVector x hx y hy (Ξ *ᵥ fun i => (a i : ℕ)) ((x1 _).2 ⟨_, rfl⟩) U W U' W' u0 hUPrimeDetNeZero, IsSeparatelyHolomorphic.det (S := algebraicIntegers) ((IsSeparatelyHolomorphic.mul (fun i j =>
      IsIntegral.map (starRingEnd ℂ).toIntAlgHom (hLeMul3.algebraicIntegers P₁.mul_inv j i)) (intToComplex_entries_mem _ _)).mul ((scaled_C_zero_add_beta_le_C_zero_aux _).mul (hUPrimeSpec.algebraicIntegers P'.mul_inv)))⟩) (by
      simp only [Pi.zero_apply, Fin.val_zero, Nat.cast_zero, ← Pi.zero_def, mulVec_zero, e0, map_zero, add_zero, Matrix.one_mul]
      exact ⟨hIntegerMatrixAction _ u1 hUPrimeSupplement, hIntegerMatrixAction _ hWidthBound hWPrimeSupplement, hMatrixTransform (hkLe3 x hx y hy) w0 hWPrimeDetNeZero, hermitian_det_degree_bound t d1 d3 P₁.mul_inv P'.mul_inv hLeMul3 hUPrimeSpec _,
        hermitian_det_degree_bound t d2 hRoutingCountLe (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ) (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ') hRest hWPrimeSpec _⟩) fun s hs => by
      have := hDSpec (s • fun I => ∏ j, ((periodGraphInclusion (τ y) * W)ᴴ * intToComplex (J (Fin g) ℤ) * intToComplex δ'⁻¹.1) j (I j))
      simp only [smul_dotProduct, ← det_mul_eq_dot_minors, Matrix.mul_assoc _ (intToComplex δ'⁻¹.1), intToComplex_mul_cancel (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ'), smul_eq_mul] at this
      exact mul_left_comm d s _ ▸ this hs
  obtain ⟨I, hI⟩ := exists_nonzero_expansion_minor (τ y) δ
  have fin : (T₁ : ℝ) ^ 23 ≤ (T₁ + 2) ^ c := (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_of_le6 (by linarith) (by omega))
  refine ⟨Function.ne_iff.2 ⟨.inr ⟨_, fun j => (stepFamily3 (signMatrix h hy) δ k₁.hIndexJ (I j)).1⟩, pow_ne_zero b hI⟩, E * W.det ^ b,
    mul_ne_zero hECond (pow_ne_zero _ w0), ?_⟩
  rintro (S | S) <;> refine FurtherProperties.P.mono ?_ fin
  · convert isBoundedAlgebraic_mul t E2 (hInd2 t (isBoundedAlgebraic_pow t (hCastKLeT p (by omega)) (pair2 t d1 d3 P₁.mul_inv hLeMul3 (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * killingMatrix2 D.L ℂ)
      fun i j => hInd2 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inl, selectByKeyOrder, ← Matrix.mul_assoc, det_mul _ U, mul_pow]
      field_simp
    · convert hint _ (hAbsPairingLe y hy.1 _ _ (S.2 i) (k₁.hP j)) using 1
      rw [Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, killingMatrix2, Siegel2.GaloisActionOnDomainPoints.intToComplex_apply]
  · convert isBoundedAlgebraic_mul t hEProperty (hInd2 t (isBoundedAlgebraic_pow t (hCastKLeT b (by omega)) (pair2 t d2 hRoutingCountLe (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ) hRest
      (M := (S.1.map (Int.cast : ℤ → ℂ))ᵀ * (J (Fin g) ℂ)ᵀ) fun i j => hInd2 t (k := 1) ?_))) using 1
    · rw [Sum.elim_inr, hOrderAux, ← Matrix.mul_assoc, det_mul _ W, ← (periodGraph_adjoint_relations (signMatrix h hy).1).2, ← det_transpose (_ * _ * _), transpose_mul,
        transpose_mul, transpose_transpose, Matrix.mul_assoc]
      ring
    · convert hint (-(S.1ᵀ i ⬝ᵥ J (Fin g) ℤ *ᵥ δ⁻¹.1ᵀ j)) (by
        convert (stepFamily3 (signMatrix h hy) δ k₁.hIndexJ j).2 _ (S.2 i) using 1
        · generalize S.1 = S
          rw [Int.cast_neg, abs_neg, ← Matrix.map_J _ (Int.castRingHom ℝ)]
          simp [dotProduct, mulVec, intMatrixToReal2, -Fintype.sum_sum_type, -Matrix.map_J]
        · exact pow_one _) using 1
      rw [J_transpose, ← intToComplex_J, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      simp [mul_apply, dotProduct, mulVec, Siegel2.GaloisActionOnDomainPoints.intToComplex_apply, -Fintype.sum_sum_type]
end PureShimura2.SubdataAndModularForms.R.H
namespace PureShimura2.SubdataAndModularForms.R.H
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open HasLocalProductExpansion (parameterFiber)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 up toR_intCast2)
open PureShimura2.SubdataAndModularForms.T (clear complexMatrix_smul complexMatrix_intCast)
variable {g : ℕ} {σ σ' : CoordinateFamily g}
theorem theta_height_bounds_imply_statement : ReductionTheoryBounds → periodMapLocalStructure → PureShimura2.FurtherProperties.commutingEndoThetaHeightBound → PureShimura2.FurtherProperties.isogenyThetaSquareHeightBound → PureShimura2.FurtherProperties.thetaRatioActionHeightBound := fun hRate3 intCast_mulVec_eq hScaledBound is g => by
  obtain ⟨M₀, m0, hScaledBound⟩ := hScaledBound g
  obtain ⟨M₁, m1, is⟩ := is g
  refine ⟨M₀ * M₁, by positivity, fun M hM hd n q p b c₁ => ?_⟩
  obtain ⟨c₂, hScaledBound⟩ := hScaledBound M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₃, is⟩ := is M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨c₄, intCast_mulVec_eq⟩ := intCast_mulVec_eq n g q
  obtain ⟨constBound, hRate3⟩ := hRate3 n
  obtain ⟨K, e1, e2, e3⟩ := PureShimuraBounds2.WeightedTensor.of_exists <| show ∃ K, c₁ ≤ K ∧ 3 + 2 * c₄ ≤ K ∧ 2 * constBound ≤ K from ⟨c₁ + (3 + 2 * c₄) + 2 * constBound, by omega, by omega, by omega⟩
  obtain ⟨L, f1, f2, hLBound⟩ := PureShimuraBounds2.WeightedTensor.of_exists <| show ∃ L, (K + 2) * c₁ ≤ L ∧ ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ ≤ L ∧ g + b + 1 ≤ L from
    ⟨(K + 2) * c₁ + ((2 * c₄ + 2) * c₂ + 1 + 1 + 2) * c₃ + (g + b + 1), by omega, by omega, by omega⟩
  refine ⟨L * 5, fun D l l' r r' τ τ' B B₀ 𝒥 targetFam γ φ y n1 s1 k1_2 hB h h' a f f' s i hInvJNonneg hNeZero hMonomialValue => ?_⟩
  have hy : y ∈ IsTrivialOn D (realSquareMatrix l) := ⟨s.1.1, f⟩
  have hy' : act2 γ y ∈ IsTrivialOn D (realSquareMatrix l') := ⟨(spread_bound_preserved_by_action a s.1).1, f'⟩
  obtain ⟨⟨δ, hδ⟩, U⟩ := ((intCast_mulVec_eq D l r τ B n1 s1 k1_2 h).2.2 y hy).2 B s.1
  obtain ⟨U, u1, hLeMul3⟩ := U s
  obtain ⟨P, hP⟩ := (hRate3 D B n1 s1 k1_2 3 B y s.1).1
  obtain ⟨Λ, F, q₀, hLambdaCond, q0, hFCond, hLambdaNonneg, hQ2, hFSpec⟩ := isogeny_period_relation (signMatrix h hy) (signMatrix h' hy') i
  have H := hScaledBound _ (signMatrix h hy) ((B + B + 2) ^ c₄) U (fun A m => ⟨(hLeMul3 A m).2.2, (Commute.span_left (by
    rintro _ ⟨A', m', rfl⟩
    exact (intMatrixToReal_mul3 _ _).symm.trans ((congrArg intMatrixToReal2 ((hLeMul3 A' m').2.2 A m)).trans (intMatrixToReal_mul3 _ _))) _ u1).eq,
      by exact_mod_cast (hLeMul3 A m).2.1⟩) u1
  obtain ⟨i₀, hi⟩ := Function.ne_iff.1 H.1
  obtain ⟨-, s₀, s0, hs⟩ := is _ (signMatrix h hy) _ (signMatrix h' hy') φ B _ Λ (by positivity) i hLambdaCond H
  obtain ⟨⟨-, t₁, t0, ht⟩, -, t₂, hTPrimeCond, ht'⟩ := hMonomialValue ((B + 2) ^ K) (Nat.pow_le_pow_right (by omega) e1)
  have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
  have scaled_C_zero_add_beta_le_C_zero_aux : (2 : ℝ) ≤ B + 2 := by linarith
  have x1 : ∀ k, (B : ℝ) ≤ (B + 2) ^ (k + 1) := fun k => le_trans (by linarith) (le_self_pow₀ (by linarith) k.add_one_ne_zero)
  have hInvProj : ∀ k, ((B : ℝ) + B + 2) ^ k ≤ (B + 2) ^ (2 * k) := fun k =>
    (pow_le_pow_left₀ (by positivity) (by nlinarith) k).trans_eq (pow_mul _ 2 k).symm
  have hPowLeCastPow : ∀ k ≤ K, ((B : ℝ) + 2) ^ k ≤ ((B + 2) ^ K : ℕ) := fun k l => by push_cast; exact pow_le_pow_of_le6 scaled_C_zero_add_beta_le_C_zero_aux l
  obtain ⟨I, hI⟩ := exists_nonzero_expansion_minor (τ y) δ
  obtain ⟨I', hI'⟩ : ∃ I, selectByKeyOrder D B₀ y (P.1.submatrix id I) ≠ 0 := by
    have := (gram_det_ne_zero_and_projection_eq hB hy.1).1
    rw [Matrix.mul_assoc, ← intToComplex_mul_cancel (P := P⁻¹.1ᵀ) (P' := P.1ᵀ) (M := killingMatrix2 D.L ℂ * parameterFiber D B₀ y) (by
      rw [← transpose_mul, P.mul_inv, transpose_one]), ← Matrix.mul_assoc, det_mul_eq_dot_minors] at this
    obtain ⟨I, -, k⟩ := Finset.exists_ne_zero_of_sum_ne_zero this
    exact ⟨I, by rw [selectByKeyOrder, Matrix.mul_assoc]; exact right_ne_zero_of_mul k⟩
  have v := fun j => (stepFamily3 (signMatrix h hy) δ hδ (I j)).1.trans (hInvProj _)
  have w := fun j => (hP (I' j)).trans ((hInvProj _).trans (hPowLeCastPow _ e3))
  have a1 := ht (.inl ⟨P.1.submatrix id I', w⟩)
  have a2 := ht (.inr ⟨δ⁻¹.1.submatrix id I, fun j => (v j).trans (hPowLeCastPow _ (by omega))⟩)
  have a3 := ht' (.inl ⟨γ.1 * P.1.submatrix id I', fun j =>
    ((congrArg _ (castVec_mulVec2 γ.1 (P.1ᵀ (I' j)))).trans (pair_form_invariant_of_congruence a y _)).trans_le (w j)⟩)
  have hMulLeftLe := ht' (.inr ⟨F * δ⁻¹.1.submatrix id I, fun j => by
    convert (hFSpec _).trans ((mul_le_pow_add8 scaled_C_zero_add_beta_le_C_zero_aux (pow_le_pow_left₀ hBNonneg (by linarith) 3) (v j) (abs_nonneg _)).trans (hPowLeCastPow _ e2)) using 3 <;>
      simp only [intMatrixToReal2, mul_apply, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, funext_iff, map_apply, transpose_apply,
        submatrix_apply, id, implies_true]⟩)
  have hActionMulEq : selectByKeyOrder D B₀ (act2 γ y) (γ.1 * P.1.submatrix id I') * D.idx5 (domainActionMatrix D γ) y = selectByKeyOrder D B₀ y (P.1.submatrix id I') := by
    obtain ⟨u, g1, g2⟩ := conjugation_invariance hB a hy.1
    rw [selectByKeyOrder, selectByKeyOrder, ← g2, ← det_mul, Matrix.mul_assoc, ← g1, intCast_map_mul,
      transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (killingMatrix2 D.L ℂ),
      Matrix.mul_assoc _ _ (intToComplex γ.1), show (intToComplex γ.1)ᵀ * killingMatrix2 D.L ℂ * intToComplex γ.1 = _ from cast_matrix_preserves_killing (isAut_unipotent_real a)]
  have idx5 := automorphy_factor_ne_zero5 hB a hy.1
  simp only [Sum.elim_inl, Sum.elim_inr, hQ2] at a1 a2 a3 hMulLeftLe
  rw [← hActionMulEq] at a1 hI'
  have t : (2 : ℝ) ≤ (B + 2) ^ L := scaled_C_zero_add_beta_le_C_zero_aux.trans (le_self_pow₀ (by linarith) (by omega))
  have d : ∀ k ≤ L, (k : ℝ) ≤ (B + 2) ^ L := fun k l => (natCast_le_pow_self4 scaled_C_zero_add_beta_le_C_zero_aux k).trans (pow_le_pow_of_le6 scaled_C_zero_add_beta_le_C_zero_aux l)
  have m₁ : ∀ {z}, IsBoundedAlgebraic ((((B + 2) ^ K : ℕ) + 2) ^ c₁) z → IsBoundedAlgebraic (((B + 2) ^ L) ^ 1) z := fun z => FurtherProperties.P.mono z
    ((up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) (by push_cast; rfl) c₁).trans ((pow_le_pow_of_le6 scaled_C_zero_add_beta_le_C_zero_aux f1).trans_eq (pow_one _).symm))
  have m₂ := fun i => isBoundedAlgebraic_pow t (d b (by omega)) (FurtherProperties.P.mono (hs i) ((up scaled_C_zero_add_beta_le_C_zero_aux (by positivity) ((add_le_add ((up scaled_C_zero_add_beta_le_C_zero_aux (by positivity)
    (by push_cast; exact hInvProj _) c₂).trans (pow_le_pow_of_le6 scaled_C_zero_add_beta_le_C_zero_aux (Nat.le_succ _))) (x1 _)).trans (two_pow_mono scaled_C_zero_add_beta_le_C_zero_aux _)) c₃).trans ((pow_le_pow_of_le6 scaled_C_zero_add_beta_le_C_zero_aux f2).trans_eq (pow_one _).symm)))
  refine ⟨Function.ne_iff.2 ⟨.inr i₀, mul_ne_zero (pow_ne_zero _ idx5) (mul_ne_zero hInvJNonneg (pow_ne_zero _ hi))⟩,
    s₀ ^ b * (t₁ * selectByKeyOrder D B₀ (act2 γ y) (γ.1 * P.1.submatrix id I') ^ p) * (t₂ * (q₀ ^ g * Λ.det * hOrderAux (τ y) (δ⁻¹.1.submatrix id I)) ^ b),
    by simp [s0, t0, hTPrimeCond, left_ne_zero_of_mul hI', hI, hLambdaNonneg, q0.ne'], ?_⟩
  rw [pow_mul]
  rintro (i | i)
  · convert hInd2 t (isBoundedAlgebraic_mul t (isBoundedAlgebraic_mul t (isBoundedAlgebraic_mul t (m₁ a3) (m₁ a2)) (m₂ (.inr i))) (isBoundedAlgebraic_pow t (d b (by omega)) (isBoundedAlgebraic_pow t (d g (by omega))
      (hint (k := 1) q₀ (by simpa using (Nat.cast_le.2 hFCond).trans ((x1 0).trans (pow_le_pow_of_le6 scaled_C_zero_add_beta_le_C_zero_aux (by omega)))))))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, totalVariationDistance, Int.cast_natCast]
    ring
  · convert hInd2 t (isBoundedAlgebraic_mul t (isBoundedAlgebraic_mul t (m₁ a1) (m₁ hMulLeftLe)) (m₂ (.inl i))) (k' := 5) using 1
    simp only [Sum.elim_inl, Sum.elim_inr, totalVariationDistance, Pi.smul_apply, smul_eq_mul]
    ring
end PureShimura2.SubdataAndModularForms.R.H
