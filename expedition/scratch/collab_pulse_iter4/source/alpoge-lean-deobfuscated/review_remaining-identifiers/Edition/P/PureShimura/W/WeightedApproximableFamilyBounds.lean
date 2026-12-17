/- Reading edition
Gives weighted versions of the bounded projector height statement and of the subfamily
embedding result, and derives a spread bound for points of approximable families.
-/

import P.PureShimura.P.PeriodMatricesAndCompatibleForms
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.W.WeightedTorsionBranchAssembly
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.R
open Matrix Complex PureShimura2.L
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 periodGraphQuotient periodGraphInclusion toR intToRat intMatrixToReal2 IsInfinitesimallySymplectic conjugateTauMatrix complex_structure_properties gram_bounds)
open Siegel2.GaloisActionOnDomainPoints (local_rules)
open W (IsBoundedAlgebraic HasBoundedRepresentative IsTrivialOn realSquareMatrix reindexRat IsReduced2 isIrreducibleDatum hasBoundedDenominator)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix)
open Siegel2.ThetaAndLieBounds.T (intMatrixToReal_mul3 intMatrixToReal_inv_mul toR_intCast2 up)
open EntrywiseAnalyticAt.P (base_point_mem_domain det_lift_mul_gram degree4 E liftToGenericFiber)
open HasLocalProductExpansion (parameterFiber)
open W (SubFamily)
open PureShimura2.SubdataAndModularForms.T (doubleCoverPoly)
variable {D : Datum2} {g B : ℕ} {q : ℚ} {l : SquareMatrix D.n ℚ} {r : Fin D.n → MatrixFamily g ℚ} {τ : Vec2 D.n ℝ → CoordinateFamily g} {x y v : Vec2 D.n ℝ} {ξ : Vec2 D.n ℂ}
  {σ : CoordinateFamily g} {T : ℝ} {B₀ : Frame2 D.L D.y₀}
section
variable (hB : IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀)
include hB
end
section
variable (h : ApproximableFamily D l r τ B q) (hB : IsAdaptedFrame2 D.L D.y₀ D.y₀ B₀) {𝒥 : Vec2 D.n ℝ → ℂ} {p b : ℕ}
include h hB
end
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end
theorem complex_structure_bound_of_adic (sp : complexStructureEntryHeightBound) (n : ℕ) : PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 9) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q A : Matrix ι ι ℝ) (U : Set (Matrix ι ι ℤ))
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
    exact W.CramerKernelSpan.mono (d2 _ _).1 ((mul_le_mul_of_nonneg_left ((Real.log_le_self (by positivity)).trans ((pow_one _).ge.trans
      (up t (Nat.cast_nonneg _) T1 1))) c.cast_nonneg).trans ((doubleCoverPoly _ _ t).trans (pow_le_pow_of_le6 t (by omega))))
theorem main_theorem10 (gatherAt : PureShimuraBounds2.WeightedTensor.AdaptedPolynomialBasis) (nu : NumericalDomainBounds) (hRate3 : ReductionTheoryBounds) (periodInput2 : IntegralKernelBasisBounds) (sp : complexStructureEntryHeightBound) : forAllApproximableFamilies (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 14)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c q D _ l r τ B => ∃ m V R, residualTerm2 l r m V R ∧
    ∀ (Z : ℕ) (T : ℝ), (B + Z + 2) ^ c ≤ T → (2 ≤ T ∧ m ≤ T ∧ B + q ≤ T) ∧ ∀ y ∈ IsTrivialOn D (realSquareMatrix l), SubFamily D Z y → ∃ P δ, ReducedPositionData D τ y T P δ ∧
      Condition T P.1 P⁻¹.1 (iSmulAd D.L (permutationTags y)) ∧ Condition T δ⁻¹.1 δ.1 (I • local_rules (hcLe2 (τ y))) := fun n g q => by
  obtain ⟨c, approximable_families_have_structure⟩ := approximable_families_have_structure gatherAt hRate3 n g q
  obtain ⟨c', tr⟩ := torsion_bound_weighted nu periodInput2 n
  obtain ⟨c₁, sp⟩ := complex_structure_bound_of_adic sp (n + (g + g))
  obtain ⟨_, -, nu⟩ := nu n
  refine ⟨c * ((n + (c' + 1) * n + (c' + 2)) * c₁ + 1), fun D l r τ B n1 s1 k1_2 h => ?_⟩
  obtain ⟨m, V, R, z, approximable_families_have_structure⟩ := approximable_families_have_structure D l r τ B n1 s1 k1_2 h
  refine ⟨m, V, R, z, fun Z T' l' => ?_⟩
  obtain ⟨⟨t, t1, t2, hTProp, hTBound⟩, approximable_families_have_structure⟩ := approximable_families_have_structure Z
  rw [pow_mul] at l'
  generalize ((B : ℝ) + Z + 2) ^ c = T at *
  have l1 := (le_self_pow₀ (one_le_two.trans t) (Nat.add_one_ne_zero _)).trans l'
  have hPowLower := (pow_mul _ _ _).ge.trans ((pow_le_pow_of_le6 t (Nat.le_succ _)).trans l')
  have t' := t.trans (le_self_pow₀ (one_le_two.trans t) (n := n + (c' + 1) * n + (c' + 2)) (by omega))
  have hMatrixBound : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P P' : Matrix ι ι ℤ} {H}, Condition ((T ^ (n + (c' + 1) * n + (c' + 2))) ^ c₁) P P' H →
      Condition T' P P' H := fun ⟨a, d, hBlockCondition, hBlockBound, hEntryBound⟩ => ⟨a, d, hBlockCondition, hBlockBound.trans hPowLower, fun i j => W.CramerKernelSpan.mono (hEntryBound i j) (by rwa [pow_one, pow_one])⟩
  refine ⟨⟨t.trans l1, t2.trans l1, hTBound.trans l1⟩, fun y hy s => ?_⟩
  obtain ⟨P, δ, approximable_families_have_structure⟩ := approximable_families_have_structure y hy s.1
  obtain ⟨U, u⟩ := tr D g l r τ B q m V R y Z _ P n1 h z hy s t t1 t2 hTProp approximable_families_have_structure.hP
  obtain ⟨U', u1, hUProp⟩ := exists_commuting_span_bounded_height h z hy u t t2 hTBound
  obtain ⟨tauWitness, -, hTauWitnessSpec, -⟩ := (complex_structure_properties g).1 _ (signMatrix h hy)
  have cs := (nu D n1 y hy.1 y hy.1).2.2.2.2.2.2.2
  refine ⟨P, δ, approximable_families_have_structure.mono (by linarith) l1, ?_, hMatrixBound (sp _ _ _ U' _ _ _ (by simp) t' (Siegel2.ThetaAndLieBounds.T.inv_mul2 δ) hTauWitnessSpec
    (by rw [pow_three, tauWitness, mul_neg_one]) u1 fun A a => ⟨fun i j => ?_, (hUProp A a).2.2.2, ?_⟩)⟩
  · rw [iSmulAd, ad_complexify]
    refine hMatrixBound (sp _ _ _ (ad D.L ℤ '' U) _ _ _ (by simp; omega) t' P.mul_inv (hodgeMetric_posDef2 (mem_periods_of_mem_domain hy.1)) (mem_periods_of_mem_domain hy.1).1
      (Submodule.mem_comap (f := adLinear D.L ℝ).1 (Submodule.span_le.2 ?_ u.1)) ?_)
    · rintro _ ⟨a, m, rfl⟩
      exact Submodule.subset_span ⟨_, ⟨a, m, rfl⟩, (ad_cast2 a).symm⟩
    rintro _ ⟨a, m, rfl⟩
    obtain ⟨-, a2, a3, hMatrixCondition⟩ := u.2 a m
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · rw [mul_assoc]
      refine (projective_chart_result_of_embedding hy.1 (fun v w => (cs v w).2) t t1 (k := c' + 1) (fun i => (approximable_families_have_structure.hP i).trans (le_self_pow₀ (one_le_two.trans t)
        (by omega))) (w := ad D.L ℤ a *ᵥ P.1ᵀ j) ?_ i).trans (pow_le_pow_of_le6 t (by nlinarith))
      rw [castVec_mulVec2, show (ad D.L ℤ a).map _ = _ from (ad_cast2 a).symm]
      exact (cs _ _).1.trans (mul_le_pow_add8 t a3 ((approximable_families_have_structure.hP j).trans_eq (pow_one T).symm) (domainPairMatrix_nonneg2 hy.1 _))
    · rintro _ ⟨a', m', rfl⟩
      exact intCast_matrix_injective (by rw [intMatrixToReal_mul3, intMatrixToReal_mul3, ← ad_cast2, ← ad_cast2, ← sub_eq_zero, ← ad_bracket_eq_commutator, hMatrixCondition a' m', ad_zero])
    · have := ad_bracket_eq_commutator (L := D.L) y (frameZeroSet a)
      rw [a2, ad_zero] at this
      rw [← ad_cast2, PureShimura2.L.extendModuli, twistMatrix]
      linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) (2 : ℝ) • (killingMatrix2 D.L ℝ * (this * ad D.L ℝ y + ad D.L ℝ y * this)) -
        ad_transpose_killing (L := D.L) (frameZeroSet a) * (1 + (2 : ℝ) • ad D.L ℝ y ^ 2)
  · have := approximable_families_have_structure.hA _ (hUProp A a).1 i j
    rw [← intMatrixToReal_mul3, ← intMatrixToReal_mul3, trace_form_eq_int_of_commute (signMatrix h hy) (hUProp A a).1 (hUProp A a).2.1] at this
    exact abs_le_pow_of_sq_le t (this.trans ((mul_le_mul_of_nonneg_left (hUProp A a).2.2.1 (by linarith)).trans ((pow_succ' _ _).ge.trans (pow_le_pow_of_le6 t (by omega)))))
  · have : _ = _ := (hUProp A a).1
    rw [Siegel2.extendModuli]
    linear_combination (norm := ((try simp only [mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_one, one_mul, mul_neg, neg_mul, mul_zero, zero_mul, pow_succ, pow_zero]); module)) -this * hcLe2 (τ y) - J (Fin g) ℝ * (hUProp A a).2.1
theorem approximable_families_spread_bound (exceptionRateNNReal : SmallPointNearFixedLocus) (hkLe3 : SmallFixedPointApprox) : forAllApproximableFamilies (degree19 := (PureShimuraBounds2.WeightedTensor.affineLineGrading 33)) (Sₜ := PureShimuraBounds2.WeightedTensor.KernelTestBounds.top) fun c _ D _ l _ _ B => ∀ y ∈ IsTrivialOn D (realSquareMatrix l), ∃ x ∈ IsTrivialOn D (realSquareMatrix l), ∃ Z ≤ (B + 2) ^ c, SubFamily D Z x :=
  fun n g q => by
  obtain ⟨c, exceptionRateNNReal⟩ := exceptionRateNNReal n
  obtain ⟨c', hkLe3⟩ := hkLe3 n
  refine ⟨(2 * c + 3) * c', fun D l r τ B n1 s1 k1_2 h y hy => ?_⟩
  obtain ⟨y, hy, hYCondition, -⟩ := exceptionRateNNReal D B n1 s1 k1_2 B l y h.inv.1 h.inv.2.2.1 hy
  obtain ⟨x, s, -, f⟩ := hkLe3 D B n1 s1 k1_2 ((B + B + 2) ^ c + B) (fun _ => l) y (by positivity)
    (fun _ => ⟨h.inv.1, h.inv.2.2.1.imp fun _ k => ⟨k.1, k.2.1.trans (by omega), k.2.2⟩, hy.2⟩)
    ⟨hYCondition.1, fun a n => (hYCondition.2 a n).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (domainPairMatrix_nonneg2 hYCondition.1 _))⟩
  refine ⟨x, ⟨s.1.1, f 0⟩, _, ?_, s⟩
  rw [pow_mul, pow_add, pow_mul]
  refine Nat.pow_le_pow_left ?_ _
  have := Nat.pow_le_pow_left (show B + B + 2 ≤ (B + 2) ^ 2 by nlinarith) c
  have := Nat.one_le_pow c ((B + 2) ^ 2) (by positivity)
  nlinarith [Nat.zero_le (B ^ 3 * ((B + 2) ^ 2) ^ c), Nat.zero_le (B ^ 2 * ((B + 2) ^ 2) ^ c)]
end PureShimura2.SubdataAndModularForms.R
