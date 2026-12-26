/- Reading edition
Unfolds a linear-approach instance for degree budgets and combines many framework
hypotheses, including orbit counting and polynomial perturbation bounds, into a graded
relations conclusion.
-/

import P.PureShimura.G.GlobalAutomorphicFormGluing
import P.SpecialPoints.B.BoundedWitnessBlocksForData
import P.PureShimura.E.ExplicitModularApproximationStatements
import P.PureShimura.G.GaloisLiftOrbitCounting
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
local instance (priority := 500) PureShimuraBounds2.WeightedTensor.instWeightedTensor {Sₜ outBound} {indexType3 : Type} {weights16 : indexType3 → ℝ} {w : indexType3 → ℕ} {h : indexType3 → ℕ} {a : indexType3 → ℕ} {κ : indexType3 → ℕ} [instLinear : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weights16 fun idx9 => delta% PureShimura2.ModularFunctionBounds.GradedRelations.hDegBound7 (w idx9) (h idx9) (a idx9) (κ idx9)) outBound] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.EndomorphismLevelData weights16 fun idx9 => PureShimura2.ModularFunctionBounds.GradedRelations.hDegBound7 (w idx9) (h idx9) (a idx9) (κ idx9)) outBound := instLinear
local instance PureShimuraBounds2.WeightedTensor.instLinearApproachDegreeBudget {Sₜ outBound} {w : ℕ} {h : ℕ} {a : ℕ} {κ : ℕ} [instLinear : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (delta% PureShimura2.ModularFunctionBounds.GradedRelations.hDegBound7 w h a κ)) outBound] : PureShimuraBounds2.WeightedTensor.Control Sₜ (PureShimuraBounds2.WeightedTensor.Condition (PureShimura2.ModularFunctionBounds.GradedRelations.hDegBound7 w h a κ)) outBound := instLinear
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.GradedRelations
open Matrix PureShimura2.L PureShimura2.SubdataAndModularForms PureShimura2.EntrywiseAnalyticAt.P PureShimura2.ModularFunctionBounds.GaloisTransferData Siegel2.FrobeniusProjectiveFiltration MvPolynomial
open W (boundedIntegralGeneratorData realSquareMatrix reindexRat isIrreducibleDatum AdmissibleExtension hasBoundedDenominator ExponentVector IsReduced2 SubFamily IsTrivialOn norm2 FrameworkConditions domainComplexDimension Int IsNondegenerate2 HasBoundedRepresentative IsBoundedAlgebraic)
open EntrywiseAnalyticAt (domainActionMatrix blockMinGram ProjectiveThetaImageInvariance)
variable {D : Datum2} {Γ : Subgroup (IntGL D.n)} {k : ℕ}
section
variable (D Γ) (y₀ : Vec2 D.n ℝ) (t : Fin 2 → SquareMatrix D.n ℚ) (η : ℝ) (B T : ℕ)
variable {D Γ y₀ t η B T}
end
theorem graded_relations_assembly (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (overflow_le_bucket_capacity : F.SpecialLieStructure) (hbMem : GaloisLiftOrbitCount) (finite_cusp_cover_of_inputs : BoundedWeightDominatingSections) (fs : LinearProjectiveEmbedding) (hDim10 : InvariantFormDimensionBound) (growthBound_scale : GaloisPointVanishingCriterion) (low : MultiplierExistenceExplicitStatement) (hDimBound3 : linearRelationOfSpanExplicit)
    (hFinInput : HolomorphicDivision2) : vanishingCutoffAgreementExplicit := fun η hEta D₀ y₀ t₀ C n => by
  obtain ⟨c₀, _, -, h0⟩ := hbMem D₀ y₀ t₀ C n
  obtain ⟨⟨c₁, h1⟩, c₂, h2⟩ := finite_cusp_cover_of_inputs n, hDim10 D₀ C.chartData2.1 n
  obtain ⟨⟨c₃, _, -, h3⟩, ⟨c₄, _, -, h4⟩, hFiveBound, _, -, h5⟩ := growthBound_scale D₀ y₀ t₀ C n, low D₀ y₀ t₀ C n, hDimBound3 η hEta D₀ y₀ t₀ C n
  obtain ⟨a₁, p1⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => n.factorial * (W ^ c₂ * W) * (5 * (W + 3) ^ c₁ * W ^ (c₄ + hFiveBound)) ^ n + 1 := .of_dist_le2 <| show encodedChartWitness _ from by pb
  obtain ⟨a₂, p2⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (W + 3) ^ c₁ * (n.factorial * (W ^ c₂ * W) * (2 * (W + 3) ^ c₁) ^ n * W ^ a₁) := .of_dist_le2 <| show encodedChartWitness _ from by pb
  obtain ⟨a₃, hEncodedA3⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => hDegBound7 ((W + 3) ^ c₁) (W ^ (c₄ + hFiveBound)) (W ^ a₁) (W * W ^ a₂) +
    (W ^ a₂ + 1) * hDegBound7 ((W + 3) ^ c₁) (W ^ (c₄ + hFiveBound)) (W ^ a₁) W := .of_dist_le2 <| show encodedChartWitness _ from by unfold hDegBound7; pb
  obtain ⟨a₄, hEncodedA4⟩ : PureShimuraBounds2.WeightedTensor.encodedChartWitness fun W => (W + 2 * W ^ a₃) ^ (c₃ + hFiveBound + 1) := .of_dist_le2 <| show encodedChartWitness _ from by pb
  beta_reduce at p1 p2 hEncodedA3 hEncodedA4
  refine ⟨a₄ + hFiveBound, (), trivial, fun D ι X t s hn b E Γ Y B L k f hB hf => ?_⟩
  obtain ⟨S, hS⟩ : ∃ S, S = X + Y + k + 2 := ⟨_, rfl⟩
  rw [← hS] at hB ⊢
  have hSTwoLe : 2 ≤ S := by omega
  have hBoundPred := (hEncodedA4 S hSTwoLe).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a₄ hFiveBound))
  have hPowLeB : ∀ x c, x ≤ S + 2 * S ^ a₃ → c ≤ c₃ + hFiveBound + 1 → x ^ c ≤ B := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (hBoundPred.trans hB))
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have ir := exists_torsion_mul_eval_ne_zero overflow_le_bucket_capacity D
  haveI := hermitianDomain2 ir
  obtain ⟨w, r, hBaseIndicator, hWidthBound, z, hOneLeZ2, hTopGram⟩ := h1 D X hn s b.2.2.2.2.1 3 three_pos dvd_rfl
  replace hWidthBound : w ≤ (S + 3) ^ c₁ := hWidthBound.trans (Nat.pow_le_pow_left (by omega) _)
  have G : ∃ (σ : Vec2 D.n ℝ → Fin (domainComplexDimension D + 1) → ℂ) (h : ∀ i, coefficientSpace D Γ 1 w (σ · i)), GradedGenerationData (automorphicSpace D Γ) (fun i => mk (h i)) w (S ^ c₂ * S) := by
    obtain ⟨A, a1, a2⟩ := fs D 3 w r z three_pos dvd_rfl hBaseIndicator hOneLeZ2 hTopGram
    refine ⟨fun x => A *ᵥ z x, fun i => mem_coefficientSpace_iff2.2 ⟨adjustedPlaceLogSum Finset.univ fun j => (relMatrix D).smul_mem (hOneLeZ2 j).1 (A i j), fun γ q y m => ?_⟩,
      hRelation3 L.1 hBaseIndicator _ a1 (fun k f => a2 Γ Y k f L) fun k j f u v => (h2 D ι X Γ Y k j f s hn b L u v).trans (by gcongr <;> omega)⟩
    beta_reduce
    rw [show z (act2 γ y) = D.idx5 (domainActionMatrix D γ) y ^ w • z y from funext fun j => (hOneLeZ2 j).2 γ (L.1 q) y m, mulVec_smul]; rfl
  obtain ⟨e, he⟩ := exists_domainDim_eq_succ s
  have en := he ▸ dimension_le.trans hn
  rw [he] at G
  obtain ⟨σ, hσ, G⟩ := G
  have hPowLeScaled : ∀ x c, x ≤ S → c ≤ c₄ + hFiveBound → x ^ c ≤ w * S ^ (c₄ + hFiveBound) := fun x c u v =>
    (Nat.pow_le_pow_left u c).trans ((Nat.pow_le_pow_right (by omega) v).trans (Nat.le_mul_of_pos_left _ hBaseIndicator))
  obtain ⟨u₀, ⟨u1, y₁, hy1Eq, y2⟩, -, hU0Spec⟩ := h4 D ι X t s hn b E B _ (hPowLeScaled _ _ (by omega) (by omega))
  replace u1 : coefficientSpace D Γ 1 _ u₀ := ⟨u1.1, fun γ g => u1.2 γ (L.1 g)⟩
  obtain ⟨𝓛, -, o⟩ := h0 D ι X t s hn b E Γ Y B L
  have H : GradedComparisonData (automorphicSpace D Γ) (baseMultiplicity D Γ (reindexRat ι y₀) t η B (B ^ (a₄ + hFiveBound))) (evalAtPoints D t B) (mk u1) (w * S ^ (c₄ + hFiveBound)) (S ^ a₃) := {
    mul := mul_mem_localFormSubmodule
    res := restrict_mem_localFormSubmodule L.1
    mem := ⟨mk_mem_automorphicSpace u1, fun z => y2 (congrArg (eval_comp_aeval ⟨y₁, hy1Eq⟩) z)⟩
    growthBound_scale := fun j l g m z => by
      obtain ⟨g, a, rfl⟩ := exists_mk_of_mem_weightSpace L.1 m
      exact Subtype.ext (funext fun y => h3 D ι X t s hn b E Γ Y j B g L (hPowLeB _ _ (by omega) (by omega)) a
        (fun l y u v x => congrFun z ⟨(0, l, y), u, x.1.1, v⟩) y y.2)
    hDimBound3 := fun j l g m i => by
      haveI := (G.dim (w * S ^ (c₄ + hFiveBound) + (w * S ^ (c₄ + hFiveBound) + j))).1
      obtain ⟨z, hOneLeZ2, -⟩ := exists_spanning_forms_of_basis L.1 (Module.finBasis ℂ (automorphicSpace D Γ (w * S ^ (c₄ + hFiveBound) + (w * S ^ (c₄ + hFiveBound) + j))))
      choose g' g1 g2 using m
      have hExistsScalar : ∀ x, ∃ (C : ℝ) (g'' : QuasiperiodicLift D), C ≠ 0 ∧ (ReducedPositionData D (reindexRat ι y₀) t η Γ B (B ^ hFiveBound) _ g'' ∧ normBoundedBy D t B _ g'' 1) ∧
          progression2 D t B g'' = (C : ℂ) • (evalAtPoints D t B (mk u1) * g x) := fun x => by
        choose! C hC using fun (p : Fin 2 × 𝓛) (m : HasCompatibleGaloisLift D B (t p.1) p.2) =>
          (hU0Spec Γ Y j _ 0 _ _ L m (component_mem_coefficientSpace (g1 x) m (o _ _ m).1)).1
        obtain ⟨C', hC'⟩ := (Set.finite_range C).bddAbove
        have hCompat := projTorusParam_mul_left (g1 x) u1
        have C0 : 0 < |C'| + 1 := by positivity
        refine ⟨(|C'| + 1)⁻¹, _, (inv_pos.2 C0).ne', ⟨projTorusParam_antitone (projTorusParam_smul_sub hCompat coefficientSpace_zero ((|C'| + 1)⁻¹ : ℝ))
          (Nat.pow_le_pow_right (hPowLeB 1 0 (by omega) (by omega)) (by omega)), fun i l m y a => ?_⟩, by
            rw [← g2]; simp only [sub_zero]; rfl⟩
        obtain ⟨-, ⟨γ, v1, v2⟩, v3⟩ := o i l m
        rw [normFromZero_smul, sub_zero, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 C0).le, inv_mul_le_iff₀ C0,
          ← normFromZero_action_eq cn (L.1 v1) a.1 ((hCompat.1 i l m y a).2 γ v1)]
        linarith [hC (i, ⟨_, v2⟩) (v3 γ v1) _ (arithmeticAction_mem_conj_locus (L.1 v1) a), hC' ⟨(i, ⟨_, v2⟩), rfl⟩, le_abs_self C']
      choose C g'' b1 b2 first_index_card_le_two_pow_T using hExistsScalar
      obtain ⟨a, a0, a1⟩ := h5 D ι X t s hn b E Γ Y B L _ _ _ z g'' (by have := hPowLeScaled 1 0 (by omega) (by omega); omega)
        (hPowLeScaled _ _ (by omega) (by omega)) (hPowLeB _ _ (by omega) (by omega)) hOneLeZ2 b2
      refine a0 (funext fun x => (mul_eq_zero.1 (Fintype.linearIndependent_iff.1 i (fun x => a x * C x) (funext fun p => ?_)
        x)).resolve_right (Complex.ofReal_ne_zero.2 (b1 x)))
      simp only [mul_smul, ← first_index_card_le_two_pow_T, Finset.sum_apply]
      exact a1 _ _ p.2.1 _ p.2.2 }
  have f1 : ∀ x y, 1 ≤ y → x ≤ y → x ^ (e + 1) ≤ y ^ n := fun x y u v => (Nat.pow_le_pow_left v _).trans (Nat.pow_le_pow_right u en)
  obtain ⟨K, P, φ, R, r1, r2, hImageEq, hEvalFour, hRAux, hGrowth, hCoordEq⟩ := exists_monic_scaled_relation G H (by positivity) (a := S ^ a₁) (lt_of_le_of_lt (Nat.mul_le_mul
    (Nat.mul_le_mul_right _ (Nat.factorial_le (by omega))) (f1 _ _ (Nat.succ_le_of_lt (by positivity)) (by gcongr))) (p1 S hSTwoLe))
    ⟨f, hf, rfl⟩ rfl (le_trans (by
      have := (Nat.mul_le_mul hWidthBound (Nat.mul_le_mul_right (S ^ a₁) (Nat.mul_le_mul (Nat.mul_le_mul_right (S ^ c₂ * S)
        (Nat.factorial_le en)) (f1 (2 * w) _ (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left 2 hWidthBound))))).trans (p2 S hSTwoLe)
      have : k ≤ S := by omega
      unfold hDegBound7
      generalize w * (_ * S ^ a₁) = N at *
      gcongr) (hEncodedA3 S hSTwoLe))
  obtain ⟨φ, f2, rfl⟩ := exists_mk_of_mem_weightSpace L.1 hEvalFour
  obtain ⟨p, hpMem, hPairEq⟩ := exists_mk_of_mem_weightSpace L.1 (G.ev r2)
  have p0 : mk hpMem ≠ 0 := fun z => hImageEq (G.ind _ _ r2 (hPairEq.trans z))
  obtain ⟨u, huMem, huSpec⟩ := denominator_mul_inv_height_pow_le hFinInput cn c ir L.1 (fun i => (mem_coefficientSpace_iff2.1 (hσ i)).1) hGrowth hBaseIndicator f2 hpMem
    (fun y m => (congrArg (eval_comp_aeval ⟨y, m⟩) hPairEq).symm.trans (RingHom.congr_fun (evalAt_comp_aeval_mk hσ ⟨y, m⟩) P))
    (fun z => p0 (Subtype.ext (funext fun y => z y y.2))) fun y m => by
      have := congrArg (eval_comp_aeval ⟨y, m⟩).toRingHom hCoordEq
      rwa [Polynomial.hom_eval₂, evalAt_comp_aeval_mk, map_zero, map_pow] at this
  obtain ⟨v, hvMem, hvEq⟩ := exists_mk_of_mem_weightSpace L.1 (G.mul H.mem.1 (mk_mem_automorphicSpace hpMem))
  refine ⟨u, _, v, huMem, r1.trans ((show _ ≤ S + 2 * S ^ a₃ by omega).trans ((Nat.le_self_pow (by omega) _).trans hBoundPred)),
    ⟨hvMem, by_contra fun z => mul_ne_zero H.mem.2 p0 (hvEq.trans (Subtype.ext (funext fun y => by_contra fun n => z ⟨y, y.2, n⟩)))⟩,
    fun i l m y a v0 => mul_left_cancel₀ v0 ?_⟩
  have hProdEq : u₀ y * p y = v y := congrArg (eval_comp_aeval ⟨y, a.1⟩) hvEq
  have hResidZero : u₀ y * (p y * f i l y - φ y) = 0 := congrFun (hPairEq ▸ hRAux) ⟨(i, l, y), m, a⟩
  rw [← hProdEq]
  linear_combination -hResidZero - u₀ y * huSpec y a.1
end PureShimura2.ModularFunctionBounds.GradedRelations
