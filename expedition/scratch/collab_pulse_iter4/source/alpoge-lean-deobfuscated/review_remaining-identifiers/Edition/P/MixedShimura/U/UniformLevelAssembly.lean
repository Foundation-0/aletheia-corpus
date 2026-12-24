/- Reading edition
Proves monotonicity of segment outputs, a polynomial bound for nested profile quantities,
positivity of the level from its witness, and assembles these into the uniform level
statement.
-/

import P.Siegel.E.ExplicitCostBoundsArithmetic
import P.Siegel.M.ModelCoordinateIntegralityBounds
import P.MixedShimura.T.ThetaGaloisLevelStructureStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2.K
open Matrix Complex Siegel2 Siegel2.uniformHeightOrSubspace.AnalyticRigidity MvPolynomial
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace.I (boundedPoly_prod)
variable {g r M m : ℕ}

theorem segment_outputs_mono {𝔲 : Sub r} {Y Y' : ℝ} {B B' : ℕ} {T T' : CoordinateFamily (g + r)} {t : CaseIndex g r M} (h : SegmentOutputs 𝔲 Y B T T' t)
    (hY : Y ≤ Y') (hB : B ≤ B') : SegmentOutputs 𝔲 Y' B' T T' t := by
  rcases t with a | a
  · obtain ⟨⟨q, N, h1, h2⟩, 𝔫, a1, a2, ⟨γ, hScaledNLe, hAMulNLe⟩, a3⟩ := h
    exact ⟨⟨q, N, h1.trans hY, h2⟩, 𝔫, a1, a2, ⟨γ, hScaledNLe, hAMulNLe.trans (Submodule.span_mono fun A ⟨c1, B₀, c2, finiteness_branch_of_auxiliary_results⟩ =>
      ⟨c1, B₀, fun i j => (c2 i j).trans (by exact_mod_cast hB), finiteness_branch_of_auxiliary_results⟩)⟩, a3⟩
  · obtain ⟨γ, N, h1, h2, h3⟩ := h
    exact ⟨γ, N, h1, h2.trans hY, h3⟩

theorem isTagged_map_mono {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {I : RefinementWitness g r M m} {C C' X X' : ℕ}
    {ξ : Fin m → E} {t : CaseIndex g r M} (h : Is I C X ξ t) (hC : C' ≤ C) (hX : X ≤ X') :
    Is I C' X' (fun i => φ (ξ i)) t := by
  rcases t with ⟨T, c₁⟩ | ⟨Z, a, c₁⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := h
    refine ⟨h1, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using congrArg φ h2
    · simpa using congrArg φ h3
    · simpa using congrArg φ h4
    · simpa using congrArg φ (h5 c)
  · obtain ⟨h1, h2, h3, h4, h5, hDepthExpLower, h7, hDepthAux, hDepthStep, N₀, h0⟩ := h
    refine ⟨h1, h2, fun c => (h3 c).trans hX, congrArg φ h4, fun c => congrArg φ (h5 c), fun c hc => ?_,
      fun c hc => ⟨?_, ?_⟩, hDepthAux, hDepthStep, N₀, fun c hc =>
        (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hC) (abs_nonneg _)).trans (h0 c hc)⟩
    · simpa using congrArg φ (hDepthExpLower c hc)
    · simpa using congrArg φ (h7 c hc).1
    · simpa using congrArg φ (h7 c hc).2

theorem relation_transfer (h : Siegel2.uniformHeightOrSubspace.BoundedSeminormKernelGenerators) (g r M m : ℕ) : ∃ c : ℕ, ∀ (σ : Type) [Fintype σ] (L : Type) [Field L] [CharZero L]
    [IsAlgClosed L] (S : Fin m → ℂ) (C X Z : ℕ) (T : σ → L) ξ ev N (I : RefinementWitness g r M m) t, ImportedModel S X Z T ξ ev N → 2 ≤ X →
    X ^ c ≤ Z → Is I C X S t → Is I C X ξ t := by
  obtain ⟨c, H⟩ := h m
  obtain ⟨c', hc⟩ := ((encodedChartWitness.id2.add (encodedChartWitness.const (Fintype.card (PreservesUpper g r M) + 1))).pow c)
  refine ⟨c', fun σ _ L _ _ _ S C X Z T ξ ev N I t h hXLe hDataZ => ?_⟩
  obtain ⟨Y, hYDef, hYPowLe⟩ : ∃ Y, Y = X + (Fintype.card (PreservesUpper g r M) + 1) ∧ Y ^ c ≤ Z := ⟨_, rfl, (hc X hXLe).trans hDataZ⟩
  have K : ∀ {f f' : MvPolynomial (Fin m) ℤ} {D D' B B'}, HasPermutationExpansion f D B → HasPermutationExpansion f' D' B' → D ≤ Y → D' ≤ Y →
      B + B' ≤ 2 ^ 2 → aeval S f = aeval S f' → aeval ξ f = aeval ξ f' := fun p p' d d' b e => by
    rw [← sub_eq_zero, ← map_sub] at e ⊢
    exact H σ L S X Y Z T ξ ev N h (by omega) (by omega) hYPowLe _ (((p.mono d le_rfl).sub2 (p'.mono d' le_rfl)).mono
      le_rfl (b.trans (pow_le_pow_right₀ one_le_two (by omega)))) e
  have x := HasPermutationExpansion.X (σ := Fin m)
  obtain ⟨T, c₁⟩ | ⟨Z, a, c₁⟩ := t
  · rintro ⟨q, h1, h2, h3, h4⟩
    have := Finset.card_le_univ T
    refine ⟨q, ?_, ?_, ?_, fun c => ?_⟩
    · simpa using K ((x I.χ).mul (boundedPoly_prod T I.u)) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K ((x I.χ').mul (boundedPoly_prod T I.u')) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num)
        (by simpa using h2)
    · simpa using K (x I.z) ((x (I.u c₁)).sub2 (x (I.u' c₁))) (by omega) (by omega) (by norm_num)
        (by simpa using h3)
    · simpa using K ((x (I.u c)).sub2 (x (I.u' c))) ((x I.z).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using h4 c)
  · rintro ⟨baseSet, baseParam, hBaseSpec, h1, h2, h3, h4, q⟩
    refine ⟨baseSet, baseParam, hBaseSpec, ?_, fun c => ?_, fun c hc => ?_, fun c hc => ⟨?_, ?_⟩, q⟩
    · simpa using K (x I.z) (x (I.u (none, c₁))) (by omega) (by omega) (by norm_num) (by simpa using h1)
    · simpa using K (x (I.u' c)) (x (I.u c)) (by omega) (by omega) (by norm_num) (by simpa using h2 c)
    · simpa using K (x (I.u c)) (HasPermutationExpansion.C 0) (by omega) (by omega) (by norm_num) (by simpa using h3 c hc)
    · have := hBaseSpec c
      have := hBaseSpec (none, c₁)
      simpa using K ((x (I.u c)).pow (a (none, c₁))) (((x I.z).pow (a c)).mul (x (I.ρ c))) (by omega) (by omega)
        (by norm_num) (by simpa using (h4 c hc).1)
    · simpa using K ((x (I.ρ c)).mul (x (I.ρ' c))) HasPermutationExpansion.one2 (by omega) (by omega) (by norm_num)
        (by simpa using (h4 c hc).2)

theorem valuation_bound_mono {k : ComplexSubfield} [NumberField k] {P Q : ValuationSubring ℂ → Prop} {s t : ℝ} (h : LaurentPoly k P s)
    (h1 : ∀ O, Q O → P O) (h2 : s ≤ t) : LaurentPoly k Q t := fun S hS =>
  (h S fun v hv => (hS v hv).imp fun O a => ⟨h1 O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))

theorem valuation_bound_add_of_cover (hW : WeightedTensor) {k : ComplexSubfield} [NumberField k] {P P' Q : ValuationSubring ℂ → Prop} {s s' : ℝ} (h : LaurentPoly k P s)
    (h' : LaurentPoly k P' s') (h1 : ∀ O, Q O → ¬ P O → P' O) : LaurentPoly k Q (s + s') := by
  simpa using (hW k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b s s') Q
    (fun b _ => by cases b; exacts [h', h]) fun O _ q => by
      by_cases p : P O
      exacts [⟨true, Finset.mem_univ _, p⟩, ⟨false, Finset.mem_univ _, h1 O q p⟩]

theorem ht_nonneg {k : ComplexSubfield} [NumberField k] {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun i _ => by rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _)
    (Nat.cast_nonneg _)

def powerProductBound (n c X : ℕ) : ℕ := X ^ c * (cubicFactor n X * (n + 4 + (X ^ c + 1) * cubicFactor n X) ^ n) + 1
def augmentedPowerBound (n c X : ℕ) : ℕ := (X + powerProductBound n c X) ^ c + X ^ c + X
def combinedArithmeticBound (n c c' X l W N : ℕ) : ℕ := N * ((n + 3) * (N * W)) + N * (evenLinearForm n c' X W N + 1) +
  (evenLinearForm n c' X W N + X * ((n + 3) * (N * W)) + 2 * X + l) + X ^ c

theorem exists_poly_bound_of_profile (n c2 finiteness_branch_of_auxiliary_results widthFactor hPowerLower2 : ℕ) : ∃ c : ℕ, ∀ X, 2 ≤ X → ∀ l N, l ≤ augmentedPowerBound n c2 X ^ hPowerLower2 → N ≤ (X + l) ^ finiteness_branch_of_auxiliary_results →
    combinedArithmeticBound n c2 widthFactor X l ((X + l) ^ finiteness_branch_of_auxiliary_results) N ≤ X ^ c := by
  have hR : encodedChartWitness (cubicFactor n) := ((encodedChartWitness.const _).mul encodedChartWitness.id2).mul encodedChartWitness.id2
  have hK : encodedChartWitness (powerProductBound n c2) := ((encodedChartWitness.id2.pow c2).mul (hR.mul (((encodedChartWitness.const (n + 4)).add
    (((encodedChartWitness.id2.pow c2).add (encodedChartWitness.const 1)).mul hR)).pow n))).add (encodedChartWitness.const 1)
  have hY : encodedChartWitness (augmentedPowerBound n c2) := (((encodedChartWitness.id2.add hK).pow c2).add (encodedChartWitness.id2.pow c2)).add encodedChartWitness.id2
  have hl : encodedChartWitness fun X => augmentedPowerBound n c2 X ^ hPowerLower2 := hY.pow hPowerLower2
  have hW := (encodedChartWitness.id2.add hl).pow finiteness_branch_of_auxiliary_results
  have hE := ((((hW.add hW).add (hW.mul hW)).add ((hW.mul hW).mul hR)).add (encodedChartWitness.const 2)).pow widthFactor
  have hD := (encodedChartWitness.const (n + 3)).mul (hW.mul hW)
  obtain ⟨c, hc⟩ := (((hW.mul hD).add (hW.mul (hE.add (encodedChartWitness.const 1)))).add
    (((hE.add (encodedChartWitness.id2.mul hD)).add ((encodedChartWitness.const 2).mul encodedChartWitness.id2)).add hl)).add (encodedChartWitness.id2.pow c2)
  refine ⟨c, fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h4 : (X + l) ^ finiteness_branch_of_auxiliary_results ≤ (X + augmentedPowerBound n c2 X ^ hPowerLower2) ^ finiteness_branch_of_auxiliary_results := by gcongr
  have h3 := h2.trans h4
  generalize (X + l) ^ finiteness_branch_of_auxiliary_results = W at h4
  unfold combinedArithmeticBound evenLinearForm
  beta_reduce
  gcongr

theorem uniform_segmentOutputs_or_valuation_dichotomy (hPrimary : FrobeniusProjectiveFiltration.AuxiliaryElementExists) (hST : FrobeniusProjectiveFiltration.vanishingCriterion) (hCanonical : SegmentOrPolynomialStatement) (hH : ThetaFieldIntegralityStatement) (hLocalLog : LocalValuationTransferStatement) (hSubspace : Siegel2.uniformHeightOrSubspace.valuationTransfer) (hDiscBounds : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds)
    (hBaseInput17 : ValuationDominationCountStatement) (hW : WeightedTensor) (hP : Siegel2.uniformHeightOrSubspace.BoundedExistenceStatement) (g r M m n : ℕ) (lv : Lw g M) (M0 : 0 < M) : ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L] (I : RefinementWitness g r M m) (c₀ : LayeredIndex g M) (t : CaseIndex g r M)
    (T₁ T₂ : CoordinateFamily (g + r)) (𝔲 : Sub r) (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (Z : ℕ) (T : Fin (n + 1) → L)
    (ξ : Fin m → L) (ev : integralClosureSubring T →+* ℂ) (N : ℕ), Datum2 I C t (fun i => y i) X Z T ξ ev N → FieldInequalityAt I c₀ T₁ T₂ (fun i => y i) →
    X ^ c ≤ Z → M ≤ X → depth4 𝔲 → Module.finrank ℚ (beta2 𝔲 T₁) = Module.finrank ℚ (beta2 𝔲 T₂) → SegmentOutputs 𝔲 (X ^ c) B T₁ T₂ t ∨
    LaurentPoly k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → X < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → relMatrix (l ^ n) (CaseMatrixCondition (l ^ n) 𝔲 T₁ T₂ t) (y I.ζ : ℂ) (y I.z : ℂ) (hom_isSaturated_mono (l ^ n) c₀ T₁)
          (hom_isSaturated_mono (l ^ n) c₀ T₂) O' t) (ht y / X + X ^ c) := by
  classical
  obtain ⟨C, c2, hCanonical⟩ := hCanonical g r M m n lv
  obtain ⟨finiteness_branch_of_auxiliary_results, hH⟩ := hH g r M m n lv
  obtain ⟨widthFactor, hPrimary⟩ := hPrimary n
  obtain ⟨hPowerLower2, hP⟩ := hP
  obtain ⟨c, hc⟩ := exists_poly_bound_of_profile n c2 finiteness_branch_of_auxiliary_results widthFactor hPowerLower2
  refine ⟨C, c, fun X => ?_⟩
  obtain ⟨B₀, hCanonical⟩ := hCanonical X
  refine ⟨B₀, fun L _ _ _ I c₀ t T₁ T₂ 𝔲 k _ y Z T ξ ev N hd hat hDataZ MX hyPolar rk => ?_⟩
  have hTwoLeX2 := hd.two
  have hXPowLe : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X hTwoLeX2 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hCanonical L I c₀ t T₁ T₂ _ Z T ξ ev N 𝔲 (powerProductBound n c2 X) hd hat (hXPowLe.trans hDataZ) hyPolar rk with h | ⟨J, levelPowerOperator, hIndexJ, hJBound12, hLevelPow, hJProp4, hl⟩
  · exact .inl (segment_outputs_mono h (by exact_mod_cast hXPowLe) le_rfl)
  right
  obtain ⟨l, lp, hlBound, hlMod, hLambda⟩ := hP (augmentedPowerBound n c2 X) levelPowerOperator (hTwoLeX2.trans (Nat.le_add_left _ _)) hLevelPow
    (hJProp4.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hXLtL : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) hlBound
  obtain ⟨n₀, e, G, hGood, O, B, n0, hd', ok, hto, hU, sep, hBound, hBc, sat, hB⟩ := hl l lp hLambda
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) hlBound)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, fd, hN, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ C t _ X Z T ξ hGood N G l hd' odd ok
  obtain ⟨-, -, hDeg, -, up, -⟩ := hH L I c₀ C t _ X Z T ξ hGood N G (l ^ n₀) hd' odd.pow ok
  replace up := up l (dvd_pow_self l n0.ne')
  have hF := hc X hTwoLeX2 l _ hlMod hN
  have hFinrankPos : 0 < Module.finrank (baseKernel T) (G.K l T ξ) := Module.finrank_pos
  have hSumPowPos : 0 < (X + l) ^ finiteness_branch_of_auxiliary_results := pow_pos (by omega) _
  have hXPowLeSumPow : X ^ finiteness_branch_of_auxiliary_results ≤ (X + l) ^ finiteness_branch_of_auxiliary_results := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, hPsiMem, hψ, hPsiBound⟩ := hPrimary L T hd'.mod.basis κ x ((X + l) ^ finiteness_branch_of_auxiliary_results) (X ^ c2) _ _ _ J O (G.K l T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono hXPowLeSumPow (pow_le_pow_right₀ one_le_two hXPowLeSumPow)) hIndexJ hJBound12 sep hBound sat
    (weighted_count_lt_power hFinrankPos hSumPowPos hBc)
  have hDegLeFinrank : FrobeniusProjectiveFiltration.indexWeight T (ψ : L) ≤ Module.finrank (baseKernel T) (G.K l T ξ) := filtrationScore_le_genericInner _ ψ
  generalize Module.finrank (baseKernel T) (G.K l T ξ) = N₁ at hF hFinrankPos hψ hPsiBound hDegLeFinrank
  generalize (X + l) ^ finiteness_branch_of_auxiliary_results = W at hF hSumPowPos hψ hPsiBound
  have hWeightSumEq : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have hWeightProductEq : N₁ * W * cubicFactor n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubicFactor; ring
  rw [hWeightSumEq] at hψ
  change diagonalEqualizer T (ψ : L) _ (2 ^ evenLinearForm n widthFactor X W N₁) at hψ
  rw [hWeightProductEq] at hPsiBound
  unfold combinedArithmeticBound at hF
  have hDPos : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hPsiBound hDPos
  generalize evenLinearForm n widthFactor X W N₁ = E at hF hψ
  have x0 : val hGood (ψ : L) ≠ 0 := fun e => hPsiMem (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ hGood ψ D E N₁ Z hd'.mod.indep hψ hDegLeFinrank (by omega) (by omega) e))
  have z0 : val hGood (T 0) ≠ 0 := fun e => MvPolynomial.X_ne_zero (R := ℤ) (0 : Fin (n + 1))
    (hd'.mod.indep _ ((HasPermutationExpansion.X 0).mono (by omega) (one_le_pow₀ one_le_two)) (by simpa using e))
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := hDiscBounds m _ L _ X Z T ξ hGood N ψ D _ hd'.mod hOneLeTwoPow hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hXDPos : 0 < X * D := Nat.mul_pos (by omega) hDPos
  have p0 : 0 < M * N * l := Nat.mul_pos (Nat.mul_pos M0 hd'.mod.pos) lp.pos
  refine valuation_bound_mono (valuation_bound_add_of_cover hW ((hW k).2.1 _ p0) (hBaseInput17 k (Fin m) y (y I.z) (val hGood ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le hOneLeTwoPow (one_le_pow₀ one_le_two)) (Nat.mul_pos hXDPos (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · rintro hMem ⟨hyMem11, wz, hM⟩ hn
    refine ⟨wz, fun O' e => ?_⟩
    have u : ∀ a : ℕ, a ∣ M * N * l → O'.valuation (a : ℂ) = 1 := by
      rintro a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (M * N * l : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← valuation_comap_lt_one_iff, e, valuation_comap_lt_one_iff, map_natCast] at this
    have hyMemO : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ hyMem11 i)
    refine hSubspace m n L _ X Z T ξ hGood N I.z Q (G.K (l ^ n₀) T ξ) O O' ψ _ hd'.mod hT
      (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) (up ψ.2) hψ.1 hBound
      (u N ((Dvd.intro_left _ rfl).mul_right _)) hyMemO fun σ h1 h2 => ?_
    exact hPsiBound _ ((hB σ h1).2 (hLocalLog g r M m n lv L I c₀ C t T₁ T₂ _ X Z T ξ hGood N (l ^ n₀) _ G _ O' (Siegel2.uniformHeightOrSubspace.bracket2 O σ) hd'
      hat odd.pow ok hto hU z0 (by exact_mod_cast u (M * N) (Dvd.intro _ rfl)) hyMemO
      (hM O' e l n₀ lp hXLtL n0 (u l (Dvd.intro_left _ rfl))) (over_galois_translate hBound σ) ((valuation_comap_lt_one_iff _ O _).2 h1) h2 (hB σ h1).1))
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogPowProductLe : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLeOne
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 hXDPos
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := le_div_add_of_mul_le (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    a1 a2 (Nat.cast_nonneg (E + X * D)) (by
      rw [Nat.cast_mul (X * D), mul_div_cancel₀ _ (by positivity)]; linarith)
  have hBoundAux := log_le_of_le_two_pow2 (a := X + X + l) p0 (by
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (MX.trans Nat.lt_two_pow_self.le) hd'.mod.le) Nat.lt_two_pow_self.le)
  have hSumLePow : ((E + X * D : ℕ) : ℝ) + (X + X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : E + X * D + (X + X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith

theorem uniform_level_assembly_of_pos (pos : ∀ g M, Lw g M → 0 < M) : UniformLevelAssembly := by
  intro h2 hPrimary hST hStep hCanonical hH hLocalLog hSubspace hDiscBounds hBaseInput17 hW hP g r M m lv
  choose perNConst cn boundFn5 hCoverResult using fun n => uniform_segmentOutputs_or_valuation_dichotomy hPrimary hST hCanonical hH hLocalLog hSubspace hDiscBounds hBaseInput17 hW hP g r M m n lv (pos g M lv)
  obtain ⟨c1, hR⟩ := relation_transfer hStep g r M m
  obtain ⟨C, hBaseLeC, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  obtain ⟨c, hc⟩ := (((encodedChartWitness.id2.add (encodedChartWitness.const M)).add (encodedChartWitness.const (2 * (g + r)))).pow C').pow (C + 1)
  refine ⟨(Finset.range m).sup perNConst, c, fun P hPLe => ⟨(Finset.range m ×ˢ Finset.range ((P + M + 2 * (g + r)) ^ C' + 1)).sup
    fun p => boundFn5 p.1 p.2, fun I c₀ t T₁ T₂ 𝔲 k _ y hat his hz hyPolar rk => ?_⟩⟩
  replace hc : ((P + M + 2 * (g + r)) ^ C') ^ (C + 1) ≤ P ^ c := hc P hPLe
  have h0 := ht_nonneg y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have z0 : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  rcases h2 ℂ (fun i => y i) I.z (P + M + 2 * (g + r)) z0 (by omega) with ⟨G, Q, hG7, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, pulledComponent, DomainOrbitGeometry, mod, hUnitCancel⟩
  · have hGAbsPos : 0 < G.natAbs := Int.natAbs_pos.2 hG7
    refine .inr (valuation_bound_mono ((hW k).2.1 _ hGAbsPos) (fun O ⟨hyMem11, wz, _⟩ => ?_) ?_)
    · have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (FrobeniusProjectiveFiltration.aeval_mem O hyMem11 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simpa only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg] using a2
    · have s2 := log_le_of_le_two_pow2 (a := P ^ c) hGAbsPos (by
        rw [Int.abs_eq_natAbs] at hG
        exact le_trans (by exact_mod_cast hG) (Nat.pow_le_pow_right two_pos ((Nat.le_self_pow (by omega) _).trans hc)))
      have := div_nonneg h0 P0.le
      push_cast at s2 ⊢
      linarith
  have hTwoLeX2 : 2 ≤ X := by omega
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ c := by
    exact_mod_cast ((Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans
      (Nat.pow_le_pow_left DomainOrbitGeometry _)).trans hc
  rcases hCoverResult n X L I c₀ t T₁ T₂ 𝔲 k y (X ^ C) T ξ ev N' ⟨hTwoLeX2, mod, hUnitCancel, hR _ L _ _ X _ T ξ ev N' I t mod hTwoLeX2 (up _ hBaseLeC)
    (isTagged_map_mono (algebraMap k ℂ) his (Finset.le_sup (f := perNConst) (Finset.mem_range.2 nm)) (by omega)), z0⟩ hat
    (up _ (hC n nm)) (by omega) hyPolar rk with h | h
  · exact .inl (segment_outputs_mono h top (Finset.le_sup (f := fun p : ℕ × ℕ => boundFn5 p.1 p.2) (b := (n, X))
      (Finset.mem_product.2 ⟨Finset.mem_range.2 nm, Finset.mem_range.2 (Nat.lt_succ_of_le DomainOrbitGeometry)⟩)))
  · exact .inr (valuation_bound_mono h (fun O ⟨a, b, d⟩ => ⟨a, b, fun O' e l n lp hl => d O' e l n lp (lt_of_le_of_lt pulledComponent hl)⟩)
      (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 (by omega))) top))

theorem pos_of_level_witness {g M : ℕ} (h : Lw g M) : 0 < M := by
  obtain ⟨c, 𝒯, G, -⟩ := h.2.1 g (.inl rfl)
  exact G.grading_rep.1

theorem uniform_level_assembly_holds : UniformLevelAssembly := uniform_level_assembly_of_pos fun _ _ => pos_of_level_witness

end MixedShimura2.Special2.K
