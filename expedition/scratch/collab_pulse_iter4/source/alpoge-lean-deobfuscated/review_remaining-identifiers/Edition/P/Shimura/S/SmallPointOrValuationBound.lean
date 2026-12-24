/- Reading edition
Derives a small-point or valuation-bound alternative under polynomial vanishing
hypotheses, then combines the resulting classification with both Boolean cases of a
secondary statement.
-/

import P.SpecialSubvarieties.R.RowScheduleBoundStatements
import P.Shimura.C.CountingPlacesReductions
import P.PureShimura.E.ExplicitRelationTransfer

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura3.R.C
open Matrix Complex PureShimura2 PureShimura2.H PureShimura2.H.U Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible bracket2)
open MixedShimura2.Special2 (coordinateRatio ht LaurentPoly isInertConjugate WeightedTensor ValuationDominationCountStatement)
open scoped IntermediateField
attribute [local irreducible] PureShimuraBounds2.A GrowthBounds.E
variable {D : Datum2} (C : D.ThetaFamilyData) {ζ : ℂ}
theorem small_or_valuation_bound {level18 : ℕ} (hCore16 : PureShimuraBounds2.ScaleAtLeast65536 level18) (hPrimary : ExplicitSmallValuationElement) (hST : vanishingCriterion) (hSubspace : Siegel2.uniformHeightOrSubspace.valuationTransfer) (hDiscBounds : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds) (hW : WeightedTensor) (hReduction39 : ValuationDominationCountStatement) (powAct : ExtendAutomorphismMatchingValuation) (theta_values_galois_transform : GaloisConjugationStatement)
    (aut : Siegel2.F.domainAutomorphismProperties) (hcLe2 : CartanTransferAlongBracket) (isActiveSlot : PowerValuesCommuteWithCells C) (z : zFamily C ζ) (m₀ m c₁ n : ℕ) (exists_injective_family_of_distinct_fibers : m₀ ≤ level18) (b1 : m ≤ level18) (b2 : c₁ ≤ level18) (first_index_card_le_two_pow_T : n ≤ level18)
    (hCanonical : ∃ c ≤ PureShimuraBounds2.A 260 level18, ShimuraComponentBounds.R.pointRepresentationConst C ζ m n c) (scaleChain : ∃ c ≤ level18, PureShimuraBounds2.H.thetaLevelConst C ζ m₀ c) : ∃ c ≤ PureShimuraBounds2.A 261 level18,
    ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : BoundedIndexData C m) x (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integralClosureSubring T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : Place2), GaussianFiltrationData I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z →
    IsSubalgebraAdmissible D U (x false) → D.IsCellProjection U N₀ v → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, HasPermutationExpansion f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    isValuationSeparated I ζ m₀ c₁ P x y 𝒬 → Small2 D (x false) (X ^ c) ∨ LaurentPoly k 𝒬 (ht y / X + X ^ c) := by
  classical
  obtain ⟨c2, hC2Prop, hCanonical⟩ := hCanonical
  obtain ⟨hSub, hFirstAux, hH⟩ := generated_field_schedule_le_three theta_values_galois_transform aut D C ζ z m n
  obtain ⟨widthFactor, hWidthBound, hPrimary⟩ := PureShimuraBounds2.H.ofE (hPrimary n level18 hCore16 first_index_card_le_two_pow_T)
  obtain ⟨hPowerLower, hScaleSpec, scaleChain⟩ := scaleChain
  obtain ⟨polyBound, hPolyBound, h7⟩ := GrowthBounds.PolyBoundedBy.ex <| (((GrowthBounds.PolyBoundedBy.id2.add (GrowthBounds.PolyBoundedBy.id2.pow hPowerLower)).pow c₁).add (GrowthBounds.PolyBoundedBy.id2.pow hPowerLower)).add
    ((GrowthBounds.PolyBoundedBy.const m).add ((GrowthBounds.PolyBoundedBy.const 2).mul ((GrowthBounds.PolyBoundedBy.const m₀).mul (GrowthBounds.PolyBoundedBy.id2.pow hPowerLower))))
  obtain ⟨c, q, hc⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 261) (PureShimuraBounds2.H.ofE (explicit_cost_le_pow_of_bounded_params n c2 (hSub + 1) 3 widthFactor polyBound (PureShimuraBounds2.A 260 level18) (PureShimuraBounds2.Setup6.hundred_le_lam hCore16) (PureShimuraBounds2.Setup6.standardProductBasis first_index_card_le_two_pow_T) hC2Prop (PureShimuraBounds2.Setup6.constantLift hCore16 (by omega))
    (PureShimuraBounds2.Setup6.constantLift hCore16 (by decide)) (PureShimuraBounds2.Setup6.up hWidthBound) (by
      subst hPolyBound
      exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore16 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore16 | apply PureShimuraBounds2.Setup6.segmentProfile hCore16 | apply PureShimuraBounds2.Setup6.scale2 hCore16 | apply max_le)))
  refine ⟨c, q, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 hd hHyp hUniform12 hpr pulledComponent rel hQ => ?_⟩
  clear q hC2Prop hFirstAux hWidthBound hScaleSpec hPolyBound exists_injective_family_of_distinct_fibers b1 b2 first_index_card_le_two_pow_T
  have hTwoLeX2 := hd.two
  have hXPowLe : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X hTwoLeX2 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hCanonical L I x _ X Z T ξ ev N U N₀ v (degreeBound23 n c2 X) hd (hXPowLe.trans hHyp) hUniform12 hpr with h | ⟨J, levelPowerOperator, hIndexJ, hJBound12, hLevelPow, hJProp4, hl⟩
  · exact .inl (small_mono31 h (by exact_mod_cast hXPowLe))
  right
  have hXLeScale : X ≤ hFixQ n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, hLevelLower, hLevelUpper, hLevelCondition, ⟨Λ⟩⟩ := scaleChain (hFixQ n c2 X) levelPowerOperator (hTwoLeX2.trans hXLeScale) hLevelPow
    (hJProp4.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (hTwoLeX2.trans hXLeScale)
  replace hc := fun N => hc X hTwoLeX2 _ N le_rfl
  beta_reduce at h7
  generalize hFixQ n c2 X ^ hPowerLower = Y at hLevelUpper Λ h7
  generalize hFixQ n c2 X ^ polyBound = b at h7 hc
  obtain ⟨w, hw, G, hG2, O, hd', ok, hto, sep, hSpec, hex, hB⟩ := hl m₀ l Y Λ lp hLevelCondition (by omega)
  obtain ⟨M, M0, hM1, hM⟩ := hQ.2 l Y Λ lp (by omega) (by omega)
  obtain ⟨v', hM⟩ := hM w (cartan_of_mem_span C hcLe2 (fun σ u m => isActiveSlot σ _ u U N₀ v m hUniform12 hpr) hw)
  replace hM1 : M ≤ 2 ^ b := hM1.trans (Nat.pow_le_pow_right two_pos
    ((Nat.pow_le_pow_left (show P + Y ≤ hFixQ n c2 X + Y by omega) c₁).trans (by omega)))
  obtain ⟨B, hBc, sat, hB⟩ := hB v'
  obtain ⟨hx, fd, hN⟩ := hH L I T ξ _ X Z hG2 N m₀ l Y Λ G hd'.mod hTwoLeX2 ok
  have hF := hc _ (hN.trans ((Nat.mul_le_mul (Nat.le_add_right X b) (Nat.pow_le_pow_left (show Y ≤ X + b by omega) 2)).trans_eq
    (pow_succ' _ 2).symm))
  have hFinrankPos : 0 < Module.finrank (baseKernel T) (G.K T ξ) := Module.finrank_pos
  have hAddPowPos : 0 < (X + b) ^ (hSub + 1) := pow_pos (by omega) _
  have hAddLePow : X + b ≤ (X + b) ^ (hSub + 1) := Nat.le_self_pow (by omega) _
  have hAddPowLe : (X + Y) ^ hSub ≤ (X + b) ^ (hSub + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (baseKernel T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have hSubsetAdjoin := IntermediateField.subset_adjoin (baseKernel T) (E := L)
  obtain ⟨ψ, hPsiAux, hψ, hPsiBound⟩ := hPrimary L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (hSub + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
    (le_antisymm (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ((⟨i, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
        exacts [(un _ 1 _).1 (hSubsetAdjoin _ ⟨.inl i, rfl⟩), (un _ Y _).1 (hSubsetAdjoin _ ⟨.inr (false, a), rfl⟩), (un _ Y _).1 (hSubsetAdjoin _ ⟨.inr (true, a), rfl⟩)]))
      (IntermediateField.adjoin_le_iff.2 (by
        rintro _ ⟨i | ⟨_ | _, a⟩, rfl⟩
        exacts [(un _ 1 _).2 (hSubsetAdjoin _ (.inl (.inl ⟨i, rfl⟩))), (un _ Y _).2 (hSubsetAdjoin _ (.inl (.inr ⟨a, rfl⟩))), (un _ Y _).2 (hSubsetAdjoin _ (.inr ⟨a, rfl⟩))])))
    rfl (le_trans (by
      have := Nat.mul_le_mul_left m₀ Λ.card.1
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega) Nat.lt_two_pow_self.le)
    (by
      rintro (i | p)
      · rw [Sum.elim_inl, pow_one]
        exact (hd'.mod.hs i).mono (by omega) (pow_le_pow_right₀ one_le_two (by omega))
      · exact (hx p.1 p.2).mono hAddPowLe (pow_le_pow_right₀ one_le_two hAddPowLe)) hIndexJ hJBound12 sep hSpec sat (weighted_count_lt_power hFinrankPos hAddPowPos hBc)
  clear hc hAddLePow hAddPowLe
  have hPsiLeFinrank : indexWeight T (ψ : L) ≤ Module.finrank (baseKernel T) (G.K T ξ) := filtrationScore_le_genericInner _ ψ
  generalize Module.finrank (baseKernel T) (G.K T ξ) = N₁ at hF hFinrankPos hψ hPsiBound hPsiLeFinrank
  generalize (X + b) ^ (hSub + 1) = W at hF hAddPowPos hψ hPsiBound
  have hWeightSumEq : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have hWeightProductEq : N₁ * W * cubicFactor n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubicFactor; ring
  rw [hWeightSumEq] at hψ
  change diagonalEqualizer T (ψ : L) _ (2 ^ evenLinearForm n widthFactor X W N₁) at hψ
  rw [hWeightProductEq] at hPsiBound
  unfold fF2 at hF
  have hDPos : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hPsiBound hDPos
  generalize evenLinearForm n widthFactor X W N₁ = E at hF hψ
  have x0 : val hG2 (ψ : L) ≠ 0 := fun e => hPsiAux (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ hG2 ψ D E N₁ Z hd'.mod.indep hψ hPsiLeFinrank (by omega) (by omega) e))
  have hOneLeTwoPow : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := hDiscBounds m _ L _ X Z T ξ hG2 N ψ D _ hd'.mod hOneLeTwoPow hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hXDPos : 0 < X * D := Nat.mul_pos (by omega) hDPos
  have p0 : 0 < N * M := Nat.mul_pos hd'.mod.pos M0
  refine mono_of_imp_of_le (add_of_imp_of_not hW ((hW k).2.1 _ p0) (hReduction39 k (Fin m) y (y I.z) (val hG2 ψ) (X * D) (X * D * X)
    (2 ^ E * 2 ^ (X * D)) x0 (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le hOneLeTwoPow (one_le_pow₀ one_le_two)) (Nat.mul_pos hXDPos (by omega)) v2 v3) ?_)
    (fun _ h => h) ?_
  · intro subringO hp q hn
    obtain ⟨hyMem11, wz⟩ := hQ.1 subringO q
    have u : ∀ O' : ValuationSubring ℂ, O'.comap (algebraMap k ℂ) = subringO.comap (algebraMap k ℂ) →
        ∀ a : ℕ, a ∣ N * M → O'.valuation (a : ℂ) = 1 := by
      rintro O' e a ⟨b, hb⟩
      refine ((O'.valuation_le_one_iff _).2 (natCast_mem O' a)).eq_or_lt.resolve_right fun lt => hn ?_
      have : O'.valuation (algebraMap k ℂ (N * M : ℕ)) < 1 := by
        rw [map_natCast, hb, Nat.cast_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O'.valuation_le_one_iff _).2 (natCast_mem O' b))) lt
      rwa [← valuation_comap_lt_one_iff, e, valuation_comap_lt_one_iff, map_natCast] at this
    refine ⟨wz, fun O' e => ?_⟩
    have hyMemO : ∀ i, (y i : ℂ) ∈ O' := fun i => (show y i ∈ O'.comap (algebraMap k ℂ) from e ▸ hyMem11 i)
    have huApply := u O' e N (Dvd.intro _ rfl)
    obtain ⟨F, _, le, hE⟩ := exists_finite_extension2 powAct hd'.mod ok hto huApply (fun f a => rel f (a.mono pulledComponent (pow_le_pow_right₀ one_le_two pulledComponent))) _
      (hM subringO O' q hp (u subringO rfl M (Dvd.intro_left _ rfl)) e)
    refine hSubspace m n L _ X Z T ξ hG2 N I.z Q F O O' ψ _ hd'.mod hT (le (hSubsetAdjoin _ (.inl (.inl ⟨_, rfl⟩)))) (le ψ.2) hψ.1 hSpec huApply hyMemO
      fun σ h1 h2 => hPsiBound _ (hB σ h1 (hE _ (fun i => ?_) h2 fun ht => hex ht σ h1))
    simpa [intPolyEval] using (over_galois_translate hSpec σ (MvPolynomial.X i)).1
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have hLogPowProductLe : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) hLogTwoLeOne
  have a1 : (1 : ℝ) ≤ (X * D : ℕ) := Nat.one_le_cast.2 hXDPos
  have a2 : (1 : ℝ) ≤ X := Nat.one_le_cast.2 (by omega)
  have s1 := le_div_add_of_mul_le (s := (Real.log (2 ^ E * 2 ^ (X * D)) + (X * D : ℕ) * ht y) / (X * D * X : ℕ)) (h := ht y)
    (b := (E + X * D : ℕ)) a1 a2 (Nat.cast_nonneg _) (by
      rw [Nat.cast_mul (X * D) X, mul_div_cancel₀ _ (by positivity)]; linarith)
  have mulVec_eq_zero_of_det_ne_zero := log_le_of_le_two_pow2 (a := X + b) p0 (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le hM1)
  have hSumLeXPow : ((E + X * D : ℕ) : ℝ) + (X + b : ℕ) ≤ (X : ℝ) ^ c := by
    have := Nat.le_mul_of_pos_left (E + X * D) (show 0 < X by omega)
    have : E + X * D + (X + b) ≤ X ^ c := by omega
    exact_mod_cast this
  linarith
theorem classification_of_local_bounds (h2 : ExplicitModelWithGenerator) (hPrimary : ExplicitSmallValuationElement) (hST : vanishingCriterion) (hUniformHeight : Siegel2.uniformHeightOrSubspace.SmallRelationTransfer) (hSubspace : Siegel2.uniformHeightOrSubspace.valuationTransfer) (hDiscBounds : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds) (powAct : ExtendAutomorphismMatchingValuation) (theta_values_galois_transform : GaloisConjugationStatement)
    (aut : Siegel2.F.domainAutomorphismProperties) (overflow_le_bucket_capacity : F.SpecialLieStructure) (hW : WeightedTensor) (hReduction39 : ValuationDominationCountStatement) (hcLe2 : CartanTransferAlongBracket) (hCanonical : ShimuraComponentBounds.R.BoundedPointsAndRepresentations) : ShimuraComponentBounds.R.BoundedTorsionLevels := by
  intro D K ζ level18 m₀ m c₁ matrixCentralizer isActiveSlot exists_injective_family_of_distinct_fibers b1 b2 scaleChain
  have hCore16 := matrixCentralizer.hDist7.hundred_le_lam
  choose! cn hC hCoverResult using fun n (h : n < m) => small_or_valuation_bound K hCore16 hPrimary hST hSubspace hDiscBounds hW hReduction39 powAct theta_values_galois_transform aut hcLe2 isActiveSlot matrixCentralizer.seq2 m₀ m c₁ n exists_injective_family_of_distinct_fibers b1 b2 (h.le.trans b1)
    (hCanonical D K ζ level18 m n matrixCentralizer b1 (h.le.trans b1)) scaleChain
  obtain ⟨c1, hC1Pos, hR⟩ := tower_of_complexity K hCore16 hUniformHeight m b1 (le_self_add.trans matrixCentralizer.matrixCentralizer.2.1)
  obtain ⟨C, q, hC1LeC, hC⟩ : ∃ C ≤ PureShimuraBounds2.A 261 level18, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, PureShimuraBounds2.Setup6.up hC1Pos, hC⟩
  obtain ⟨C', q', h2⟩ := PureShimuraBounds2.Setup6.flipFirstBlock (i := 266) (PureShimuraBounds2.H.ofE (h2 m C _ (PureShimuraBounds2.Setup6.hundred_le_lam hCore16) (PureShimuraBounds2.Setup6.standardProductBasis b1) q))
  refine ⟨C' * (C + 1), by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore16 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore16 | apply PureShimuraBounds2.Setup6.segmentProfile hCore16 | apply PureShimuraBounds2.Setup6.scale2 hCore16 | apply PureShimuraBounds2.Setup6.toPoint2 hCore16,
    fun I x k _ y P 𝒬 hat his hz BinaryPolynomial2 hQ => ?_⟩
  obtain ⟨U, N, v, hUniform12, hpr⟩ := exists_unipotent_chart_data overflow_le_bucket_capacity (hat.2 false).1
  have h0 := ht_nonneg y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomial2 with ⟨G, Q, hG7, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, pulledComponent, DomainOrbitGeometry, mod, hUnitCancel⟩
  · right
    have hGNatAbsPos : 0 < G.natAbs := Int.natAbs_pos.2 hG7
    refine mono_of_imp_of_le ((hW k).2.1 _ hGNatAbsPos) (fun O q => ?_) ?_
    · obtain ⟨hyMem11, wz⟩ := hQ.1 O q
      have a2 : O.valuation (G : ℂ) < 1 := by
        rw [e, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (aeval_mem O hyMem11 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;>
        simpa only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg] using a2
    have s2 := log_le_of_le_two_pow2 (a := P ^ C') hGNatAbsPos (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have mulVec_eq_zero_of_det_ne_zero : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have hTwoLeX2 : 2 ≤ X := BinaryPolynomial2.trans pulledComponent
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left DomainOrbitGeometry _)
    exact_mod_cast this
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod hTwoLeX2 (up _ hC1LeC)
  rcases hCoverResult n nm L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 ⟨hTwoLeX2, mod, hUnitCancel, hat, r2 (bounded_type_map_mono (algebraMap k ℂ) his pulledComponent)⟩
    (up _ (hC n nm)) hUniform12 hpr pulledComponent r1 hQ with h | h
  · exact .inl (small_mono31 h top)
  · exact .inr (mono_of_imp_of_le h (fun _ h => h) (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 pulledComponent)) top))
theorem combine_classification_and_both_cases (hW : WeightedTensor) (cls : ShimuraComponentBounds.R.BoundedTorsionLevels) (s1 : ShimuraComponentBounds.R.BoundedBranch true) (s2 : ShimuraComponentBounds.R.BoundedBranch false) : ShimuraComponentBounds.R.SpecialRowScheduleBound := by
  intro S D ζ level18 m₀ matrixCentralizer isActiveSlot exists_injective_family_of_distinct_fibers scaleChain
  have hCore16 := matrixCentralizer.hDist7.hundred_le_lam
  choose m c mul_le_shifted_ack_pow qc sp using fun t => (show ShimuraComponentBounds.R.BoundedBranch t by cases t; exacts [s2, s1]) D _ ζ matrixCentralizer.seq2 m₀ level18 matrixCentralizer.matrixCentralizer exists_injective_family_of_distinct_fibers
  choose e expMap he using fun t => PureShimuraBounds2.Setup6.flipFirstBlock (i := 329) (cls D _ ζ _ m₀ (m t) (c t) (matrixCentralizer.up (PureShimuraBounds2.Setup6.standardProductBasis le_rfl)) isActiveSlot (PureShimuraBounds2.Setup6.standardProductBasis exists_injective_family_of_distinct_fibers) (mul_le_shifted_ack_pow t) (qc t) (PureShimuraBounds2.Setup6.relativeMass scaleChain))
  choose d quadratic_limit_of_bounded_defect hd using fun t => GrowthBounds.PolyBoundedBy.ex <| ((GrowthBounds.PolyBoundedBy.id2.pow (c t)).add (GrowthBounds.PolyBoundedBy.const 1)).add
    (((GrowthBounds.PolyBoundedBy.id2.pow (c t)).pow 2).mul ((((GrowthBounds.PolyBoundedBy.id2.pow (c t)).pow 3).mul GrowthBounds.PolyBoundedBy.id2).pow (e t)))
  replace quadratic_limit_of_bounded_defect : ∀ t, d t ≤ PureShimuraBounds2.A 340 level18 := fun t => by
    rw [quadratic_limit_of_bounded_defect]
    have := qc t
    have := expMap t
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore16 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore16 | apply PureShimuraBounds2.Setup6.segmentProfile hCore16 | apply PureShimuraBounds2.Setup6.scale2 hCore16 | apply max_le
  refine ⟨4 * (d false + d true) + 1, by
    have := quadratic_limit_of_bounded_defect true
    have := quadratic_limit_of_bounded_defect false
    exact by repeat' first | exact PureShimuraBounds2.Setup6.standardProductBasis ‹_› | exact PureShimuraBounds2.Setup6.up ‹_› | exact PureShimuraBounds2.Setup6.constantLift hCore16 (by decide) | with_reducible first | apply PureShimuraBounds2.Setup6.ad hCore16 | apply PureShimuraBounds2.Setup6.segmentProfile hCore16 | apply PureShimuraBounds2.Setup6.scale2 hCore16 | apply PureShimuraBounds2.Setup6.toPoint2 hCore16,
    fun A hA y y' k _ ξ pt hy' => or_iff_not_imp_left.2 fun hNotLeft => ?_⟩
  have hXiProp := ht_nonneg ξ
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two hA 3
    nlinarith⟩
  have BinaryPolynomial2 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key : ∀ t : Bool, LaurentPoly k (fun O => (errorSubspace (S.C D) y O ↔ ¬ t) ∧ (t → isInertConjugate (coordinateRatio ((S.C D).θ 3 y)) (coordinateRatio ((S.C D).θ 3 y')) O ∧
      y' ∉ orbitSet (D.level2 3) {y})) (2 * (ht ξ / P) + A ^ (4 * (d false + d true))) := fun t => by
    obtain ⟨ℱ, f1, f2, hFamilyProp⟩ := sp t y y' k ξ P pt hy' BinaryPolynomial2
    have hd := hd t P BinaryPolynomial2
    have hOneLePPow : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at f2 hFamilyProp
    beta_reduce at hd
    generalize P ^ c t = Q at f1 f2 hFamilyProp hd hOneLePPow
    have u1 : P ≤ Q ^ 3 * P := Nat.le_mul_of_pos_left P (pow_pos hOneLePPow 3)
    have hQLeCubeMulP : Q ≤ Q ^ 3 * P := (Nat.le_self_pow (by omega) Q).trans (Nat.le_mul_of_pos_right _ (by omega))
    have hd' : (Q : ℝ) + 1 + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have hOneLeQ : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 hOneLePPow
    have hOneLeQSq : (1 : ℝ) ≤ Q ^ 2 := one_le_pow₀ hOneLeQ
    have hPowNonneg : (0 : ℝ) ≤ ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by positivity
    have o := (hW k).1 Place2 ℱ (fun q => q) (fun _ => Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t))
      (fun O => ∃ q ∈ ℱ, q O) (fun q hq => by
        obtain ⟨I, x, k', _, η, le, rfl, b1, b2, first_index_card_le_two_pow_T, hCondFourth, hCondLast⟩ := hFamilyProp q hq
        refine ((hW k).2.2.2 k' q _ Q le).2 first_index_card_le_two_pow_T (mono_of_imp_of_le ((he t I x k' η _ q b1 (hCondLast _ hQLeCubeMulP).1 b2 (BinaryPolynomial2.trans u1)
          (hCondLast _ hQLeCubeMulP).2).resolve_left fun h => hNotLeft (small_mono31 h ?_)) (fun _ h => h) (by gcongr))
        rw [pow_succ A]; nlinarith [top t, mul_le_mul_of_nonneg_right hOneLeQSq hPowNonneg]) fun _ _ h => h
    refine mono_of_imp_of_le (add_of_imp_of_not hW o f2 fun O _ a b => ⟨a.1, a.2, fun q hq h => b ⟨q, hq, h⟩⟩) (fun _ h => h) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have e0 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 f1)
      (show 0 ≤ (Q : ℝ) * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t) by positivity)
    have e1 : (Q : ℝ) * (Q * (Q * (ht ξ + 1) / (Q ^ 3 * P : ℕ) + ((Q ^ 3 * P : ℕ) : ℝ) ^ e t)) =
        ht ξ / P + 1 / P + Q ^ 2 * ((Q ^ 3 * P : ℕ) : ℝ) ^ e t := by
      generalize ((Q ^ 3 * P : ℕ) : ℝ) ^ e t = w
      push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    linarith [top t]
  have hFourHtDivLe : 4 * (ht ξ / P) ≤ ht ξ / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  refine mono_of_imp_of_le (add_of_imp_of_not hW (key false) (key true) fun O _ a b => ?_) (fun _ h => h) (by rw [pow_succ A]; nlinarith)
  have nb : ¬ errorSubspace (S.C D) y O := fun h => b ⟨by simpa using h, by simp⟩
  exact ⟨by simpa using nb, fun _ => Or.resolve_left a nb⟩
end MixedShimura3.R.C
