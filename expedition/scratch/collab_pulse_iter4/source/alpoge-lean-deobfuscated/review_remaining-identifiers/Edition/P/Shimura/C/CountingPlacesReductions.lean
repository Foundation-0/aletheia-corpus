/- Reading edition
Proves monotonicity and union rules for counting places, closure of the Cartan condition
under spanning, existence of unipotent chart data, and assembles these into reduction
implications.
-/

import P.Shimura.R.ReductionStepStatements
import P.PureShimura.S.SchemeClassFromZeroBound
import P.PureShimura.R.RationalSubspaceRealSpans

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.R.C
open Matrix Complex PureShimura2 PureShimura2.H PureShimura2.H.U Siegel2.FrobeniusProjectiveFiltration Siegel2.uniformHeightOrSubspace.AnalyticRigidity
open MvPolynomial (aeval eval monomial)
open Siegel2.F (embed2)
open Siegel2.uniformHeightOrSubspace (IsValuationCompatible bracket2)
open MixedShimura2.Special2 (coordinateRatio ht LaurentPoly isInertConjugate WeightedTensor ValuationDominationCountStatement)
open scoped IntermediateField

section
variable {k : IntermediateField ℚ ℂ} [NumberField k] {P P' Q : Place2} {s t : ℝ}
theorem mono_of_imp_of_le (h : LaurentPoly k P s) (h1 : ∀ O, Q O → P O) (h2 : s ≤ t) : LaurentPoly k Q t := fun S hS =>
  (h S fun v hv => (hS v hv).imp fun O a => ⟨h1 O a.1, a.2⟩).trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
theorem add_of_imp_of_not (hW : WeightedTensor) (h : LaurentPoly k P s) (h' : LaurentPoly k P' t)
    (h1 : ∀ O, (∃ p : ℕ, p.Prime ∧ O.valuation (p : ℂ) < 1) → Q O → ¬ P O → P' O) : LaurentPoly k Q (s + t) := by
  simpa using (hW k).1 Bool Finset.univ (fun b => cond b P P') (fun b => cond b s t) Q
    (fun b _ => by cases b; exacts [h', h]) fun O r q => by
      by_cases p : P O
      exacts [⟨true, Finset.mem_univ _, p⟩, ⟨false, Finset.mem_univ _, h1 O r q p⟩]
theorem ht_nonneg {κ : Type} [Fintype κ] (y : κ → k) : 0 ≤ ht y :=
  div_nonneg (Finset.sum_nonneg fun i _ => by rw [Height.logHeight₁_eq_logHeight]; exact Height.logHeight_nonneg _)
    (Nat.cast_nonneg _)
end
variable {D : Datum2} (C : D.ThetaFamilyData) {ζ : ℂ}

theorem cartan_of_mem_span (hcLe2 : CartanTransferAlongBracket) {y v w} (h : eligible C y v) (hw : w ∈ smallCols D y v) : eligible C y w := by
  induction hw using Submodule.span_induction with
  | mem w h' => exact hcLe2 D C y v w h h'
  | zero => intro σ u _ M _ i j; simp
  | add a b _ _ ha hb =>
    intro σ u m M M0 i j
    rw [show u M * (a + b) - (a + b) * u M = (u M * a - a * u M) + (u M * b - b * u M) by noncomm_ring]
    exact dvd_add (ha σ u m M M0 i j) (hb σ u m M M0 i j)
  | smul c a _ ha =>
    intro σ u m M M0 i j
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
    exact (ha σ u m M M0 i j).mul_left c
theorem exists_unipotent_chart_data (overflow_le_bucket_capacity : F.SpecialLieStructure) {y} (h : y ∈ D.X) : ∃ U N v, IsSubalgebraAdmissible D U y ∧ D.IsCellProjection U N v := by
  have a := (overflow_le_bucket_capacity D ⊤ y ⟨h, fun _ _ _ _ => trivial, fun x _ => by
    generalize ad D.L ℝ y *ᵥ countable_algebraicClosure_rat x = a
    rw [pi_eq_sum_univ' a]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, ?_⟩)
    ext j
    by_cases e : j = i <;> simp [countable_algebraicClosure_rat, Pi.single_apply, e]⟩).2.2.2.2.1
  obtain ⟨⟨N, d⟩, e, -⟩ := overflow_le_bucket_capacity D _ y (PureShimura2.L.compatible_of_admissible a)
  obtain ⟨v, p⟩ := (e N).1 d
  exact ⟨_, N, v, ⟨a, a.2.1⟩, p⟩

theorem exists_exponent_small_or_laurentPoly_of_valuationSeparated (hPrimary : AuxiliaryElementExists) (hST : vanishingCriterion) (hSubspace : Siegel2.uniformHeightOrSubspace.valuationTransfer) (hDiscBounds : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds) (hW : WeightedTensor) (hReduction39 : ValuationDominationCountStatement) (powAct : ExtendAutomorphismMatchingValuation) (hH : GeneratedFieldDegreeBound) (hcLe2 : CartanTransferAlongBracket)
    (hCanonical : CanonicalHeights2) (isActiveSlot : PowerValuesCommuteWithCells C)
    (z : zFamily C ζ) (m₀ m c₁ n : ℕ) (exists_scheme_bound_of_orthogonality : kernelLevelBound C) (scaleChain : HasSmallPrimeLevelStructure C ζ m₀) : ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : BoundedIndexData C m) x (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (P X Z : ℕ) (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integralClosureSubring T →+* ℂ)
    (N : ℕ) U (N₀ : ℕ) v (𝒬 : Place2), GaussianFiltrationData I ζ x (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z →
    IsSubalgebraAdmissible D U (x false) → D.IsCellProjection U N₀ v → P ≤ X →
    (∀ f : MvPolynomial (Fin m) ℤ, HasPermutationExpansion f X (2 ^ X) → aeval (fun i => (y i : ℂ)) f = 0 → aeval ξ f = 0) →
    isValuationSeparated I ζ m₀ c₁ P x y 𝒬 → Small2 D (x false) (X ^ c) ∨ LaurentPoly k 𝒬 (ht y / X + X ^ c) := by
  classical
  obtain ⟨c2, hCanonical⟩ := hCanonical D C ζ z m n exists_scheme_bound_of_orthogonality
  obtain ⟨cHeight, hH⟩ := hH D C ζ z m n exists_scheme_bound_of_orthogonality
  obtain ⟨cAX, hPrimary⟩ := hPrimary n
  obtain ⟨scaleExponent, scaleChain⟩ := scaleChain
  obtain ⟨growthExponent, h7⟩ := (((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.add (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.pow scaleExponent)).pow c₁).add (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.pow scaleExponent)).add
    ((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const m).add ((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const 2).mul ((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const m₀).mul (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.pow scaleExponent))))
  obtain ⟨c, hc⟩ := combinedCost_le_pow n c2 (cHeight + 1) 3 cAX growthExponent
  refine ⟨c, fun L _ _ _ I x k _ y P X Z T ξ ev N U N₀ v 𝒬 hd hCond hUniform12 hpr pulledComponent rel hQ => ?_⟩
  have hTwoLeX2 := hd.two
  have hXPowLe : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X hTwoLeX2 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases hCanonical L I x _ X Z T ξ ev N U N₀ v (degreeBound23 n c2 X) hd (hXPowLe.trans hCond) hUniform12 hpr with h | ⟨J, levelPowerOperator, hIndexJ, hJBound12, hLevelPow, hJProp4, hl⟩
  · exact .inl (small_mono31 h (by exact_mod_cast hXPowLe))
  right
  have hXLeScale : X ≤ hFixQ n c2 X := Nat.le_add_left _ _
  obtain ⟨l, lp, hLevelLower, hLevelUpper, hLevelCondition, ⟨Λ⟩⟩ := scaleChain (hFixQ n c2 X) levelPowerOperator (hTwoLeX2.trans hXLeScale) hLevelPow
    (hJProp4.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  replace h7 := h7 _ (hTwoLeX2.trans hXLeScale)
  replace hc := fun N => hc X hTwoLeX2 _ N le_rfl
  beta_reduce at h7
  generalize hFixQ n c2 X ^ scaleExponent = Y at hLevelUpper Λ h7
  generalize hFixQ n c2 X ^ growthExponent = b at h7 hc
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
  have hAddPowPos : 0 < (X + b) ^ (cHeight + 1) := pow_pos (by omega) _
  have hAddLePow : X + b ≤ (X + b) ^ (cHeight + 1) := Nat.le_self_pow (by omega) _
  have hAddPowLe : (X + Y) ^ cHeight ≤ (X + b) ^ (cHeight + 1) :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
  have un : ∀ (E : IntermediateField (baseKernel T) L) (j : ℕ) a, (N : L) ^ j * a ∈ E ↔ a ∈ E := fun E j a => ⟨fun h => by
    have := mul_mem (inv_mem (pow_mem (natCast_mem E N) j)) h
    rwa [inv_mul_cancel_left₀ (pow_ne_zero j (Nat.cast_ne_zero.2 hd'.mod.pos.ne'))] at this, mul_mem (pow_mem (natCast_mem E N) j)⟩
  have hSubsetAdjoin := IntermediateField.subset_adjoin (baseKernel T) (E := L)
  obtain ⟨ψ, hPsiAux, hψ, hPsiBound⟩ := hPrimary L T hd'.mod.basis (Fin m ⊕ Bool × Λ.A)
    (Sum.elim (fun i => N ^ 1 * ξ i) fun p => N ^ Y * G.U p.1 p.2) ((X + b) ^ (cHeight + 1)) (X ^ c2) _ _ _ J O (G.K T ξ) B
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
  generalize (X + b) ^ (cHeight + 1) = W at hF hAddPowPos hψ hPsiBound
  have hWeightSumEq : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have hWeightProductEq : N₁ * W * cubicFactor n X = X * ((n + 3) * (N₁ * W)) * X := by unfold cubicFactor; ring
  rw [hWeightSumEq] at hψ
  change diagonalEqualizer T (ψ : L) _ (2 ^ evenLinearForm n cAX X W N₁) at hψ
  rw [hWeightProductEq] at hPsiBound
  unfold fF2 at hF
  have hDPos : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ hPsiBound hDPos
  generalize evenLinearForm n cAX X W N₁ = E at hF hψ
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

theorem final_assembly4 (h2 : ModelWithNormalizedGenerator) (hPrimary : AuxiliaryElementExists) (hST : vanishingCriterion) (hUniformHeight : Siegel2.uniformHeightOrSubspace.BoundedSeminormKernelGenerators) (hSubspace : Siegel2.uniformHeightOrSubspace.valuationTransfer) (hDiscBounds : Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds) (powAct : ExtendAutomorphismMatchingValuation) (hH : GeneratedFieldDegreeBound)
    (overflow_le_bucket_capacity : F.SpecialLieStructure) : AuxReduction := by
  intro hW hReduction39 hcLe2 hCanonical D K ζ z m₀ m c₁ exists_scheme_bound_of_orthogonality scaleChain isActiveSlot
  choose cn hCoverResult using fun n => exists_exponent_small_or_laurentPoly_of_valuationSeparated K hPrimary hST hSubspace hDiscBounds hW hReduction39 powAct hH hcLe2 hCanonical isActiveSlot z m₀ m c₁ n exists_scheme_bound_of_orthogonality scaleChain
  obtain ⟨c1, hR⟩ := relation_transfer K hUniformHeight m
  obtain ⟨C, hBaseLeC, hC⟩ : ∃ C, c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨c1 + ∑ n ∈ Finset.range m, cn n, Nat.le_add_right _ _,
    fun n hn => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hn)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨C', h2⟩ := h2 m C
  refine ⟨C' * (C + 1), fun I x k _ y P 𝒬 hat his hz BinaryPolynomial2 hQ => ?_⟩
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
  obtain ⟨r1, r2⟩ := hR _ L _ X _ T ξ ev N' I mod hTwoLeX2 (up _ hBaseLeC)
  rcases hCoverResult n L I x k y P X (X ^ C) T ξ ev N' U N v 𝒬 ⟨hTwoLeX2, mod, hUnitCancel, hat, r2 (bounded_type_map_mono (algebraMap k ℂ) his pulledComponent)⟩
    (up _ (hC n nm)) hUniform12 hpr pulledComponent r1 hQ with h | h
  · exact .inl (small_mono31 h top)
  · exact .inr (mono_of_imp_of_le h (fun _ h => h) (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 pulledComponent)) top))

theorem height_gap_alternative_of_bounds : MainStepReduction2 := by
  intro hW cls s1 s2 S isActiveSlot scaleChain exists_scheme_bound_of_orthogonality D
  obtain ⟨ζ, m₀, z, scaleChain⟩ := scaleChain D
  choose m c sp using fun t => (show ResidueSubspaceFamily t by cases t; exacts [s2, s1]) D _ ζ z m₀
  choose e he using fun t => cls D _ ζ z m₀ (m t) (c t) (exists_scheme_bound_of_orthogonality D) scaleChain (isActiveSlot D)
  choose d hd using fun t => ((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.pow (c t)).add (Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.const 1)).add
    (((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.pow (c t)).pow 2).mul ((((Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2.pow (c t)).pow 3).mul Siegel2.uniformHeightOrSubspace.AnalyticRigidity.encodedChartWitness.id2).pow (e t)))
  refine ⟨4 * (d false + d true) + 1, fun A hA y y' k _ ξ pt hy' => or_iff_not_imp_left.2 fun hNotLeft => ?_⟩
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
        obtain ⟨I, x, k', _, η, le, rfl, hCondFst, hCondSnd, hCondThird, hCondFourth, hCondLast⟩ := hFamilyProp q hq
        refine ((hW k).2.2.2 k' q _ Q le).2 hCondThird (mono_of_imp_of_le ((he t I x k' η _ q hCondFst (hCondLast _ hQLeCubeMulP).1 hCondSnd (BinaryPolynomial2.trans u1)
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
