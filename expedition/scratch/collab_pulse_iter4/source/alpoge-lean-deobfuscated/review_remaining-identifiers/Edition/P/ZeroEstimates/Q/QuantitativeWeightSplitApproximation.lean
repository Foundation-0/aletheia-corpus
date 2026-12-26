/- Reading edition
Proves a quantitative splitting bound for Galois number fields decomposing a bounded
measurable profile into two complementary prime-weighted support terms up to an
inverse-square scale error.
-/

module
public import P.ZeroEstimates.D.DepthOnePlateauApproximation
public import P.ZeroEstimates.U.UniformResidueWitnesses
public import P.ZeroEstimates.S.SingleLayerAndSmallIndexCones
public import P.ZeroEstimates.U.UnipotentFibreInterpolationApproximation
public import P.ZeroEstimates.S.ScaleHierarchyDenominatorErrorBound
public import P.ZeroEstimates.E.ErrorNumeratorScaleHierarchyBound
public import P.ZeroEstimates.P.ParameterHierarchyPrimeBounds
public import P.ZeroEstimates.R.ReductionAtPrimeProperties
public import P.ZeroEstimates.S.ScaledIntegerStepApproximation
public import P.ZeroEstimates.T.TranslationFiberNormEstimate
public import P.ZeroEstimates.E.ExpansionFiberReductionAtIntegerPoints
public import P.ZeroEstimates.Q.QuantitativeLogarithmicErrorBounds
public import P.ZeroEstimates.S.ShearMatrixExpansionAndHeightBudget
public import P.ZeroEstimates.A.AffineShiftModularApproximation
public import P.ZeroEstimates.S.SupportFiltrationDegreeAndUnipotentBounds
public import P.ZeroEstimates.F.FiniteBasicGenericFiber
public import P.Auxiliary.S.SupportFiltrationGenericFiberEstimates
public import P.ZeroEstimates.P.ProportionalPairsAndIntegerMatrixData
public import P.Auxiliary.F.FiltrationTruncationAndDiscretizationPart3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

set_option maxHeartbeats 800000 in
theorem exists_uniform_split_support_approx (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] :
    ∃ c : ℕ, ∀ (w : Setup2 L) (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (S G xVal2 l B e R₀ : ℝ) (k q₀ q' Q : ℕ)
    [NeZero q₀] [NeZero q'] (f : ℝ → ℝ≥0) (X : SampleDomain → ResidueVector w.D q₀) (Y : SampleDomain → ResidueVector w.D q') (y : w.W.M.F)
    (f₀ : Nat.Primes → ℝ),
    w.GrowthScale ω S G → w.supportedSet ≤ xVal2 → 2 ≤ xVal2 → xVal2 ^ c ≤ S → Real.log S ≤ xVal2 → (∀ P ∈ ω.S, Real.log P ≤ xVal2) →
    S ^ 60 ≤ l → l ^ 2 ≤ G →
    Measurable f → (∀ μ, (f μ : ℝ) ≤ l) → (∀ μ, 0 ≤ μ → (f μ : ℝ) ≤ μ) → (∀ μ, f μ ≠ 0 → μ ∈ Set.Icc 1 (2 * l)) →
    (∀ P ∈ ω.S, l ^ 2 ≤ P) → 3 ≤ k → (k : ℝ) ≤ xVal2 ^ 2 → 1 ≤ Q → Real.log Q ≤ S ^ (1 / 4 : ℝ) →
    B ≤ l * S → e ≤ 2 * S ^ (-(1 / 2) : ℝ) →
    Uniform2 (pair2 X Y) → w.IsRat y R₀ B → R₀ ≤ 100 * xVal2 ^ 2 → (∀ P, 0 ≤ f₀ P) → ∑ P ∈ ω.S, ω.w P * f₀ P ≤ e →
    (∀ P ∈ ω.S, ∀ E : SampleDomain → ZMod ((P : ℕ) ^ 1), w.nearResidues P 1 (tau2 S) E (w.galoisIntegerLift β X) →
      dist (w.reduce2 P y) (w.toBase5.digitPartition P (fun μ => f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E)) ≤ f₀ P) →
    (∀ P ∈ ω.S, ∃ E E₀ : SampleDomain → ZMod ((P : ℕ) ^ 1), Uniform2 (pair2 E E₀) ∧
      ∀ v : ℕ, v < k → w.nearResidues P 1 (tau2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
        (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => -(v : 𝓞 L) * w.galoisIntegerLift β Y o))) →
    ∃ (u : w.W.M.F) (g : Nat.Primes → ℝ),
      w.IsRat u (S ^ 7)
        (B + Real.log Q * (2 * (∫ μ, (reduceProfile k f μ : ℝ)) / l - (∫ μ, (f μ : ℝ)) / l) + l * xVal2 ^ c) ∧
      (∀ P, 0 ≤ g P) ∧ ∑ P ∈ ω.S, ω.w P * g P ≤ e + 7 / S ∧
      ω.ForMostGoodPrimes (S ^ 9)⁻¹ fun P => ∀ E E₀ : SampleDomain → ZMod ((P : ℕ) ^ 1), Uniform2 (pair2 E E₀) →
        (∀ v : ℕ, v < k → w.nearResidues P 1 (tau2 S) (fun o => E o - ((Q + v : ℕ) : ZMod ((P : ℕ) ^ 1)) * E₀ o)
          (w.galoisIntegerLift β (w.shiftByIntegralVector β X fun o => -(v : 𝓞 L) * w.galoisIntegerLift β Y o))) →
        dist (w.reduce2 P u) (w.toBase5.digitPartition P (fun μ => reduceProfile k f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E) ⊞₂
          w.toBase5.digitPartition P (fun μ => (f μ - reduceProfile k f μ) / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E₀)) ≤ g P + (S ^ 2)⁻¹ := by
  refine ⟨42, ?_⟩
  intro w ω β S G xVal2 l B e R₀ k q₀ q' Q _ _ f X Y y f₀ hreg hcLarge hL2 hLc hLogSLe hLogP hLogSixMulNonneg hLogTwo hfm hfl hfμ hPairingSubLeft hPl
    hThreeLeK hkLeLSq hPrimeParameterBound hLogQBound6 hB he hXY hy hR₀ hf₀ hRatProp hRatBound hSplit17
  have hScaleRegular : ZeroEstimates.GrowthScale ω S G := hreg.1
  have hω : w.Support2 ω := hreg.2.1
  have hS : 100 ≤ S := hScaleRegular.1
  have hSPowLeG : S ^ 50 ≤ G := hScaleRegular.2.1
  have hΛ : G ^ 1000 ≤ ω.Λ := hScaleRegular.2.2.2
  have hBasePowLeS : w.supportedSet ^ 10 ≤ S := hreg.2.2
  have hCPowLeS : xVal2 ^ 40 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hLc
  have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.one_le_card_index
  have hdc : (Fintype.card w.D : ℝ) ≤ w.supportedSet := w.card_index_le_scale
  have hSNonempty : ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := ω.weightSum3
    rw [h, Finset.sum_empty] at this
    exact zero_ne_one this
  obtain ⟨P₀, hP₀⟩ := hSNonempty
  have hOneLeL : 1 ≤ l := le_trans (one_le_pow₀ (by linarith)) hLogSixMulNonneg
  have hLPos : 0 < l := by linarith
  have hLogLLeC : Real.log l ≤ xVal2 := by
    have h1 := hPl P₀ hP₀
    have h2 := hLogP P₀ hP₀
    have h3 : l ≤ (P₀ : ℝ) := by nlinarith
    have := Real.log_le_log hLPos h3
    linarith
  have hOneLeK : 1 ≤ k := by omega
  have hThreeLeKReal : (3 : ℝ) ≤ k := by exact_mod_cast hThreeLeK
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hPrimeParameterBound
  obtain ⟨z, N, hZSpec, hzint, hN, hNAux, hDV, hZAux⟩ := exists_integer_step_approx_smul_of_rat w hy hOneLeL
  set R : ℕ := N + 1 with hRDef
  have hGraded : LocalModels.IsIntegerStep z R := by
    refine ⟨hzint.1, ?_, ?_⟩
    · apply top_unique
      rw [← hzint.2.1]
      exact z.anti (by simp only [hRDef]; push_cast; linarith)
    · apply le_antisymm _ bot_le
      rw [← hzint.2.2]
      exact z.anti (by simp only [hRDef]; push_cast; linarith)
  have hR1 : (1 : ℝ) ≤ R := by simp [hRDef]
  have hRUpper : (R : ℝ) ≤ 100 * l * xVal2 ^ 2 + 4 := by
    have : (R : ℝ) = N + 1 := by simp [hRDef]
    nlinarith
  choose g hXAction hYBound4 using fun v : Fin k => exists_renaming_shift (w.galoisConjugateBasis β) hXY ((v : ℕ) : 𝓞 L)
  have hfin : ∀ v, w.isFiniteBasic (g v • z) := fun v => by
    rw [EquivariantModel.smul_eq_actOn]; exact w.isFiniteBasic_modularAction _ hZSpec
  have hint : ∀ v, LocalModels.IsIntegerStep (g v • z) R := fun v => by
    rw [EquivariantModel.smul_eq_actOn]; exact AuxiliaryTheory.GrowthScaleModels.FiltrationApproximation.isIntegerStep_modularAction hGraded _
  obtain ⟨E, hEZEqSmul, hTowerLe, hBounds, hH⟩ : ∃ E : w.ExpansionData k, (∀ v, E.z v = g v • z) ∧
      (∀ v, E.mappedLift v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) ∧ (∀ v, E.R v = R) ∧ E.H = k :=
    ⟨GenericFiberBounds.unipotentExpansionData w hOneLeK (fun v => g v • z) R hfin hint, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  have hTotalRadius : (E.degree2 : ℝ) = k * R := by
    simp [LocalModels.Data2.degree2, hBounds]
  have hDz : ∀ v, w.integratedScore (E.z v) = w.integratedScore z := fun v => by
    rw [hEZEqSmul, EquivariantModel.smul_eq_actOn, w.height_modularAction _ hZSpec]
  set B' : ℝ := max B 0 with hBPrimeDef
  have hMaxBNonneg : 0 ≤ B' := le_max_right _ _
  have hBB' : B ≤ B' := le_max_left _ _
  have hMaxBLe : B' ≤ l * S := max_le hB (by positivity)
  set M₀ : ℝ := 2000 * ((k : ℝ) * R + 1) ^ 2 * ((k : ℝ) * (l * B') + ((k : ℝ) * R + 1) ^ 2 *
    (Real.log (2 * (k : ℝ) * ((k : ℝ) * R + 1)) + Real.log Q + Real.log k)) with hM5
  have hLogKNonneg : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith)
  have hLogQNonneg : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg hQR
  have hnb : w.nodeHeightBudget w.supportedSet E (Q + k) ≤ w.supportedSet / 1000 * M₀ :=
    GenericFiberBounds.expansion_bound_unipotent w E hOneLeK hPrimeParameterBound hTotalRadius hH hDz (hDV.trans (mul_le_mul_of_nonneg_left hBB' hLPos.le))
      (mul_nonneg hLPos.le hMaxBNonneg) (by linarith)
  have hPrimeEstimate2 := forMostGoodPrimes_expansion_values_close w ω hω E Q hnb
  have hErrorBound : ((k : ℝ) + 1) * ((Fintype.card w.D : ℝ) * (4 * ((E.degree2 : ℝ) + 1) * (w.supportedSet / 1000 * M₀)) / ω.Λ) ≤
      (S ^ 9)⁻¹ := by
    rw [hTotalRadius]
    exact LogarithmicErrorBounds.scaled_log_error_le_inv_pow_nine hS hSPowLeG hΛ hCPowLeS hL2 (by linarith) hkLeLSq hR1 hRUpper hOneLeL hLogTwo hMaxBLe hQR hLogQBound6
      (by linarith) hdc hBasePowLeS
  have hInvSLeHalf : (S ^ 9)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (100 : ℝ) ≤ S ^ 9 := le_trans hS (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hf₀ P)) hRatProp
  obtain ⟨P₁, hP₁, hP1Good, hWeightedAverage⟩ := PrimeWeights2.ForMostGoodPrimes.exists_good_prime_weight_le ω hPrimeEstimate2 (by linarith) f₀ hf₀ hRatProp
  have hF0Le : f₀ P₁ ≤ 2 * e := by
    refine le_trans hWeightedAverage ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hX : Loc X := (nondegenerate_pair_iff.1 hXY).1.1
  have hY : Loc Y := (nondegenerate_pair_iff.1 hXY).2.1.1
  have hPrimeProps : ∀ P ∈ ω.S, (k : ℝ) ≤ (P : ℕ) ∧ 2 * l < (P : ℕ) ∧
      4 * k * l * √(Real.log (P : ℕ)) / (P : ℕ) ≤ 1 ∧ 4 / l ≤ (S ^ 2)⁻¹ ∧ 100 * xVal2 ^ 2 + 6 ≤ S ^ 7 :=
    fun P hP => scale_hierarchy_prime_bounds hS hL2 hCPowLeS hLogSixMulNonneg (hPl P hP) (hLogP P hP) hThreeLeKReal hkLeLSq
  obtain ⟨hFiniteBasic, hBasicSpec, hBasicAux⟩ := GenericFiberBounds.genericFiber_props_unipotent w E hTowerLe hPrimeParameterBound
  have hTotalRadiusBound : IsBoundedBy (E.eval2 ((Q : L), 1)) E.degree2 := ZeroEstimates.bounded_of_integerStep2 hBasicSpec
  have hFirstMomentEq : ∀ v, (E.z v).mean2 = z.mean2 := fun v => by
    rw [hEZEqSmul, EquivariantModel.smul_eq_actOn, EquivariantModel.degree_actOn]
  have hAbsFirstMomentLe : |(E.eval2 ((Q : L), 1)).mean2| ≤ 2 * k := by
    rw [hBasicAux, Finset.sum_congr rfl (fun v _ => hFirstMomentEq v),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul, Nat.abs_cast]
    rw [mul_comm 2]
    exact mul_le_mul_of_nonneg_left hNAux (Nat.cast_nonneg _)
  have hScaledIsRat := Ext.IsRat.smul (Ext.IsRat.center2 hFiniteBasic hTotalRadiusBound) (((k : ℝ≥0) * l.toNNReal)⁻¹)
  rw [← Filtration2.truncation_smul] at hScaledIsRat
  have hc : ((((k : ℝ≥0) * l.toNNReal)⁻¹ : ℝ≥0) : ℝ) = 1 / ((k : ℝ) * l) := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal _ hLPos.le, one_div]
  rw [hc] at hScaledIsRat
  have hKLPos : (0 : ℝ) < k * l := by positivity
  obtain ⟨E₁, E₂, hELe, hESecond⟩ := hSplit17 P₁ hP₁
  have hFirstPrimeMem : P₁ ∈ w.SubFamily := hω hP₁
  have hsz₁ := hPrimeProps P₁ hP₁
  have hActionX : ∀ v : Fin k, rename2 (g v) X = w.shiftByIntegralVector β X fun o => -((v : ℕ) : 𝓞 L) * w.galoisIntegerLift β Y o := hXAction
  have hFirstReductionSpec : ∀ E' : LocalModels.Data2 (w.A.res P₁).M k, E.IsReduction (w.primePoint P₁ hFirstPrimeMem) E' →
      dist (w.reduce2 P₁ ((E.h w.W.mass).eval2 (((Q : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).eval2 (((Q : ℤ) : algClosureZMod P₁), ((1 : ℤ) : algClosureZMod P₁))) ≤ 1 ∧
      ∀ v : Fin k, dist (w.reduce2 P₁ ((E.h w.W.mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
          ((E'.h (w.A.res P₁).mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : algClosureZMod P₁), ((1 : ℤ) : algClosureZMod P₁))) ≤ 1 :=
    by
      intro E' hRenamed
      obtain ⟨h1, h2⟩ := hP1Good hFirstPrimeMem E' hRenamed
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
  have hy₁ : ∀ E : SampleDomain → ZMod ((P₁ : ℕ) ^ 1), w.nearResidues P₁ 1 (tau2 S) E (w.galoisIntegerLift β X) →
      dist (w.reduce2 P₁ y) (w.toBase5.digitPartition P₁ (fun μ => f μ / l.toNNReal) (slotCompression (P₁ : ℕ) 0 ∘ E)) ≤ f₀ P₁ := hRatBound P₁ hP₁
  have hKLeFirstPrime : k ≤ (P₁ : ℕ) := by exact_mod_cast hsz₁.1
  have hp₁ := (generic_fiber_dist_sq_le_integral_bound w hFirstPrimeMem hThreeLeK hKLeFirstPrime hfm hOneLeL hfl hfμ hPairingSubLeft hsz₁.2.1 hsz₁.2.2.1 hX hY
    (hf₀ P₁) hy₁ hZAux g hActionX E hEZEqSmul hTowerLe hBounds hPrimeParameterBound hFirstReductionSpec hELe hESecond).2
  simp only [Int.cast_natCast, Int.cast_neg, Int.cast_one] at hp₁
  have hDataEstimate := w.growthBound4.nodeBound E hOneLeK (by omega : 1 ≤ R) hPrimeParameterBound hBounds hH hTowerLe
  have hSumDzLe : ∑ v, w.integratedScore (E.z v) ≤ k * (l * B) := by
    rw [Finset.sum_congr rfl (fun v _ => hDz v), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hDV (by positivity)
  have ha : f₀ P₁ ≤ 4 * S ^ (-(1 / 2) : ℝ) := by linarith
  have hCombinedEstimate := LogarithmicErrorBounds.log_ratio_le_scale_mul_pow_forty_two hS hL2 hLc hLogSixMulNonneg hLogLLeC (hf₀ P₁) ha hLogQNonneg hLogQBound6 hThreeLeKReal hkLeLSq hR1 hRUpper hOneLeCardD hdc hcLarge
  rw [div_le_iff₀ hKLPos] at hCombinedEstimate
  refine ⟨_, f₀, hScaledIsRat.mono ?_ ?_, hf₀, ?_, PrimeWeights2.ForMostGoodPrimes.mono ω hPrimeEstimate2 hErrorBound fun P hP hPrimeSpec E₁ E₂ hE hReductionSpec => ?_⟩
  · rw [hTotalRadius, div_mul_eq_mul_div, one_mul, div_le_iff₀ hKLPos]
    have h1 : (k : ℝ) * R + |(E.eval2 ((Q : L), 1)).mean2| ≤ k * (100 * l * xVal2 ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left hRUpper (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
      linarith
    have h2 : (k : ℝ) * (100 * l * xVal2 ^ 2 + 6) ≤ k * l * (100 * xVal2 ^ 2 + 6) := by
      have := mul_le_mul_of_nonneg_left hOneLeL (by positivity : (0 : ℝ) ≤ 6 * k)
      linarith
    have h3 : (k : ℝ) * l * (100 * xVal2 ^ 2 + 6) ≤ k * l * S ^ 7 :=
      mul_le_mul_of_nonneg_left hsz₁.2.2.2.2 hKLPos.le
    linarith
  · generalize hI1 : (∫ μ, (reduceProfile k f μ : ℝ)) = upperRate2 at hp₁ ⊢
    generalize hI2 : (∫ μ, (f μ : ℝ)) = lowerRate at hp₁ ⊢
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hKLPos]
    have hm := mul_le_mul_of_nonneg_left hp₁ hLogQNonneg
    have hmid : Real.log Q * (2 * upperRate2 / l - lowerRate / l) * (k * l) = Real.log Q * (k * (2 * upperRate2 - lowerRate)) := by
      field_simp
    have hScaledBoundEq : (B + Real.log Q * (2 * upperRate2 / l - lowerRate / l) + l * xVal2 ^ 42) * (k * l) =
        B * (k * l) + Real.log Q * (2 * upperRate2 / l - lowerRate / l) * (k * l) + l * xVal2 ^ 42 * (k * l) := by ring
    rw [hScaledBoundEq, hmid]
    linarith
  · have : 0 ≤ 7 / S := by positivity
    linarith
  · have hPIn : P ∈ w.SubFamily := hω hP
    have hPrimeBounds := hPrimeProps P hP
    have hReductionBound : ∀ E' : LocalModels.Data2 (w.A.res P).M k, E.IsReduction (w.primePoint P hPIn) E' →
        dist (w.reduce2 P ((E.h w.W.mass).eval2 (((Q : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).eval2 (((Q : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1 ∧
        ∀ v : Fin k, dist (w.reduce2 P ((E.h w.W.mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : L), ((1 : ℤ) : L))))
            ((E'.h (w.A.res P).mass).eval2 (((-((v : ℕ) : ℤ) : ℤ) : algClosureZMod P), ((1 : ℤ) : algClosureZMod P))) ≤ 1 := by
      intro E' hRenamed
      obtain ⟨h1, h2⟩ := hPrimeSpec hPIn E' hRenamed
      exact ⟨h1, fun v => by simpa only [Int.cast_neg] using h2 v⟩
    have hModPrimeSpec : ∀ E : SampleDomain → ZMod ((P : ℕ) ^ 1), w.nearResidues P 1 (tau2 S) E (w.galoisIntegerLift β X) →
        dist (w.reduce2 P y) (w.toBase5.digitPartition P (fun μ => f μ / l.toNNReal) (slotCompression (P : ℕ) 0 ∘ E)) ≤ f₀ P := hRatBound P hP
    have hKLeP : k ≤ (P : ℕ) := by exact_mod_cast hPrimeBounds.1
    have := (generic_fiber_dist_sq_le_integral_bound w hPIn hThreeLeK hKLeP hfm hOneLeL hfl hfμ hPairingSubLeft hPrimeBounds.2.1 hPrimeBounds.2.2.1 hX hY
      (hf₀ P) hModPrimeSpec hZAux g hActionX E hEZEqSmul hTowerLe hBounds hPrimeParameterBound hReductionBound hE hReductionSpec).1
    simp only [Int.cast_natCast, Int.cast_one] at this
    linarith [hPrimeBounds.2.2.2.1]

end ZeroEstimates.Field.Quantitative2
