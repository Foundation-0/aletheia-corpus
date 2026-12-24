/- Reading edition
For sufficiently large parameters, asserts a further structural property of outputs built
from nondegenerate inputs in a refined setup, with the precise conclusion elided in this
excerpt.
-/

module

public import P.Zeta.S.SeedAndBlockOutputSplit
public import P.PrimeCoordinates.D.DigitPartitionGeometryLemmas
public import P.Zeta.N.NormalizedModelIdentities
public import P.Zeta.P.PartitionAndGatheredProfileNormBounds
public import P.Zeta.L.LogPrimeWeightSummation
public import P.Zeta.A.AdmissibleExtensionRegimeBounds
public import P.Zeta.R.RingHomAndPlaceCounting
public import P.ZeroEstimates.F.FirstMomentsOfMixedBoxSums
public import P.Zeta.B.BalancedBoxProjectionsAndMoments
public import P.Zeta.B.BalancedModularCouplingMaps

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace OutputSplit

open AuxiliaryTheory.PrimeCoordinates.Locality

set_option maxHeartbeats 800000 in
theorem output_property_of_nondegenerate :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
    haveI := Support2.qNeZero
    haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.hQPrime.ne_zero⟩
    Uniform2 (LevelState R X blockPoints) ∧ Uniform2 (pairedResidueFamily R X blockPoints) ∧ Real.log (Fintype.card (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q)) ≤ R.Z ∧
      Real.log (Fintype.card ((Fin Support2.I → ResidueVector Support2.w.D (Q ^ R.r')) × (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q))) ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  obtain ⟨initialBound, hBoundSpec⟩ := RefinedSetup.normalized_model_identities (L := L) β₀ A a K₀ Q cH
  refine ⟨initialBound, fun bound5 hBound windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨xThreshold, hThresholdSpec⟩ := hBoundSpec bound5 hBound windowProfileFamily2 upperExponent c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have hOneLeD : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hDNonneg : (0 : ℝ) ≤ d := by linarith
  obtain ⟨combinedConstant, hCombinedConstantEq⟩ : ∃ combinedConstant : ℝ, combinedConstant = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  refine ⟨max xThreshold 16, fun Support2 R hx X blockPoints hXAux => ?_⟩
  haveI := Support2.qNeZero
  haveI : NeZero (Q ^ R.r') := ⟨pow_ne_zero _ R.hQPrime.ne_zero⟩
  have hSixteenLeX : (16 : ℝ) ≤ Support2.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hFinalEstimate⟩ := hThresholdSpec Support2 R (le_trans (le_max_left _ _) hx)
  have hx1 : (1 : ℝ) ≤ Support2.x := by linarith
  have hx0 : (0 : ℝ) < Support2.x := by linarith
  have hLogXNonneg : 0 ≤ Real.log Support2.x := Real.log_nonneg hx1
  have hLogXPos : 0 < Real.log Support2.x := Real.log_pos (by linarith)
  have hLogXLeX : Real.log Support2.x ≤ Support2.x := by have := Real.log_le_sub_one_of_pos hx0; linarith
  have hcc : 1 ≤ c := le_trans R.hOneLeCH R.hCHLeC
  have hT : (100 : ℝ) ≤ Support2.sc.T := Support2.sc.hundred_le_T
  have hTLeTPow : Support2.sc.T ≤ Support2.sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hTLeH : Support2.sc.T ≤ Support2.h := le_trans hTLeTPow Support2.hSieve2.hPowLeH
  have hh : 0 < Support2.h := by linarith
  have hHLeHT : Support2.h ≤ Support2.h * Support2.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have hHLeLo : Support2.h ≤ Support2.sc.lo :=
    le_trans hHLeHT (le_trans (le_self_pow₀ (by nlinarith) (by omega)) Support2.hSieve2.lamLower)
  have hOneLeLo : (1 : ℝ) ≤ Support2.sc.lo := by linarith
  have ha0 : 0 < Support2.a₀ := by show 0 < Support2.h * Support2.x; exact mul_pos hh hx0
  have hQZeroPos : (0 : ℝ) < R.q₀ := by exact_mod_cast R.hqZeroPrime.pos
  have hOneLeQ : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.one_lt.le
  have hOneLeCombinedConstant : 1 ≤ combinedConstant := by
    have ha := R.ha0_2
    have hOneLeCH2 : (1 : ℝ) ≤ cH := by exact_mod_cast R.hOneLeCH
    rw [hCombinedConstantEq]; nlinarith
  have hxq : Support2.x ≤ (R.q₀ : ℝ) :=
    calc Support2.x = Support2.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ Support2.x ^ combinedConstant := Real.rpow_le_rpow_of_exponent_le hx1 hOneLeCombinedConstant
      _ ≤ R.q₀ := by rw [hCombinedConstantEq]; exact R.hqZeroLower
  have hTwoLeLogQZero : 2 ≤ Real.log R.q₀ := by
    rw [Real.le_log_iff_exp_le hQZeroPos]
    have he := Real.exp_one_lt_d9
    have he0 := Real.exp_pos 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have hLogQZeroNonneg : 0 ≤ Real.log R.q₀ := by linarith
  have hQPrimeRealEq : (R.q' : ℝ) = (Q : ℝ) ^ R.r' * (R.q₀ : ℝ) ^ Support2.sc.n := by simp [RefinedSetup.q']
  have hQPrimePos : (0 : ℝ) < R.q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne R.q')
  have hOneLeLoCube : (1 : ℝ) ≤ Support2.sc.lo ^ 3 := one_le_pow₀ hOneLeLo
  have hQPrimeMulLoCubeLeQ : (R.q' : ℝ) * Support2.sc.lo ^ 3 ≤ Support2.q := by rw [hQPrimeRealEq]; exact R.hqLower2
  have hQPrimeLeQ : (R.q' : ℝ) ≤ Support2.q := by nlinarith
  have hLogQPrimeLeLogQ : Real.log R.q' ≤ Real.log Support2.q := Real.log_le_log hQPrimePos hQPrimeLeQ
  have hLogQLeTwoXSq : Real.log Support2.q ≤ 2 * Support2.x ^ 2 := Support2.log_two_mul_cube_le
  have hN : (Support2.N : ℝ) ≤ Support2.I * Support2.x := by
    have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin Support2.N)))
      (t := (Finset.univ : Finset (Fin Support2.I))) (f := Support2.matrixBlock) (by intro x _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h
    have h' : (Support2.N : ℝ) = ∑ b : Fin Support2.I,
        (((Finset.univ.filter fun ν => Support2.matrixBlock ν = b).card : ℕ) : ℝ) := by exact_mod_cast h
    rw [h']
    calc ∑ b : Fin Support2.I, (((Finset.univ.filter fun ν => Support2.matrixBlock ν = b).card : ℕ) : ℝ)
        ≤ ∑ _b : Fin Support2.I, Support2.x := Finset.sum_le_sum fun b _ => Support2.card_fiber_le b
      _ = Support2.I * Support2.x := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hpc : (R.componentInterval : ℝ) ≤ 3 * Real.log R.q₀ := by
    unfold RefinedSetup.componentInterval RefinedSetup.logBaseModulus RefinedSetup.agreeOn
    have hη : 0 < Support2.η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) Support2.hEtaLower4
    have hM : (1 : ℝ) ≤ R.M₀ := by exact_mod_cast R.hMZeroPos
    exact blockCount_le (div_pos hη (by linarith))
      (le_trans (div_le_self hη.le hM) (le_trans Support2.etaLe (by norm_num))) hTwoLeLogQZero
  have hI0 : (0 : ℝ) ≤ Support2.I := Nat.cast_nonneg _
  have hCardAddILe : (Fintype.card R.ComponentIndex2 : ℝ) + Support2.I ≤ Support2.I * (Support2.x + 3 * Real.log R.q₀ + 1) := by
    have : Fintype.card R.ComponentIndex2 = Support2.N + Support2.I * R.componentInterval := by
      simp [RefinedSetup.ComponentIndex2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [this]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hpc hI0
    linarith
  have hCardDEqD : (Fintype.card Support2.w.D : ℝ) = d := by rw [hd, PrimeScaleAux.card_basisIndex_eq_card_galois Support2.w.toLocalExpansionData]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * d * (Support2.x + 3 * Real.log R.q₀ + 1) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; have := mul_nonneg hDNonneg (by linarith : (0 : ℝ) ≤ Support2.x + 3 * Real.log R.q₀ + 1); linarith
  have hCardTermLe : ((Fintype.card R.ComponentIndex2 : ℝ) + Support2.I) * (d * (2 * Support2.x ^ 2)) ≤ Support2.I * (Support2.x ^ 2 * S) := by
    have := mul_le_mul_of_nonneg_right hCardAddILe (mul_nonneg hDNonneg (by positivity : (0 : ℝ) ≤ 2 * Support2.x ^ 2))
    rw [hS]; linarith
  have hP0 : (0 : ℝ) ≤ Fintype.card R.ComponentIndex2 := Nat.cast_nonneg _
  have hUp : Uniform2 fun o => ((fun k => X k o), fun b => blockPoints b o) := hXAux
  have hNondegSwap2 : Uniform2 (fun o b => blockPoints b o) := nondegenerate_snd_of_pair (E := fun o k => X k o) hUp
  have hNondegEach : ∀ b, Uniform2 (blockPoints b) := fun b => ((nondegenerate_family_iff (E := fun b o => blockPoints b o)).1 hNondegSwap2).1 b
  let e : (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q) × (Fin Support2.I → ResidueVector Support2.w.D R.q') ≃
      (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q) × (Fin Support2.I → ResidueVector Support2.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + coordReduce (Support2.w.galoisConjugateBasis 1) Support2.q (-lift2 (Support2.w.galoisConjugateBasis 1) (z.2 (R.pieceBlock k))), z.2)
      invFun := fun z => (fun k => z.1 k - coordReduce (Support2.w.galoisConjugateBasis 1) Support2.q (-lift2 (Support2.w.galoisConjugateBasis 1) (z.2 (R.pieceBlock k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have hNondegPair : Uniform2 (pair2 (fun o k => R.transvectedInputs X blockPoints k o) (fun o b => blockPoints b o)) := nondegenerate_comp_equiv hUp e
  have hFstNondegenerate : Uniform2 (fun o k => R.transvectedInputs X blockPoints k o) := nondegenerate_fst_of_pair hNondegPair
  refine ⟨hFstNondegenerate, ?_, ?_, ?_⟩
  ·
    have hdvd : Q ^ R.r' ∣ R.q' := by unfold RefinedSetup.q'; exact Dvd.intro _ rfl
    let φ : ZMod R.q' →+ ZMod (Q ^ R.r') := (ZMod.castHom hdvd (ZMod (Q ^ R.r'))).toAddMonoidHom
    have hφ : Function.Surjective φ := ZMod.ringHom_surjective (ZMod.castHom hdvd (ZMod (Q ^ R.r')))
    let f : (Fin Support2.I → ResidueVector Support2.w.D R.q') →+ (Fin Support2.I → ResidueVector Support2.w.D (Q ^ R.r')) :=
      AddMonoidHom.compLeft (AddMonoidHom.compLeft φ Support2.w.D) (Fin Support2.I)
    have hSurj : Function.Surjective f := fun y =>
      ⟨fun b j => (hφ (y b j)).choose, funext fun b => funext fun j => (hφ (y b j)).choose_spec⟩
    have hMapProp : isBalancedMap f := ZetaTheory.WeightedStepFiberCompatibility.BalancedBoxProjections.is_balanced_map_of_surjective f hSurj
    have hNondegSwap := AuxiliaryTheory.PrimeCoordinates.Uniform2.swap hNondegPair
    have h2 := AuxiliaryTheory.PrimeCoordinates.DigitPartitionGeometry.nondegenerate_pair_comp_balanced hNondegSwap hMapProp (AuxiliaryTheory.PrimeCoordinates.uniform_fibers_equiv (Equiv.refl _))
    convert h2 using 1
    funext o
    refine Prod.ext ?_ rfl
    funext b j
    show coordReduce (Support2.w.galoisConjugateBasis 1) (Q ^ R.r') (Support2.w.galoisIntegerLift 1 (blockPoints b) o) j = φ (blockPoints b o j)
    simp only [ZeroEstimates.Field.Quantitative2.Setup2.galoisIntegerLift]
    rw [ZetaTheory.ZeroDensityData2.BalancedCoupling.coordReduce_integerLift2]
    simp only [φ, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, ZMod.castHom_apply, ZMod.cast_eq_val]
  ·
    have hc1 : Real.log (Fintype.card (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q)) = R.entropyBudget2 := by
      unfold RefinedSetup.entropyBudget2
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
      ring
    rw [hc1]; exact hFinalEstimate
  ·
    have hLogCardEq : Real.log (Fintype.card ((Fin Support2.I → ResidueVector Support2.w.D (Q ^ R.r')) × (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q))) =
        Support2.I * (Fintype.card Support2.w.D * (R.r' * Real.log Q)) + R.entropyBudget2 := by
      rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      unfold RefinedSetup.entropyBudget2
      simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
      ring
    rw [hLogCardEq]
    have hQPos : (0 : ℝ) < Q := by exact_mod_cast R.hQPrime.pos
    have hQPowLe : (Q : ℝ) ^ R.r' ≤ R.q' := by
      rw [hQPrimeRealEq]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeQ)
    have hRLogQLe : R.r' * Real.log Q ≤ Real.log Support2.q := by
      rw [← Real.log_pow]; exact (Real.log_le_log (by positivity) hQPowLe).trans hLogQPrimeLeLogQ
    have hLogQNonneg3 : 0 ≤ Real.log Support2.q := by linarith [Support2.xsq_le_log, sq_nonneg Support2.x]
    have hCardLogEq : R.entropyBudget2 = Fintype.card R.ComponentIndex2 * (Fintype.card Support2.w.D * Real.log Support2.q) := by
      unfold RefinedSetup.entropyBudget2; ring
    have hD0 : (0 : ℝ) ≤ Fintype.card Support2.w.D := Nat.cast_nonneg _
    have hsum : Support2.I * (Fintype.card Support2.w.D * (R.r' * Real.log Q)) + R.entropyBudget2 ≤
        ((Fintype.card R.ComponentIndex2 : ℝ) + Support2.I) * (d * (2 * Support2.x ^ 2)) := by
      rw [hCardLogEq, hCardDEqD]
      have h1 : Support2.I * (d * (R.r' * Real.log Q)) ≤ Support2.I * (d * (2 * Support2.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hRLogQLe.trans hLogQLeTwoXSq) hDNonneg) hI0
      have h2 : (Fintype.card R.ComponentIndex2 : ℝ) * (d * Real.log Support2.q) ≤ Fintype.card R.ComponentIndex2 * (d * (2 * Support2.x ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogQLeTwoXSq hDNonneg) hP0
      linarith
    refine hsum.trans (hCardTermLe.trans ?_)
    obtain ⟨G, hG⟩ : ∃ G : ℕ, G = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
    have hOneLeG : 1 ≤ G := by rw [hG]; exact Fintype.card_pos
    have hTwoLeQZero : (2 : ℝ) ≤ R.q₀ := by exact_mod_cast R.hqZeroPrime.two_le
    have hdLeQZeroPow : d ≤ (R.q₀ : ℝ) ^ G := by
      rw [hd, ← hG]
      calc (G : ℝ) ≤ 2 ^ G := by exact_mod_cast (Nat.lt_two_pow_self).le
        _ ≤ (R.q₀ : ℝ) ^ G := pow_le_pow_left₀ (by norm_num) hTwoLeQZero G
    have hLogQLeQ : Real.log R.q₀ ≤ R.q₀ := (Real.log_le_sub_one_of_pos hQZeroPos).trans (by linarith)
    have hSBound : S ≤ 2 * d * (5 * R.q₀) := by
      have hXLogBound : Support2.x + 3 * Real.log R.q₀ + 1 ≤ 5 * R.q₀ := by linarith
      rw [hS]; exact mul_le_mul_of_nonneg_left hXLogBound (by linarith)
    have hxa : Support2.x ^ a * Support2.x ^ 2 ≤ Support2.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith [R.ha0_2])
    have hTenPowLe : 10 * (R.q₀ : ℝ) ^ (G + 1) ≤ (R.q₀ : ℝ) ^ (10 * G) := by
      have hTwoPowLe : (2 : ℝ) ^ 8 ≤ (R.q₀ : ℝ) ^ (9 * G - 1) :=
        (pow_le_pow_left₀ (by norm_num) hTwoLeQZero 8).trans (pow_le_pow_right₀ (by linarith) (by omega))
      have he : (R.q₀ : ℝ) ^ (10 * G) = (R.q₀ : ℝ) ^ (G + 1) * (R.q₀ : ℝ) ^ (9 * G - 1) := by
        rw [← pow_add]; congr 1; omega
      rw [he]
      have : (0 : ℝ) ≤ (R.q₀ : ℝ) ^ (G + 1) := by positivity
      nlinarith
    have hXPowNonneg : 0 ≤ Support2.x ^ a := Real.rpow_nonneg hx0.le _
    have hXPowShiftNonneg : 0 ≤ Support2.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    have hRProp := R.hZLower
    rw [← hG] at hRProp
    calc (Support2.I : ℝ) * (Support2.x ^ 2 * S) ≤ Support2.x ^ a * (Support2.x ^ 2 * (2 * d * (5 * R.q₀))) :=
          mul_le_mul Support2.index_le_pow (mul_le_mul_of_nonneg_left hSBound (by positivity)) (by positivity) hXPowNonneg
      _ = 10 * (d * R.q₀) * (Support2.x ^ a * Support2.x ^ 2) := by ring
      _ ≤ 10 * ((R.q₀ : ℝ) ^ G * R.q₀) * Support2.x ^ (4 * (a + 30)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdLeQZeroPow (by linarith)) (by norm_num))
            hxa (by positivity) (by positivity)
      _ = 10 * (R.q₀ : ℝ) ^ (G + 1) * Support2.x ^ (4 * (a + 30)) := by ring
      _ ≤ (R.q₀ : ℝ) ^ (10 * G) * Support2.x ^ (4 * (a + 30)) := mul_le_mul_of_nonneg_right hTenPowLe hXPowShiftNonneg
      _ ≤ R.Z := hRProp

end OutputSplit

end ZetaTheory
