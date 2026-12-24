/- Reading edition
For sufficiently large parameters and nondegenerate inputs, bounds the norms of the
shifted pair outputs by a width times √I x² and the combined part by a0 √I x⁴.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs
public import P.Zeta.E.EventualLogarithmicRootBounds
public import P.Zeta.P.PartitionAndGatheredProfileNormBounds
public import P.Zeta.A.AdmissibleExtensionRegimeBounds
public import P.Zeta.R.RingHomAndPlaceCounting
public import P.ZeroEstimates.F.FirstMomentsOfMixedBoxSums

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open MeasureTheory
open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.PrimeCoordinates.Locality MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem RefinedSetup.shiftedPair_and_hPart_norm_bounds :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      (∀ p ∈ R.attachedLargePrimeSupport, ∀ v : Fin Support2.I → ZeroDensityData2.WeightProfile L, (∀ b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v b)) →
        norm2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints) ≤ Support2.scaledWeightPerPrime p.1 * Real.sqrt Support2.I * Support2.x ^ 2) ∧
      norm2 (R.hPart2 X blockPoints) ≤ Support2.a₀ * Real.sqrt Support2.I * Support2.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c2, hcTwo⟩ := RegimeChecks.scaleFilter (L := L) β₀ A a K₀ Q cH
  refine ⟨max 4 c2, fun bound5 primitiveElementBound windowProfileFamily2 upperExponent c B => ?_⟩
  have hFourLe : 4 ≤ bound5 := le_trans (le_max_left _ _) primitiveElementBound
  obtain ⟨xBound, hx2⟩ := hcTwo bound5 (le_trans (le_max_right _ _) primitiveElementBound) windowProfileFamily2 upperExponent c B
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) := ⟨_, rfl⟩
  have hOneLeD : (1 : ℝ) ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hDNonneg : (0 : ℝ) ≤ d := by linarith
  obtain ⟨combinedConstant, hCombinedConstantEq⟩ : ∃ combinedConstant : ℝ, combinedConstant = (a + 12) * cH + 10 * (a + 8) := ⟨_, rfl⟩
  obtain ⟨zCoeff, hCoeffDef⟩ : ∃ zCoeff : ℝ,
      zCoeff = 40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31)) := ⟨_, rfl⟩
  obtain ⟨threshold, -, hx3⟩ := LogarithmicRootBounds.eventually_sqrt_sum_and_sqrt_le d (max 1 combinedConstant) (max 1 zCoeff) hDNonneg
    (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _))
  refine ⟨max (max xBound threshold) 16, fun Support2 R hx X blockPoints hJAux => ?_⟩
  haveI := Support2.qNeZero
  have hFirstLeX : xBound ≤ Support2.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hThreshLeX : threshold ≤ Support2.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hSixteenLeX : (16 : ℝ) ≤ Support2.x := le_trans (le_max_right _ _) hx
  obtain ⟨-, hEst, -⟩ := hx2 Support2 R hFirstLeX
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
  have hExponentUpper : (Support2.exponentBound : ℝ) ≤ Support2.x * Real.log Support2.x ^ 2 + 1 := by
    unfold ZeroDensityData.exponentBound; exact (Nat.ceil_lt_add_one (mul_nonneg hx0.le (sq_nonneg _))).le
  have hOneLeCeil : 1 ≤ Support2.exponentBound := by unfold ZeroDensityData.exponentBound; exact Nat.ceil_pos.mpr (mul_pos hx0 (pow_pos hLogXPos 2))
  have hOneLeCeilCast : (1 : ℝ) ≤ Support2.exponentBound := by exact_mod_cast hOneLeCeil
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
  have hLogQNonneg : 0 ≤ Real.log R.q₀ := by linarith
  have hLogQLe : Real.log R.q₀ ≤ Real.log 2 + max 1 combinedConstant * Real.log Support2.x := by
    have h1 : Real.log R.q₀ ≤ Real.log (2 * Support2.x ^ combinedConstant) :=
      Real.log_le_log hQZeroPos (by rw [hCombinedConstantEq]; exact R.hLogQBound5)
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0] at h1
    have := mul_le_mul_of_nonneg_right (le_max_right 1 combinedConstant) hLogXNonneg
    linarith
  have hHundredLeZ : (100 : ℝ) ≤ R.Z := R.hundred_le
  have hLogZNonneg : 0 ≤ Real.log R.Z := Real.log_nonneg (by linarith)
  have hLogZLe : Real.log R.Z ≤ max 1 zCoeff * Real.log Support2.x := by
    have h1 := Real.log_le_log (by linarith) R.hZLe9
    rw [Real.log_rpow hx0] at h1
    have h2 : (40 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((a + 12) * cH + 11 * (a + 31))) * Real.log Support2.x ≤
        max 1 zCoeff * Real.log Support2.x :=
      mul_le_mul_of_nonneg_right (by rw [← hCoeffDef]; exact le_max_right 1 zCoeff) hLogXNonneg
    push_cast at h1 h2 ⊢
    linarith
  have hxLogSqLeZ : Support2.x * Real.log Support2.x ^ 2 ≤ R.Z := by
    have h3 : Support2.x * Real.log Support2.x ^ 2 ≤ Support2.x ^ 3 := by
      have : Real.log Support2.x ^ 2 ≤ Support2.x ^ 2 := pow_le_pow_left₀ hLogXNonneg hLogXLeX 2
      calc Support2.x * Real.log Support2.x ^ 2 ≤ Support2.x * Support2.x ^ 2 := mul_le_mul_of_nonneg_left this hx0.le
        _ = Support2.x ^ 3 := by ring
    have h4 : Support2.x ^ (3 : ℕ) ≤ Support2.x ^ (4 * (a + 30)) := by
      rw [← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hx1
      have := R.ha0_2
      push_cast
      linarith
    have h5 : Support2.x ^ (4 * (a + 30)) ≤ R.Z :=
      le_trans (le_mul_of_one_le_left (Real.rpow_pos_of_pos hx0 _).le (one_le_pow₀ hOneLeQ)) R.hZLower
    linarith
  have hLogRangeEstimate := hx3 Support2.x hThreshLeX (Real.log R.q₀) (Real.log R.Z) Support2.exponentBound hLogQNonneg hLogQLe hLogZNonneg hLogZLe
    (Nat.cast_nonneg _) hExponentUpper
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
  have hUp : Uniform2 fun o => ((fun k => X k o), fun b => blockPoints b o) := hJAux
  have hNondegSwap : Uniform2 (fun o b => blockPoints b o) := nondegenerate_snd_of_pair (E := fun o k => X k o) hUp
  have hNondegEach : ∀ b, Uniform2 (blockPoints b) := fun b => ((nondegenerate_family_iff (E := fun b o => blockPoints b o)).1 hNondegSwap).1 b
  let e : (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q) × (Fin Support2.I → ResidueVector Support2.w.D R.q') ≃
      (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q) × (Fin Support2.I → ResidueVector Support2.w.D R.q') :=
    { toFun := fun z => (fun k => z.1 k + coordReduce (Support2.w.galoisConjugateBasis 1) Support2.q (-lift2 (Support2.w.galoisConjugateBasis 1) (z.2 (R.pieceBlock k))), z.2)
      invFun := fun z => (fun k => z.1 k - coordReduce (Support2.w.galoisConjugateBasis 1) Support2.q (-lift2 (Support2.w.galoisConjugateBasis 1) (z.2 (R.pieceBlock k))), z.2)
      left_inv := fun z => Prod.ext (funext fun k => add_sub_cancel_right _ _) rfl
      right_inv := fun z => Prod.ext (funext fun k => sub_add_cancel _ _) rfl }
  have hNondegPair : Uniform2 (pair2 (fun o k => R.transvectedInputs X blockPoints k o) (fun o b => blockPoints b o)) := nondegenerate_comp_equiv hUp e
  have hFstNondegenerate : Uniform2 (fun o k => R.transvectedInputs X blockPoints k o) := nondegenerate_fst_of_pair hNondegPair
  have hNormSqEq : norm2 (R.coordinatePartition X blockPoints) ^ 2 = R.entropyBudget2 := by
    unfold RefinedSetup.coordinatePartition
    rw [normFromZero_partitionElement_sq hFstNondegenerate.1, entropy_eq_log_card_of_uniform hFstNondegenerate]
    unfold RefinedSetup.entropyBudget2
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have hSqBound : R.entropyBudget2 ≤ Support2.I * (Support2.x ^ 2 * S) := by
    unfold RefinedSetup.entropyBudget2
    rw [hCardDEqD]
    have h1 := mul_le_mul_of_nonneg_left hLogQLeTwoXSq (mul_nonneg hP0 hDNonneg)
    have h0 := mul_nonneg hI0 (mul_nonneg hDNonneg (by positivity : (0 : ℝ) ≤ 2 * Support2.x ^ 2))
    linarith
  have hNormLe : norm2 (R.coordinatePartition X blockPoints) ≤ Real.sqrt Support2.I * (Support2.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (normOf_nonneg (R.coordinatePartition X blockPoints))]
    exact LogarithmicRootBounds.sqrt_le_of_mul_bound hI0 hx0.le (by rw [hNormSqEq]; exact hSqBound)
  have hDetBy : determinedBy (fun o => ((fun b => coordReduce (Support2.w.galoisConjugateBasis 1) (Q ^ R.r') (Support2.w.galoisIntegerLift 1 (blockPoints b) o)),
      fun k => R.transvectedInputs X blockPoints k o)) (fun o => ((fun k => X k o), fun b => blockPoints b o)) := by
    intro ω ω' hω
    obtain ⟨h1, h2⟩ := Prod.mk.inj hω
    have hX : ∀ k, X k ω = X k ω' := fun k => congrFun h1 k
    have hCoordEq : ∀ b, blockPoints b ω = blockPoints b ω' := fun b => congrFun h2 b
    simp only [RefinedSetup.transvectedInputs, ZeroEstimates.Field.Quantitative2.Setup2.shiftByIntegralVector, ZeroEstimates.Field.Quantitative2.Setup2.galoisIntegerLift, hX, hCoordEq]
  have hL2 : Loc (fun o => ((fun b => coordReduce (Support2.w.galoisConjugateBasis 1) (Q ^ R.r') (Support2.w.galoisIntegerLift 1 (blockPoints b) o)),
      fun k => R.transvectedInputs X blockPoints k o)) := by
    obtain ⟨I, hI⟩ := hUp.1
    exact ⟨I, fun ω ω' hω => hDetBy ω ω' (hI hω)⟩
  have hcard : Real.log (Fintype.card ((R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q) × (Fin Support2.I → ResidueVector Support2.w.D R.q'))) =
      Fintype.card R.ComponentIndex2 * (Fintype.card Support2.w.D * Real.log Support2.q) +
        Support2.I * (Fintype.card Support2.w.D * Real.log R.q') := by
    rw [Fintype.card_prod, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow, Fintype.card_fin]
    try ring
  have hNormSqLe : norm2 (R.jointCoordinatePartition X blockPoints) ^ 2 ≤ Support2.I * (Support2.x ^ 2 * S) := by
    unfold RefinedSetup.jointCoordinatePartition
    rw [normFromZero_partitionElement_sq hL2]
    refine le_trans (entropy_le_of_measurable hUp.1 hDetBy) ?_
    rw [entropy_eq_log_card_of_uniform hUp, hcard, hCardDEqD]
    have e1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogQLeTwoXSq hDNonneg) hP0
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hLogQPrimeLeLogQ.trans hLogQLeTwoXSq) hDNonneg) hI0
    linarith only [e1, e2, hCardTermLe]
  have hNormBound : norm2 (R.jointCoordinatePartition X blockPoints) ≤ Real.sqrt Support2.I * (Support2.x * Real.sqrt S) := by
    rw [← Real.sqrt_sq (normOf_nonneg (R.jointCoordinatePartition X blockPoints))]
    exact LogarithmicRootBounds.sqrt_le_of_mul_bound hI0 hx0.le hNormSqLe
  have hPLeQSq : ∀ p ∈ R.attachedLargePrimeSupport, (p.1.1.P : ℕ) ≤ R.q₀ ^ 2 := by
    intro p hp
    have hK : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2
    rcases (R.mem_supp p.1).1 p.2 with h | h
    · exact h.2
    · have := R.hQK0; omega
  have hmn : Support2.exponentBound ≤ R.sc'.n := by rw [R.n'_eq]; unfold ZeroDensityData.exponentBound; exact Nat.ceil_mono hxLogSqLeZ
  obtain ⟨sqrtTerm, hSqrtTermDef⟩ : ∃ sqrtTerm : ℝ, sqrtTerm = Real.sqrt (d * Support2.exponentBound * Real.log R.Z + 1) := ⟨_, rfl⟩
  have hRadicandNonneg : 0 ≤ d * Support2.exponentBound * Real.log R.Z + 1 := by
    exact add_nonneg (mul_nonneg (mul_nonneg hDNonneg (Nat.cast_nonneg Support2.exponentBound)) hLogZNonneg) zero_le_one
  have hForallPrimeVector : ∀ p ∈ R.attachedLargePrimeSupport, ∀ v : Fin Support2.I → ZeroDensityData2.WeightProfile L,
      (∀ b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v b)) → norm2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints) ≤
      Support2.scaledWeightPerPrime p.1 * (Real.sqrt Support2.I * (sqrtTerm + Support2.x * Real.sqrt S)) := by
    intro p hp v hWitness
    have hFiveLeP : (5 : ℝ) ≤ (p.1.1.P : ℕ) := by exact_mod_cast (R.pl p.1 p.2).primeBound
    have hP0 : (0 : ℝ) < (p.1.1.P : ℕ) := by linarith only [hFiveLeP]
    have hWidthLower3 : 0 < Support2.scaledWeightPerPrime p.1 := by
      unfold ZeroDensityData.scaledWeightPerPrime; exact div_pos (mul_pos (by linarith only [hOneLeCeilCast]) ha0) hP0
    have hPProp := R.hPlanWithinBounds p.1 p.2
    have hZT : R.Z ≤ R.sc'.T :=
      le_trans (le_self_pow₀ (by linarith only [hHundredLeZ] : (1 : ℝ) ≤ R.Z) (by omega : bound5 ≠ 0)) hPProp.2.1
    have hBetaLe : (R.L' p).g.β ≤ Support2.scaledWeightPerPrime p.1 := by
      show (R.pl p.1 p.2).g.β ≤ _
      rw [R.hPlanBetaEq, R.β_eq]
      unfold ZeroDensityData.scaledWeightPerPrime ZeroDensityData.a₀
      have hPLeQZeroCube : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 3 := by
        have : ((p.1.1.P : ℕ) : ℝ) ≤ (R.q₀ : ℝ) ^ 2 := by exact_mod_cast hPLeQSq p hp
        exact le_trans this (pow_le_pow_right₀ hOneLeQ (by norm_num))
      have hhx : 0 < Support2.h * Support2.x := mul_pos hh hx0
      calc Support2.h * Support2.x / (R.q₀ : ℝ) ^ 3 ≤ Support2.h * Support2.x / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hhx.le hP0 hPLeQZeroCube
        _ ≤ Support2.exponentBound * (Support2.h * Support2.x) / ((p.1.1.P : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (le_mul_of_one_le_left hhx.le hOneLeCeilCast) hP0.le
    have hWeightCondition : ∀ b, ShiftChainCondition Support2.w R.sc' R.depth6 R.B' Support2.exponentBound ((R.L' p).weight3 (v b)) := fun b => by
      obtain ⟨-, -, -, hon, -⟩ := hWitness b
      exact ⟨hOneLeCeil, hmn, (R.L' p).g, (R.L' p).width_params_exist, (R.L' p).hAdmit, hon⟩
    have hb : ∀ b, norm2 ((R.L' p).A • R.ℛ.evalOrZero ((R.L' p).weight3 (v b)) R.q' (blockPoints b)) ^ 2 ≤
        Support2.scaledWeightPerPrime p.1 ^ 2 * (d * Support2.exponentBound * Real.log R.Z + 1) := by
      intro b
      obtain ⟨-, -, hAv, hon, -⟩ := hWitness b
      have := WeightedNormEstimates2.scaled_gather_norm_sq_le (R.L' p) R.hFourLeExponent hZT hWidthLower3 hon hOneLeCeil hmn hAv hBetaLe hEst (hNondegEach b)
      rw [hd]; exact this
    have hy : ∀ b, InFixedPolar ((R.L' p).A • R.ℛ.evalOrZero ((R.L' p).weight3 (v b)) R.q' (blockPoints b)) := fun b =>
      (R.ℛ.outputNode (blockPoints b) (hWeightCondition b) hEst (hNondegEach b)).smul _
    have hf : ∀ b, Invariant2 (blockPoints b) ((R.L' p).A • R.ℛ.evalOrZero ((R.L' p).weight3 (v b)) R.q' (blockPoints b)) := fun b =>
      WeightedNormEstimates2.fixed_smul Support2.w (R.ℛ.fix (blockPoints b) (hWeightCondition b) hEst (hNondegEach b)) _
    have hAuxApp := WeightedNormEstimates2.norm_finset_box_sum_sq_eq_sum_sq Support2.w (X := blockPoints) hNondegSwap
      (fun b => (R.L' p).A • R.ℛ.evalOrZero ((R.L' p).weight3 (v b)) R.q' (blockPoints b)) hy hf
    have hSumBound2 : norm2 (coneSum Finset.univ fun b => (R.L' p).A • R.ℛ.evalOrZero ((R.L' p).weight3 (v b)) R.q' (blockPoints b)) ≤
        Support2.scaledWeightPerPrime p.1 * (Real.sqrt Support2.I * sqrtTerm) := by
      apply LogarithmicRootBounds.le_of_sq_le_sq_of_nonneg7
        (mul_nonneg hWidthLower3.le (mul_nonneg (Real.sqrt_nonneg _) (by rw [hSqrtTermDef]; exact Real.sqrt_nonneg _)))
      rw [hAuxApp]
      calc ∑ b, norm2 ((R.L' p).A • R.ℛ.evalOrZero ((R.L' p).weight3 (v b)) R.q' (blockPoints b)) ^ 2
          ≤ ∑ _b : Fin Support2.I, Support2.scaledWeightPerPrime p.1 ^ 2 * (d * Support2.exponentBound * Real.log R.Z + 1) :=
            Finset.sum_le_sum fun b _ => hb b
        _ = (Support2.scaledWeightPerPrime p.1 * (Real.sqrt Support2.I * sqrtTerm)) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
              Real.sq_sqrt hI0, hSqrtTermDef, Real.sq_sqrt hRadicandNonneg]
            ring
    calc norm2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints)
        ≤ norm2 (coneSum Finset.univ fun b => (R.L' p).A • R.ℛ.evalOrZero ((R.L' p).weight3 (v b)) R.q' (blockPoints b)) +
            norm2 ((Support2.scaledWeightPerPrime p.1).toNNReal • R.coordinatePartition X blockPoints) := WeightedNormEstimates2.norm_box_le_add _ _
      _ ≤ Support2.scaledWeightPerPrime p.1 * (Real.sqrt Support2.I * sqrtTerm) + Support2.scaledWeightPerPrime p.1 * (Real.sqrt Support2.I * (Support2.x * Real.sqrt S)) := by
            rw [normOf_smul, Real.coe_toNNReal _ hWidthLower3.le]
            exact add_le_add hSumBound2 (mul_le_mul_of_nonneg_left hNormLe hWidthLower3.le)
      _ = Support2.scaledWeightPerPrime p.1 * (Real.sqrt Support2.I * (sqrtTerm + Support2.x * Real.sqrt S)) := by ring
  refine ⟨fun p hp v hWitness => ?_, ?_⟩
  · have hWidthLower3 : 0 ≤ Support2.scaledWeightPerPrime p.1 := by
      unfold ZeroDensityData.scaledWeightPerPrime
      exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) ha0.le) (Nat.cast_nonneg _)
    calc norm2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints) ≤ Support2.scaledWeightPerPrime p.1 * (Real.sqrt Support2.I * (sqrtTerm + Support2.x * Real.sqrt S)) :=
          hForallPrimeVector p hp v hWitness
      _ ≤ Support2.scaledWeightPerPrime p.1 * (Real.sqrt Support2.I * Support2.x ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ hWidthLower3
          apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
          rw [hSqrtTermDef, hS]; exact hLogRangeEstimate.1
      _ = Support2.scaledWeightPerPrime p.1 * Real.sqrt Support2.I * Support2.x ^ 2 := by ring
  · have hParameterNonneg : 0 ≤ Support2.twiceSquareScale := by unfold ZeroDensityData.twiceSquareScale; exact mul_nonneg (by positivity) ha0.le
    have hu : norm2 (R.hPart2 X blockPoints) ≤ Support2.twiceSquareScale * (Real.sqrt Support2.I * (Support2.x * Real.sqrt S)) := by
      unfold RefinedSetup.hPart2
      rw [normOf_smul, Real.coe_toNNReal          _ hParameterNonneg]
      exact mul_le_mul_of_nonneg_left         hNormBound hParameterNonneg
    have h2 : 2 * Real.sqrt S ≤               Support2.x := by rw [hS]; exact hLogRangeEstimate.2
    have hI' : 0 ≤ Support2.a₀ * Real.sqrt     Support2.I := mul_nonneg ha0.le (Real.sqrt_nonneg _)
    calc norm2 (R.hPart2 X blockPoints) ≤ Support2.twiceSquareScale * (Real.sqrt Support2.I * (Support2.x * Real.sqrt S)) := hu
      _ = Support2.a₀ * Real.sqrt Support2.I    * (Support2.x ^ 3 * (2 * Real.sqrt S)) := by unfold ZeroDensityData.twiceSquareScale; ring
      _ ≤ Support2.a₀ * Real.sqrt Support2.I    * (Support2.x ^ 3 * Support2.x) := by
          apply mul_le_mul_of_nonneg_left     _ hI'
          exact mul_le_mul_of_nonneg_left     h2 (pow_nonneg hx0.le 3)
      _ = Support2.a₀ * Real.sqrt Support2.I    * Support2.x ^ 4 := by ring

end ZetaTheory

namespace ZetaTheory.OutputNormBounds

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem shiftedPair_norm_le :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ p ∈ R.attachedLargePrimeSupport, ∀ v : Fin Support2.I → ZeroDensityData2.WeightProfile L, (∀ b, (R.L' p).admissibleWeight Support2.exponentBound (Support2.scaledWeightPerPrime p.1) (v b)) →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      norm2 (R.boxWithWeightedPartition p.1 p.2 v X blockPoints) ≤ Support2.scaledWeightPerPrime p.1 * Real.sqrt Support2.I * Support2.x ^ 2 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := RefinedSetup.shiftedPair_and_hPart_norm_bounds (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun bound5 primitiveElementBound windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ bound5 primitiveElementBound windowProfileFamily2 upperExponent c B
  exact ⟨x₀, fun Support2 R hx p hp v hWitness X blockPoints hJAux => (hx₀ Support2 R hx X blockPoints hJAux).1 p hp v hWitness⟩

theorem hPart_norm_le :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ bound5 : ℕ, c₀ ≤ bound5 → ∀ (windowProfileFamily2 upperExponent c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (Support2 : ZeroDensityData L β₀ A a c B) (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent), x₀ ≤ Support2.x →
    ∀ (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q'), R.inputsNondegenerate X blockPoints →
      norm2 (R.hPart2 X blockPoints) ≤ Support2.a₀ * Real.sqrt Support2.I * Support2.x ^ 4 := by
  intro β₀ A a K₀ Q cH
  obtain ⟨c₀, hc₀⟩ := RefinedSetup.shiftedPair_and_hPart_norm_bounds (L := L) β₀ A a K₀ Q cH
  refine ⟨c₀, fun bound5 primitiveElementBound windowProfileFamily2 upperExponent c B => ?_⟩
  obtain ⟨x₀, hx₀⟩ := hc₀ bound5 primitiveElementBound windowProfileFamily2 upperExponent c B
  exact ⟨x₀, fun Support2 R hx X blockPoints hJAux => (hx₀ Support2 R hx X blockPoints hJAux).2⟩

end ZetaTheory.OutputNormBounds

end
