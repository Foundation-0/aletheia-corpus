/- Reading edition
Proves scaling identities and bounds for distances under multiplication by k and 1/k, a
square root budget inequality, and combines them to obtain the integral representation
reduction.
-/

import P.NumberFields.P.ProofStepStatementRegistry
import P.NumberFields.A.AdmissibleValueContextInequalities

open scoped NNReal
noncomputable section
namespace ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone NumberField HeightElimination
open ArithmeticCore.E (IntegerObservable JointLawApproximation IsAdapted renameFamily2)
open ArithmeticCore.E.InfiniteDepthScaling (map_mem2)

namespace IntegralRepresentation

theorem dist_nu_nat_smul_le {A : LocalExpansionData} (q : Nat.Primes) (m : ℕ) (x y : A.M.F) :
    dist ((A.bracket2 q).centeredLift ((m : ℝ≥0) • x)) ((A.bracket2 q).centeredLift ((m : ℝ≥0) • y)) ≤ m * dist x y := by
  refine ((A.bracket2 q).centeredLift_bounds _ _).1.trans ?_
  rw [Filtration2.centerByFirstMoment_smul, Filtration2.centerByFirstMoment_smul, MetricCone.dist_smul_smul, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (Filtration2.dist_centerByFirstMoment_le (A.bracket2 q).mass_eq_one x y) (Nat.cast_nonneg m)

theorem dist_inv_smul_eq {A : LocalExpansionData} {k : ℕ} (hk : k ≠ 0) (x z : A.M.F) :
    dist x ((k : ℝ≥0)⁻¹ • z) = (k : ℝ)⁻¹ * dist ((k : ℝ≥0) • x) z := by
  have hk' : (k : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 hk
  conv_lhs => rw [← one_smul ℝ≥0 x, ← inv_mul_cancel₀ hk', mul_smul]
  rw [MetricCone.dist_smul_smul, NNReal.coe_inv, NNReal.coe_natCast]

theorem dist_inv_smul_le_of_dist_smul_le {A : LocalExpansionData} {k : ℕ} (hk : 1 ≤ k) {e : ℝ} (he : 1 ≤ e) {x z : A.M.F}
    (h : dist ((k : ℝ≥0) • x) z ≤ k * e + k * (2 * e) + 1) : dist x ((k : ℝ≥0)⁻¹ • z) ≤ 4 * e := by
  have hKOne2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [dist_inv_smul_eq (by omega) x z, inv_mul_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul hKOne2 he zero_le_one (by linarith : (0 : ℝ) ≤ k)]

theorem combined_span_mono {A : LocalExpansionData} {n : ℕ} {K : ValueContext A n} (hK : K.Admissible6) (m : ℕ) {g : ℝ}
    (hg : g ≤ K.k / (4 * (K.ρ₀ + 1))) :
    2 * m + √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ m * K.invLogPow 60 := by
  have hk : (0 : ℝ) < K.k := by
    have : 1 ≤ K.k := le_trans (hK.one_le_Q_pow 122) hK.nodes.1
    exact_mod_cast this
  have hρ : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.hCardBound4.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_Q_pow 45)) hK.hCardBound4.1)
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmm : (m : ℝ) ≤ m ^ 2 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast h
      nlinarith
  have h4 : 4 * m * (K.ρ₀ + 1) * g / K.k ≤ m := by
    rw [div_le_iff₀ hk]
    rw [le_div_iff₀ (by positivity)] at hg
    nlinarith [mul_le_mul_of_nonneg_left hg hm]
  have hsq : √(m ^ 2 * (8 * K.ρ₀ + 4) + 4 * m * (K.ρ₀ + 1) * g / K.k) ≤ 4 * m * √(K.ρ₀ : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hKProp := hK.hCardBound4.2.2.2
  have hs1 : (1 : ℝ) ≤ √(K.ρ₀ : ℝ) := Real.one_le_sqrt.2 hρ
  nlinarith

end IntegralRepresentation

open IntegralRepresentation in
theorem integral_representation_reduction : primeSelectionInputReduction := by
  intro hSlopeInput hLogHouseBounds hFirstConseq hStageInput hStageReduction hSecondConseq hIntermediateStep A n K hK σ _ _ _ Z z α γ a y hc
    hSizeIneq hcard hNonzero hAddBound8 hGapLe hNodes2 hrp hIL
  have hM := hSlopeInput K.S
  have hStageSigma := (hStageInput K).1 σ
  have hReduced := (hStageReduction K hK).2 Z z hc hcard
  have hL := hFirstConseq K hK Z (K.indexedBlockRow σ)
  have hloc : ∀ l, Loc (Z l) := hc.1
  obtain ⟨-, -, -, -, -, -, hLogBound, -, -⟩ := hLogHouseBounds (F := A.F) 0 0
  have hKOne2 : 1 ≤ K.k := le_trans (hK.one_le_Q_pow 122) hK.nodes.1
  have hTwoLeK : 2 ≤ K.k := by
    have := hK.hundred_mul_pow_le_pow_nat (i := 0) (j := 122) (by norm_num)
    have := hK.nodes.1
    rw [pow_zero] at *
    omega
  have hKPos : (0 : ℝ) < K.k := by exact_mod_cast hKOne2
  have he1 : 1 ≤ K.invLogPow 60 := hK.one_le_invLogPow le_rfl
  have hπ : K.π / (K.Q : ℝ) ^ 20 ≤ K.π := div_le_self hK.piBound2.1.le (hK.one_le_lam_pow 20)
  have hcc : 1 + 2 ≤ K.Q ^ 59 := by
    have := hK.hundred_mul_pow_le_pow_nat (i := 0) (j := 59) (by norm_num)
    rw [pow_zero] at this
    omega
  have hSTenPi : K.S.StructuralData Z ((10 : ℕ) * K.π) := hReduced.1 hSizeIneq 10 (by norm_num)
  let N : Fin K.k → ℤ := fun v => -((v : ℕ) : ℤ) - 1
  have hNNeg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have hNInj : Function.Injective N := fun v w h => by simp only [N] at h; exact Fin.ext (by omega)
  have hNAbsLe : ∀ v, |N v| ≤ K.k := fun v => by
    have := v.isLt
    simp only [N]
    rw [abs_le]
    constructor <;> omega
  have hNExpBound : ∀ v, |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.hXAux) ≤ Real.exp (z α) := fun v => by
    have h1 : |((N v : ℤ) : ℝ)| ≤ Real.exp K.hXAux := by
      have : |((N v : ℤ) : ℝ)| ≤ (K.k : ℝ) := by
        rw [← Int.cast_abs]
        exact_mod_cast hNAbsLe v
      exact this.trans hK.nodes.2.2.2.2.1
    calc |((N v : ℤ) : ℝ)| * Real.exp (z γ + K.hXAux) ≤ Real.exp K.hXAux * Real.exp (z γ + K.hXAux) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (z γ + 2 * K.hXAux) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (z α) := Real.exp_le_exp.2 hGapLe
  choose g hg using fun v => hReduced.2.1 α γ (N v) hNonzero (hNExpBound v)
  obtain ⟨C, hCSpec, hCBound⟩ := hIntermediateStep K hK Z (K.indexedBlockRow σ) (K.indexedBlockRow σ) α γ a y N g
    (fun v => mapFirstCoordinate (singleCoordinateShear α γ (N v))) hloc hNonzero hIL hNInj hNAbsLe hNodes2 hrp hStageSigma.frame
    fun v => ⟨le_trans (hg v) hπ, hStageSigma.add α γ (N v) hNonzero hAddBound8⟩
  obtain ⟨G, hGSpec, hGBound⟩ := K.S.additionLawsExistIff.saturated_of_lift_base.step C hTwoLeK hNNeg
  rw [hCSpec] at hGSpec
  have hRhoZeroGeOne : (1 : ℝ) ≤ K.ρ₀ := by
    have : 1 ≤ K.ρ₀ :=
      le_trans hK.hCardBound4.2.1 (le_trans (Nat.le_mul_of_pos_left _ (hK.one_le_Q_pow 45)) hK.hCardBound4.1)
    exact_mod_cast this
  have hRatioPos : (0 : ℝ) < K.k / (4 * (K.ρ₀ + 1)) := by positivity
  have hMPrime := hM.of_prime hGSpec hRatioPos
  have hX :
      2 * (K.k * A.D y + boxErrorTerm K.S.c₀ K.k K.ρ₀ K.k) / (K.k / (4 * (K.ρ₀ + 1))) ≤ K.μ := by
    have hKDegBound := hK.D_pos2
    have h1 : K.k * A.D y + boxErrorTerm K.S.c₀ K.k K.ρ₀ K.k ≤ 2 * K.D₀ := by
      have := mul_le_mul_of_nonneg_left hNodes2.2.2 hKPos.le
      linarith [hK.nodes.2.2.1, hK.nodes.2.2.2.2.2.1, hK.low.2.2.1]
    have hKRhoLe : (K.k : ℝ) * K.ρ₀ ≤ K.ρ := by exact_mod_cast hK.nodes.2.1
    have hQPowBound : 100 * (K.Q : ℝ) ^ 0 ≤ (K.Q : ℝ) ^ 20 := hK.hundred_mul_pow_le_pow (by norm_num)
    have h3 : 32 * (K.k * K.ρ₀) * K.D₀ ≤ K.μ := by
      have hl := hK.levelBounds3.2.2
      have hη := hK.eta_le_one
      have hμ := hK.mu_nonneg
      have hRhoDNonneg : 0 ≤ (K.ρ : ℝ) * K.D₀ := by positivity
      rw [pow_zero, mul_one] at hQPowBound
      nlinarith [mul_le_mul_of_nonneg_right hKRhoLe hKDegBound.le]
    rw [div_le_iff₀ hRatioPos, mul_div_assoc', le_div_iff₀ (by positivity)]
    have hOneLeK : (1 : ℝ) ≤ K.k := by exact_mod_cast hKOne2
    have h4 : 16 * (K.ρ₀ + 1) * K.D₀ ≤ 32 * (K.k * K.ρ₀) * K.D₀ := by
      have : (K.ρ₀ + 1 : ℝ) ≤ 2 * (K.k * K.ρ₀) := by nlinarith
      nlinarith
    have h5 : K.μ ≤ K.μ * K.k := le_mul_of_one_le_right hK.mu_nonneg hOneLeK
    nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * (K.ρ₀ + 1))]
  refine hM.mono hMPrime hX fun P _ hP m hm hPm => ?_
  have hPOneLt : (1 : ℝ) < ((P.1 : ℕ) : ℝ) := by exact_mod_cast P.1.2.one_lt
  have hMLogNonneg : 0 ≤ m * Real.log (P.1 : ℕ) := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hPOneLt.le)
  have hu : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| = Real.exp (m * Real.log (P.1 : ℕ)) := by
    rw [Int.cast_pow, Int.cast_natCast, abs_of_nonneg (by positivity), Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  have hPowExpBound : |((((P.1 : ℕ) : ℤ) ^ m : ℤ) : ℝ)| * Real.exp (z γ + K.hXAux) ≤ Real.exp (z α) := by
    rw [hu, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  obtain ⟨g', hg'⟩ := hReduced.2.1 α γ (((P.1 : ℕ) : ℤ) ^ m) hNonzero hPowExpBound
  refine ⟨g', hg', ?_⟩
  have hy : K.WittRepresentable Z (K.indexedBlockRow σ) ((K.k : ℝ≥0) • a) ((K.k : ℝ≥0) • y) (K.k * K.invLogPow 60) 100 1 :=
    hL.hCardBound4 a y (K.invLogPow 60) 100 hNodes2 hrp
  have hsN : ∀ u : ℤ, 0 ≤ u → ∀ v, (u : A.CoordPolynomial) ≠ (N v : A.CoordPolynomial) := fun u hu v h => by
    have := Int.cast_injective h
    linarith [hNNeg v]
  have hZeroHeight : logHouse (0 : A.CoordPolynomial) ≤ 3 * K.J := by
    have := hLogBound 0 0 le_rfl (by simp)
    rw [Int.cast_zero] at this
    linarith [hK.j_pos]
  have h0 := hCBound 0 hZeroHeight (by simpa using hsN 0 le_rfl)
  have hTrivialEq :
      addRowsWithCoefficients (fun _ : Unit => α) (fun _ => γ) (fun _ => (0 : A.CoordPolynomial)) (K.indexedBlockRow σ) = K.indexedBlockRow σ := by
    funext β l
    simp [addRowsWithCoefficients]
  rw [hTrivialEq] at h0
  have d0 := hSecondConseq K hK Z _ _ _ _ _ _ _ 100 99 1 2 hSTenPi hy h0 (by norm_num) (by norm_num) hcc
  have hDistBound : dist y ((K.k : ℝ≥0)⁻¹ • C.eval2 0) ≤ 4 * K.invLogPow 60 := by
    refine dist_inv_smul_le_of_dist_smul_le hKOne2 he1 ?_
    have := d0.1
    rw [d0.2.2.2.2, sub_zero] at this
    exact (le_abs_self _).trans this
  have hPowHeight : logHouse (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoordPolynomial) ≤ 3 * K.J := by
    have := hLogBound _ _ hMLogNonneg hu.le
    linarith [hK.j_pos]
  have hU := hCBound _ hPowHeight (hsN _ (by positivity))
  have hgy := hL.carry Z (mapFirstCoordinate (singleCoordinateShear α γ (((P.1 : ℕ) : ℤ) ^ m))) _ g' _ _ _ 99 1 _ hloc
    (le_trans hg' (by rw [Nat.cast_one, one_mul]; exact hπ)) (hStageSigma.add α γ _ hNonzero hAddBound8) hy
  have d1 := hSecondConseq K hK Z _ _ _ _ _ _ _ 99 99 1 2 hSTenPi hgy hU (by norm_num) (by norm_num) hcc
  have hcomm : g' • ((K.k : ℝ≥0) • y) = (K.k : ℝ≥0) • (g' • y) := A.toEquivariantModel.actOn_smul g' _ y
  have A1 :
      dist (g' • y) ((K.k : ℝ≥0)⁻¹ • C.eval2 (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoordPolynomial)) ≤ 4 * K.invLogPow 60 := by
    refine dist_inv_smul_le_of_dist_smul_le hKOne2 he1 ?_
    have := d1.1
    rw [d1.2.2.2.2, sub_zero, hcomm] at this
    exact (le_abs_self _).trans this
  have hActionComm : g' • (A.bracket2 P.1).centeredLift ((m : ℝ≥0) • y) = (A.bracket2 P.1).centeredLift ((m : ℝ≥0) • (g' • y)) := by
    rw [← (A.placeData_actOn P.1 g' ((m : ℝ≥0) • y) 0 IntegrableChain.o).1]
    exact congrArg _ (A.toEquivariantModel.actOn_smul g' _ y)
  have hGPBound := (hGBound P.1 m).trans (combined_span_mono hK m hP)
  have hcast : (((((P.1 : ℕ) : ℤ) ^ m : ℤ)) : A.CoordPolynomial) = ((P.1 : ℕ) : A.CoordPolynomial) ^ m := by push_cast; rfl
  have e1 := (dist_nu_nat_smul_le P.1 m (g' • y) _).trans
    (mul_le_mul_of_nonneg_left A1 (Nat.cast_nonneg m))
  have hMulBound := (dist_nu_nat_smul_le P.1 m y _).trans (mul_le_mul_of_nonneg_left hDistBound (Nat.cast_nonneg m))
  rw [dist_comm] at hMulBound hGPBound
  rw [hcast] at e1
  have hScaledBound := mul_le_mul_of_nonneg_left (hK.hundred_mul_invLogPow_le (show 59 < 60 by norm_num))
    (Nat.cast_nonneg (α := ℝ) m)
  have hMInvLogNonneg : 0 ≤ (m : ℝ) * K.invLogPow 60 := mul_nonneg (Nat.cast_nonneg m) (hK.errorBound_pos 60).le
  rw [hActionComm]
  calc _ ≤ _ := dist_triangle4 _
        ((A.bracket2 P.1).centeredLift ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.eval2 (((P.1 : ℕ) : A.CoordPolynomial) ^ m)))
        ((A.bracket2 P.1).centeredLift ((m : ℝ≥0) • (K.k : ℝ≥0)⁻¹ • C.eval2 0)) _
    _ ≤ m * (4 * K.invLogPow 60) + m * K.invLogPow 60 + m * (4 * K.invLogPow 60) := add_le_add (add_le_add e1 hGPBound) hMulBound
    _ ≤ m * K.invLogPow 59 := by linarith

end ArithmeticCore.NumberFields.SlopeEstimates.Bounded2
