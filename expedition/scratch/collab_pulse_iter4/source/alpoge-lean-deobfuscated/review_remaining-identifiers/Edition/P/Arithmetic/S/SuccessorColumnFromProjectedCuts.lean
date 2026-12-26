/- Reading edition
Combines projected cut comparisons, iterated digit estimates, and shift model bounds with
explicit error inequalities to establish the successor column.
-/

import P.Arithmetic.P.PreliminaryLevelApproximationFrameworkPart2
import P.PrimeCoordinates.E.EquivariantProjectionAndEntropyBounds
import P.PrimeCoordinates.S.ScaleBoundsAndFiniteDescent

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open ArithmeticCore.Scales (logT tOfScale etaOfScale invLogPow residueRatio)

section Order
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

private theorem approxLe_smul {δ : ℝ} {x y : (SampleDomain → Γ) → W.M.F} (h : ApproxLe δ x y) (c : ℝ≥0) :
    ApproxLe (c * δ) (fun E => c • x E) fun E => c • y E := fun E E' hE => by
  rw [← smul_box, ← smul_box, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (h E E' hE) c.2

private theorem approxLe_mono_error {δ δ' : ℝ} {x y : (SampleDomain → Γ) → W.M.F} (h : ApproxLe δ x y) (hδ : δ ≤ δ') : ApproxLe δ' x y :=
  fun E E' hE => (h E E' hE).trans hδ

omit [AddCommGroup Γ] in
private theorem symmetric_smul2 {x : (SampleDomain → Γ) → W.M.F} (hx : EquivariantPolarFamily x) (c : ℝ≥0) :
    EquivariantPolarFamily fun E => c • x E :=
  ⟨EquivariantPartitions.eqv_smul hx.eqv c, fun E hE => (hx.inFixedPolar E hE).smul c⟩

variable [NeZero p] [W.IsDense]

private theorem le_trans_approxLe (hT : ApproxShiftTransfer) {b : ℝ} {x y z : (SampleDomain → Γ) →
    W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y)
    (hz : Eqv z) (h : Le x y) (h' : ApproxLe b y z) : ApproxLe (2 * b) x z :=
  approx_le_iff_shift_invariant.2 fun E' hRenamed => by
    simpa using hT hx hy (hz.invariant_of_uniform hRenamed) (app_le_app_iff.1 h)
        (approx_le_iff_shift_invariant.1 h' E' hRenamed)

private theorem approxLe_trans_le (hT : ApproxShiftTransfer) {b : ℝ} {x y z : (SampleDomain → Γ) →
    W.M.F} (hx : Eqv x) (hy : EquivariantPolarFamily y)
    (hz : Eqv z) (h : ApproxLe b x y) (h' : Le y z) : ApproxLe (2 * b) x z :=
  approx_le_iff_shift_invariant.2 fun E' hRenamed => by
    simpa using hT hx hy (hz.invariant_of_uniform hRenamed) h (approx_le_iff_shift_invariant.1
        (app_le_app_iff.1 h') E' hRenamed)

omit [NeZero p] in
private theorem norm_le_scaled_sqrt_log_card {x : (SampleDomain → Γ) → W.M.F} {R : ℝ≥0} (hR : 0 < R) (hx : EquivariantPolarFamily x)
    (h : Le x fun E => R • partitionValue W E) {E : SampleDomain → Γ} (hE : Uniform2 E) :
    norm2 (x E) ≤ R * √(Real.log (Fintype.card Γ)) := by
  have h' : Le (fun E => R⁻¹ • x E) (partitionValue W) := by
    simpa [smul_smul, inv_mul_cancel₀ hR.ne'] using h.smul R⁻¹
  have key := EquivariantPartitions.norm_le_sqrt_log_card (symmetric_smul2 hx R⁻¹) h' hE
  rw [normOf_smul] at key
  have hR' : (0 : ℝ) < R := hR
  calc norm2 (x E) = R * (((R⁻¹ : ℝ≥0) : ℝ) * norm2 (x E)) := by push_cast; field_simp
    _ ≤ _ := by gcongr
end Order

section InfiniteDepthScaling
variable [logT] {n a : ℕ} {s : Sc}

private theorem scale_bounds_of_assumptions (h : ScaleAssumptions n a s) :
    (10 : ℝ) ^ 6 ≤ tOfScale s ∧ (2 : ℝ) ^ n ≤ s.J ∧ tOfScale s ^ 2 ≤ s.lam ∧
        1 ≤ s.lam ∧ s.lam ^ 530 ≤ s.J ∧
      tOfScale s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam := by
  obtain ⟨hT, hScaleParam, hbe, -⟩ := h.ok
  have ht : (10 : ℝ) ^ 6 ≤ tOfScale s := (ArithmeticCore.Scales.le_T_of_le_million le_rfl).trans hT
  have hOneLeT4 : 1 ≤ tOfScale s := le_trans (by norm_num) ht
  have hE : tOfScale s ^ ((12 * a + 12) * (n + 1) + 9) ≤ s.lam :=
    (pow_le_pow_right₀ hOneLeT4 h.exponent).trans hScaleParam
  have hOneLe23 : 1 ≤ s.lam := (one_le_pow₀ hOneLeT4).trans hE
  have hLamPowLeJ : s.lam ^ 530 ≤ s.J := (pow_le_pow_right₀ hOneLe23 logT.be_lower_bound).trans hbe
  have hl : s.lam ≤ s.lam ^ 530 := le_self_pow₀ hOneLe23 (by norm_num)
  refine ⟨ht, ?_, (pow_le_pow_right₀ hOneLeT4 (by nlinarith)).trans hE, hOneLe23, hLamPowLeJ, hE⟩
  calc (2 : ℝ) ^ n ≤ tOfScale s ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) n
    _ ≤ tOfScale s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ hOneLeT4 (by nlinarith)
    _ ≤ s.J := hE.trans (hl.trans hLamPowLeJ)

private theorem sizeParams_integerLift_of_budget_le (h : ScaleAssumptions n a s) {q : ℕ} [NeZero q] {X : SampleDomain →
    ZMod q} (hX : Uniform2 X)
    (hq : s.budget n 10 1 ≤ q) : HasUniformPrimePowerApproximations s n 10 (lift2 X) := by
  obtain ⟨-, hScaleBound, -, hOneLe23, hLamPowLeJ, -⟩ := scale_bounds_of_assumptions h
  have hIndexJ : 1 ≤ s.J := hOneLe23.trans ((le_self_pow₀ hOneLe23 (by norm_num)).trans hLamPowLeJ)
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  have : NeZero ((p.1 : ℕ) ^ n) := ⟨(pow_pos p.1.2.pos n).ne'⟩
  have hbase : s.J ^ (10 * n + 60) ≤ (q : ℝ) := by
    have h1 : (s.budget n 10 1 : ℝ) ≤ q := by exact_mod_cast hq
    refine le_trans ?_ h1
    simp only [Sc.budget, Sc.baseSizeBound, pow_one]
    push_cast
    have := Nat.le_ceil (s.J ^ ((n + 4) * 10 + 20))
    rw [show (n + 4) * 10 + 20 = 10 * n + 60 by ring] at this ⊢
    linarith
  have hp : ((p.1 : ℕ) : ℝ) ≤ 2 * s.J ^ 10 := p.2.2
  have hpn : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 5 ≤ q := by
    push_cast
    calc ((p.1 : ℕ) : ℝ) ^ n * s.J ^ 5 ≤ (2 * s.J ^ 10) ^ n * s.J ^ 5 := by gcongr
      _ = 2 ^ n * s.J ^ (10 * n + 5) := by ring
      _ ≤ s.J * s.J ^ (10 * n + 5) := by gcongr
      _ = s.J ^ (10 * n + 6) := by ring
      _ ≤ s.J ^ (10 * n + 60) := pow_le_pow_right₀ hIndexJ (by omega)
      _ ≤ q := hbase
  have hm : (p.1 : ℕ) ^ n ≤ q := by
    have : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hIndexJ)).trans hpn
    exact_mod_cast this
  obtain ⟨E, hE, -, hτ⟩ := FiniteProbability.exists_indep_mod_approx hm hX (FiniteProbability.indep_const_unit hX.1)
  refine ⟨E, hE, ?_⟩
  have hrs : project2 ((p.1 : ℕ) ^ n) (lift2 X) = fun ω => ((X ω).val : ZMod ((p.1 : ℕ) ^ n)) :=
    funext fun ω => by simp [project2, lift2]
  rw [hrs]
  refine hτ.trans ?_
  have hqPos : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hJPowFivePos : (0 : ℝ) < s.J ^ 5 := by positivity
  rw [div_le_iff₀ hqPos, inv_pow]
  have key : (((p.1 : ℕ) ^ n : ℕ) : ℝ) ≤ q / s.J ^ 5 := by rw [le_div_iff₀ hJPowFivePos]; exact hpn
  have : q / s.J ^ 5 ≤ 2 * (s.J ^ 5)⁻¹ * q := by
    rw [div_eq_inv_mul]
    nlinarith [inv_pos.2 hJPowFivePos]
  linarith
end InfiniteDepthScaling

section CutParameters

private theorem sqrt_le_of_le_sq {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 2) : √x ≤ c :=
  (Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hc).le

private theorem combined_scale_error_bounds {P Θ ε ρ t l J σ e d : ℝ} (ht : 10 ^ 6 ≤ t) (hρ : 1 ≤ ρ) (hΘ : 202 * ρ ≤ Θ)
    (hε : 0 < ε) (h6 : t ^ 6 ≤ ε ^ 3 * l) (hSigmaNonneg5 : 0 ≤ σ) (hσ1 : σ ≤ 1) (hSigmaSq : σ ^ 2 = t * ε) (hP : 1 ≤ P)
    (hl : 40 * ρ * P * t ^ 2 ≤ l) (hIndexJ : l ^ 530 ≤ J) (he : e = P * ε * l) (hd : d = P * σ * l) :
    30 ≤ e ∧ 3 * (6 * P * l * t ^ 2) ≤ l ^ 2 ∧ 3 * (3 * P * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) ≤ l ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) ≤ J ∧
    ρ * (6 * (6 * P * l * t ^ 2) + 4 * l * t ^ 2) + l * t ^ 2 + 2 ≤ 6 * (P * Θ) * l * t ^ 2 ∧
    ρ * (6 * (3 * P * l ^ 255) + 2 * l ^ 255) + l ^ 138 ≤ 3 * (P * Θ) * l ^ 255 ∧
    9 * P * ε + 9 * P * ε + (2 * (9 * P * ε) + l⁻¹ ^ 1) + (2 * (9 * P * ε) + l⁻¹ ^ 1 + 3 * l⁻¹ ^ 1) ≤
      9 * (P * Θ) * ε ∧
    2 * (9 * P * ε) + l⁻¹ ^ 1 + 2 * l⁻¹ ^ 1 ≤ 9 * (P * Θ) * ε ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)))) + 2 * ρ * (12 * e) + 1 + 1 ≤ P * Θ * σ * l ∧
    2 * (ρ * (6 * d + 2 * √(20 * l * t * (19 * e)) + 2 * (12 * e)) + 1 +
      2 * √(6 * ρ * l * t * (ρ * (7 * e) + 2 * ρ * (12 * e) + 5))) ≤ P * Θ * σ * l ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 5 ≤ 2 * (P * Θ * ε * l) ∧
    ρ * (7 * e) + 2 * ρ * (12 * e) + 4 ≤ P * Θ * ε * l := by
  have hOneLeT4 : 1 ≤ t := le_trans (by norm_num) ht
  have hOneLeTSq : 1 ≤ t ^ 2 := one_le_pow₀ hOneLeT4
  have hP0 : 0 ≤ P := by linarith
  have hRhoNonneg : 0 ≤ ρ := by linarith
  have hThetaNonneg : 0 ≤ Θ := by linarith
  have htEpsLeOne : t * ε ≤ 1 := by rw [← hSigmaSq]; nlinarith
  have hEpsLeOne : ε ≤ 1 := by nlinarith
  have hEpsLeSigma : ε ≤ σ := (pow_le_pow_iff_left₀ hε.le hSigmaNonneg5 two_ne_zero).1 (by rw [hSigmaSq]; nlinarith)
  have hPTSqLeRhoPTSq : P * t ^ 2 ≤ ρ * P * t ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hρ (by positivity : 0 ≤ P * t ^ 2)]
  have hRhoPLeRhoPTSq : ρ * P ≤ ρ * P * t ^ 2 := le_mul_of_one_le_right (by positivity) hOneLeTSq
  have hA : 1 ≤ ρ * P := one_le_mul_of_one_le_of_one_le hρ hP
  have hOneLe23 : 1 ≤ l := by linarith
  have hLamPos8 : 0 ≤ l := by linarith
  have hEpsCubeLeEps : ε ^ 3 ≤ ε := by
    have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have htPowSixLeEpsL : t ^ 6 ≤ ε * l := h6.trans (mul_le_mul_of_nonneg_right hEpsCubeLeEps hLamPos8)
  have hMillionLeTPowSix : 10 ^ 6 ≤ t ^ 6 := le_trans ht (le_self_pow₀ hOneLeT4 (by norm_num))
  have hEpsLLePEpsL : ε * l ≤ P * (ε * l) := le_mul_of_one_le_left (by linarith) hP
  subst he hd
  have hThirtyLePEpsL : 30 ≤ P * ε * l := by linarith
  have hed : P * ε * l ≤ P * σ * l := by gcongr
  have hThirtyLePSigmaL : 30 ≤ P * σ * l := hThirtyLePEpsL.trans hed
  have hltPEpsLLePSigmaLSq : l * t * (P * ε * l) ≤ (P * σ * l) ^ 2 := by
    have hPLePSq : P ≤ P ^ 2 := by nlinarith
    have : l * t * (P * ε * l) = P * (σ ^ 2 * l ^ 2) := by rw [hSigmaSq]; ring
    rw [this]
    linarith [mul_le_mul_of_nonneg_right hPLePSq (by positivity : 0 ≤ σ ^ 2 * l ^ 2)]
  have hlt : 30 * (l * t) ≤ (P * σ * l) ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hThirtyLePEpsL (by positivity : 0 ≤ l * t)]
  have hs1 : √(20 * l * t * (19 * (P * ε * l))) ≤ 20 * (P * σ * l) :=
    sqrt_le_of_le_sq (by positivity) (by linarith [sq_nonneg (P * σ * l)])
  have hSqrtBound : √(6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5)) ≤
      14 * (ρ * (P * σ * l)) := by
    refine sqrt_le_of_le_sq (by positivity) ?_
    have e1 : 6 * ρ * l * t * (ρ * (7 * (P * ε * l)) + 2 * ρ * (12 * (P * ε * l)) + 5) =
        186 * (ρ ^ 2 * (l * t * (P * ε * l))) + ρ * (30 * (l * t)) := by ring
    rw [e1]
    have f1 := mul_le_mul_of_nonneg_left hltPEpsLLePSigmaLSq (sq_nonneg ρ)
    have f2 := mul_le_mul_of_nonneg_left hlt hRhoNonneg
    have hRhoMulSqLeRhoSqMulSq : ρ * (P * σ * l) ^ 2 ≤ ρ ^ 2 * (P * σ * l) ^ 2 := by
      have : ρ ≤ ρ ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
    linarith [mul_nonneg (sq_nonneg ρ) (sq_nonneg (P * σ * l))]
  have hPSigmaLLeRhoPSigmaL : P * σ * l ≤ ρ * (P * σ * l) := le_mul_of_one_le_left (by positivity) hρ
  have hRhoPEpsLLeRhoPSigmaL : ρ * (P * ε * l) ≤ ρ * (P * σ * l) := mul_le_mul_of_nonneg_left hed hRhoNonneg
  have hThirtyLeRhoPEpsL : 30 ≤ ρ * (P * ε * l) := hThirtyLePEpsL.trans (le_mul_of_one_le_left (by positivity) hρ)
  have hThetaMulPSigmaL := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * σ * l)
  have hThetaMulPEpsL := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * ε * l)
  have hRhoMulScaleLe := mul_le_mul_of_nonneg_left hs1 hRhoNonneg
  have hinv : l⁻¹ ^ 1 ≤ P * ε := by
    rw [pow_one, inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hPε : 0 ≤ P * ε := by positivity
  have hPEpsLeRhoPEps : P * ε ≤ ρ * (P * ε) := le_mul_of_one_le_left hPε hρ
  have hX := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * (l * t ^ 2))
  have hY := mul_le_mul_of_nonneg_left hP (by positivity : 0 ≤ ρ * l ^ 255)
  have hOneLeLTSq : 1 ≤ l * t ^ 2 := one_le_mul_of_one_le_of_one_le hOneLe23 hOneLeTSq
  have hOneLeLPow255 : 1 ≤ l ^ 255 := one_le_pow₀ hOneLe23
  have hlPow138LePow255 : l ^ 138 ≤ l ^ 255 := pow_le_pow_right₀ hOneLe23 (by norm_num)
  have hlMulPow255LeJ : l * l ^ 255 ≤ J := by
    calc l * l ^ 255 = l ^ 256 := by ring
      _ ≤ l ^ 530 := pow_le_pow_right₀ hOneLe23 (by norm_num)
      _ ≤ J := hIndexJ
  have hRhoPTSqNonneg : 0 ≤ ρ * P * t ^ 2 := by positivity
  have hPLePTSq : P ≤ P * t ^ 2 := le_mul_of_one_le_right hP0 hOneLeTSq
  have hEighteenPTSqLeL : 18 * P * t ^ 2 ≤ l := by linarith
  have hTwentyRhoPLeL : 20 * (ρ * P) ≤ l := by linarith
  have hNinePLeL : 9 * P ≤ l := by linarith
  have hEighteenPTSqMulL := mul_le_mul_of_nonneg_right hEighteenPTSqLeL hLamPos8
  have hlBoundMulL := mul_le_mul_of_nonneg_right hl hLamPos8
  have hTwentyRhoPMulLPow255 := mul_le_mul_of_nonneg_right hTwentyRhoPLeL (by positivity : 0 ≤ l ^ 255)
  have hNinePMulLPow255 := mul_le_mul_of_nonneg_right hNinePLeL (by positivity : 0 ≤ l ^ 255)
  have hAMulLTSq := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l * t ^ 2)
  have hAMulLPow255 := mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ l ^ 255)
  have hThetaMulPLTSq := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * (l * t ^ 2))
  have hThetaMulPLPow255 := mul_le_mul_of_nonneg_right hΘ (by positivity : 0 ≤ P * l ^ 255)
  have hThetaMulPEps := mul_le_mul_of_nonneg_right hΘ hPε
  refine ⟨hThirtyLePEpsL, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩
end CutParameters

private theorem abs_integerLift_le_modulus2 {q : ℕ} [NeZero q] (X : SampleDomain → ZMod q) (ω : SampleDomain) :
    |(lift2 X ω : ℝ)| ≤ q := by
  simp only [lift2]
  push_cast
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast (ZMod.val_lt _).le

theorem successor_column (hPrimeParameterBounds2 : PrimeParameterBounds) (hScaleBounds : ScaleBounds) (hThreePointCut :
    threePointCutEstimate)
    (hRationalApproximation : RationalApproximation) (hProjectedCutExistence : ProjectedCutExistence)
        (hProjectedCutComparison : ProjectedCutComparison) (hShiftedParameterComparison : ShiftedParameterComparison)
    (hIteratedPreEstimate : IteratedPreEstimate) (hApproxShiftTransfer : ApproxShiftTransfer) (hApproximationShiftBounds :
        ApproximationShiftBounds)
    (hShiftLevelExistence : ShiftLevelExistence) (hShiftLevelLowerBound : ShiftLevelLowerBound)
        (hProjectedUpperComparison : ProjectedUpperComparison) : SuccessorColumn := by
  intro _ A d C n a s _ _ _ 𝒮 T hA hadm k j hkj hjn h1 h0
  obtain ⟨y, hy2, hyProp, hyL⟩ := h1
  obtain ⟨y', hyPrime, hyPrimeProp, hyPrimeApprox⟩ := h0
  have hPrimeBounds2 := hPrimeParameterBounds2 hadm
  obtain ⟨hRhoIneq, hDepthBound, h6, hsq, -, -, hAlgSize, hLogLt⟩ := hScaleBounds hadm
  obtain ⟨ht, -, hLevelScaleBound, hOneLe23, hLamPowLeJ, hLevelScaleAux⟩ := scale_bounds_of_assumptions hadm
  have hOneLeT4 : 1 ≤ tOfScale s := le_trans (by norm_num) ht
  have hEncodingNonneg : 0 ≤ tOfScale s := by linarith
  have hOneLeWidthDenom : (1 : ℝ) ≤ widthDenominator n a s := by exact_mod_cast hRhoIneq
  have hε : 0 < firstErrorBound n a s := pow_pos (inv_pos.2 (by linarith)) _
  have hOneLeAux : 1 ≤ errorScaleFactor a s := by linarith
  have hSigmaNonneg5 := Real.sqrt_nonneg (tOfScale s * firstErrorBound n a s)
  have hσ1 : √(tOfScale s * firstErrorBound n a s) ≤ 1 := by nlinarith [one_le_pow₀ (n := n + 1) hOneLeAux]
  have hSigmaSq : √(tOfScale s * firstErrorBound n a s) ^ 2 = tOfScale s *
      firstErrorBound n a s := Real.sq_sqrt (by positivity)
  have hLamCoeEq : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith)
  have hn : (n : ℝ) ≤ tOfScale s := (ArithmeticCore.Scales.le_T (n : ℝ)).trans hadm.ok.1
  have hScaleLeLam : 40 * (widthDenominator n a s : ℝ) * errorScaleFactor a s ^ k *
      tOfScale s ^ 2 ≤ s.lam := by
    have hScaleCoeEq : (widthDenominator n a s : ℝ) = 8 * n * tOfScale s ^ (2 * a) :=
        Real.coe_toNNReal _ (by positivity)
    have hk : errorScaleFactor a s ^ k ≤ tOfScale s ^ ((2 * a + 2) * n) := by
      rw [errorScaleFactor, ← pow_mul]
      exact pow_le_pow_right₀ hOneLeT4 (Nat.mul_le_mul_left _ (by omega))
    have hEncodingCubeLower : (320 : ℝ) ≤ tOfScale s ^ 3 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) ht 3)
    rw [hScaleCoeEq]
    calc 40 * (8 * n * tOfScale s ^ (2 * a)) * errorScaleFactor a s ^ k *
        tOfScale s ^ 2
        ≤ 40 * (8 * tOfScale s * tOfScale s ^ (2 * a)) *
            tOfScale s ^ ((2 * a + 2) * n) * tOfScale s ^ 2 := by gcongr
      _ = 320 * tOfScale s ^ (2 * a + (2 * a + 2) * n + 3) := by ring
      _ ≤ tOfScale s ^ 3 * tOfScale s ^ (2 * a + (2 * a + 2) * n + 3) := by gcongr
      _ = tOfScale s ^ (2 * a + (2 * a + 2) * n + 6) := by ring
      _ ≤ tOfScale s ^ ((12 * a + 12) * (n + 1) + 9) := pow_le_pow_right₀ hOneLeT4 (by nlinarith)
      _ ≤ s.lam := hLevelScaleAux
  obtain ⟨n1, hISupFinTwoEqMax, sampleDegrees, hPeriodLeft, hPeriodRight, hMonoLeft, hSmall, hDenomNeZero,
      hSmallVal, hRatioZeroOne, hUniformBound, hFirstBound, hRatioOneThreeNe⟩ :=
    combined_scale_error_bounds (e := errorScaleFactor a s ^ k * firstErrorBound n a s * s.lam) (d :=
        errorScaleFactor a s ^ k * √(tOfScale s * firstErrorBound n a s) *
        s.lam) ht hOneLeWidthDenom
      hDepthBound hε h6 hSigmaNonneg5 hσ1 hSigmaSq (one_le_pow₀ hOneLeAux) hScaleLeLam hLamPowLeJ rfl rfl
  rw [← show s.invLambdaPow 1 = s.lam⁻¹ ^ 1 from rfl] at hDenomNeZero hSmallVal
  set θ := upperLevel (enlargedWidth n a s) s.lambdaNNReal with hThetaDef
  have h7 : ∀ p : PrimeInDyadicInterval 10 s.J, 7 ≤ (p.1 : ℕ) := fun p => (hPrimeBounds2 p).1.seven_le_p
  choose y₄ hProjectedCut using fun p => hProjectedCutExistence (W := (𝒮 p).W) θ (h7 p) (hy2 p) (hyPrime p)
  have hθ : (θ : ℝ) ≤ 2 * s.lam := by
    have hη : 0 ≤ enlargedWidth n a s := add_nonneg (by unfold etaOfScale; positivity) (by positivity)
    rw [hThetaDef, upperLevel, Real.coe_toNNReal', hLamCoeEq]
    exact max_le (by nlinarith) (by linarith)
  have hBudgetMono : ∀ {i i' : ℕ}, i ≤ i' → s.budget n 10 i ≤ s.budget n 10 i' := fun h => by
    have hb : 1 ≤ s.baseSizeBound n 10 := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by
      have : (1 : ℝ) ≤ s.J := hOneLe23.trans ((le_self_pow₀ hOneLe23 (by norm_num)).trans hLamPowLeJ)
      positivity)).ne'
    exact Nat.add_le_add_right (Nat.pow_le_pow_right hb h) 2
  have hTwoLeBudgetOne := s.two_le_budget n 10 1
  have hTwoLeBudgetK := s.two_le_budget n 10 (2 * n + 50 - k)
  have : NeZero (s.budget n 10 1) := ⟨by omega⟩
  have : NeZero (s.budget n 10 (2 * n + 50 - k)) := ⟨by omega⟩
  obtain ⟨B, -, -⟩ := exists_box_of_distinct_indices hTwoLeBudgetK hTwoLeBudgetOne (firstIndex := 0) (secondIndex :=
      1) fun h => Nat.zero_ne_one (congrArg Prod.snd h)
  have hX : Uniform2 B.X := ImportedChain.nondegenerate_coord2 hTwoLeBudgetK B.firstIndex
  have hY : Uniform2 B.Y := ImportedChain.nondegenerate_coord2 hTwoLeBudgetOne B.secondIndex
  have hPointAtSixNondegenerate : Uniform2 B.pointAtSix := hX.rename2 _
  have h1K : s.budget n 10 1 ≤ s.budget n 10 (2 * n + 50 - k) := hBudgetMono (by omega)
  obtain ⟨u1, huOneSpec2, huOneApprox⟩ := hyL (lift2 B.X) (sizeParams_integerLift_of_budget_le hadm hX h1K)
      (abs_integerLift_le_modulus2 B.X)
  obtain ⟨u0, huZeroSpec2, huZeroApprox⟩ := hyPrimeApprox (lift2 B.Y) (sizeParams_integerLift_of_budget_le hadm hY le_rfl)
    fun ω => (abs_integerLift_le_modulus2 B.Y ω).trans (by exact_mod_cast hBudgetMono (by omega))
  obtain ⟨u, b, hu, hbSpec, hAuxFamilyProp⟩ := hThreePointCut (𝒮 := 𝒮) (k := 2 * n + 50 - k) (j := j) B (θ := θ) (y := y) (y₄ := y₄)
    (y' := y') hA hadm (by omega) (by omega) hjn hθ huOneSpec2 huZeroSpec2 hISupFinTwoEqMax sampleDegrees n1 (fun p =>
        ⟨hy2 p, hyPrime p⟩) hProjectedCut huOneApprox huZeroApprox
  have hJ1 : (1 : ℝ) ≤ s.J := hOneLe23.trans ((le_self_pow₀ hOneLe23 (by norm_num)).trans hLamPowLeJ)
  have hj1 : j + 1 ≤ n := hjn
  have hK' : 2 * n + 49 - k + 1 = 2 * n + 50 - k := by omega
  have hpn : ∀ p : PrimeInDyadicInterval 10 s.J, ((p.1 : ℕ) : ℝ) ^ n ≤ 2 * (s.budget n 10 (2 * n + 49 - k) : ℝ) := fun p =>
    (hPrimeBounds2 p).2.2.2.trans (by
      have : (s.budget n 10 1 : ℝ) ≤ s.budget n 10 (2 * n + 49 - k) := by exact_mod_cast hBudgetMono (by omega)
      linarith only [this, (by positivity : (0 : ℝ) ≤ s.budget n 10 1)])
  have hsize : ∀ p : PrimeInDyadicInterval 10 s.J, 2 * ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ 2 * (s.budget n 10 (2 * n + 49 - k) : ℝ) ∧
      2 * (s.budget n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ (s.budget n 10 (2 * n + 50 - k) : ℕ) ∧
      Real.log (s.budget n 10 (2 * n + 50 - k) : ℕ) ≤ s.J := fun p => by
    have hp1 : (1 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast (p.1.2.one_lt).le
    refine ⟨?_, ?_, ?_⟩
    · have := (hPrimeBounds2 p).2.2.2
      have h2 : ((p.1 : ℕ) : ℝ) ^ (j + 1) ≤ ((p.1 : ℕ) : ℝ) ^ n := pow_le_pow_right₀ hp1 hj1
      have h3 : (s.budget n 10 1 : ℝ) ≤ s.budget n 10 (2 * n + 49 - k) := by exact_mod_cast hBudgetMono (by omega)
      linarith only [this, h2, h3]
    · have := hAlgSize (2 * n + 49 - k)
      rw [hK'] at this
      calc 2 * (s.budget n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 5 ≤ 2 * (s.budget n 10 (2 * n + 49 - k) : ℝ) * s.J ^ 45 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hJ1 (by norm_num)) (by positivity)
        _ ≤ _ := this
    · have hle : (s.budget n 10 (2 * n + 50 - k) : ℝ) ≤ (size n s 0 : ℕ) := by exact_mod_cast hBudgetMono (by omega)
      have hpos : (0 : ℝ) < s.budget n 10 (2 * n + 50 - k) := by exact_mod_cast (by omega : 0 < s.budget n 10 (2 * n + 50 - k))
      have hLamPos8 : 0 ≤ Real.log (size n s 0 : ℕ) := Real.log_nonneg (by
        exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (s.two_le_budget n 10 (3 *       n + 51 - 0)))
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hadm.order
      have hLamLeJ : s.lam ≤ s.J := (le_self_pow₀ hOneLe23 (by norm_num)).trans hLamPowLeJ
      calc Real.log (s.budget n 10 (2 * n + 50 - k) : ℕ) ≤ Real.log (size n s 0 : ℕ) := Real.log_le_log hpos hle
        _ ≤ 400 * n * Real.log (size n s 0 : ℕ) := le_mul_of_one_le_left hLamPos8 (by linarith only [hn1])
        _ ≤ s.J := by linarith only [hLogLt, hLevelScaleBound, hLamLeJ]
  have hShiftParams : ∀ p, ShiftModelParameters B.pointAtSix id (b p) (j + 1) (2 * (s.budget n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨hPointAtSixNondegenerate.1, hPointAtSixNondegenerate, hbSpec p, hsize p⟩
  have hScaledShiftParams : ∀ p, ShiftModelParameters B.pointAtSix id (widthDenominator n a s • b p) (j + 1)
      (2 * (s.budget n 10 (2 * n + 49 - k) : ℝ)) s.J := fun p =>
    ⟨hPointAtSixNondegenerate.1, hPointAtSixNondegenerate, EquivariantPartitions.fixed_smul (hbSpec p) _, hsize p⟩
  have hPointImplication := fun p (hp : ∀ E : SampleDomain → ZMod ((p.1 : ℕ) ^ n), Uniform2 E →
      prob (fun ω => E ω ≠ project2 _ (lift2 B.pointAtSix) ω) ≤ s.J⁻¹ ^ 4 / 2 →
      dist (b p) ((y₄ p).up n E) ≤ 12 * (errorScaleFactor a s ^ k * firstErrorBound n a s * s.lam)) =>
    hApproximationShiftBounds (widthDenominator n a s) (hPrimeBounds2 p).1 hj1 (hShiftParams p) (hProjectedCut p).1 (hpn p) hp
  choose Y hShiftLevel using fun p => hShiftLevelExistence (W := (𝒮 p).W) s.lambdaNNReal (hScaledShiftParams p)
  have hErrorBound : ForMostGoodPrimes (2 * (9 * errorScaleFactor a s ^ k * firstErrorBound n a s) +
      s.invLambdaPow 1) fun p =>
      dist (A.reduceFiltration p.1 (widthDenominator n a s • u)) ((𝒮 p).pushforward (widthDenominator n a s • b p)) ≤
        widthDenominator n a s * (7 * (errorScaleFactor a s ^ k * firstErrorBound n a s * s.lam)) ∧
      ApproxPrimeShift B.pointAtSix id (widthDenominator n a s • b p) (j + 1) (2 * (s.budget n 10 (2 * n + 49 - k) : ℝ)) s.J
        (2 * widthDenominator n a s * (12 * (errorScaleFactor a s ^ k * firstErrorBound n a s * s.lam))) :=
    hAuxFamilyProp.mono le_rfl fun p hp => ⟨by
      rw [ArithmeticModel.reduce_smul, TowerTransport.pushforward_smul, MetricCone.dist_smul_smul]
      exact mul_le_mul_of_nonneg_left hp.1 (widthDenominator n a s).2, (hPointImplication p hp.2.2).1⟩
  obtain ⟨hRatApproxSpec, hGrowthUpper⟩ := hRationalApproximation (𝒮 := 𝒮) (k := 2 * n + 49 - k) (j :=
      j + 1) (Q := s.budget n 10 (2 * n + 50 - k))
    (Z := B.pointAtSix) (x := id) (v := widthDenominator n a s • u) (b := fun p => widthDenominator n a s • b p) (Y :=
        Y) hA hadm (by omega) (by omega)
    hj1 (hBudgetMono (by omega)) (hu.smul hA _) hPeriodLeft hPeriodRight hScaledShiftParams hShiftLevel hErrorBound
  refine ⟨Y, fun p => (hShiftLevel p).1, ?_, fun V hV hVProp => ?_⟩
  swap
  · rw [show 2 * n + 50 - (k + 1) = 2 * n + 49 - k by omega] at hVProp
    obtain ⟨w, hw, hwBound⟩ := hGrowthUpper V hV hVProp
    rw [pow_succ (errorScaleFactor a s) k]
    exact ⟨w, hw.mono hMonoLeft hSmall, hwBound.mono hSmallVal hRatioOneThreeNe⟩
  rw [pow_succ (errorScaleFactor a s) k, Nat.add_sub_add_right]
  refine (((hyProp.conj2 hyPrimeProp).conj2 hAuxFamilyProp).conj2 hRatApproxSpec).mono hDenomNeZero fun p ⟨⟨⟨H1,
      H0⟩, Hc⟩, Hp⟩ => ⟨?_, ?_, fun E hE => (Hp E hE).trans hFirstBound⟩
  ·
    obtain ⟨hLowBound, hqAux, hLowEstimate2⟩ := hShiftedParameterComparison (L :=
        T.low p) (hPrimeBounds2 p).1 (hPrimeBounds2 p).2.2.1 (hPrimeBounds2 p).2.1 hRhoIneq rfl hjn
    have hLowCompare := (hProjectedCutComparison (h7 p) hqAux (hy2 p) (hyPrime p) (hProjectedCut p) hEncodingNonneg Hc.2.1).1 H1.1 H0.1
    have r := symmetric_smul2 hqAux.symmetric2.1 s.lambdaNNReal
    have hLowTransfer := le_trans_approxLe hApproxShiftTransfer r.eqv (symmetric_smul2 hqAux.symmetric2.2.2 _)
      (EquivariantPartitions.eqv_smul (hProjectedCut p).1 _) hLowEstimate2 (approxLe_smul hLowCompare (widthDenominator n a s))
    have lm := hShiftLevelLowerBound (hPrimeBounds2 p).1 hj1 (hScaledShiftParams p) (hShiftLevel p) r (hqAux.le.1.smul s.lambdaNNReal)
      ((hPointImplication p Hc.2.2).2.1 _ _ r.eqv (hqAux.le.1.smul s.lambdaNNReal) hLowTransfer)
    exact approxLe_mono_error lm (by rw [hLamCoeEq]; exact hRatioZeroOne)
  ·
    obtain ⟨hU, hSizeEstimate, hHighBound, hHighAux⟩ := hIteratedPreEstimate (L := T.high p) (i := j - k) (j :=
        j) (hPrimeBounds2 p).1 (hPrimeBounds2 p).2.2.1 hRhoIneq
      (Nat.sub_le j k) hjn
    have hHighSucc := H1.2.1
    rw [show j + 1 - k = j - k + 1 by omega] at hHighSucc
    have hHighCompare := (hProjectedCutComparison (h7 p) hSizeEstimate (hy2 p) (hyPrime p)
        (hProjectedCut p) hEncodingNonneg Hc.2.1).2 hHighSucc H0.2.1
    have hR : (0 : ℝ≥0) < upperScaleNN (enlargedWidth n a s) s.lambdaNNReal :=
      lt_of_lt_of_le (by rw [← NNReal.coe_pos, hLamCoeEq]; linarith) (hPrimeBounds2 p).1.le.2.1
    have hcard : √(Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ (j + 1))))) ≤ tOfScale s := by
      refine sqrt_le_of_le_sq hEncodingNonneg ?_
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have hp0 : 0 ≤ Real.log ((p.1 : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast (p.1.2.one_lt).le)
      have hjSuccLeN : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj1
      exact (mul_le_mul_of_nonneg_right hjSuccLeN hp0).trans (hPrimeBounds2 p).1.logModulusBounds.1
    have hPointSuccProp : ∀ E : SampleDomain → ZMod ((p.1 : ℕ) ^ (j + 1)), Uniform2 E →
        norm2 (widthDenominator n a s • hU E) ≤ 2 * widthDenominator n a s * s.lambdaNNReal *
            tOfScale s := fun E hE => by
      rw [normOf_smul, hLamCoeEq]
      have h1 := norm_le_scaled_sqrt_log_card hR hSizeEstimate.symmetric2.2.2 hSizeEstimate.le.2.2 hE
      have h2 : (upperScaleNN (enlargedWidth n a s) s.lambdaNNReal : ℝ) ≤ 2 * s.lam := by
        rw [← hLamCoeEq]; exact_mod_cast (hPrimeBounds2 p).1.le.2.2
      have h3 : norm2 (hU E) ≤ 2 * s.lam * tOfScale s :=
        h1.trans (mul_le_mul h2 hcard (Real.sqrt_nonneg _) (by linarith))
      calc (widthDenominator n a s : ℝ) * norm2 (hU E) ≤ widthDenominator n a s * (2 * s.lam * tOfScale s) :=
            mul_le_mul_of_nonneg_left h3 (widthDenominator n a s).2
        _ = _ := by ring
    have hHighEstimate2 := hProjectedUpperComparison (hPrimeBounds2 p).1 hj1 (hScaledShiftParams p) (hShiftLevel p)
        (symmetric_smul2 hSizeEstimate.symmetric2.2.2 _) hRhoIneq hPointSuccProp hHighBound
      ((hPointImplication p Hc.2.2).2.2 hU _ hHighCompare) Hp
    have hz : EquivariantPolarFamily (iteratedPrependLevel (T.high p) (j - k) (j + 1)) := by
      rcases Nat.eq_zero_or_pos (j - k) with h | h
      · rw [h]
        exact ((T.high p).good (j + 1)).symmetric2
      · obtain ⟨i, hi⟩ : ∃ i, j - k = i + 1 := ⟨j - k - 1, by omega⟩
        rw [hi]
        exact (hIteratedPreEstimate (L := T.high p) (i := i) (j := j) (hPrimeBounds2 p).1 (hPrimeBounds2 p).2.2.1 hRhoIneq
            (by omega) hjn).choose_spec.1.symmetric2.1
    have hHighTransfer := approxLe_trans_le hApproxShiftTransfer (hShiftLevel p).1 hHighBound
        (EquivariantPartitions.eqv_smul hz.eqv _) hHighEstimate2 hHighAux
    exact approxLe_mono_error hHighTransfer (by rw [hLamCoeEq]; exact hUniformBound)

end ArithmeticCore.E.PreliminaryApproximation
