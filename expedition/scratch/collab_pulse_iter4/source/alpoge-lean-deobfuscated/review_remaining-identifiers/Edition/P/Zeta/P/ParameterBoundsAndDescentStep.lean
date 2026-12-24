/- Reading edition
Assembles numeric parameter inequalities for large thresholds, monotonicity of modulus
domination, a triangle estimate for shifted projections, and an almost-everywhere prime
statement for reduction distances.
-/

module

public import P.Zeta.W.WindowLiftAndScaleCoarsening
import P.Zeta.T.TruncatedDominatedFilter
import P.Zeta.F.FilterParameterMonotonicity
import P.ZeroEstimates.R.RationalApproximationOfLatticeVectors
import P.ZeroEstimates.R.RationalBoxSumApproximation
import P.ZeroEstimates.P.ProjectionApproximationAcrossPrimes
import P.ZeroEstimates.C.CorePushforwardCompatibility
import P.PrimeCoordinates.C.CutOutWeightProjections
import P.PrimeCoordinates.C.CoordinateBlocksAndIndependentCopies
import P.PrimeCoordinates.L.LocalConfigurationsAndEventProbabilities
import P.PrimeCoordinates.P.PartitionElementsAndEntropyGeometry
import P.PrimeCoordinates.R.RenamingGroupFixedProjection
import P.PrimeCoordinates.R.RationalFiniteDegreeElements

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.WindowStability

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

section BoundLemmas

theorem log_card_residue_box_le {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {L : ℝ}
    (hL : ∀ i, Real.log (Q i) ≤ L) :
    Real.log (Fintype.card (ResidueBox (κ := κ) Q)) ≤ (κ * (m + 1) : ℕ) * L := by
  have hpos : ∀ α : CoordIndex2 κ m, (Q α.2 : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (Q α.2)
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod fun α _ => hpos α]
  calc ∑ α : CoordIndex2 κ m, Real.log (Q α.2) ≤ ∑ _α : CoordIndex2 κ m, L := Finset.sum_le_sum fun α _ => hL α.2
    _ = (κ * (m + 1) : ℕ) * L := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [CoordIndex2, Fintype.card_prod, Fintype.card_fin]

theorem div_T_le_low_digit_sum_three (sc : InfiniteDepthScaling) (hT : (10 : ℝ) ^ 5000 ≤ sc.T) : 270 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
  have hBillionLeT : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity) hBillionLeT
  clear hT
  set u := sc.T ^ ((1 : ℝ) / 27) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hTPos4 _
  have hUPow3 : u ^ 27 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos4.le]
    norm_num
  have hLowDigitSumEqInv : PrimePowerApproximation.lowDigitSum sc 3 = u⁻¹ := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [hu, ← Real.rpow_neg hTPos4.le]
    norm_num
  have hu2 : 2 ≤ u := by
    by_contra h
    push_neg at h
    have h1 : u ^ 27 < 2 ^ 27 := pow_lt_pow_left₀ h hu0.le (by norm_num)
    have h2 : (2 : ℝ) ^ 27 < 10 ^ 9 := by norm_num
    linarith
  have hTwoPowLeU : (2 : ℝ) ^ 26 ≤ u ^ 26 := pow_le_pow_left₀ (by norm_num) hu2 26
  have hk : u⁻¹ * u ^ 27 = u ^ 26 := by
    field_simp
  rw [hLowDigitSumEqInv, ← hUPow3, div_le_iff₀ (by positivity), hk]
  linarith

theorem isModuliDominated_mono {m : ℕ} {K K' : ℝ} (hK : K' ≤ K) {Q : Fin (m + 1) → ℕ} (hQ : isModuliDominated K Q) :
    isModuliDominated K' Q := by
  intro i
  refine le_trans (Finset.sum_le_sum fun l _ => ?_) (hQ i)
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem threshold_param_bounds {T θ : ℝ} (hT : 100 ≤ T) (hThetaNonneg19 : 0 ≤ θ) (hThetaLe14 : θ ≤ 5 * T) :
    0 < 1 / T ^ 2 ∧ 1 / T ^ 2 ≤ 1 / 10 ^ 4 ∧ 1 / T ^ 2 ≤ 1 / T ∧ θ * (1 / T ^ 2) ≤ 5 / T ∧
      θ * (20 * T * (1 + Real.log (T / (1 / T ^ 2)))) ≤ 400 * T ^ 3 ∧
      0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ∧ θ * (2000 * (T + 1)) ≤ 20000 * T ^ 2 := by
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hTenFourthLeTSq : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have hTDivInvSq : T / (1 / T ^ 2) = T ^ 3 := by field_simp
  have hLogTLeT : Real.log T ≤ T := (Real.log_le_sub_one_of_pos hTPos4).trans (by linarith)
  have hLogTNonneg : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hRs : 20 * T * (1 + Real.log (T / (1 / T ^ 2))) ≤ 80 * T ^ 2 := by
    rw [hTDivInvSq, Real.log_pow]
    push_cast
    nlinarith
  have hThresholdNonneg : 0 ≤ 20 * T * (1 + Real.log (T / (1 / T ^ 2))) := by
    rw [hTDivInvSq, Real.log_pow]
    push_cast
    positivity
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hTenFourthLeTSq,
    one_div_le_one_div_of_le hTPos4 (by nlinarith), ?_, ?_, hThresholdNonneg, ?_⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) hTPos4]
    nlinarith
  · have := mul_le_mul hThetaLe14 hRs hThresholdNonneg (by linarith)
    nlinarith
  · have := mul_le_mul hThetaLe14 (show 2000 * (T + 1) ≤ 4000 * T by linarith) (by positivity) (by linarith)
    nlinarith

theorem growth_param_bounds {T G extraTerm2 auxParam : ℝ} (hT : 100 ≤ T) (hTLeG : T ≤ G) (hAlgebraAux : extraTerm2 ≤ 400 * T ^ 3) (hParamNonneg4 : 0 ≤ extraTerm2)
    (hAuxLe6 : auxParam ≤ 20000 * T ^ 2) :
    100 ≤ G ^ 30 ∧ 1 / G ^ 30 ≤ 1 / T ^ 2 ∧ G ^ 10 ≤ G ^ 30 ∧ extraTerm2 ≤ G ^ 30 ∧ auxParam ≤ G ^ 30 ∧
      G ^ 10 + extraTerm2 + 1 / T ^ 2 ≤ G ^ 30 ∧
      G ^ 10 + auxParam + 10 ^ 4 * (G ^ 10 + extraTerm2 + 1) * Real.log (G ^ 30) ≤ G ^ 30 ∧
      0 < ⌈G ^ 26⌉₊ ∧ (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 ∧
      2 * (G ^ 10 + extraTerm2 + 1 / T ^ 2) / Real.sqrt (⌈G ^ 26⌉₊ : ℝ) ≤ 4 / T ∧
      2 * (G ^ 10 + extraTerm2 + 1 / T ^ 2) / Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) ≤ 4 / T := by
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hGPos8 : (0 : ℝ) < G := by linarith
  have hOneLeG5 : (1 : ℝ) ≤ G := by linarith
  have hHundredLeG : (100 : ℝ) ≤ G := by linarith
  have hTCubeLeGCube : T ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ hTPos4.le hTLeG 3
  have hTSqLeGSq : T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ hTPos4.le hTLeG 2
  have hTenSixthLeGCube : (10 : ℝ) ^ 6 ≤ G ^ 3 :=
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ G ^ 3 := pow_le_pow_left₀ (by norm_num) hHundredLeG 3
  have hTenFourthLeGSq : (10 : ℝ) ^ 4 ≤ G ^ 2 :=
    calc (10 : ℝ) ^ 4 = 100 ^ 2 := by norm_num
      _ ≤ G ^ 2 := pow_le_pow_left₀ (by norm_num) hHundredLeG 2
  have hMulGCubeLeGTen : 10 ^ 6 * G ^ 3 ≤ G ^ 10 :=
    calc 10 ^ 6 * G ^ 3 ≤ G ^ 7 * G ^ 3 :=
          mul_le_mul_of_nonneg_right (hTenSixthLeGCube.trans (pow_le_pow_right₀ hOneLeG5 (by norm_num))) (by positivity)
      _ = G ^ 10 := by ring
  have hGTenLeThirty : G ^ 10 ≤ G ^ 30 := pow_le_pow_right₀ hOneLeG5 (by norm_num)
  have hGFifteenLeThirty : G ^ 15 ≤ G ^ 30 := pow_le_pow_right₀ hOneLeG5 (by norm_num)
  have hδ : 1 / T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have hSumLeTwoGTen : G ^ 10 + extraTerm2 + 1 / T ^ 2 ≤ 2 * G ^ 10 := by nlinarith
  have hTwoGTenLeGThirty : 2 * G ^ 10 ≤ G ^ 30 :=
    calc 2 * G ^ 10 ≤ G ^ 20 * G ^ 10 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeG 20))
            (by positivity)
      _ = G ^ 30 := by ring
  have hBAuxBound : auxParam ≤ G ^ 10 := by
    have : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hOneLeG5 (by norm_num)
    nlinarith
  have hLogGThirtyLe : Real.log (G ^ 30) ≤ 30 * G := by
    rw [Real.log_pow]; push_cast
    nlinarith [Real.log_le_sub_one_of_pos hGPos8]
  have hLogGThirtyNonneg : 0 ≤ Real.log (G ^ 30) := Real.log_nonneg (one_le_pow₀ hOneLeG5)
  have hSumLe42 : G ^ 10 + auxParam + 10 ^ 4 * (G ^ 10 + extraTerm2 + 1) * Real.log (G ^ 30) ≤ G ^ 30 := by
    have h1 : G ^ 10 + extraTerm2 + 1 ≤ 2 * G ^ 10 := by nlinarith
    have h2 : 10 ^ 4 * (G ^ 10 + extraTerm2 + 1) * Real.log (G ^ 30) ≤ 10 ^ 4 * (2 * G ^ 10) * (30 * G) :=
      mul_le_mul (by linarith) hLogGThirtyLe hLogGThirtyNonneg (by positivity)
    have h3 : 10 ^ 4 * (2 * G ^ 10) * (30 * G) ≤ G ^ 14 :=
      calc 10 ^ 4 * (2 * G ^ 10) * (30 * G) = 6 * 10 ^ 5 * (G * G ^ 10) := by ring
        _ ≤ G ^ 3 * (G * G ^ 10) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 14 := by ring
    have h5 : 2 * G ^ 10 ≤ G ^ 14 :=
      calc 2 * G ^ 10 ≤ G ^ 4 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeG 4))
              (by positivity)
        _ = G ^ 14 := by ring
    have hTwoGPow14Le15 : 2 * G ^ 14 ≤ G ^ 15 :=
      calc 2 * G ^ 14 ≤ G * G ^ 14 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = G ^ 15 := by ring
    linarith
  have hGPowLeCeil : G ^ 26 ≤ (⌈G ^ 26⌉₊ : ℝ) := Nat.le_ceil _
  have hNPos7 : 0 < ⌈G ^ 26⌉₊ := by
    have : (0 : ℝ) < ⌈G ^ 26⌉₊ := lt_of_lt_of_le (by positivity) hGPowLeCeil
    exact_mod_cast this
  have hCeilLe10 : (⌈G ^ 26⌉₊ : ℝ) ≤ G ^ 30 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ G ^ 26 by positivity)
    have h2 : G ^ 26 + 1 ≤ G ^ 30 :=
      calc G ^ 26 + 1 ≤ G ^ 26 + G ^ 26 := by linarith [one_le_pow₀ (n := 26) hOneLeG5]
        _ = 2 * G ^ 26 := by ring
        _ ≤ G ^ 4 * G ^ 26 :=
          mul_le_mul_of_nonneg_right (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hHundredLeG 4))
            (by positivity)
        _ = G ^ 30 := by ring
    linarith
  have hGPow12SqLeCeil : (G ^ 12) ^ 2 ≤ (⌈G ^ 26⌉₊ : ℝ) * (1 / 32) := by
    have e : G ^ 26 * (1 / 32) = G ^ 2 / 32 * (G ^ 12) ^ 2 := by ring
    have h1 : (G ^ 12) ^ 2 ≤ G ^ 26 * (1 / 32) := by
      rw [e]
      have : (1 : ℝ) ≤ G ^ 2 / 32 := by rw [le_div_iff₀ (by norm_num)]; linarith
      nlinarith [pow_pos hGPos8 12]
    nlinarith
  have hGPow12LeSqrtScaled : G ^ 12 ≤ Real.sqrt ((⌈G ^ 26⌉₊ : ℝ) * (1 / 32)) := by
    rw [← Real.sqrt_sq (pow_pos hGPos8 12).le]; exact Real.sqrt_le_sqrt hGPow12SqLeCeil
  have hGPow12LeSqrtCeil : G ^ 12 ≤ Real.sqrt (⌈G ^ 26⌉₊ : ℝ) :=
    hGPow12LeSqrtScaled.trans (Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) ⌈G ^ 26⌉₊]))
  have hq : ∀ q : ℝ, G ^ 12 ≤ q → 2 * (G ^ 10 + extraTerm2 + 1 / T ^ 2) / q ≤ 4 / T := by
    intro q hq
    have hqPos : 0 < q := lt_of_lt_of_le (by positivity) hq
    rw [div_le_div_iff₀ hqPos hTPos4]
    have h1 : T * G ^ 10 ≤ G ^ 12 :=
      calc T * G ^ 10 ≤ G ^ 2 * G ^ 10 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = G ^ 12 := by ring
    have h2 : 2 * (G ^ 10 + extraTerm2 + 1 / T ^ 2) * T ≤ 4 * G ^ 12 := by nlinarith
    nlinarith
  exact ⟨by nlinarith, one_div_le_one_div_of_le (by positivity) (hTSqLeGSq.trans (pow_le_pow_right₀ hOneLeG5 (by norm_num))),
    hGTenLeThirty, by nlinarith, by linarith, hSumLeTwoGTen.trans hTwoGTenLeGThirty, hSumLe42, hNPos7, hCeilLe10, hq _ hGPow12LeSqrtCeil, hq _ hGPow12LeSqrtScaled⟩

end BoundLemmas

section ScaleEstimates5

variable {K : Type} [Field K] {W : EquivariantModel K} (c : Core W)

theorem dist_shiftIncrement_le {Γ : Type} {X : SampleDomain → Γ} {model6 : SignedDigitExpansion} (hB : model6.Is X) (θ : ℝ≥0) {q : PartitionPath CoordSlot} (hq : q.IsFinitelyAdapted)
    (hneg : model6.neg2 c.W' = c.W'.F q) {a μ μ' ρ σ : W.M.F} (ha : Invariant2 X a) {δ₁ e δ δ₂ : ℝ}
    (h1 : dist μ (ρ ⊞₂ θ • σ) ≤ δ₁) (h2 : dist ρ a ≤ e) (h3 : dist σ (W.F q) ≤ δ)
    (h4 : ∀ z : c.W'.M.F, dist μ' (c.shiftIncrement (stabilizerProj X z)) ≤ dist μ (c.shiftIncrement z) + δ₂)
    (y : c.W'.M.F) (hy : FixedByFiniteCoordStabilizer y) :
    dist μ' (c.shiftIncrement (cut2 c.W' θ y)) ≤ 3 * dist a (c.shiftIncrement y) + (δ₁ + e + θ * δ + δ₂) := by
  have hloc : Loc X := hB.compare_of_coordinate_dependence
  set y' := stabilizerProj X y with hy'
  have hYPrimeCond : Invariant2 X y' := EventMeasure.fixed_proj X y
  have hShiftYPrimeEq : c.shiftIncrement y' = stabilizerProj X (c.shiftIncrement y) := ZeroEstimates.shiftIncrement_stabilizerProj c hloc y
  have hda : dist a (c.shiftIncrement y') ≤ dist a (c.shiftIncrement y) := by
    have hl := (CompleteCATZeroSpace.lipschitz_proj ((stabilizer_fixed_closed_subcone X).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone X).2)).dist_le_mul a (c.shiftIncrement y)
    have hpa : stabilizerProj X a = a := EventMeasure.stabilizer_proj_eq_of_fixed2 ha
    rw [hShiftYPrimeEq]
    calc dist a (stabilizerProj X (c.shiftIncrement y)) = dist (stabilizerProj X a) (stabilizerProj X (c.shiftIncrement y)) := by rw [hpa]
      _ ≤ dist a (c.shiftIncrement y) := by simpa [stabilizerProj] using hl
  have hDistYPrimeYLe : dist y' y ≤ 2 * dist a (c.shiftIncrement y) := by
    rw [← c.isometry_pushforward.dist_eq]
    have := dist_triangle (c.shiftIncrement y') a (c.shiftIncrement y)
    rw [dist_comm (c.shiftIncrement y') a] at this
    linarith
  have hCutOutYPrimeEq : cut2 c.W' θ y' = stabilizerProj X (y' ⊞₂ θ • c.W'.F q) := by
    rw [signedStep_eq hB hYPrimeCond θ, hneg]
  have hz : c.shiftIncrement (y' ⊞₂ θ • c.W'.F q) = c.shiftIncrement y' ⊞₂ θ • W.F q := by
    rw [c.pushforward_add, c.pushforward_smul]
    congr 2
    exact c.F q hq
  have hμ : dist μ (c.shiftIncrement (y' ⊞₂ θ • c.W'.F q)) ≤ δ₁ + (e + dist a (c.shiftIncrement y) + θ * δ) := by
    rw [hz]
    have hb := MetricCone.dist_box_eq_of_compatible ρ (θ • σ) (c.shiftIncrement y') (θ • W.F q)
    rw [MetricCone.dist_smul_smul] at hb
    have hρ := dist_triangle ρ a (c.shiftIncrement y')
    have hθ := mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg θ)
    linarith [dist_triangle μ (ρ ⊞₂ θ • σ) (c.shiftIncrement y' ⊞₂ θ • W.F q)]
  have hCutOutStep := h4 (y' ⊞₂ θ • c.W'.F q)
  rw [← hCutOutYPrimeEq] at hCutOutStep
  have hlip : dist (cut2 c.W' θ y') (cut2 c.W' θ y) ≤ dist y' y := dist_weight_cut_le (Invariant2.fixed_by_finite_coord_stabilizer hYPrimeCond hloc) hy θ
  rw [← c.isometry_pushforward.dist_eq] at hlip
  have hDistShiftNonneg : 0 ≤ dist a (c.shiftIncrement y) := dist_nonneg
  linarith [dist_triangle μ' (c.shiftIncrement (cut2 c.W' θ y')) (c.shiftIncrement (cut2 c.W' θ y))]

end ScaleEstimates5

section Setup2

set_option maxHeartbeats 800000 in
theorem reduction_dist_le_most_primes (w : ZeroEstimates.Setup2) (ω : PrimeWeights2) {Γ : Type} [Fintype Γ] {X : SampleDomain → Γ} (hX : Uniform2 X)
    {x : w.A.M.F} (hx : Invariant2 X x) {T G : ℝ} (hT : 100 ≤ T) (hTLeG : T ≤ G) (hΛ : G ^ 4200 ≤ ω.Λ)
    (hcard : Real.log (Fintype.card Γ) ≤ T ^ 2) {r₀ : w.A.M.F} (hr₀ : IsRat w.d r₀ (G ^ 10) (G ^ 10))
    (hReductionAux3 : dist r₀ x ≤ 100 / T) (θ : ℝ≥0) (hThetaLe14 : (θ : ℝ) ≤ 5 * T) :
    ω.ForMostGoodPrimes (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer y →
      dist (w.A.restrictValue P (cut2 w.A.toEquivariantModel θ x)) ((w.core P).shiftIncrement (cut2 (w.core P).W' θ y)) ≤
        3 * dist (w.A.restrictValue P x) ((w.core P).shiftIncrement y) + 270 / T := by
  have hTPos4 : (0 : ℝ) < T := by linarith
  have hGPos8 : (0 : ℝ) < G := by linarith
  have hOneLeG5 : (1 : ℝ) ≤ G := by linarith
  have hThetaNonneg19 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have hind : PrimeCoordinates.Indep X (fun _ : SampleDomain => ()) := by
    refine ⟨hX.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => ?_⟩
    rw [Locality.prob_eq_one (A := fun ω => (fun _ : SampleDomain => ()) ω = z) (fun _ => Subsingleton.elim _ _),
      mul_one]
    exact Locality.prob_congr (fun ω => ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩)
  obtain ⟨model6, hMappedB, -⟩ := Uniform2.exists_representative_of_blocks hX hind
  have hMovedPath : ((PartitionPath.negStep ⊤ model6.I).move model6.g.1).IsFinitelyAdapted := (negStep_top_adapted model6.I).move model6.g.2
  have hModelAux5 : ∀ {K' : Type} [Field K'] (W : EquivariantModel K'),
      model6.neg2 W = W.F ((PartitionPath.negStep ⊤ model6.I).move model6.g.1) := by
    intro K' _ W
    rw [SignedDigitExpansion.neg2, indexElement]
    exact smul_F_of_adapted model6.g (negStep_top_adapted model6.I)
  have hCutOutEqProj : cut2 w.A.toEquivariantModel θ x =
      stabilizerProj X (x ⊞₂ θ • w.A.toEquivariantModel.F ((PartitionPath.negStep ⊤ model6.I).move model6.g.1)) := by
    rw [signedStep_eq hMappedB hx θ, hModelAux5]
  have hNormLeT : norm2 (partitionValue w.A.toEquivariantModel X) ≤ T := by
    have h2 : norm2 (partitionValue w.A.toEquivariantModel X) ^ 2 ≤ T ^ 2 := by
      rw [normFromZero_partitionElement_sq hX.1, Uniform2.H hX]; exact hcard
    nlinarith [normOf_nonneg (partitionValue w.A.toEquivariantModel X)]
  have hnN : norm2 (model6.neg2 w.A.toEquivariantModel) = norm2 (partitionValue w.A.toEquivariantModel X) := by
    have ho : model6.top w.A.toEquivariantModel ⊞₂ model6.neg2 w.A.toEquivariantModel = 0 := SignedDigitExpansion.of_equiv2 (W := w.A.toEquivariantModel) model6
    have e := dist_self_box (model6.top w.A.toEquivariantModel) (model6.neg2 w.A.toEquivariantModel)
    rw [ho] at e
    have e2 := dist_self_box (0 : w.A.M.F) (model6.top w.A.toEquivariantModel)
    rw [zero_box] at e2
    rw [← e, dist_comm, e2, SignedDigitExpansion.Is.top hMappedB]
  obtain ⟨hDeltaNonneg, hδ1, hDeltaProp, hScaleProp, hAlgebraAux, hThresholdNonneg, hAuxLe6⟩ := threshold_param_bounds hT hThetaNonneg19 hThetaLe14
  obtain ⟨s, hs, hsProp, hsP⟩ := exists_rat_near_adapted w.additionLawsExistIff hMovedPath (σ := T) (by linarith) hDeltaNonneg (by linarith)
    (by rw [← hModelAux5, hnN]; exact hNormLeT)
  have hθs := IsRat.smul w.additionLawsExistIff hs θ
  obtain ⟨hHundredLeS, hSDelta, hGTenLeThirty, hScaleLower12, hScaleUpper7, hScaleAux22, hSumLe42, hNPos7, hCeilLe10, hqLower, hTwoLe⟩ :=
    growth_param_bounds hT hTLeG hAlgebraAux (mul_nonneg hThetaNonneg19 hThresholdNonneg) hAuxLe6
  have hGThirtyPowTenLe : (G ^ 30) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hOneLeG5 (by norm_num)).trans hΛ
  have hGOneFortyLeLambda : (G ^ 30) ^ 140 ≤ ω.Λ := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hOneLeG5 (by norm_num)).trans hΛ
  obtain ⟨u, hu, hud, huProp⟩ := exists_rat_box_sum_approx w.additionLawsExistIff ω hHundredLeS hSDelta (by linarith) hGTenLeThirty hScaleLower12 hGTenLeThirty hScaleUpper7 hGThirtyPowTenLe hr₀ hθs
  obtain ⟨u', hu', hUPrimeAux2, hUPrimeBound⟩ := w.exists_rat_near_projection_core ω hHundredLeS hSDelta (by linarith) hScaleAux22 hSumLe42 hX.1 hu
    hNPos7 hCeilLe10 (σ := 1 / 32) (by norm_num) (by norm_num) hGOneFortyLeLambda
  refine PrimeWeights2.ForMostGoodPrimes.mono ω (PrimeWeights2.ForMostGoodPrimes.conj2 ω huProp hUPrimeBound) (by linarith) fun P _ hP => ?_
  obtain ⟨⟨hb1, -⟩, hPRight⟩ := hP
  intro y hy
  have hw : dist (cut2 w.A.toEquivariantModel θ x) u' ≤ 100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := by
    rw [hCutOutEqProj]
    have hl := (CompleteCATZeroSpace.lipschitz_proj ((stabilizer_fixed_closed_subcone X).1.closed_convex_nonempty (stabilizer_fixed_closed_subcone X).2)).dist_le_mul
      (x ⊞₂ θ • w.A.toEquivariantModel.F ((PartitionPath.negStep ⊤ model6.I).move model6.g.1)) u
    have hl' : dist (stabilizerProj X (x ⊞₂ θ • w.A.toEquivariantModel.F ((PartitionPath.negStep ⊤ model6.I).move model6.g.1))) (stabilizerProj X u) ≤
        dist (x ⊞₂ θ • w.A.toEquivariantModel.F ((PartitionPath.negStep ⊤ model6.I).move model6.g.1)) u := by simpa [stabilizerProj] using hl
    have hb := MetricCone.dist_box_eq_of_compatible x (θ • w.A.toEquivariantModel.F ((PartitionPath.negStep ⊤ model6.I).move model6.g.1)) r₀ (θ • s)
    rw [MetricCone.dist_smul_smul] at hb
    have hs' : dist (w.A.toEquivariantModel.F ((PartitionPath.negStep ⊤ model6.I).move model6.g.1)) s ≤ (1 / T ^ 2) := by
      rw [dist_comm]; exact hsProp
    have hThetaMulS := mul_le_mul_of_nonneg_left hs' hThetaNonneg19
    have t1 := dist_triangle (x ⊞₂ θ • w.A.toEquivariantModel.F ((PartitionPath.negStep ⊤ model6.I).move model6.g.1)) (r₀ ⊞₂ θ • s) u
    have t2 := dist_triangle (stabilizerProj X (x ⊞₂ θ • w.A.toEquivariantModel.F ((PartitionPath.negStep ⊤ model6.I).move model6.g.1))) (stabilizerProj X u) u'
    rw [dist_comm r₀ x] at hReductionAux3
    rw [dist_comm (r₀ ⊞₂ θ • s) u, dist_comm (stabilizerProj X u) u'] at *
    linarith
  have hDistReduceLe : dist (w.A.restrictValue P (cut2 w.A.toEquivariantModel θ x)) (w.A.restrictValue P u') ≤
      100 / T + θ * (1 / T ^ 2) + 2 * (1 / T ^ 2) + 4 / T := (lipschitz_reduce P _ _).trans hw
  have ha : Invariant2 X (w.A.restrictValue P x) := by
    intro g hg
    rw [← reduce_smul_action, hx g hg]
  have h1 : dist (w.A.restrictValue P u) (w.A.restrictValue P r₀ ⊞₂ θ • w.A.restrictValue P s) ≤ (1 / T ^ 2) := by
    rw [← ArithmeticModel.reduce_smul]; exact hb1
  have h2 : dist (w.A.restrictValue P r₀) (w.A.restrictValue P x) ≤ 100 / T := (lipschitz_reduce P r₀ x).trans hReductionAux3
  have hc := dist_shiftIncrement_le (w.core P) hMappedB θ hMovedPath (hModelAux5 _) ha h1 h2 (hsP P) hPRight y hy
  have hTi : 0 ≤ 1 / T := by positivity
  have hHundredDivT : 100 / T = 100 * (1 / T) := by ring
  have hDivTwoSeventy : 270 / T = 270 * (1 / T) := by ring
  have hFourDiv : 4 / T = 4 * (1 / T) := by ring
  have hFiveDiv : 5 / T = 5 * (1 / T) := by ring
  linarith [dist_triangle (w.A.restrictValue P (cut2 w.A.toEquivariantModel θ x)) (w.A.restrictValue P u')
    ((w.core P).shiftIncrement (cut2 (w.core P).W' θ y))]

end Setup2

theorem exists_constants_band_descent (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ sc' : InfiniteDepthScaling, ScaleBounds7 c sc' g → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → sc'.n = m →
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], isModuliDominated ((g.β * sc.T) ^ c) Q' →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ K : ∀ i, w.VanishingWeights sc' (Q' i) (Cone.prefixProfile sc'.n ((scaleWindow g i₀ kl logTwoSteps).indicator fun _ => (1 : ℝ≥0))),
    ∀ B : SampleDomain → ResidueBox (κ := κ) Q', Uniform2 B →
      sc.ω.ForMostGoodPrimes (1 / 16) fun P => ∀ y : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer y →
        dist (w.A.restrictValue P ((windowFamily (κ := κ) ϖ R' K).Y B)) ((w.core P).shiftIncrement (cut2 (w.core P).W' (5 * m) y)) ≤
          3 * dist (w.A.restrictValue P ((combineNodes ϖ R' fun v => placeModFamily (κ := κ) K v).Y B)) ((w.core P).shiftIncrement y) + PrimePowerApproximation.lowDigitSum sc 3 := by
  obtain ⟨c₁, hc₁⟩ := ZetaTheory.Filter.UniformProfileFilter.exists_truncated_dominated_filter
  refine ⟨0, c₁ + 4300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS R' hR1 hRBound sc' hscPrime hω hT hG hn Q' _ hQ hQProp K B hB
  have hDivTLeLowDigitSum : 270 / sc.T ≤ PrimePowerApproximation.lowDigitSum sc 3 := div_T_le_low_digit_sum_three sc hE.prime_power_scale_of_bounds.1
  have hΛ : sc.G ^ (c₁ + 4300) ≤ sc.ω.Λ := hE.lambdaLe
  have hΘ := hS.theta_ge_hundred
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hMLeTheta : (m : ℝ) ≤ Θ := (Nat.cast_le.mpr hS.mLeR).trans hS.r_le
  have hThetaPowLeT : ∀ k, k ≤ c₁ + 4300 → Θ ^ k ≤ sc.T := fun k hk =>
    (pow_le_pow_right₀ hOneLeTheta hk).trans hS.baseLe2
  obtain ⟨⟨⟨-, -⟩, -, hEInnerLeft, hEInnerRight, -⟩, -, -, -⟩ := id hE
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hOneLeG5 : (1 : ℝ) ≤ sc.G := by linarith
  have hTSqLeTPow : sc.T ^ 2 ≤ sc.T ^ (c₁ + 4300) := pow_le_pow_right₀ (by linarith) (by omega)
  have hβ : sc.T ^ 2 ≤ g.β := hTSqLeTPow.trans hEInnerRight
  have hExpIndexLeT : Real.exp (i₀ * g.η) ≤ sc.T := by
    refine le_trans (Real.exp_le_exp.mpr ?_) hEInnerLeft
    have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (Nat.le_add_right i₀ logTwoSteps).trans hS.indexLe
    exact mul_le_mul_of_nonneg_right this g.etaPos.le
  have he1 : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.etaPos.le; positivity)
  have hTPrimeLeVarpi : sc'.T ≤ ϖ := by
    rw [hT, hS.varpiEq]
    have : sc.T ≤ 2 / 5 * g.β := by nlinarith
    nlinarith
  have hVarpiLeBetaTPrime : (ϖ : ℝ) ≤ g.β * sc'.T := by
    rw [hT, hS.varpiEq]
    have hBetaNonneg : 0 ≤ g.β := g.betaPos.le
    nlinarith
  have hOneLeBetaT : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hThetaCubeLeT : Θ ^ 3 ≤ sc.T := hThetaPowLeT 3 (by omega)
  have hmLeT : (m : ℝ) ≤ sc.T := by nlinarith [pow_le_pow_right₀ hOneLeTheta (show 1 ≤ 3 by omega)]
  have hx := (hc₁ w sc' g (hscPrime.mono (by omega)) Θ hΘ (by rw [hT]; exact hThetaPowLeT c₁ (by omega)) κ m hS.one_le_m3
    hMLeTheta hS.kappaLe ϖ R' hTPrimeLeVarpi hVarpiLeBetaTPrime (by rw [hG]; exact hR1) (by rw [hG]; exact hRBound) Q'
    (by rw [hT]; exact isModuliDominated_mono (pow_le_pow_right₀ hOneLeBetaT (by omega)) hQ) (by rw [hT]; exact hQProp)
    _ K B hB).1
  clear hc₁
  rw [hG, hT] at hx
  obtain ⟨r₀, hr₀, hReductionAux3⟩ := hx
  have hfix := (combineNodes ϖ R' fun v => placeModFamily (κ := κ) K v).fix B hB
  have hcard : Real.log (Fintype.card (ResidueBox (κ := κ) Q')) ≤ sc.T ^ 2 := by
    refine (log_card_residue_box_le (κ := κ) (L := sc.T) Q' fun i => (hQProp i).trans ?_).trans ?_
    · exact (half_le_self (by positivity)).trans (Real.rpow_le_self_of_one_le (by linarith) (by norm_num))
    · push_cast
      have hκ : (κ : ℝ) ≤ Θ := hS.kappaLe
      have : (κ : ℝ) * (m + 1) ≤ sc.T := by
        have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (2 * Θ) := mul_le_mul hκ (by linarith) (by positivity) (by linarith)
        have h2 : Θ * (2 * Θ) ≤ Θ ^ 3 :=
          calc Θ * (2 * Θ) = 2 * Θ ^ 2 := by ring
            _ ≤ Θ * Θ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Θ)
            _ = Θ ^ 3 := by ring
        linarith
      nlinarith
  have hGPow4200LeLambda : sc.G ^ 4200 ≤ sc.ω.Λ := (pow_le_pow_right₀ hOneLeG5 (by omega)).trans hΛ
  have hThetaLe14 : ((5 * (m : ℝ≥0) : ℝ≥0) : ℝ) ≤ 5 * sc.T := by push_cast; linarith
  have hMainStep := reduction_dist_le_most_primes w sc.ω hB hfix hHundredLeT hTLeG hGPow4200LeLambda hcard hr₀ hReductionAux3 (5 * (m : ℝ≥0)) hThetaLe14
  refine PrimeWeights2.ForMostGoodPrimes.mono _ hMainStep le_rfl fun P _ hP y hy => ?_
  have h := hP y hy
  have hxi : (windowFamily (κ := κ) ϖ R' K).Y B =
      cut2 w.A.toEquivariantModel (5 * (m : ℝ≥0)) ((combineNodes ϖ R' fun v => placeModFamily (κ := κ) K v).Y B) := rfl
  rw [hxi]
  linarith

end ZetaTheory.Filter.WindowStability
