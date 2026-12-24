/- Reading edition
Defines an order bound at infinity and uses order estimates to control coordinate distance
and local pairings for suitable combined points.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.Zeta.C.CapApproximationAtShiftedPoints
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.ZeroEstimates.D.DegreeAndLocalPairingErrorBound
public import P.Zeta.E.ErrorBoundFromLocalPairingAndDegree
public import P.ZeroEstimates.P.ProjectiveReductionDegreeDeficiency
public import P.ZeroEstimates.L.LocalPairingProjectiveReductionBounds
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.G.GaloisIntegerLiftBounds
public import P.Zeta.C.CapOrderErrorArithmetic
public import P.Zeta.B.BaseMomentPairingAtInfinity
public import P.Zeta.C.CapFiberDistanceAtInfinity
public import P.Zeta.S.SwappedLocalPairingLowerBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SphereCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)


def inftyOrderBound (eps3 : ℝ) : ℝ := D.cur.k * D.transfer16.betaScale2 * (D.hi * eps3 + g.β * sc.T ^ 2 * sc.T ^ (-8 : ℤ))

theorem endomorphism_orders_infty_le (w₀ : C) (V₀ : SampleDomain → 𝓞 L) (hLoc19 : Loc V₀)
    (hpr : prob (fun o => V₀ o ≠ D.transfer16.V none o + D.ul w₀ * D.transfer16.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc D.transfer16.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.transfer16.U γ)) x) (eps3 : ℝ) (hθ₀ : 0 ≤ eps3)
    (hθ : pairing2 (S.reduce2 x) (D.stepFiber D.transfer16.X) ≤ D.hDigitSumMem + eps3) (q : ℕ) (hq : 2 * betaScaleIndex sc g ≤ q) :
    S.res.filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ D.inftyOrderBound eps3 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hBetaPos : 0 < g.β := g.betaPos
  have hBetaLeActivity : g.β ≤ D.transfer16.betaScale2 := D.transfer16.betaLower
  have hActivityPos : 0 < D.transfer16.betaScale2 := lt_of_lt_of_le hBetaPos hBetaLeActivity
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) D.width_params_exist.1.2.2.2.1
  have hOneLeHi : 1 ≤ D.hi := le_trans hOneLeBeta (le_trans D.lamLower D.lo_le)
  have hHiNonneg : 0 ≤ D.hi := by linarith
  obtain ⟨hCurrentSpec, -, -⟩ := nondegenerate_pair_iff.1 D.transfer16.exists_uniform_multiplier_of_lifts
  have hoff : ∀ v, D.transfer16.τ • (0 : 𝓞 L) ≠ ((D.cur.cN v : ℤ) : 𝓞 L) := by
    intro v h
    rw [_root_.smul_zero] at h
    have h1 : D.cur.cN v = 0 := by exact_mod_cast h.symm
    have := (D.cur.cN_bounds v).2
    omega
  have hLogHouseZeroLeTSq : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T ^ 2 := by
    simp [NumberField.house]; positivity
  have hcard : (Fintype.card (ResidueVector w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [w.card_copy_sum, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [← Real.exp_log (pow_pos hN _), Real.log_pow]
    exact Real.exp_le_exp.2 (by linarith [D.transfer16.cardBounds.2])
  have hNeLiftProp : prob (fun o => (fun v => lift2 (w.galoisConjugateBasis 1) v) (D.transfer16.X o) ≠
      D.transfer16.V none o + (0 : 𝓞 L) * D.transfer16.V (some (.inr D.transfer16.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    have : (fun o => (fun v => lift2 (w.galoisConjugateBasis 1) v) (D.transfer16.X o) ≠
        D.transfer16.V none o + (0 : 𝓞 L) * D.transfer16.V (some (.inr D.transfer16.j)) o) = fun _ => False := by
      funext o; simp [ProfilePerturbationData.V]
    rw [this, AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_eq_zero_of_impossible (fun _ h => h)]
    positivity
  obtain ⟨y, hy, hyProp, hyc⟩ := D.cur.hUniformEstimate4 0 hoff hLogHouseZeroLeTSq D.hi hOneLeHi D.upper_scale_le (ResidueVector w.D N) hcard D.transfer16.X hCurrentSpec
    (fun v => lift2 (w.galoisConjugateBasis 1) v) hNeLiftProp ∅ (by simp) (by simp)
  have hEmptyFormula : D.transfer16.truncatedProfileSum D.hi ∅ = D.hi * D.transfer16.betaScale2 * D.hDigitSumMem + D.transfer16.D₁ := by
    have heq : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
        ((D.transfer16.b (none, D.transfer16.τ) m μ : ℝ) - D.transfer16.b (some (.inr D.transfer16.j), D.transfer16.τ) m μ) * min D.hi μ / μ) =
        D.transfer16.D₁ := by
      unfold ProfilePerturbationData.D₁ positiveProfileGap
      refine Finset.sum_congr rfl fun m _ => ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      by_cases hd : (D.transfer16.a (none, D.transfer16.τ) m μ : ℝ) - D.transfer16.a (some (.inr D.transfer16.j), D.transfer16.τ) m μ = 0
      · have : (D.transfer16.b (none, D.transfer16.τ) m μ : ℝ) - D.transfer16.b (some (.inr D.transfer16.j), D.transfer16.τ) m μ = 0 := by
          simp only [ProfilePerturbationData.b, NNReal.coe_mul]; rw [← mul_sub, hd, mul_zero]
        simp [this]
      · have hw := (D.joinShiftedUnit m μ hd).2
        rw [min_eq_right hw, mul_div_assoc, div_self hμ0.ne', mul_one]
    have hDigitSumEq : ∑ τ', totalWeight5 sc.n (D.transfer16.b (some (.inr D.transfer16.j), τ')) = D.transfer16.betaScale2 * D.hDigitSumMem := by
      unfold SphereCapData.hDigitSumMem
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun τ' _ => WeightSums.weight_mass_const_mul sc.n hActivityPos.le _
    unfold ProfilePerturbationData.truncatedProfileSum
    rw [heq, hDigitSumEq, Finset.sum_empty, mul_zero, add_zero]
    ring
  have hg0 : (upperShear2 (0 : 𝓞 L)).det = 1 := by simp [upperShear2, Matrix.det_fin_two]
  have hMapZeroEq : (upperShear2 (0 : 𝓞 L)).map p.1.ι = chartMatrix (((0 : algClosureZMod p.1.P)) : OnePoint (algClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear2, chartMatrix]
  have hcon := S.res.truncatedLocalPairing_le_projRed D.cur.D.supportFiltration hg0 hMapZeroEq hy hq
  rw [_root_.smul_zero] at hyc
  set a : ℝ≥0 := (D.cur.k : ℝ≥0) * D.transfer16.betaScale2.toNNReal with hAEq6
  have ha0 : a ≠ 0 := by
    rw [hAEq6]; refine mul_ne_zero ?_ ?_
    · have : (0 : ℝ) < D.cur.k := lt_of_lt_of_le (by positivity) hk
      exact_mod_cast this.ne'
    · exact (Real.toNNReal_pos.2 hActivityPos).ne'
  have haCoeEq : (a : ℝ) = D.cur.k * D.transfer16.betaScale2 := by
    rw [hAEq6, NNReal.coe_mul, Real.coe_toNNReal _ hActivityPos.le]; simp
  set s : OnePoint (algClosureZMod p.1.P) := D.point2 w₀ with hsDef2
  have hGenericFiberSmul : (S.res.projectiveReduction D.cur.D.supportFiltration).eval2 s = a • D.projectiveFiltration.eval2 s := by
    rw [SphereCapData.projectiveFiltration, S.res.scaledReduced_genericFiber, ← hAEq6, smul_inv_smul₀ ha0, S.res.genericFiber_projectiveReduction]
  have hApplyD := D.dist_generic_fiber_reduce_le_approx_error (D.ul w₀) (D.off w₀) ?hh w₀ rfl V₀ hLoc19 hpr x hx
  case hh =>
    have h1 := D.houseBound3 w₀
    have h0 : 0 ≤ NumberField.house ((D.ul w₀ : 𝓞 L) : L) := NumberField.house_nonneg _
    have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
    have hle : 1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 62 * 2 ≤ sc.T ^ 63 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hOneLeTPow : 1 ≤ sc.T ^ 62 := one_le_pow₀ hOneLeT
      linarith
    calc Real.log (1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L)) ≤ Real.log (sc.T ^ 63) :=
          Real.log_le_log (by linarith) hle
      _ = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * (sc.T - 1) := by linarith [Real.log_le_sub_one_of_pos hTPos]
      _ ≤ sc.T ^ 2 := by nlinarith
  set stepFiber : S.R.F := D.stepFiber D.transfer16.X with hF2
  have hHXLeT : H D.transfer16.X ≤ sc.T := by
    rw [hCurrentSpec.H, w.card_copy_sum, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.transfer16.cardBounds.2]
  have hNormLeSqrtT : norm2 stepFiber ≤ √sc.T := by
    have h2 : norm2 stepFiber ^ 2 = H D.transfer16.X := by
      rw [← MetricCone.inner_self]; exact S.gram_reduced_eq_entropy hCurrentSpec fun _ _ h => h
    rw [← Real.sqrt_sq (MetricCone.normOf_nonneg stepFiber)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact hHXLeT)
  have hScaledDecompEq : D.hi.toNNReal • stepFiber = S.reduce2 (D.hi.toNNReal • partitionValue w.W D.transfer16.X) :=
    (S.res.reduce_smul _ _).symm
  have hdy : dist (S.reduce2 y) (D.hi.toNNReal • stepFiber) ≤ 3 := by
    rw [hScaledDecompEq]; exact le_trans (S.res.reduceFiltration_dist_le _ _) hyProp
  set fiberCoord := D.projectiveFiltration.eval2 s with hFromSpecEq
  have hGramUpper : pairing2 fiberCoord stepFiber ≤ D.hDigitSumMem + eps3 + √sc.T * D.hThirdOpposite := by
    have e1 := MetricCone.inner_sub_le_norm_mul_dist stepFiber fiberCoord (S.reduce2 x)
    have e2 : norm2 stepFiber * dist fiberCoord (S.reduce2 x) ≤ √sc.T * D.hThirdOpposite :=
      mul_le_mul hNormLeSqrtT hApplyD dist_nonneg (Real.sqrt_nonneg _)
    rw [MetricCone.inner_comm fiberCoord stepFiber]
    rw [MetricCone.inner_comm] at hθ
    linarith
  set hh := S.res.projectiveReduction D.cur.D.supportFiltration with hHhDef
  have hw : pairing2 (hh.eval2 s) (S.reduce2 y) ≤
      D.hi * (a * D.hDigitSumMem) + (D.hi * (a * (eps3 + √sc.T * D.hThirdOpposite)) + 3 * norm2 hh) := by
    have e1 := MetricCone.inner_sub_le_norm_mul_dist (hh.eval2 s) (S.reduce2 y) (D.hi.toNNReal • stepFiber)
    have e2 : norm2 (hh.eval2 s) * dist (S.reduce2 y) (D.hi.toNNReal • stepFiber) ≤ norm2 hh * 3 := by
      rw [LocalModels.ProjectiveFiltration.normFromZero_genericFiber]; exact mul_le_mul_of_nonneg_left hdy (MetricCone.normOf_nonneg _)
    have hGramFiberSmulEq : pairing2 (hh.eval2 s) (D.hi.toNNReal • stepFiber) = D.hi * (a * pairing2 fiberCoord stepFiber) := by
      rw [MetricCone.inner_smul_right2, hGenericFiberSmul, MetricCone.inner_smul_left2, Real.coe_toNNReal _ hHiNonneg]
    have hScaledGramUpper : D.hi * (a * pairing2 fiberCoord stepFiber) ≤ D.hi * (a * (D.hDigitSumMem + eps3 + √sc.T * D.hThirdOpposite)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGramUpper a.2) hHiNonneg
    linarith
  have h0 : D.cur.D.supportFiltration.degree4 + ((1 : ℝ≥0) : ℝ) * (D.hi * (a * D.hDigitSumMem)) - 3 * D.cur.err ≤
      ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) ((1 : ℝ≥0) • S.reduce2 y) hh +
        S.res.filtrationDefect D.cur.D.supportFiltration ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) q := by
    rw [one_smul, NNReal.coe_one, one_mul]
    have third_joint_of_generation_and_bounds := D.cur.degree_le2
    have hG : (D.cur.k : ℝ) * D.transfer16.truncatedProfileSum D.hi ∅ = D.hi * (a * D.hDigitSumMem) + D.cur.k * D.transfer16.D₁ := by
      rw [hEmptyFormula, haCoeEq]; ring
    linarith
  have hZeroNeInfty : ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have third_joint_of_generation_and_bounds : hh.degree4 + (S.res.filtrationDefect D.cur.D.supportFiltration ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) q +
      S.res.filtrationDefect D.cur.D.supportFiltration OnePoint.infty q) ≤ D.cur.D.supportFiltration.degree4 + 3 * D.cur.err := by
    have hb := S.res.degree_projectiveReduction_add_sum_le D.cur.D.supportFiltration {((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair hZeroNeInfty] at hb
    linarith [D.cur.hErrNonneg6]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hPrimeStepSpec := ZetaTheory.SmallDigitFold.error_le_of_pairing_gram_and_degree (K := algClosureZMod p.1.P) (p.1.P : ℕ) s 1 (hb := hh) (S.res.projectiveReduction_finite_degree_le _).1
    h0 hw third_joint_of_generation_and_bounds le_rfl
  have hH : 3 * norm2 hh ≤ D.cur.err := by
    rw [hHhDef, S.res.normFromZero_projectiveReduction D.cur.D.supportFiltration (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.hTripleNormLeErr
  have hfin := CapOrderArithmetic.combined_error_le_scaled_theta hT hBetaPos (a := D.cur.k * D.transfer16.betaScale2)
    (mul_le_mul hk hBetaLeActivity hBetaPos.le (Nat.cast_nonneg _)) D.upper_scale_le (le_refl (0 : ℝ)) D.cur.hErrNonneg6 D.cur.graded_piece_map_le hH
  rw [haCoeEq] at hPrimeStepSpec
  simp only [SphereCapData.hThirdOpposite, NNReal.coe_one, one_mul] at hPrimeStepSpec
  unfold SphereCapData.inftyOrderBound
  linarith [hPrimeStepSpec, hfin]

theorem base_mass_sub_errors_le_local_pairing_infty {Or : ℝ}
    (hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → S.res.filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseWeightMass - D.o - Or / (D.cur.k * D.transfer16.betaScale2) ≤ ProjectiveFiltration.localPairing OnePoint.infty (t • D.stepFiber D.Y) D.projectiveFiltration :=
  InfinityOrderEstimates.base_mass_sub_errors_le_local_pairing_infty2 D hOr t ht

theorem dist_generic_fiber_infty_le2 {Or : ℝ}
    (hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → S.res.filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc (D.transfer16.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.transfer16.τ) (some (.inr ()), D.transfer16.τ))
      D.transfer16.V x) :
    dist (D.projectiveFiltration.eval2 OnePoint.infty) (S.reduce2 x) ≤ D.hThirdOpposite + √(2 * Or / D.cur.k) / D.transfer16.betaScale2 :=
  InfinityFiberBound.dist_generic_fiber_infty_le D hOr x hx

theorem norm_sq_sub_errors_le_local_pairing_infty {Or : ℝ}
    (hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → S.res.filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ Or) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc (D.transfer16.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.transfer16.τ) (some (.inr ()), D.transfer16.τ))
      D.transfer16.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.transfer16.betaScale2) :
    t * norm2 (S.reduce2 x) ^ 2 - t * (norm2 (S.reduce2 x) + 1) * sc.T ^ (-8 : ℤ) - t * Or / (D.cur.k * D.transfer16.betaScale2 ^ 2) ≤
      ProjectiveFiltration.localPairing OnePoint.infty (t • S.reduce2 x) D.projectiveFiltration :=
  SwappedPairingBounds.norm_sq_sub_errors_le_local_pairing_infty2 D hOr x hx t ht


end SphereCapData

end ZetaTheory.SmallDigitFold
