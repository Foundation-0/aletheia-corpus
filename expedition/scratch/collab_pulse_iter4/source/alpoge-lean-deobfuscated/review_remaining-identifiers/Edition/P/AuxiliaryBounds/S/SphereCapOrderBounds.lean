/- Reading edition
For sphere cap data, bounds vanishing orders at infinity by an explicit target and
converts such order bounds into distance estimates and lower bounds for local pairings
with the coordinate.
-/

module
public import P.AuxiliaryBounds.S.SphereCapLocalPairingEstimates
public import P.AuxiliaryBounds.I.InfinityOrderLowerEstimate
public import P.AuxiliaryBounds.I.InfinityFiberDistanceBound
public import P.AuxiliaryBounds.S.SwappedPointPairingEstimate
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.ZeroEstimates.D.DegreeAndLocalPairingErrorBound
public import P.ZeroEstimates.P.ProjectiveReductionDegreeDeficiency
public import P.ZeroEstimates.L.LocalPairingProjectiveReductionBounds
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.AuxiliaryBounds.G.GaloisIntegerLiftBasics

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem cap_error_arith_le {T β a hi theta10 e H : ℝ} (hT : 100 ≤ T) (hβ : 0 < β) (ha : T ^ 60 * β ≤ a)
    (hhi : hi ≤ β * T ^ 2) (hθ : 0 ≤ theta10) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) (hH : 3 * H ≤ e) :
    6 * e + (hi * a * (theta10 + √T * (4 * T ^ (-9 : ℤ))) + 3 * H) ≤ a * (β * T ^ 2) * (theta10 + T ^ (-8 : ℤ)) := by
  have hTPos4 : 0 < T := by linarith
  have hOneLeT5 : 1 ≤ T := by linarith
  have ha0 : 0 ≤ a := le_trans (by positivity) ha
  set X : ℝ := T ^ (-9 : ℤ) with hXDef5
  have hXPos : 0 < X := zpow_pos hTPos4 _
  have hTNegEightEqTX : T ^ (-8 : ℤ) = T * X := by
    rw [hXDef5, ← zpow_one_add₀ hTPos4.ne']; norm_num
  have hTNineMulXEqOne : T ^ 9 * X = 1 := by
    rw [hXDef5, ← zpow_natCast, ← zpow_add₀ hTPos4.ne']; norm_num
  have hs : 10 ≤ √T := by
    rw [show (10 : ℝ) = √100 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  have hEightSqrtTLeT : 8 * √T ≤ T := by
    have := Real.mul_self_sqrt hTPos4.le
    nlinarith
  rw [hTNegEightEqTX]
  have h1 : hi * a * theta10 ≤ a * (β * T ^ 2) * theta10 := by
    have : hi * a ≤ (β * T ^ 2) * a := mul_le_mul_of_nonneg_right hhi ha0
    nlinarith [mul_le_mul_of_nonneg_right this hθ]
  have h2 : hi * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hs0 : 0 ≤ √T := Real.sqrt_nonneg _
    have e1 : hi * a * (√T * (4 * X)) ≤ (β * T ^ 2) * a * (√T * (4 * X)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi ha0) (by positivity)
    have e2 : (β * T ^ 2) * a * (√T * (4 * X)) ≤ a * (β * T ^ 2) * (T * X) / 2 := by
      have hb : 0 ≤ (β * T ^ 2) * a * X := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hEightSqrtTLeT hb]
    linarith
  have h3 : 7 * e ≤ a * (β * T ^ 2) * (T * X) / 2 := by
    have hFourteenLeTPow : 14 ≤ T ^ 24 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 24)
    have hScaledBetaLeScaledA : T ^ 60 * β * (β * T ^ 2) * (T * X) ≤ a * (β * T ^ 2) * (T * X) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) (by positivity)
    have hBetaProductFactor : T ^ 60 * β * (β * T ^ 2) * (T * X) = β ^ 2 * T ^ 54 * (T ^ 9 * X) := by ring
    rw [hBetaProductFactor, hTNineMulXEqOne, mul_one] at hScaledBetaLeScaledA
    have hFourteenBetaSqPowLe : 14 * (β ^ 2 * T ^ 30) ≤ β ^ 2 * T ^ 54 := by
      have : β ^ 2 * T ^ 54 = (β ^ 2 * T ^ 30) * T ^ 24 := by ring
      rw [this]; nlinarith [show 0 ≤ β ^ 2 * T ^ 30 by positivity]
    linarith
  nlinarith [h1, h2, h3]

namespace CapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (D : CapData w sc g c σ₀ Nodes Grid N AlgNumbers C p)

def thetaError (theta10 : ℝ) : ℝ := D.cur.k * D.frame4.betaScale2 * (g.β * sc.T ^ 2) * (theta10 + sc.T ^ (-8 : ℤ))

theorem order_le_capOrderBound (w₀ : C) (V₀ : SampleDomain → 𝓞 L) (hLoc20 : Loc V₀)
    (hpr : prob (fun o => V₀ o ≠ D.frame4.V none o + D.ul w₀ * D.frame4.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc D.frame4.a (fun α => α.elim V₀ fun γ => w.galoisIntegerLift 1 (D.frame4.U γ)) x) (theta10 : ℝ) (hθ₀ : 0 ≤ theta10)
    (hθ : pairing2 (w.restrictValue p x) (D.residuePartitionElement D.frame4.X) ≤ theta10) (q : ℕ) (hq : 2 * betaScaleIndex sc g ≤ q) :
    (w.res p).filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ D.thetaError theta10 := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hBetaPos : 0 < g.β := g.beta_pos
  have hBetaLeActivity : g.β ≤ D.frame4.betaScale2 := D.frame4.base_le
  have hActivityPos : 0 < D.frame4.betaScale2 := lt_of_lt_of_le hBetaPos hBetaLeActivity
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) D.hGood14.1.2.2.2.1
  have hOneLeHi : 1 ≤ D.hi := le_trans hOneLeBeta (le_trans D.halfLeLo D.lo_le)
  have hHiNonneg : 0 ≤ D.hi := by linarith
  obtain ⟨hXNondeg, -, -⟩ := nondegenerate_pair_iff.1 D.frame4.exists_uniform_multiplier_of_lifts
  have hLocX : Loc D.frame4.X := hXNondeg.1
  have hoff : ∀ v, D.frame4.τ • (0 : 𝓞 L) ≠ ((D.cur.cN v : ℤ) : 𝓞 L) := by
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
    exact Real.exp_le_exp.2 (by linarith [D.frame4.scale_bounds2.2])
  have hNeLiftProp : prob (fun o => (fun v => lift2 (w.galoisConjugateBasis 1) v) (D.frame4.X o) ≠
      D.frame4.V none o + (0 : 𝓞 L) * D.frame4.V (some (.inr D.frame4.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    have : (fun o => (fun v => lift2 (w.galoisConjugateBasis 1) v) (D.frame4.X o) ≠
        D.frame4.V none o + (0 : 𝓞 L) * D.frame4.V (some (.inr D.frame4.j)) o) = fun _ => False := by
      funext o; simp [ProfilePerturbationData.V]
    rw [this, AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_eq_zero_of_impossible (fun _ h => h)]
    positivity
  obtain ⟨y, hy, hyProp, hyc⟩ := D.cur.hUniformEstimate4 0 hoff hLogHouseZeroLeTSq D.hi hOneLeHi D.upperScaleNN_le_two_mul2 (ResidueVector w.D N) hcard D.frame4.X hXNondeg
    (fun v => lift2 (w.galoisConjugateBasis 1) v) hNeLiftProp ∅ (by simp) (by simp)
  have hDOneLe : D.frame4.D₁ ≤ D.frame4.profileTransferCost D.hi ∅ := by
    have hm : 0 ≤ D.hi * ∑ τ', totalWeight5 sc.n (D.frame4.b (some (.inr D.frame4.j), τ')) := by
      refine mul_nonneg hHiNonneg (Finset.sum_nonneg fun τ' _ => Finset.sum_nonneg fun m _ => ?_)
      exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ =>
        div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
    have heq : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
        ((D.frame4.b (none, D.frame4.τ) m μ : ℝ) - D.frame4.b (some (.inr D.frame4.j), D.frame4.τ) m μ) * min D.hi μ / μ) =
        D.frame4.D₁ := by
      unfold ProfilePerturbationData.D₁ positiveProfileGap
      refine Finset.sum_congr rfl fun m _ => ?_
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
      have hμ0 : (0 : ℝ) < μ := hμ
      by_cases hd : (D.frame4.a (none, D.frame4.τ) m μ : ℝ) - D.frame4.a (some (.inr D.frame4.j), D.frame4.τ) m μ = 0
      · have : (D.frame4.b (none, D.frame4.τ) m μ : ℝ) - D.frame4.b (some (.inr D.frame4.j), D.frame4.τ) m μ = 0 := by
          simp only [ProfilePerturbationData.b, NNReal.coe_mul]; rw [← mul_sub, hd, mul_zero]
        simp [this]
      · have hw := (D.joinShiftedUnit m μ hd).2
        rw [min_eq_right hw, mul_div_assoc, div_self hμ0.ne', mul_one]
    unfold ProfilePerturbationData.profileTransferCost
    rw [heq]
    simp
    linarith
  have hg0 : (upperShear2 (0 : 𝓞 L)).det = 1 := by simp [upperShear2, Matrix.det_fin_two]
  have hMapZeroEq : (upperShear2 (0 : 𝓞 L)).map p.1.ι = chartMatrix (((0 : algClosureZMod p.1.P)) : OnePoint (algClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear2, chartMatrix]
  have hcon := (w.res p).truncatedLocalPairing_le_projRed D.cur.D.supportFiltration hg0 hMapZeroEq hy hq
  rw [_root_.smul_zero] at hyc
  set a : ℝ≥0 := (D.cur.k : ℝ≥0) * D.frame4.betaScale2.toNNReal with hAEq6
  have ha0 : a ≠ 0 := by
    rw [hAEq6]; refine mul_ne_zero ?_ ?_
    · have : (0 : ℝ) < D.cur.k := lt_of_lt_of_le (by positivity) hk
      exact_mod_cast this.ne'
    · exact (Real.toNNReal_pos.2 hActivityPos).ne'
  have haCoeEq : (a : ℝ) = D.cur.k * D.frame4.betaScale2 := by
    rw [hAEq6, NNReal.coe_mul, Real.coe_toNNReal _ hActivityPos.le]; simp
  set s : OnePoint (algClosureZMod p.1.P) := D.point2 w₀ with hsDef2
  have hFiberSmulEq : ((w.res p).projectiveReduction D.cur.D.supportFiltration).eval2 s = a • D.currentChainFiltration.eval2 s := by
    rw [CapData.currentChainFiltration, (w.res p).scaledReduced_genericFiber, ← hAEq6, smul_inv_smul₀ ha0, (w.res p).genericFiber_projectiveReduction]
  have hApplyD := D.dist_reduction_le_approxError (D.ul w₀) (D.off w₀) ?hh w₀ rfl V₀ hLoc20 hpr x hx
  case hh =>
    have h1 := D.houseBound3 w₀
    have h0 : 0 ≤ NumberField.house ((D.ul w₀ : 𝓞 L) : L) := NumberField.house_nonneg _
    have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
    have hle : 1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 62 * 2 ≤ sc.T ^ 63 := by
        rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hOneLeTPow : 1 ≤ sc.T ^ 62 := one_le_pow₀ hOneLeT5
      linarith
    calc Real.log (1 + NumberField.house ((D.ul w₀ : 𝓞 L) : L)) ≤ Real.log (sc.T ^ 63) :=
          Real.log_le_log (by linarith) hle
      _ = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      _ ≤ 63 * (sc.T - 1) := by linarith [Real.log_le_sub_one_of_pos hTPos4]
      _ ≤ sc.T ^ 2 := by nlinarith
  set residuePartitionElement : (w.A.res p.1.P).M.F := D.residuePartitionElement D.frame4.X with approx4
  have hHXLeT : H D.frame4.X ≤ sc.T := by
    rw [hXNondeg.H, w.card_copy_sum, Nat.cast_pow]
    have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    rw [Real.log_pow]; linarith [D.frame4.scale_bounds2.2]
  have hValLeSqrtT : norm2 residuePartitionElement ≤ √sc.T := by
    have h2 : norm2 residuePartitionElement ^ 2 = H D.frame4.X := normFromZero_partitionElement_sq hLocX
    rw [← Real.sqrt_sq (MetricCone.normOf_nonneg residuePartitionElement)]
    exact Real.sqrt_le_sqrt (by rw [h2]; exact hHXLeT)
  have hSmulReduceEq : D.hi.toNNReal • residuePartitionElement = (w.res p).restrictValue (D.hi.toNNReal • partitionValue w.W D.frame4.X) := by
    rw [(w.res p).reduce_smul]
    have := reduce_partitionElement w.toLocalExpansionData p hLocX
    simp only [LocalExpansionData.restrictValue] at this
    rw [this]
  have hdy : dist ((w.res p).restrictValue y) (D.hi.toNNReal • residuePartitionElement) ≤ 3 := by
    rw [hSmulReduceEq]; exact le_trans ((w.res p).reduceFiltration_dist_le _ _) hyProp
  set fiberS := D.currentChainFiltration.eval2 s with hFromSpecEq
  have hGramFiberLe : pairing2 fiberS residuePartitionElement ≤ theta10 + √sc.T * D.hThirdOpposite := by
    have e1 := MetricCone.inner_sub_le_norm_mul_dist residuePartitionElement fiberS (w.restrictValue p x)
    have e2 : norm2 residuePartitionElement * dist fiberS (w.restrictValue p x) ≤ √sc.T * D.hThirdOpposite :=
      mul_le_mul hValLeSqrtT hApplyD dist_nonneg (Real.sqrt_nonneg _)
    rw [MetricCone.inner_comm fiberS residuePartitionElement]
    rw [MetricCone.inner_comm] at hθ
    linarith
  set hh := (w.res p).projectiveReduction D.cur.D.supportFiltration with hHDef6
  have hw : pairing2 (hh.eval2 s) ((w.res p).restrictValue y) ≤
      D.hi * (a * (theta10 + √sc.T * D.hThirdOpposite)) + 3 * norm2 hh := by
    have e1 := MetricCone.inner_sub_le_norm_mul_dist (hh.eval2 s) ((w.res p).restrictValue y) (D.hi.toNNReal • residuePartitionElement)
    have e2 : norm2 (hh.eval2 s) * dist ((w.res p).restrictValue y) (D.hi.toNNReal • residuePartitionElement) ≤ norm2 hh * 3 := by
      rw [LocalModels.ProjectiveFiltration.normFromZero_genericFiber]; exact mul_le_mul_of_nonneg_left hdy (MetricCone.normOf_nonneg _)
    have hGramFiberSmulEq : pairing2 (hh.eval2 s) (D.hi.toNNReal • residuePartitionElement) = D.hi * (a * pairing2 fiberS residuePartitionElement) := by
      rw [MetricCone.inner_smul_right2, hFiberSmulEq, MetricCone.inner_smul_left2, Real.coe_toNNReal _ hHiNonneg]
    have hScaledGramLe : D.hi * (a * pairing2 fiberS residuePartitionElement) ≤ D.hi * (a * (theta10 + √sc.T * D.hThirdOpposite)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGramFiberLe a.2) hHiNonneg
    linarith
  have h0 : D.cur.D.supportFiltration.degree4 - 3 * D.cur.err ≤
      ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) ((1 : ℝ≥0) • (w.res p).restrictValue y) hh +
        (w.res p).filtrationDefect D.cur.D.supportFiltration ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) q := by
    rw [one_smul]
    have third_joint_of_generation_and_bounds := D.cur.degree_le2
    have hkNonneg : (0 : ℝ) ≤ D.cur.k := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hDOneLe hkNonneg
    linarith
  have hZeroNeInfty : ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) ≠ OnePoint.infty := OnePoint.coe_ne_infty _
  have third_joint_of_generation_and_bounds : hh.degree4 + ((w.res p).filtrationDefect D.cur.D.supportFiltration ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) q +
      (w.res p).filtrationDefect D.cur.D.supportFiltration OnePoint.infty q) ≤ D.cur.D.supportFiltration.degree4 + 3 * D.cur.err := by
    have hb := (w.res p).degree_projectiveReduction_add_sum_le D.cur.D.supportFiltration {((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)), OnePoint.infty} q
    rw [Finset.sum_pair hZeroNeInfty] at hb
    linarith [D.cur.hErrNonneg6]
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hFieldAux := ZeroEstimates.Field.LowerBound.error_le_of_degree_and_localPairing (K := algClosureZMod p.1.P) (p.1.P : ℕ) s 1 (hb := hh) ((w.res p).projectiveReduction_finite_degree_le _).1
    h0 hw third_joint_of_generation_and_bounds le_rfl
  have hH : 3 * norm2 hh ≤ D.cur.err := by
    rw [hHDef6, (w.res p).normFromZero_projectiveReduction D.cur.D.supportFiltration (p := ((0 : L), (1 : L))) (by simp)]
    exact D.cur.hTripleNormLeErr
  have hfin := cap_error_arith_le hT hBetaPos (a := D.cur.k * D.frame4.betaScale2) (mul_le_mul hk hBetaLeActivity hBetaPos.le (Nat.cast_nonneg _))
    D.upperScaleNN_le_two_mul2 hθ₀ D.cur.hErrNonneg6 D.cur.graded_piece_map_le hH
  rw [haCoeEq] at hFieldAux
  simp only [CapData.hThirdOpposite, NNReal.coe_one, one_mul] at hFieldAux
  unfold CapData.thetaError
  linarith [hFieldAux, hfin]

theorem pairing_coord_lower_bound {thetaError : ℝ}
    (hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → (w.res p).filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ thetaError)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseMoment - D.o - thetaError / (D.cur.k * D.frame4.betaScale2) ≤ ProjectiveFiltration.localPairing OnePoint.infty (t • D.residuePartitionElement D.Y) D.currentChainFiltration :=
  ZeroEstimates.Field.Quantitative2.LowerBound.InfinityOrderEstimates.lower_bound_at_infty_of_order_le D hOr t ht

theorem dist_coord_le_of_order_bound {thetaError : ℝ}
    (hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → (w.res p).filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ thetaError) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc (D.frame4.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.frame4.τ) (some (.inr ()), D.frame4.τ))
      D.frame4.V x) :
    dist (D.currentChainFiltration.eval2 OnePoint.infty) (w.restrictValue p x) ≤ D.hThirdOpposite + √(2 * thetaError / D.cur.k) / D.frame4.betaScale2 :=
  ZeroEstimates.Field.Quantitative2.LowerBound.InfinityFiberBound.dist_genericFiber_infty_le D hOr x hx

theorem pairing_point_lower_bound {thetaError : ℝ}
    (hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → (w.res p).filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ thetaError) (x : w.W.M.F)
    (hx : w.IsGoodCombinedPoint sc (D.frame4.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.frame4.τ) (some (.inr ()), D.frame4.τ))
      D.frame4.V x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.frame4.betaScale2) :
    t * norm2 (w.restrictValue p x) ^ 2 - t * (norm2 (w.restrictValue p x) + 1) * sc.T ^ (-8 : ℤ) - t * thetaError / (D.cur.k * D.frame4.betaScale2 ^ 2) ≤
      ProjectiveFiltration.localPairing OnePoint.infty (t • w.restrictValue p x) D.currentChainFiltration :=
  ZeroEstimates.Field.Quantitative2.LowerBound.SwappedPairingBounds.local_pairing_infty_ge_swapped_norm D hOr x hx t ht

end CapData

end ZeroEstimates.Field.Quantitative2.LowerBound
