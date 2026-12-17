/- Reading edition
Derives a local pairing lower bound at infinity from a uniform order bound, subtracting
the normalized order contribution from the scaled base moment.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.Zeta.P.ProfileIntegrabilityAndBaseMoment
public import P.ZeroEstimates.R.ReductionOfOppositeFiltrations
public import P.ZeroEstimates.I.IntegratedDefectProperties
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.S.ScaledReductionPairingAndDegreeBounds
public import P.Auxiliary.M.MetricConeGramBasics

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory.SmallDigitFold.InfinityOrderEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates ZeroEstimates.Field.Quantitative2 ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C]
  {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

theorem base_mass_sub_errors_le_local_pairing_infty2 {Or : ℝ}
    (hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → S.res.filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseWeightMass - D.o - Or / (D.cur.k * D.transfer16.betaScale2) ≤ ProjectiveFiltration.localPairing OnePoint.infty (t • D.stepFiber D.Y) D.projectiveFiltration := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans D.width_params_exist.1.2.2.2.1
  have hBetaLeActivity : g.β ≤ D.transfer16.betaScale2 := D.transfer16.betaLower
  have hActivityPos : 0 < D.transfer16.betaScale2 := by linarith
  have hOneLeLo : 1 ≤ D.lo := hOneLeBeta.trans D.lamLower
  have hLoPos : 0 < D.lo := by linarith
  have hLoLeBetaTSq : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.upper_scale_le
  have hOrNonneg : 0 ≤ Or :=
    (S.res.integratedDefect_nonneg D.cur.D.supportFiltration OnePoint.infty (2 * betaScaleIndex sc g)).trans (hOr _ le_rfl)
  have hcard : (Fintype.card (ResidueVector w.D (AlgNumbers (.inr ()))) : ℝ) ≤ Real.exp (2 * sc.T) := by
    have hQ : (0 : ℝ) < AlgNumbers (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hs := (D.transfer16.qBounds (.inr ())).2
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← Real.exp_log hQ, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hpr : prob (fun o => (fun x => lift2 (w.galoisConjugateBasis 1) x) (D.Y o) ≠ D.transfer16.V (some (.inr D.transfer16.j)) o) ≤
      (sc.T ^ 901)⁻¹ := by
    rw [Locality.prob_eq_zero (fun o h => h rfl)]
    positivity
  obtain ⟨y, hy, hdy, hySpec⟩ := D.cur.hUniformEstimate3 D.lo hOneLeLo hLoLeBetaTSq (ResidueVector w.D (AlgNumbers (.inr ()))) hcard D.Y
    (D.transfer16.uniformBound2 _) (fun x => lift2 (w.galoisConjugateBasis 1) x) hpr ∅ (by simp) (by simp)
  rw [WeightSums.product_le_sections_empty D D.lo hLoPos.le le_rfl] at hySpec
  let g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]
  have hg₀ : g₀.det = 1 := by simp [g₀, Matrix.det_fin_two_of]
  have hgx : g₀.map p.1.ι = chartMatrix (OnePoint.infty : OnePoint (algClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, chartMatrix]
  have hToFGZeroEqInfty : toF (𝔽 := L) g₀ = chartMatrix (OnePoint.infty : OnePoint L) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, chartMatrix]
  have hw : dist (D.lo.toNNReal • D.stepFiber D.Y) (S.res.restrictValue y) ≤ 3 := by
    have hF : D.stepFiber D.Y = S.res.restrictValue (partitionValue w.W D.Y) :=
      rfl
    rw [hF, ← ReductionData6.reduce_smul]
    exact (S.res.reduceFiltration_dist_le _ _).trans (by rw [dist_comm]; exact hdy)
  have hFiltrationEstimate := ReductionData6.le_localPairing_scaledReduction (Z := S.res) D.cur.D.supportFiltration D.cur.k D.transfer16.betaScale2.toNNReal hg₀ hgx hy hw
    (le_refl (2 * betaScaleIndex sc g)) (hOr _ le_rfl)
  rw [hToFGZeroEqInfty] at hFiltrationEstimate
  have hSixNormLeTwiceErr : 6 * norm2 (S.res.projectiveReduction D.cur.D.supportFiltration) ≤ 2 * D.cur.err := by
    rw [S.res.normFromZero_projectiveReduction D.cur.D.supportFiltration (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.hTripleNormLeErr]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.transfer16.betaScale2 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) hActivityPos
  have hFourErrBound : 4 * D.cur.err ≤ D.o * ((D.cur.k : ℝ) * D.transfer16.betaScale2) := by
    have hInvTPowMul : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have hBetaNonneg2 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.transfer16.betaScale2) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← hInvTPowMul]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.transfer16.betaScale2) := by
            have hTPos : 0 < sc.T := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul hk hBetaLeActivity hBetaNonneg2 (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) hBetaNonneg2) (by positivity))
        _ = D.o * ((D.cur.k : ℝ) * D.transfer16.betaScale2) := by
            rw [SphereCapData.o, zpow_neg, zpow_ofNat]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have h3 := D.cur.graded_piece_map_le
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have hBetaSqTPowNonneg : 0 ≤ g.β ^ 2 * sc.T ^ 40 := mul_nonneg h4 (by positivity)
    linarith
  have hLoCoe : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ hLoPos.le
  have hActivityCoe : ((D.transfer16.betaScale2.toNNReal : ℝ≥0) : ℝ) = D.transfer16.betaScale2 := Real.coe_toNNReal _ hActivityPos.le
  have hLoMulSubBound : D.lo * D.baseWeightMass - D.o - Or / (D.cur.k * D.transfer16.betaScale2) ≤
      ProjectiveFiltration.localPairing OnePoint.infty (D.lo.toNNReal • D.stepFiber D.Y) D.projectiveFiltration := by
    refine le_trans ?_ hFiltrationEstimate
    rw [hActivityCoe, le_div_iff₀ hK, sub_mul, sub_mul, div_mul_cancel₀ _ hK.ne']
    have e : D.lo * D.baseWeightMass * ((D.cur.k : ℝ) * D.transfer16.betaScale2) = D.cur.k * (D.lo * D.transfer16.betaScale2 * D.baseWeightMass) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with hLoPrimeDef
  have hLoPrimePos : 0 < lo' := by rw [← NNReal.coe_pos, hLoCoe]; exact hLoPos
  set s : ℝ≥0 := t / lo' with hsDef
  have hs1 : s ≤ 1 := by
    rw [hsDef, div_le_one hLoPrimePos, ← NNReal.coe_le_coe, hLoCoe]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ hLoPrimePos.ne'
  have hcc := LocalModels.ProjectiveFiltration.local_pairing_concave D.projectiveFiltration OnePoint.infty 0 (lo' • D.stepFiber D.Y) (s : ℝ)
    ⟨s.2, by exact_mod_cast hs1⟩
  rw [MetricCone.MetricCone2.geodesic_zero_left _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [LocalModels.ProjectiveFiltration.local_pairing_zero_left] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← hLoCoe, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hSCastLeOne : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o + Or / (D.cur.k * D.transfer16.betaScale2) := by
    have : 0 ≤ D.o := by
      simp only [SphereCapData.o]; have := g.betaPos; positivity
    have : 0 ≤ Or / (D.cur.k * D.transfer16.betaScale2) := div_nonneg hOrNonneg hK.le
    linarith
  have hm := mul_le_mul_of_nonneg_left hLoMulSubBound hs0
  have e2 : (s : ℝ) * (D.lo * D.baseWeightMass - D.o - Or / (D.cur.k * D.transfer16.betaScale2)) =
      t * D.baseWeightMass - s * (D.o + Or / (D.cur.k * D.transfer16.betaScale2)) := by rw [← hsr]; ring
  rw [e2] at hm
  have hScaledErrorLe : s * (D.o + Or / (D.cur.k * D.transfer16.betaScale2)) ≤ D.o + Or / (D.cur.k * D.transfer16.betaScale2) :=
    mul_le_of_le_one_left hE hSCastLeOne
  have hWeightedValueEq : (1 - (s : ℝ)) * 0 + s * ProjectiveFiltration.localPairing OnePoint.infty (lo' • D.stepFiber D.Y) D.projectiveFiltration =
      s * ProjectiveFiltration.localPairing OnePoint.infty (lo' • D.stepFiber D.Y) D.projectiveFiltration := by ring
  rw [hWeightedValueEq] at hcc
  linarith

end ZetaTheory.SmallDigitFold.InfinityOrderEstimates
