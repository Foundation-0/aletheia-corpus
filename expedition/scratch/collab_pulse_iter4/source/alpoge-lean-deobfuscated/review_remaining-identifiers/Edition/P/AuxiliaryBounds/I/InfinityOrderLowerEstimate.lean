/- Reading edition
Uses a uniform bound on integrated orders at infinity for sufficiently large indices to
derive a lower estimate with an explicit normalized order penalty.
-/

module
public import P.AuxiliaryBounds.S.SphereCapLocalPairingEstimates
public import P.AuxiliaryBounds.B.BandConstantWeightIntegrability
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.ZeroEstimates.I.IntegratedDefectProperties
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.S.ScaledReductionPairingAndDegreeBounds
public import P.Auxiliary.M.MetricConeGramBasics

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.InfinityOrderEstimates

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2.LowerBound

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C]
  {p : Place2 L} (D : CapData w sc g c σ₀ Nodes Grid N AlgNumbers C p)

theorem lower_bound_at_infty_of_order_le {Or : ℝ}
    (hOr : ∀ q, 2 * betaScaleIndex sc g ≤ q → (w.res p).filtrationDefect D.cur.D.supportFiltration OnePoint.infty q ≤ Or)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseMoment - D.o - Or / (D.cur.k * D.frame4.betaScale2) ≤ ProjectiveFiltration.localPairing OnePoint.infty (t • D.residuePartitionElement D.Y) D.currentChainFiltration := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans D.hGood14.1.2.2.2.1
  have hBetaLeActivity : g.β ≤ D.frame4.betaScale2 := D.frame4.base_le
  have hActivityPos : 0 < D.frame4.betaScale2 := by linarith
  have hOneLeLo : 1 ≤ D.lo := hOneLeBeta.trans D.halfLeLo
  have hLoPos : 0 < D.lo := by linarith
  have hLoLeBetaTSq : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.upperScaleNN_le_two_mul2
  have hOrNonneg : 0 ≤ Or :=
    ((w.res p).integratedDefect_nonneg D.cur.D.supportFiltration OnePoint.infty (2 * betaScaleIndex sc g)).trans (hOr _ le_rfl)
  have hcard : (Fintype.card (ResidueVector w.D (AlgNumbers (.inr ()))) : ℝ) ≤ Real.exp (2 * sc.T) := by
    have hQ : (0 : ℝ) < AlgNumbers (.inr ()) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hs := (D.frame4.pow_bounds2 (.inr ())).2
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, ← Real.exp_log hQ, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by linarith)
  have hpr : prob (fun o => (fun x => lift2 (w.galoisConjugateBasis 1) x) (D.Y o) ≠ D.frame4.V (some (.inr D.frame4.j)) o) ≤
      (sc.T ^ 901)⁻¹ := by
    rw [Locality.prob_eq_zero (fun o h => h rfl)]
    positivity
  obtain ⟨y, hy, hdy, hySpec⟩ := D.cur.hUniformEstimate3 D.lo hOneLeLo hLoLeBetaTSq (ResidueVector w.D (AlgNumbers (.inr ()))) hcard D.Y
    (D.frame4.cont2 _) (fun x => lift2 (w.galoisConjugateBasis 1) x) hpr ∅ (by simp) (by simp)
  rw [WeightIntegrability.weighted_sum_empty_eq_base_moment D D.lo hLoPos.le le_rfl] at hySpec
  let g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L) := !![0, 1; -1, 0]
  have hg₀ : g₀.det = 1 := by simp [g₀, Matrix.det_fin_two_of]
  have hgx : g₀.map p.1.ι = chartMatrix (OnePoint.infty : OnePoint (algClosureZMod p.1.P)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, chartMatrix]
  have hToFGZeroEqInfty : toF (𝔽 := L) g₀ = chartMatrix (OnePoint.infty : OnePoint L) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g₀, chartMatrix]
  have hw : dist (D.lo.toNNReal • D.residuePartitionElement D.Y) ((w.res p).restrictValue y) ≤ 3 := by
    have hF : D.residuePartitionElement D.Y = (w.res p).restrictValue (partitionValue w.W D.Y) :=
      (reduce_partitionElement w.toLocalExpansionData p (D.frame4.cont2 (.inr ())).1).symm
    rw [hF, ← ReductionData6.reduce_smul]
    exact ((w.res p).reduceFiltration_dist_le _ _).trans (by rw [dist_comm]; exact hdy)
  have hApprox := ReductionData6.le_localPairing_scaledReduction (Z := w.res p) D.cur.D.supportFiltration D.cur.k D.frame4.betaScale2.toNNReal hg₀ hgx hy hw
    (le_refl (2 * betaScaleIndex sc g)) (hOr _ le_rfl)
  rw [hToFGZeroEqInfty] at hApprox
  have hNormLe : 6 * norm2 ((w.res p).projectiveReduction D.cur.D.supportFiltration) ≤ 2 * D.cur.err := by
    rw [(w.res p).normFromZero_projectiveReduction D.cur.D.supportFiltration (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.hTripleNormLeErr]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.frame4.betaScale2 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) hActivityPos
  have hFourErrBound : 4 * D.cur.err ≤ D.o * ((D.cur.k : ℝ) * D.frame4.betaScale2) := by
    have hInvTPowMul : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have hBetaNonneg2 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.frame4.betaScale2) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← hInvTPowMul]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.frame4.betaScale2) := by
            have hTPos : 0 < sc.T := by linarith
            exact mul_le_mul_of_nonneg_left (mul_le_mul hk hBetaLeActivity hBetaNonneg2 (Nat.cast_nonneg _))
              (mul_nonneg (mul_nonneg (by norm_num) hBetaNonneg2) (by positivity))
        _ = D.o * ((D.cur.k : ℝ) * D.frame4.betaScale2) := by
            rw [CapData.o, zpow_neg, zpow_ofNat]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT (by norm_num)
    have h3 := D.cur.graded_piece_map_le
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have hBetaSqTPowNonneg : 0 ≤ g.β ^ 2 * sc.T ^ 40 := mul_nonneg h4 (by positivity)
    linarith
  have hLoCoe : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ hLoPos.le
  have hActivityCoe : ((D.frame4.betaScale2.toNNReal : ℝ≥0) : ℝ) = D.frame4.betaScale2 := Real.coe_toNNReal _ hActivityPos.le
  have hLoMulSubBound : D.lo * D.baseMoment - D.o - Or / (D.cur.k * D.frame4.betaScale2) ≤
      ProjectiveFiltration.localPairing OnePoint.infty (D.lo.toNNReal • D.residuePartitionElement D.Y) D.currentChainFiltration := by
    refine le_trans ?_ hApprox
    rw [hActivityCoe, le_div_iff₀ hK, sub_mul, sub_mul, div_mul_cancel₀ _ hK.ne']
    have e : D.lo * D.baseMoment * ((D.cur.k : ℝ) * D.frame4.betaScale2) = D.cur.k * (D.lo * D.frame4.betaScale2 * D.baseMoment) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with hLoPrimeDef
  have hLoPrimePos : 0 < lo' := by rw [← NNReal.coe_pos, hLoCoe]; exact hLoPos
  set s : ℝ≥0 := t / lo' with hsDef
  have hs1 : s ≤ 1 := by
    rw [hsDef, div_le_one hLoPrimePos, ← NNReal.coe_le_coe, hLoCoe]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ hLoPrimePos.ne'
  have hcc := LocalModels.ProjectiveFiltration.local_pairing_concave D.currentChainFiltration OnePoint.infty 0 (lo' • D.residuePartitionElement D.Y) (s : ℝ)
    ⟨s.2, by exact_mod_cast hs1⟩
  rw [MetricCone.MetricCone2.geodesic_zero_left _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [LocalModels.ProjectiveFiltration.local_pairing_zero_left] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← hLoCoe, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hSCastLeOne : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o + Or / (D.cur.k * D.frame4.betaScale2) := by
    have : 0 ≤ D.o := by
      simp only [CapData.o]; have := g.beta_pos; positivity
    have : 0 ≤ Or / (D.cur.k * D.frame4.betaScale2) := div_nonneg hOrNonneg hK.le
    linarith
  have hm := mul_le_mul_of_nonneg_left hLoMulSubBound hs0
  have e2 : (s : ℝ) * (D.lo * D.baseMoment - D.o - Or / (D.cur.k * D.frame4.betaScale2)) =
      t * D.baseMoment - s * (D.o + Or / (D.cur.k * D.frame4.betaScale2)) := by rw [← hsr]; ring
  rw [e2] at hm
  have hScaledErrorLe : s * (D.o + Or / (D.cur.k * D.frame4.betaScale2)) ≤ D.o + Or / (D.cur.k * D.frame4.betaScale2) :=
    mul_le_of_le_one_left hE hSCastLeOne
  have hWeightedValueEq : (1 - (s : ℝ)) * 0 + s * ProjectiveFiltration.localPairing OnePoint.infty (lo' • D.residuePartitionElement D.Y) D.currentChainFiltration =
      s * ProjectiveFiltration.localPairing OnePoint.infty (lo' • D.residuePartitionElement D.Y) D.currentChainFiltration := by ring
  rw [hWeightedValueEq] at hcc
  linarith

end ZeroEstimates.Field.Quantitative2.LowerBound.InfinityOrderEstimates
