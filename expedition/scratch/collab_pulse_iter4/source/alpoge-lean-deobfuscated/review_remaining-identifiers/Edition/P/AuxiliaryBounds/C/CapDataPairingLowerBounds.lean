/- Reading edition
Gives a logarithmic height estimate and lower bounds for transcendental pairings of scaled
local points, derived from determinant one lifts and orbit bounds.
-/

module
public import P.AuxiliaryBounds.S.SphereCapSetupData
public import P.AuxiliaryBounds.S.SphereCapLiftCoordinateBounds
public import P.AuxiliaryBounds.S.ScaledProfileWeightAndMomentFormulas
public import P.AuxiliaryBounds.R.ReductionOfSignedDigitExpansions
public import P.AuxiliaryBounds.T.TransvectionSignedExpansion
public import P.ZeroEstimates.I.IntegratedDefectProperties
public import P.ZeroEstimates.R.ReductionOfFiltrationOperations
public import P.ZeroEstimates.F.FiltrationReductionMetricEstimates
public import P.ZeroEstimates.S.ScaledReductionPairingAndDegreeBounds
public import P.Auxiliary.M.MetricConeGramBasics
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroEstimates.Field.Quantitative2.LowerBound.CapSetup

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace Data2

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {Nodes Grid : Type} [Fintype Nodes] [DecidableEq Nodes] [Fintype Grid] [DecidableEq Grid] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : Place2 L}
  (D : Data2 w sc g c σ₀ Nodes Grid N AlgNumbers C p)

theorem log_one_add_le_sq {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTPos : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ hOneLeT5
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hTPos
  push_cast at h3
  nlinarith

theorem pairing_lower_bound_of_lift (x : OnePoint (algClosureZMod p.1.P)) (g₀ : Matrix (Fin 2) (Fin 2) (𝓞 L)) (hg₀ : g₀.det = 1)
    (hgx : g₀.map p.1.ι = chartMatrix x) {Γ : Type} (Z : SampleDomain → Γ) (hDataZ : Loc Z) (m : ℝ) (y : w.W.M.F)
    (hy : IsIntegerStep y (betaScaleIndex sc g)) (hdy : dist y (D.lo.toNNReal • partitionValue w.W Z) ≤ 3)
    (hPairingLower2 : D.cur.k * (D.lo * D.frame4.betaScale2 * m) - 2 * D.cur.err ≤
      D.cur.D.supportFiltration.truncatedLocalPairing (toF g₀) y (betaScaleIndex sc g))
    (hOr : (w.res p).filtrationDefect D.cur.D.supportFiltration x (2 * betaScaleIndex sc g) ≤ g.β ^ 2 * sc.T ^ 40)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * m - D.o ≤ ProjectiveFiltration.localPairing x (t • D.residuePartitionElement Z) D.currentChainFiltration := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.hThousandLeC
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeBeta7 : 1 ≤ g.β := by
    obtain ⟨-, -, hPowLeBeta, -⟩ := D.hGood14.1.2
    exact le_trans (one_le_pow₀ (by linarith)) hPowLeBeta
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaLeActivity : g.β ≤ D.frame4.betaScale2 := D.frame4.base_le
  have hActivityPos : 0 < D.frame4.betaScale2 := by linarith
  have hOneLeLo : 1 ≤ D.lo := hOneLeBeta7.trans D.halfLeLo
  have hLoPos : 0 < D.lo := by linarith
  have hw : dist (D.lo.toNNReal • D.residuePartitionElement Z) ((w.res p).restrictValue y) ≤ 3 := by
    have hF : D.residuePartitionElement Z = (w.res p).restrictValue (partitionValue w.W Z) := (reduce_partitionElement w.toLocalExpansionData p hDataZ).symm
    rw [hF, ← ReductionData6.reduce_smul]
    exact ((w.res p).reduceFiltration_dist_le _ _).trans (by rw [dist_comm]; exact hdy)
  have hApprox := ReductionData6.le_localPairing_scaledReduction (Z := w.res p) D.cur.D.supportFiltration D.cur.k D.frame4.betaScale2.toNNReal hg₀ hgx hy hw
    (le_refl (2 * betaScaleIndex sc g)) hOr
  have hNormLe : 6 * norm2 ((w.res p).projectiveReduction D.cur.D.supportFiltration) ≤ 2 * D.cur.err := by
    rw [(w.res p).normFromZero_projectiveReduction D.cur.D.supportFiltration (p := ((0 : L), (1 : L))) (by simp)]
    linarith [D.cur.hTripleNormLeErr]
  have hk : sc.T ^ 60 ≤ (D.cur.k : ℝ) := by rw [D.cur.hk]; exact Nat.le_ceil _
  have hK : 0 < (D.cur.k : ℝ) * D.frame4.betaScale2 := by
    have : 0 < sc.T ^ 60 := by positivity
    exact mul_pos (by linarith) hActivityPos
  have hErrLe : 4 * D.cur.err + g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.frame4.betaScale2) := by
    have hInvTPowMul : (sc.T ^ 20)⁻¹ * sc.T ^ 60 = sc.T ^ 40 := by
      field_simp
    have hBetaNonneg2 : 0 ≤ g.β := by linarith
    have h1 : 20 * g.β ^ 2 * sc.T ^ 40 ≤ D.o * ((D.cur.k : ℝ) * D.frame4.betaScale2) := by
      calc 20 * g.β ^ 2 * sc.T ^ 40 = 20 * g.β * (sc.T ^ 20)⁻¹ * (sc.T ^ 60 * g.β) := by
            rw [← hInvTPowMul]; ring
        _ ≤ 20 * g.β * (sc.T ^ 20)⁻¹ * ((D.cur.k : ℝ) * D.frame4.betaScale2) := by gcongr
        _ = D.o * ((D.cur.k : ℝ) * D.frame4.betaScale2) := by
            rw [show D.o = 20 * g.β * (sc.T ^ 20)⁻¹ by simp [Data2.o, zpow_neg]]
    have h2 : sc.T ^ 30 ≤ sc.T ^ 40 := pow_le_pow_right₀ hOneLeT5 (by norm_num)
    have h3 := D.cur.graded_piece_map_le
    have h4 : 0 ≤ g.β ^ 2 := sq_nonneg _
    have h5 : g.β ^ 2 * sc.T ^ 30 ≤ g.β ^ 2 * sc.T ^ 40 := mul_le_mul_of_nonneg_left h2 h4
    have hBetaTermNonneg : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith
  have hActivityCoe : ((D.frame4.betaScale2.toNNReal : ℝ≥0) : ℝ) = D.frame4.betaScale2 := Real.coe_toNNReal _ hActivityPos.le
  have hLoCoe : ((D.lo.toNNReal : ℝ≥0) : ℝ) = D.lo := Real.coe_toNNReal _ hLoPos.le
  have hPairingLower : D.lo * m - D.o ≤ ProjectiveFiltration.localPairing x (D.lo.toNNReal • D.residuePartitionElement Z) D.currentChainFiltration := by
    refine le_trans ?_ hApprox
    rw [hActivityCoe, le_div_iff₀ hK, sub_mul]
    have e : D.lo * m * ((D.cur.k : ℝ) * D.frame4.betaScale2) = D.cur.k * (D.lo * D.frame4.betaScale2 * m) := by ring
    linarith
  set lo' : ℝ≥0 := D.lo.toNNReal with hLoPrimeDef
  have hLoPrimePos : 0 < lo' := by rw [← NNReal.coe_pos, hLoCoe]; exact hLoPos
  set s : ℝ≥0 := t / lo' with hsDef
  have hs1 : s ≤ 1 := by
    rw [hsDef, div_le_one hLoPrimePos, ← NNReal.coe_le_coe, hLoCoe]; exact ht
  have hst : s * lo' = t := div_mul_cancel₀ _ hLoPrimePos.ne'
  have hcc := LocalModels.ProjectiveFiltration.local_pairing_concave D.currentChainFiltration x 0 (lo' • D.residuePartitionElement Z) (s : ℝ) ⟨s.2, by exact_mod_cast hs1⟩
  rw [MetricCone.MetricCone2.geodesic_zero_left _ hs1, smul_smul, hst] at hcc
  beta_reduce at hcc
  rw [LocalModels.ProjectiveFiltration.local_pairing_zero_left] at hcc
  have hsr : (s : ℝ) * D.lo = t := by rw [← hLoCoe, ← NNReal.coe_mul, hst]
  have hs0 : (0 : ℝ) ≤ s := s.2
  have hSLeOne : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
  have hE : 0 ≤ D.o := by simp only [Data2.o]; have := g.beta_pos; positivity
  have hm := mul_le_mul_of_nonneg_left hPairingLower hs0
  have e2 : (s : ℝ) * (D.lo * m - D.o) = t * m - s * D.o := by rw [← hsr]; ring
  rw [e2] at hm
  have hSMulLe : s * D.o ≤ D.o := mul_le_of_le_one_left hE hSLeOne
  have hConvexEq : (1 - (s : ℝ)) * 0 + s * ProjectiveFiltration.localPairing x (lo' • D.residuePartitionElement Z) D.currentChainFiltration = s * ProjectiveFiltration.localPairing x (lo' • D.residuePartitionElement Z) D.currentChainFiltration := by ring
  rw [hConvexEq] at hcc
  linarith

theorem localPairing_root_lower (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseAndLeftWeightMass - D.o ≤ ProjectiveFiltration.localPairing (D.point2 v) (t • D.residuePartitionElement fun o => (D.shiftedX v o, D.frame4.T₀ o)) D.currentChainFiltration := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.hThousandLeC
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeBeta7 : 1 ≤ g.β := by
    obtain ⟨-, -, hPowLeBeta, -⟩ := D.hGood14.1.2
    exact le_trans (one_le_pow₀ (by linarith)) hPowLeBeta
  have hOneLeLo : 1 ≤ D.lo := hOneLeBeta7.trans D.halfLeLo
  have hLoLeBetaTSq : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.upperScaleNN_le_two_mul2
  have hDetBy : determinedBy (w.galoisIntegerLift 1 (D.frame4.U (.inr D.frame4.j))) D.frame4.T₁ := fun o o' h => by
    simp only [Setup2.galoisIntegerLift]; rw [D.frame4.mono36 D.frame4.j o o' h]
  obtain ⟨hSplit, _, _, hNondegFamily⟩ := ProfilePerturbation.exists_signed_expansion_transvection w p D.frame4.X D.frame4.T₀ D.frame4.T₁ D.frame4.exists_uniform_multiplier_of_lifts D.frame4.scale_bounds2.2
    D.frame4.firstBound D.frame4.auxBound8 (w.galoisIntegerLift 1 (D.frame4.U (.inr D.frame4.j))) hDetBy
  have hNondegPair : Uniform2 (fun o => (D.shiftedX v o, D.frame4.T₀ o)) := (hNondegFamily (D.ul v)).1
  have hcard : (Fintype.card (ResidueVector w.D N × Nodes) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have hNPos7 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hNPowLeExp : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos hNPos7 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.frame4.scale_bounds2.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul hNPowLeExp D.frame4.firstBound (by positivity) (Real.exp_pos _).le
  have hLogBound28 := log_one_add_le_sq hT (NumberField.house_nonneg _) (D.houseBound3 v)
  have hκ : prob (fun o => (fun z : ResidueVector w.D N × Nodes => lift2 (w.galoisConjugateBasis 1) z.1) (D.shiftedX v o, D.frame4.T₀ o) ≠
      D.frame4.V none o + D.ul v * D.frame4.V (some (.inr D.frame4.j)) o) ≤ (sc.T ^ 901)⁻¹ := LiftCoordinateBounds.foldToWindow D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      determinedBy (D.frame4.U γ) fun o => (D.shiftedX v o, D.frame4.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.frame4.baseCondition2 a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, hYDist, hyc⟩ := D.cur.hUniformEstimate4 (D.ul v) (D.off v) hLogBound28 D.lo hOneLeLo hLoLeBetaTSq (ResidueVector w.D N × Nodes) hcard
    _ hNondegPair (fun z => lift2 (w.galoisConjugateBasis 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [ScaledProfileMoments.weighted_sum_inl_eq_scaled_moment D] at hyc
  have hg₀ : (upperShear2 (D.frame4.τ • D.ul v)).det = 1 := by simp [upperShear2, Matrix.det_fin_two_of]
  have hgx : (upperShear2 (D.frame4.τ • D.ul v)).map p.1.ι = chartMatrix (D.point2 v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear2, chartMatrix, Data2.point2]
  exact D.pairing_lower_bound_of_lift (D.point2 v) _ hg₀ hgx _ hNondegPair.1 D.baseAndLeftWeightMass y hyI hYDist hyc (D.ord v _) t ht

theorem extension_zero (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseMoment - D.o ≤ ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (t • D.residuePartitionElement D.frame4.X) D.currentChainFiltration := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.hThousandLeC
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeBeta7 : 1 ≤ g.β := by
    obtain ⟨-, -, hPowLeBeta, -⟩ := D.hGood14.1.2
    exact le_trans (one_le_pow₀ (by linarith)) hPowLeBeta
  have hOneLeLo : 1 ≤ D.lo := hOneLeBeta7.trans D.halfLeLo
  have hLoLeBetaTSq : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.upperScaleNN_le_two_mul2
  obtain ⟨hX, -, -⟩ := nondegenerate_pair_iff.1 D.frame4.exists_uniform_multiplier_of_lifts
  have hcard : (Fintype.card (ResidueVector w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have hNPos7 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hNPowLeExp : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos hNPos7 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.frame4.scale_bounds2.2
    exact hNPowLeExp.trans (Real.exp_le_exp.2 (by linarith))
  have hLogBound28 := log_one_add_le_sq hT (NumberField.house_nonneg _) (D.houseBound3 D.c₀)
  have hκ : prob (fun o => (fun z : ResidueVector w.D N => lift2 (w.galoisConjugateBasis 1) z) (D.frame4.X o) ≠
      D.frame4.V none o + D.ul D.c₀ * D.frame4.V (some (.inr D.frame4.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [FiniteProbability.prob_eq_zero_of_impossible (fun o h => h (by simp [D.ul_base_zero, ProfilePerturbationData.V, Setup2.galoisIntegerLift]))]
    positivity
  obtain ⟨y, hyI, hYDist, hyc⟩ := D.cur.hUniformEstimate4 (D.ul D.c₀) (D.off D.c₀) hLogBound28 D.lo hOneLeLo hLoLeBetaTSq (ResidueVector w.D N) hcard
    D.frame4.X hX (fun z => lift2 (w.galoisConjugateBasis 1) z) hκ ∅ (by simp) (by simp)
  rw [ScaledProfileMoments.weighted_sum_empty_eq_base_moment D] at hyc
  have hPointZero : D.point2 D.c₀ = ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) := by simp [Data2.point2, D.ul_base_zero]
  have hg₀ : (upperShear2 (D.frame4.τ • D.ul D.c₀)).det = 1 := by simp [upperShear2, Matrix.det_fin_two_of]
  have hgx : (upperShear2 (D.frame4.τ • D.ul D.c₀)).map p.1.ι = chartMatrix ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) := by
    rw [← hPointZero]; ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear2, chartMatrix, Data2.point2]
  have hOr : (w.res p).filtrationDefect D.cur.D.supportFiltration (D.point2 D.c₀) (2 * betaScaleIndex sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [hPointZero] at hOr
  exact D.pairing_lower_bound_of_lift _ _ hg₀ hgx D.frame4.X hX.1 D.baseMoment y hyI hYDist hyc hOr t ht

end Data2

end ZeroEstimates.Field.Quantitative2.LowerBound.CapSetup
