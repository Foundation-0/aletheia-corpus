/- Reading edition
Combines integer shift witness estimates and arithmetic error bounds to control individual
and summed orders at distinct reduced shifts by β²T⁴⁰.
-/

module
public import P.Zeta.C.CommonTopForShiftedPartitions
public import P.ZeroEstimates.I.IntegerShiftApproximationWitness
public import P.ZeroEstimates.L.LocalDefectAveragingBounds
public import P.ZeroEstimates.I.IntegratedDefectProperties
public import P.ZeroEstimates.P.ProfileIntervalMassBounds
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]
  {transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers} {F : Finset (𝓞 L)} {cp : PermutingSymmetry w.toExt} {p : Place2 L}

private theorem log_one_add_le_sq_of_pow_bound {T x : ℝ} (hT : 100 ≤ T) (hx0 : 0 ≤ x) (hx : x ≤ T ^ 62) :
    Real.log (1 + x) ≤ T ^ 2 := by
  have hOneLeT5 : (1 : ℝ) ≤ T := by linarith
  have hTLower10 : (0 : ℝ) < T := by linarith
  have h1 : 1 + x ≤ T ^ 63 := by
    have : (1 : ℝ) ≤ T ^ 62 := one_le_pow₀ hOneLeT5
    have h2 : T ^ 63 = T * T ^ 62 := by ring
    nlinarith
  have h3 : Real.log (1 + x) ≤ Real.log (T ^ 63) := Real.log_le_log (by linarith) h1
  rw [Real.log_pow] at h3
  have h4 : Real.log T ≤ T - 1 := Real.log_le_sub_one_of_pos hTLower10
  push_cast at h3
  nlinarith

private theorem scaled_error_le_beta_sq_mul_T_pow {T β e : ℝ} (hT : 100 ≤ T) (he0 : 0 ≤ e) (he : e ≤ β ^ 2 * T ^ 30) :
    (1 + T) * ((5 + 3 * T) * e) ≤ β ^ 2 * T ^ 40 := by
  have hTLower10 : (0 : ℝ) ≤ T := by linarith
  have h1 : (1 + T) * (5 + 3 * T) ≤ T ^ 10 := by
    have hHundredPowLeTPow : (100 : ℝ) ^ 8 ≤ T ^ 8 := pow_le_pow_left₀ (by norm_num) hT 8
    have : T ^ 10 = T ^ 8 * T ^ 2 := by ring
    nlinarith
  have hβ : 0 ≤ β ^ 2 * T ^ 30 := by positivity
  calc (1 + T) * ((5 + 3 * T) * e) = ((1 + T) * (5 + 3 * T)) * e := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul h1 he he0 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

private theorem integer_shift_order_estimates (FrobeniusProjectiveFiltration : IntegerShiftWitness transfer16 F) (hc : 1000 ≤ c) (hScaleConditions2 : w.HasBalancedWitness c sc g) (S : ImportedHeightTransferSite w.toLocalExpansionData cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (transfer16.τ • ul v)) (hSmulNeCN : ∀ v v', transfer16.τ • ul v ≠ ((FrobeniusProjectiveFiltration.cN v' : ℤ) : 𝓞 L))
    (hHouseUlLe : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (hMismatchProbLe : ∀ v, prob (fun o => w.galoisIntegerLift 1 (w.shiftByIntegralVector 1 transfer16.X (fun o => ul v * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o)) o ≠
      w.galoisIntegerLift 1 transfer16.X o + ul v * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (hBetaLeLo : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (hAdmissible22 : transfer16.UnitIntervalModel lo hi)
    (hRatioLe11 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) :
    ∃ (T₀ secondTerm2 F₁ : w.W.M.F) (F₂ : C → w.W.M.F) (y : w.W.M.F) (x : C → w.W.M.F) (α₁ α₂ b : ℝ),
      S.res.restrictValue T₀ ⊞₂ S.res.restrictValue secondTerm2 = 0 ∧
      (∀ v, S.res.restrictValue F₁ ⊞₂ S.res.restrictValue (F₂ v) = S.res.restrictValue T₀) ∧
      IsIntegerStep y (betaScaleIndex sc g) ∧ (∀ v, IsIntegerStep (x v) (betaScaleIndex sc g)) ∧
      dist y (hi.toNNReal • F₁) ≤ 3 ∧ (∀ v, dist (x v) (lo.toNNReal • F₂ v) ≤ 3) ∧
      α₁ ≤ FrobeniusProjectiveFiltration.D.supportFiltration.truncatedLocalPairing (chartMatrix OnePoint.infty) y (betaScaleIndex sc g) - FrobeniusProjectiveFiltration.D.supportFiltration.degree4 ∧
      (∀ v, α₂ ≤ FrobeniusProjectiveFiltration.D.supportFiltration.truncatedLocalPairing (toF !![(1 : 𝓞 L), -(transfer16.τ • ul v); 0, 1]) (x v) (betaScaleIndex sc g)) ∧
      -b ≤ ∑ w', pairing2 (FrobeniusProjectiveFiltration.D.z w') secondTerm2 ∧
      hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (FrobeniusProjectiveFiltration.err / 3) ≤ (5 + 3 * sc.T) * FrobeniusProjectiveFiltration.err := by
  classical
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have hTLower10 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, hPowLeBeta2, -⟩ := hScaleConditions2.1.2
  have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ hOneLeT5) hPowLeBeta2
  have hBetaPos5 : (0 : ℝ) < g.β := by linarith
  have hOneLeLo : 1 ≤ lo := le_trans hOneLeBeta hBetaLeLo
  have hLoPos4 : 0 < lo := by linarith
  have hOneLeHi : 1 ≤ hi := le_trans hOneLeLo hlh
  have hLoLeBetaTSq : lo ≤ g.β * sc.T ^ 2 := le_trans hlh hhi
  have hErrNonneg := FrobeniusProjectiveFiltration.hErrNonneg6
  obtain ⟨hX, hTPairNondeg, -⟩ := nondegenerate_pair_iff.1 transfer16.exists_uniform_multiplier_of_lifts
  obtain ⟨-, hTOneNondeg, -⟩ := nondegenerate_pair_iff.1 hTPairNondeg
  have hImageDeterminedByTOne : determinedBy (w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j))) transfer16.T₁ := fun o o' h => by
    simp only [Setup2.galoisIntegerLift]; rw [transfer16.factorsThrough transfer16.j o o' h]
  obtain ⟨multiplier, hMultiplierBound, hMulT, hMultiplierSpec⟩ := exists_common_top_for_shifts w S transfer16.X transfer16.T₀ transfer16.T₁ transfer16.exists_uniform_multiplier_of_lifts transfer16.cardBounds.2 transfer16.firstBound transfer16.firstLower
    (w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j))) hImageDeterminedByTOne
  have hExpTLeExpTwoT : Real.exp sc.T ≤ Real.exp (2 * sc.T) := Real.exp_le_exp.2 (by linarith)
  let f : indexType2 → 𝓞 L := fun t => if h : ∃ o, transfer16.T₁ o = t then w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) h.choose else 0
  have hf : ∀ o, f (transfer16.T₁ o) = w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o := by
    intro o
    have h : ∃ o', transfer16.T₁ o' = transfer16.T₁ o := ⟨o, rfl⟩
    simp only [f, h, dite_true]
    exact hImageDeterminedByTOne _ _ h.choose_spec
  have hκ₁ : prob (fun o => f (transfer16.T₁ o) ≠ transfer16.V (some (.inr transfer16.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [FiniteProbability.prob_eq_zero_of_impossible (fun o h => h (hf o))]
    positivity
  set A₁ : Finset (σ₀ ⊕ σ₁) := (Finset.univ.erase transfer16.j).map Function.Embedding.inr with hA₁
  set A₂ : Finset (σ₀ ⊕ σ₁) := Finset.univ.map Function.Embedding.inl with hA₂
  have hInrJNotMemAOne : Sum.inr transfer16.j ∉ A₁ := by simp [hA₁]
  have hInrJNotMemATwo : Sum.inr transfer16.j ∉ A₂ := by simp [hA₂]
  have hAOneDeterminedByTOne : ∀ γ ∈ A₁, determinedBy (transfer16.U γ) transfer16.T₁ := by
    intro γ hγ
    simp only [hA₁, Finset.mem_map, Function.Embedding.inr_apply] at hγ
    obtain ⟨b', -, rfl⟩ := hγ
    exact transfer16.factorsThrough b'
  obtain ⟨y, hyI, hYDist, hyc⟩ := FrobeniusProjectiveFiltration.hUniformEstimate3 hi hOneLeHi hhi indexType2 (transfer16.firstLower.trans hExpTLeExpTwoT) transfer16.T₁ hTOneNondeg f hκ₁ A₁ hInrJNotMemAOne hAOneDeterminedByTOne
  let vectorPair : C → SampleDomain → ResidueVector w.D N × bound12 := fun v o =>
    (w.shiftByIntegralVector 1 transfer16.X (fun o => ul v * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o) o, transfer16.T₀ o)
  have hcard : (Fintype.card (ResidueVector w.D N × bound12) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hNPowCardLeExpT : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos hNPos _), Real.log_pow]
      exact Real.exp_le_exp.2 transfer16.cardBounds.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul hNPowCardLeExpT transfer16.firstBound (by positivity) (Real.exp_pos _).le
  have hExistsOutsidePoint : ∀ v, ∃ integerStepApprox : w.W.M.F, IsIntegerStep integerStepApprox (betaScaleIndex sc g) ∧
      dist integerStepApprox (lo.toNNReal • partitionValue w.W (vectorPair v)) ≤ 3 ∧
      FrobeniusProjectiveFiltration.k * transfer16.truncatedProfileSum lo A₂ - 2 * FrobeniusProjectiveFiltration.err ≤
        FrobeniusProjectiveFiltration.D.supportFiltration.truncatedLocalPairing (toF (upperShear2 (transfer16.τ • ul v))) integerStepApprox (betaScaleIndex sc g) := by
    intro v
    have hVectorPairNondeg : Uniform2 (vectorPair v) := ((hMultiplierSpec (ul v)).1)
    have hLogHouseLeTSq : Real.log (1 + NumberField.house (ul v : L)) ≤ sc.T ^ 2 :=
      log_one_add_le_sq_of_pow_bound hT (NumberField.house_nonneg _) (hHouseUlLe v)
    have hκ₂ : prob (fun o => (fun z : ResidueVector w.D N × bound12 => lift2 (w.galoisConjugateBasis 1) z.1) (vectorPair v o) ≠
        transfer16.V none o + ul v * transfer16.V (some (.inr transfer16.j)) o) ≤ (sc.T ^ 901)⁻¹ := hMismatchProbLe v
    have hATwoDeterminedByVector : ∀ γ ∈ A₂, determinedBy (transfer16.U γ) (vectorPair v) := by
      intro γ hγ
      simp only [hA₂, Finset.mem_map, Function.Embedding.inl_apply] at hγ
      obtain ⟨a', -, rfl⟩ := hγ
      intro o o' h
      exact transfer16.baseCondition2 a' o o' (congrArg Prod.snd h)
    exact FrobeniusProjectiveFiltration.hUniformEstimate4 (ul v) (fun v' => hSmulNeCN v v') hLogHouseLeTSq lo hOneLeLo hLoLeBetaTSq (ResidueVector w.D N × bound12) hcard (vectorPair v) hVectorPairNondeg
      (fun z : ResidueVector w.D N × bound12 => lift2 (w.galoisConjugateBasis 1) z.1) hκ₂ A₂
      hInrJNotMemATwo hATwoDeterminedByVector
  choose x hxI hxd hxc using hExistsOutsidePoint
  have hneg := FrobeniusProjectiveFiltration.neg multiplier hMultiplierBound
  have hLoHiBound := PairEstimates.mass_sum_le_interval_products transfer16 (lt_of_lt_of_le hBetaPos5 transfer16.betaLower) hLoPos4 hlh hAdmissible22
  have hFiltrationBound := FrobeniusProjectiveFiltration.degree_le2
  have hHiDivLoNonneg : 0 ≤ hi / lo := div_nonneg (by linarith) hLoPos4.le
  have hHiDivLoLeT : hi / lo ≤ sc.T := by
    have h1 : (1 : ℝ) - 1 / sc.T ≤ 1 := by
      have : 0 ≤ 1 / sc.T := by positivity
      linarith
    have h2 : (0 : ℝ) ≤ Fintype.card C := by positivity
    calc hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := hRatioLe11
      _ ≤ (Fintype.card C : ℝ) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ ≤ sc.T := by rw [mul_one]; exact hC
  have hKNonneg : (0 : ℝ) ≤ FrobeniusProjectiveFiltration.k := by positivity
  have hHiScaledErrLe : hi * (FrobeniusProjectiveFiltration.err / (g.β * sc.T ^ 2)) ≤ FrobeniusProjectiveFiltration.err := by
    have hpos : 0 < g.β * sc.T ^ 2 := by positivity
    rw [mul_div_assoc', div_le_iff₀ hpos]
    exact mul_le_mul_of_nonneg_right hhi hErrNonneg |>.trans_eq (by ring)
  refine ⟨multiplier.top w.W, multiplier.neg2 w.W, partitionValue w.W transfer16.T₁, fun v => partitionValue w.W (vectorPair v), y, x,
    FrobeniusProjectiveFiltration.k * transfer16.truncatedProfileSum hi A₁ - 2 * FrobeniusProjectiveFiltration.err - (FrobeniusProjectiveFiltration.k * transfer16.D₁ + FrobeniusProjectiveFiltration.err), FrobeniusProjectiveFiltration.k * transfer16.truncatedProfileSum lo A₂ - 2 * FrobeniusProjectiveFiltration.err,
    FrobeniusProjectiveFiltration.k * profileMassSum sc.n transfer16.b + FrobeniusProjectiveFiltration.err / (g.β * sc.T ^ 2), hMulT, fun v => (hMultiplierSpec (ul v)).2, hyI, hxI, ?_, hxd,
    ?_, ?_, ?_, ?_⟩
  · simpa using hYDist
  · linarith
  · intro v
    have := hxc v
    simpa [upperShear2] using this
  · linarith
  · have hk : FrobeniusProjectiveFiltration.k * (hi * profileMassSum sc.n transfer16.b) ≤
        FrobeniusProjectiveFiltration.k * (transfer16.truncatedProfileSum hi A₁ - transfer16.D₁ + hi / lo * transfer16.truncatedProfileSum lo A₂) := mul_le_mul_of_nonneg_left hLoHiBound hKNonneg
    have hCancelThree : (1 + hi / lo) * 3 * (FrobeniusProjectiveFiltration.err / 3) = (1 + hi / lo) * FrobeniusProjectiveFiltration.err := by ring
    rw [hCancelThree]
    have hRatioErrLeTErr : hi / lo * FrobeniusProjectiveFiltration.err ≤ sc.T * FrobeniusProjectiveFiltration.err := mul_le_mul_of_nonneg_right hHiDivLoLeT hErrNonneg
    nlinarith [hk, hHiScaledErrLe, hRatioErrLeTErr]

theorem order_at_shift_le_beta_sq_mul_T_pow (FrobeniusProjectiveFiltration : IntegerShiftWitness transfer16 F) (hc : 1000 ≤ c) (hScaleConditions2 : w.HasBalancedWitness c sc g) (S : ImportedHeightTransferSite w.toLocalExpansionData cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (transfer16.τ • ul v)) (hSmulNeCN : ∀ v v', transfer16.τ • ul v ≠ ((FrobeniusProjectiveFiltration.cN v' : ℤ) : 𝓞 L))
    (hHouseUlLe : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (hMismatchProbLe : ∀ v, prob (fun o => w.galoisIntegerLift 1 (w.shiftByIntegralVector 1 transfer16.X (fun o => ul v * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o)) o ≠
      w.galoisIntegerLift 1 transfer16.X o + ul v * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (hBetaLeLo : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (hAdmissible22 : transfer16.UnitIntervalModel lo hi)
    (hRatioLe11 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (v : C) (q : ℕ) :
    S.res.filtrationDefect FrobeniusProjectiveFiltration.D.supportFiltration (p.1.ι (transfer16.τ • ul v) : OnePoint (algClosureZMod p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTLower10 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, hPowLeBeta2, -⟩ := hScaleConditions2.1.2
  have hBetaPos5 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos hTLower10 _) hPowLeBeta2
  have hLoPos4 : 0 < lo := lt_of_lt_of_le hBetaPos5 hBetaLeLo
  obtain ⟨T₀, secondTerm2, F₁, F₂, y, x, α₁, α₂, b, hTermSpec, hF, hy, hx, hYDist, hxd, h₁, h₂, hb, hE⟩ :=
    integer_shift_order_estimates FrobeniusProjectiveFiltration hc hScaleConditions2 S hC ul hul hSmulNeCN hHouseUlLe hMismatchProbLe hBetaLeLo hlh hhi hAdmissible22 hRatioLe11
  have hLoNNRealPos : 0 < lo.toNNReal := Real.toNNReal_pos.2 hLoPos4
  have hLoLeHi : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have hThetaLeOne : 1 / sc.T ≤ 1 := by rw [div_le_one hTLower10]; linarith
  have hCoeHi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have hCoeLo : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoPos4.le
  have hQuotientRegular2 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [hCoeHi, hCoeLo]; exact hRatioLe11
  have hr : norm2 (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (0, 1)) ≤ FrobeniusProjectiveFiltration.err / 3 := by linarith [FrobeniusProjectiveFiltration.hTripleNormLeErr]
  set q₁ := max q (2 * betaScaleIndex sc g) with hq₁
  have hq : 2 * betaScaleIndex sc g ≤ q₁ := le_max_right _ _
  have key := ReductionData6.exists_filtration_defect_le S.res FrobeniusProjectiveFiltration.D hLoNNRealPos hLoLeHi hθ hThetaLeOne (fun v => transfer16.τ • ul v) hul hQuotientRegular2 F₂ hTermSpec hF hq
    x hy hx hYDist hxd h₁ h₂ hb hr v
  rw [hCoeHi, hCoeLo] at key
  have hmono := ReductionData6.filtration_defect_monotone S.res FrobeniusProjectiveFiltration.D.supportFiltration (p.1.ι (transfer16.τ • ul v) : OnePoint (algClosureZMod p.1.P))
    (le_max_left q (2 * betaScaleIndex sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (FrobeniusProjectiveFiltration.err / 3)) 0 ≤ (5 + 3 * sc.T) * FrobeniusProjectiveFiltration.err :=
    max_le hE (by have := FrobeniusProjectiveFiltration.hErrNonneg6; positivity)
  have hDoubleReciprocal : 1 + 1 / (1 / sc.T) = 1 + sc.T := by rw [one_div_one_div]
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * FrobeniusProjectiveFiltration.err) := by
      rw [hDoubleReciprocal]; exact mul_le_mul_of_nonneg_left hmax (by linarith)
    _ ≤ g.β ^ 2 * sc.T ^ 40 := scaled_error_le_beta_sq_mul_T_pow hT FrobeniusProjectiveFiltration.hErrNonneg6 FrobeniusProjectiveFiltration.graded_piece_map_le

theorem sum_shift_orders_le_beta_sq_mul_T_pow (FrobeniusProjectiveFiltration : IntegerShiftWitness transfer16 F) (hc : 1000 ≤ c) (hScaleConditions2 : w.HasBalancedWitness c sc g) (S : ImportedHeightTransferSite w.toLocalExpansionData cp p)
    {C : Type} [Fintype C] [Nonempty C] (hC : (Fintype.card C : ℝ) ≤ sc.T) (ul : C → 𝓞 L)
    (hul : Function.Injective fun v => p.1.ι (transfer16.τ • ul v)) (hSmulNeCN : ∀ v v', transfer16.τ • ul v ≠ ((FrobeniusProjectiveFiltration.cN v' : ℤ) : 𝓞 L))
    (hHouseUlLe : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62)
    (hMismatchProbLe : ∀ v, prob (fun o => w.galoisIntegerLift 1 (w.shiftByIntegralVector 1 transfer16.X (fun o => ul v * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o)) o ≠
      w.galoisIntegerLift 1 transfer16.X o + ul v * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o) ≤ (sc.T ^ 901)⁻¹)
    {lo hi : ℝ} (hBetaLeLo : g.β ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (hAdmissible22 : transfer16.UnitIntervalModel lo hi)
    (hRatioLe11 : hi / lo ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T)) (q : ℕ) :
    ∑ v, S.res.filtrationDefect FrobeniusProjectiveFiltration.D.supportFiltration (p.1.ι (transfer16.τ • ul v) : OnePoint (algClosureZMod p.1.P)) q ≤ g.β ^ 2 * sc.T ^ 40 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTLower10 : (0 : ℝ) < sc.T := by linarith only [hT]
  obtain ⟨-, -, hPowLeBeta2, -⟩ := hScaleConditions2.1.2
  have hBetaPos5 : (0 : ℝ) < g.β := lt_of_lt_of_le (pow_pos hTLower10 _) hPowLeBeta2
  have hLoPos4 : 0 < lo := lt_of_lt_of_le hBetaPos5 hBetaLeLo
  obtain ⟨T₀, secondTerm2, F₁, F₂, y, x, α₁, α₂, b, hTermSpec, hF, hy, hx, hYDist, hxd, h₁, h₂, hb, hE⟩ :=
    integer_shift_order_estimates FrobeniusProjectiveFiltration hc hScaleConditions2 S hC ul hul hSmulNeCN hHouseUlLe hMismatchProbLe hBetaLeLo hlh hhi hAdmissible22 hRatioLe11
  have hLoNNRealPos : 0 < lo.toNNReal := Real.toNNReal_pos.2 hLoPos4
  have hLoLeHi : lo.toNNReal ≤ hi.toNNReal := Real.toNNReal_le_toNNReal hlh
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have hThetaLeOne : 1 / sc.T ≤ 1 := by rw [div_le_one hTLower10]; linarith
  have hCoeHi : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ (by linarith)
  have hCoeLo : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hLoPos4.le
  have hQuotientRegular2 : ((hi.toNNReal : ℝ) / (lo.toNNReal : ℝ)) ≤ (Fintype.card C : ℝ) * (1 - 1 / sc.T) := by
    rw [hCoeHi, hCoeLo]; exact hRatioLe11
  have hr : norm2 (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (0, 1)) ≤ FrobeniusProjectiveFiltration.err / 3 := by linarith [FrobeniusProjectiveFiltration.hTripleNormLeErr]
  set q₁ := max q (2 * betaScaleIndex sc g) with hq₁
  have hq : 2 * betaScaleIndex sc g ≤ q₁ := le_max_right _ _
  have key := ReductionData6.sum_localDefect_le_inv_theta S.res FrobeniusProjectiveFiltration.D hLoNNRealPos hLoLeHi hθ hThetaLeOne (fun v => transfer16.τ • ul v) hul hQuotientRegular2 F₂ hTermSpec hF
    hq x hy hx hYDist hxd h₁ h₂ hb hr
  rw [hCoeHi, hCoeLo] at key
  have hmono : ∑ v, S.res.filtrationDefect FrobeniusProjectiveFiltration.D.supportFiltration (p.1.ι (transfer16.τ • ul v) : OnePoint (algClosureZMod p.1.P)) q ≤
      ∑ v, S.res.filtrationDefect FrobeniusProjectiveFiltration.D.supportFiltration (p.1.ι (transfer16.τ • ul v) : OnePoint (algClosureZMod p.1.P)) q₁ :=
    Finset.sum_le_sum fun v _ => ReductionData6.filtration_defect_monotone S.res FrobeniusProjectiveFiltration.D.supportFiltration _ (le_max_left q (2 * betaScaleIndex sc g))
  have hmax : max (hi * b - α₁ - hi / lo * α₂ + (1 + hi / lo) * 3 * (FrobeniusProjectiveFiltration.err / 3)) 0 ≤ (5 + 3 * sc.T) * FrobeniusProjectiveFiltration.err :=
    max_le hE (by have := FrobeniusProjectiveFiltration.hErrNonneg6; positivity)
  have hDoubleReciprocal : 1 / (1 / sc.T) = sc.T := one_div_one_div _
  have hnum := scaled_error_le_beta_sq_mul_T_pow hT FrobeniusProjectiveFiltration.hErrNonneg6 FrobeniusProjectiveFiltration.graded_piece_map_le
  have hpos : 0 ≤ (5 + 3 * sc.T) * FrobeniusProjectiveFiltration.err := by have := FrobeniusProjectiveFiltration.hErrNonneg6; positivity
  calc _ ≤ _ := hmono
    _ ≤ _ := key
    _ ≤ sc.T * ((5 + 3 * sc.T) * FrobeniusProjectiveFiltration.err) := by
      rw [hDoubleReciprocal]; exact mul_le_mul_of_nonneg_left hmax hTLower10.le
    _ ≤ (1 + sc.T) * ((5 + 3 * sc.T) * FrobeniusProjectiveFiltration.err) := by nlinarith
    _ ≤ g.β ^ 2 * sc.T ^ 40 := hnum

end ZetaTheory.SmallDigitFold
