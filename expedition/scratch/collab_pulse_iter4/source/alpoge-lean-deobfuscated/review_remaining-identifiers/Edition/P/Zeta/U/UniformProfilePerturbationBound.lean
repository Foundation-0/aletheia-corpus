/- Reading edition
Transfers integer shift witnesses across smaller exponents and derives a uniform profile
perturbation bound from the existence of band approximants.
-/

module
public import P.Zeta.P.ProfileAndRectanglePerturbationBounds
public import P.Zeta.O.OrderBoundsForIntegerShiftFamilies
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.S.SmallSetIntegerShiftWitness
public import P.ZeroEstimates.C.CongruentFiberDistanceBound
public import P.ZeroEstimates.P.PerturbationSquareRootErrorBound
public import P.ZeroEstimates.P.PerturbationTransvectionLiftError
public import P.ZeroEstimates.S.ScalingAndApproximationCongruence
public import P.Auxiliary.V.ValuationPairingPrimeSums
public import P.ZeroEstimates.I.IntegratedDefectProperties

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ProfileExponentTransfer
variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
  [Fintype σ₁] [DecidableEq σ₁] {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2]
  {N : ℕ} [NeZero N] {AlgNumbers : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgNumbers γ)]

def relaxExponentBound {c c₁ : ℕ} (transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers) (hcc : c₁ ≤ c) (hY : 0 ≤ sc.Y)
    (hOneLeBetaT6 : 1 ≤ g.β * sc.T) (hT : 1 ≤ sc.T) : ProfilePerturbationData w sc g c₁ σ₀ σ₁ bound12 indexType2 N AlgNumbers :=
  { transfer16 with
    qBounds := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT6 hcc) (pow_nonneg hY _))
      (transfer16.qBounds γ).1, (transfer16.qBounds γ).2⟩
    cardBounds := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hcc) (Nat.cast_nonneg _)) transfer16.cardBounds.1,
      transfer16.cardBounds.2⟩ }

def transportShiftWitness {c c₁ : ℕ} {transfer16 : ProfilePerturbationData w sc g c σ₀ σ₁ bound12 indexType2 N AlgNumbers} {hcc : c₁ ≤ c} {hY : 0 ≤ sc.Y}
    {hOneLeBetaT6 : 1 ≤ g.β * sc.T} {hT : 1 ≤ sc.T} {F : Finset (𝓞 L)} (FrobeniusProjectiveFiltration : IntegerShiftWitness (relaxExponentBound transfer16 hcc hY hOneLeBetaT6 hT) F) :
    IntegerShiftWitness transfer16 F :=
  { FrobeniusProjectiveFiltration with }

end ProfileExponentTransfer

theorem exists_profile_perturbation_bound (hH : BandApproximantExists L) :
    ∃ c : ℕ, ∀ (w : Setup2 L) (cp : PermutingSymmetry w.toExt) (p : Place2 L) (S : ImportedHeightTransferSite w.toLocalExpansionData cp p), ProfilePerturbationBound2 c w S := by
  classical
  obtain ⟨c₁, hc₁⟩ := exists_integerShiftWitness hH
  refine ⟨max c₁ 1000, ?_⟩
  intro w cp p S
  unfold ProfilePerturbationBound2
  intro sc g hApply hpT σ₀ σ₁ _ _ _ _ bound12 indexType2 _ _ _ _ N _ AlgNumbers _ transfer16 lo hi hBetaLeLo hlh hRatioBound hDivBound hJoin u u' hu hu'
    hLogHouseULe hLogHouseUPrimeLe V₀ V₀' hVLeft hVPrime3 hVZeroErrorLe hVZeroPrimeErrorLe x x' hx hx'
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hBetaLe3 : sc.T ^ (max c₁ 1000) ≤ g.β := hApply.1.2.2.2.1
  have hTPowLeBeta : sc.T ^ 200 ≤ g.β := le_trans (pow_le_pow_right₀ hOneLeT (by omega)) hBetaLe3
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hBetaLe3
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hYNonneg : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := PrimeWeights2.sum_weights_eq_one_of_subset sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.bounded2 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  obtain ⟨frobFilt⟩ := hc₁ w sc g (Setup2.HasBalancedWitness.mono w (le_max_left _ _) hApply) σ₀ σ₁ bound12 indexType2 N AlgNumbers
    (ProfileExponentTransfer.relaxExponentBound transfer16 (le_max_left _ _) hYNonneg hOneLeBetaT hOneLeT) {transfer16.τ • u, transfer16.τ • u'} Finset.card_le_two
  let FrobeniusProjectiveFiltration : IntegerShiftWitness transfer16 {transfer16.τ • u, transfer16.τ • u'} := ProfileExponentTransfer.transportShiftWitness frobFilt
  clear hc₁ hH
  have hTPowLeK : sc.T ^ 60 ≤ (FrobeniusProjectiveFiltration.k : ℝ) := by rw [FrobeniusProjectiveFiltration.hk]; exact Nat.le_ceil _
  have hTwoLeK : 2 ≤ FrobeniusProjectiveFiltration.k := by
    have h1 : sc.T ≤ sc.T ^ 60 := le_self_pow₀ hOneLeT (by norm_num)
    have : (2 : ℝ) ≤ FrobeniusProjectiveFiltration.k := by linarith
    exact_mod_cast this
  have hTauUNe : ∀ v, transfer16.τ • u ≠ ((FrobeniusProjectiveFiltration.cN v : ℤ) : 𝓞 L) := fun v h => FrobeniusProjectiveFiltration.cN_not_mem v (h ▸ by simp)
  have hTauURightNe : ∀ v, transfer16.τ • u' ≠ ((FrobeniusProjectiveFiltration.cN v : ℤ) : 𝓞 L) := fun v h => FrobeniusProjectiveFiltration.cN_not_mem v (h ▸ by simp)
  have hTLeTSq : sc.T ≤ sc.T ^ 2 := le_self_pow₀ hOneLeT (by norm_num)
  have hApprox := FrobeniusProjectiveFiltration.projection_of_avoidance u hTauUNe (hLogHouseULe.trans hTLeTSq) V₀ hVLeft hVZeroErrorLe x hx
  have hApproxRight := FrobeniusProjectiveFiltration.projection_of_avoidance u' hTauURightNe (hLogHouseUPrimeLe.trans hTLeTSq) V₀' hVPrime3 hVZeroPrimeErrorLe x' hx'
  have hNotEqMem : ∀ a : 𝓞 L, (∀ v, a ≠ ((FrobeniusProjectiveFiltration.cN v : ℤ) : 𝓞 L)) → FrobeniusProjectiveFiltration.D.IsAdapted (algebraMap (𝓞 L) L a, 1) := by
    intro a ha
    refine ⟨by simp [Prod.ext_iff], fun v hEq => ha v ?_⟩
    have hGZeroZero : FrobeniusProjectiveFiltration.D.g v 0 0 = 1 := by rw [FrobeniusProjectiveFiltration.hg]; simp [toF, upperShear2]
    have hGZeroOne : FrobeniusProjectiveFiltration.D.g v 0 1 = -algebraMap (𝓞 L) L ((FrobeniusProjectiveFiltration.cN v : ℤ) : 𝓞 L) := by rw [FrobeniusProjectiveFiltration.hg]; simp [toF, upperShear2]
    simp only [LocalModels.Data2.ratio_scalar_descends] at hEq
    rw [hGZeroZero, hGZeroOne] at hEq
    have h2 : algebraMap (𝓞 L) L a = algebraMap (𝓞 L) L ((FrobeniusProjectiveFiltration.cN v : ℤ) : 𝓞 L) := by linear_combination hEq
    exact FaithfulSMul.algebraMap_injective (𝓞 L) L h2
  have hDiffMem : transfer16.τ • u - transfer16.τ • u' ∈ p.1.kernelIdeal2 := by
    rw [Pair.kernelIdeal2, RingHom.mem_ker, map_sub, hu, hu', sub_zero]
  obtain ⟨ceilCount, hCeilDef⟩ : ∃ ceilCount : ℕ, ceilCount = ⌈g.β / sc.T ^ 10⌉₊ := ⟨_, rfl⟩
  have hOneLeRatio : 1 ≤ g.β / sc.T ^ 10 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ hOneLeT (by norm_num)) hTPowLeBeta
  have hRatioLeCeil : g.β / sc.T ^ 10 ≤ ceilCount := hCeilDef ▸ Nat.le_ceil _
  have hCeilLe : (ceilCount : ℝ) ≤ g.β / sc.T ^ 10 + 1 := hCeilDef ▸ (Nat.ceil_lt_add_one (by linarith only [hOneLeRatio])).le
  have hOneLeCeil : 1 ≤ ceilCount := by
    have : (1 : ℝ) ≤ ceilCount := by linarith only [hRatioLeCeil, hOneLeRatio]
    exact_mod_cast this
  have hResult := IntegralModelData.dist_nu_sq_le_of_congruent S.matrixBlock S.res FrobeniusProjectiveFiltration.D hTwoLeK (R₀ := transfer16.R₀) (fun v => (FrobeniusProjectiveFiltration.hR v).le) hOneLeCeil hDiffMem
    (hNotEqMem _ hTauUNe) (hNotEqMem _ hTauURightNe)
  haveI : NeZero (p.1.P : ℕ) := ⟨p.1.P.prop.ne_zero⟩
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.prop⟩
  have hTauInt : ∀ n : ℤ, transfer16.τ • (n : 𝓞 L) = n := fun n =>
    map_intCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) transfer16.τ) n
  have hIotaInt : ∀ n : ℤ, p.1.ι (n : 𝓞 L) = n := fun n => map_intCast _ _
  let ul : ZMod (p.1.P : ℕ) → 𝓞 L := fun v => (((v.val : ℕ) : ℤ) : 𝓞 L)
  have hul : Function.Injective fun v => p.1.ι (transfer16.τ • ul v) := by
    intro v v' h
    simp only [ul] at h
    rw [hTauInt, hTauInt, hIotaInt, hIotaInt] at h
    push_cast at h
    have h' : algebraMap (ZMod (p.1.P : ℕ)) (algClosureZMod p.1.P) v = algebraMap (ZMod (p.1.P : ℕ)) (algClosureZMod p.1.P) v' := by
      rw [← ZMod.natCast_zmod_val v, ← ZMod.natCast_zmod_val v', map_natCast, map_natCast]
      exact h
    exact (algebraMap (ZMod (p.1.P : ℕ)) (algClosureZMod p.1.P)).injective h'
  have hTauUlNe : ∀ v v', transfer16.τ • ul v ≠ ((FrobeniusProjectiveFiltration.cN v' : ℤ) : 𝓞 L) := by
    intro v v' h
    rw [hTauInt] at h
    have h2 : (((v.val : ℕ) : ℤ) : L) = ((FrobeniusProjectiveFiltration.cN v' : ℤ) : L) := by
      have := congrArg (algebraMap (𝓞 L) L) h
      rwa [map_intCast, map_intCast] at this
    have h3 : ((v.val : ℕ) : ℤ) = FrobeniusProjectiveFiltration.cN v' := by exact_mod_cast h2
    have := (FrobeniusProjectiveFiltration.cN_bounds v').2
    omega
  have hHouseLe2 : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62 := by
    intro v
    have h2 : (v.val : ℝ) ≤ sc.T := le_trans (by exact_mod_cast (ZMod.val_lt v).le) hpT
    have h3 : sc.T ≤ sc.T ^ 62 := le_self_pow₀ hOneLeT (by norm_num)
    show NumberField.house ((((v.val : ℕ) : ℤ) : 𝓞 L) : L) ≤ _
    generalize v.val = m at h2 ⊢
    rw [show ((((m : ℕ) : ℤ) : 𝓞 L) : L) = (((m : ℕ) : ℤ) : L) from map_intCast (algebraMap (𝓞 L) L) _,
      NumberField.house_intCast]
    calc _ = (m : ℝ) := by simp
      _ ≤ sc.T ^ 62 := h2.trans h3
  have hNe : ∀ v, prob (fun o => w.galoisIntegerLift 1 (w.shiftByIntegralVector 1 transfer16.X (fun o => ul v * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o)) o ≠
      w.galoisIntegerLift 1 transfer16.X o + ul v * w.galoisIntegerLift 1 (transfer16.U (.inr transfer16.j)) o) ≤ (sc.T ^ 901)⁻¹ :=
    fun v => PerturbationTransfer.prob_transvection_lift_ne_le transfer16 (le_max_right _ _) hpT (ZMod.val_lt v).le
  have hC : (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) ≤ sc.T := by rw [ZMod.card]; exact hpT
  have hRatioLe : hi / lo ≤ (Fintype.card (ZMod (p.1.P : ℕ)) : ℝ) * (1 - 1 / sc.T) := by
    rw [ZMod.card]; exact hDivBound
  have hMain := order_at_shift_le_beta_sq_mul_T_pow FrobeniusProjectiveFiltration (le_max_right _ _) hApply S hC ul hul hTauUlNe hHouseLe2 hNe hBetaLeLo hlh hRatioBound hJoin hRatioLe 0 ceilCount
  have hIotaEq : (p.1.ι (transfer16.τ • ul 0) : OnePoint (algClosureZMod p.1.P)) = (p.1.ι (transfer16.τ • u) : OnePoint (algClosureZMod p.1.P)) := by
    rw [hu]; simp [ul, hTauInt, hIotaInt]
  rw [hIotaEq] at hMain
  have hRLe : (transfer16.R₀ : ℝ) ≤ 3 * g.β * sc.T ^ 6 := by
    have hNonneg : 0 ≤ transfer16.betaScale2 := le_trans (by linarith) transfer16.betaLower
    have h0 : 0 ≤ 2 * transfer16.betaScale2 * sc.T ^ 4 := by positivity
    have h1 : (transfer16.R₀ : ℝ) ≤ 2 * transfer16.betaScale2 * sc.T ^ 4 + 5 := by
      unfold ProfilePerturbationData.R₀
      push_cast
      have := Nat.ceil_lt_add_one h0
      linarith
    have h2 : 2 * transfer16.betaScale2 * sc.T ^ 4 ≤ 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 := by
      gcongr
      exact transfer16.betaUpper
    have h3 : sc.T ≤ sc.T ^ 6 := le_self_pow₀ hOneLeT (by norm_num)
    have h4 : sc.T ^ 6 ≤ g.β * sc.T ^ 6 := le_mul_of_one_le_left (by positivity) hOneLeBeta
    have h5 : 2 * (g.β * sc.T ^ 2) * sc.T ^ 4 = 2 * (g.β * sc.T ^ 6) := by ring
    linarith
  have hnum := PerturbationTransfer.scaled_sqrt_error_le_div hT hTPowLeBeta hTPowLeK hRatioLeCeil hCeilLe (Nat.cast_nonneg _) hRLe
    (S.res.integratedDefect_nonneg _ _ _) hMain
  have hDistLe : dist (S.nu2 ((FrobeniusProjectiveFiltration.k : ℝ≥0)⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((transfer16.τ • u : 𝓞 L) : L), 1)).center2))
      (S.nu2 ((FrobeniusProjectiveFiltration.k : ℝ≥0)⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((transfer16.τ • u' : 𝓞 L) : L), 1)).center2)) ≤
      √(4 * (8 * ceilCount * transfer16.R₀ + 4 * (transfer16.R₀ + 1) *
        S.res.filtrationDefect FrobeniusProjectiveFiltration.D.supportFiltration (p.1.ι (transfer16.τ • u) : OnePoint (algClosureZMod p.1.P)) ceilCount / (ceilCount * FrobeniusProjectiveFiltration.k) + 20 * (transfer16.R₀ + 1))) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hResult)
  have e1 : dist (S.nu2 (transfer16.betaScale2.toNNReal • x))
      (S.nu2 ((FrobeniusProjectiveFiltration.k : ℝ≥0)⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((transfer16.τ • u : 𝓞 L) : L), 1)).center2)) ≤ g.β / sc.T ^ 9 :=
    (AuxiliaryTheory.IndexSet.center_dist_le S.stageFactor _ _).trans ((dist_comm _ _).le.trans hApprox)
  have e2 : dist (S.nu2 ((FrobeniusProjectiveFiltration.k : ℝ≥0)⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((transfer16.τ • u' : 𝓞 L) : L), 1)).center2))
      (S.nu2 (transfer16.betaScale2.toNNReal • x')) ≤ g.β / sc.T ^ 9 :=
    (AuxiliaryTheory.IndexSet.center_dist_le S.stageFactor _ _).trans hApproxRight
  calc dist (S.nu2 (transfer16.betaScale2.toNNReal • x)) (S.nu2 (transfer16.betaScale2.toNNReal • x'))
      ≤ dist (S.nu2 (transfer16.betaScale2.toNNReal • x))
          (S.nu2 ((FrobeniusProjectiveFiltration.k : ℝ≥0)⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((transfer16.τ • u : 𝓞 L) : L), 1)).center2)) +
        dist (S.nu2 ((FrobeniusProjectiveFiltration.k : ℝ≥0)⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((transfer16.τ • u : 𝓞 L) : L), 1)).center2))
          (S.nu2 ((FrobeniusProjectiveFiltration.k : ℝ≥0)⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((transfer16.τ • u' : 𝓞 L) : L), 1)).center2)) +
        dist (S.nu2 ((FrobeniusProjectiveFiltration.k : ℝ≥0)⁻¹ • (FrobeniusProjectiveFiltration.D.supportFiltration.eval2 (((transfer16.τ • u' : 𝓞 L) : L), 1)).center2))
          (S.nu2 (transfer16.betaScale2.toNNReal • x')) := dist_triangle4 _ _ _ _
    _ ≤ g.β / sc.T := by linarith

end ZetaTheory.SmallDigitFold
