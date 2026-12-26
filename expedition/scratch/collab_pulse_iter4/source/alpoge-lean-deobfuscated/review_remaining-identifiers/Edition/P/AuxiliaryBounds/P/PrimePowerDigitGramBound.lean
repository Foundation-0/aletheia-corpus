/- Reading edition
Bounds partition norms by √T when log q ≤ T, relates quotient digits of residues modulo
pᵃ, and states that under balance hypotheses the Gram pairing against truncated digit
partitions is at most 1/T.
-/

module
public import P.AuxiliaryBounds.L.LevelDataSymmetricStability
public import P.AuxiliaryBounds.T.TowerTruncationProfile
public import P.AuxiliaryBounds.L.LevelDataTransferEstimates
public import P.AuxiliaryBounds.R.RepeatedSamplingPairingBound
public import P.ZeroEstimates.P.PrimePowerExponentSplittingBounds
public import P.AuxiliaryBounds.L.LevelDataDigitApproximation
public import P.AuxiliaryBounds.G.GramPartitionStability
public import P.AuxiliaryBounds.T.TowerApproximationChainConstruction
public import P.AuxiliaryBounds.H.HarmonicBalanceAndApproximationTransport
public import P.AuxiliaryBounds.C.CrossEnergyAndGramComparisons
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities
public import P.ZeroEstimates.L.LevelRecursionAndModularLifts
public import P.ZeroEstimates.D.DigitShiftsAndQuotientApproximation
public import P.ZeroEstimates.D.DigitRecursionAndRenaming

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

theorem normFromZero_partition_le_sqrt {K : Type} [Field K] (W : EquivariantModel K) {q : ℕ} [NeZero q] {X : SampleDomain → ZMod q} (hX : Uniform2 X)
    {Γ : Type} (f : ZMod q → Γ) {T : ℝ} (hT : Real.log q ≤ T) : norm2 (partitionValue W fun ω => f (X ω)) ≤ √T := by
  have hL : Loc X := hX.1
  have hLocComp : Loc fun ω => f (X ω) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have hCompDependsOnX : determinedBy (fun ω => f (X ω)) X := fun ω ω' h => by simp only [h]
  have h1 := normFromZero_partitionElement_sq (W := W) hLocComp
  have h2 := gram_partitionElement_of_coarser (W := W) hL hCompDependsOnX
  have h3 := normFromZero_partitionElement_sq (W := W) hL
  have h4 : H X = Real.log q := by rw [hX.H, ZMod.card]
  have hcs := abs_inner_le_norm_mul_norm (partitionValue W X) (partitionValue W fun ω => f (X ω))
  have hPartitionCompNormLe : norm2 (partitionValue W fun ω => f (X ω)) ≤ norm2 (partitionValue W X) := by
    rcases (normOf_nonneg (partitionValue W fun ω => f (X ω))).eq_or_lt with h | h
    · rw [← h]; exact normOf_nonneg _
    · nlinarith [le_abs_self (pairing2 (partitionValue W X) (partitionValue W fun ω => f (X ω))), normOf_nonneg (partitionValue W X)]
  calc norm2 (partitionValue W fun ω => f (X ω)) ≤ norm2 (partitionValue W X) := hPartitionCompNormLe
    _ = √(H X) := by rw [← h3, Real.sqrt_sq (normOf_nonneg _)]
    _ ≤ √T := Real.sqrt_le_sqrt (by rw [h4]; exact hT)

theorem val_div_pow_lt_pow {p a n' : ℕ} [NeZero p] (hn : n' ≤ a) (x : ZMod (p ^ a)) : x.val / p ^ n' < p ^ (a - n') :=
  Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' hn]; exact ZMod.val_lt x)

theorem partition_digit_quotient_eq {K : Type} [Field K] (W : EquivariantModel K) {p a n' : ℕ} [NeZero p] (hn : n' ≤ a)
    (X : SampleDomain → ZMod (p ^ a)) : partitionValue W (fun ω => (X ω).val / p ^ n') =
      partitionValue W (fun ω => (((X ω).val / p ^ n' : ℕ) : ZMod (p ^ (a - n')))) := by
  refine partitionElement_eq_of_refines (fun ω ω' h => ?_) (fun ω ω' h => by simp only [h])
  have h' := congrArg ZMod.val h
  simp only [ZMod.val_natCast_of_lt (val_div_pow_lt_pow hn _)] at h'
  exact h'

theorem Setup2.VanishingWeights.transport_Y_eq (w : Setup2) {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {a b : ℕ → ℝ → ℝ≥0} (h : a = b)
    (J : w.VanishingWeights sc q a) : (h ▸ J).Y = J.Y := by
  subst h; rfl

theorem exists_exponent_gram_quotient_le_inv (hH : BandApproximantExists) (hR : PerturbationDistanceBound) : ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScalingGridBounds c sc g →
    ∀ (q₀ : Nat.Primes), ((q₀ : ℕ) : ℝ) ≤ sc.T → ∀ (Lp : ℕ) (t : TowerConstants2 g Lp), t.n ≤ sc.n →
    Real.exp (Lp * g.η) ≤ ((q₀ : ℕ) : ℝ) * (1 - 1 / sc.T) →
    ∀ (k n' : ℕ), t.n ≤ n' → n' ≤ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k →
      ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp sc.T →
    ∀ (J : w.VanishingWeights sc ((q₀ : ℕ) ^ k) (t.trunc t.n).toBoundedStep) (X : SampleDomain → ZMod ((q₀ : ℕ) ^ k)), Uniform2 X →
      pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc.T := by
  obtain ⟨hSqTermNonneg, hRAux⟩ := LevelData.exists_level_data_digit_bound hR
  obtain ⟨cS, hS⟩ := exists_tower_approximation_chain hH hSqTermNonneg
  refine ⟨max cS 6, ?_⟩
  intro w sc g hApply q₀ hq₀ Lp t hTowerBound hJoin k n' hn' hNPrimeBound hLow hInd J X hX
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hHarmonicBalanceSix : ScalingGridBounds 6 sc g := ScalingGridBounds.mono (le_max_right _ _) hApply
  have hLogQZeroPowLeT : Real.log (((q₀ : ℕ) ^ k : ℕ) : ℝ) ≤ sc.T := by
    rw [Nat.cast_pow, Real.log_le_iff_le_exp (pow_pos (by exact_mod_cast q₀.2.pos) k)]; exact hInd
  have hPartitionNormLeSqrtT : norm2 (partitionValue w.A.toEquivariantModel fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ √sc.T :=
    normFromZero_partition_le_sqrt _ hX (fun x => x.val / (q₀ : ℕ) ^ n') hLogQZeroPowLeT
  rcases Nat.eq_zero_or_pos t.n with h0 | hpos
  · have he : sc.e ≤ (sc.T ^ 6)⁻¹ := hHarmonicBalanceSix.1.1
    have he0 : 0 ≤ sc.e := sc.tPowInvPos.le
    have hz : (t.trunc t.n).toBoundedStep = 0 := by
      funext m μ
      simp [RectangleRepresentation.toBoundedStep, TowerConstants2.trunc, h0]
    have hg := Setup2.VanishingWeights.normSq_sub_crossEnergy_le w J hX
    have hTruncSelfZero : crossEnergy sc.n (t.trunc t.n).toBoundedStep (t.trunc t.n).toBoundedStep = 0 := by
      rw [hz]; simp [crossEnergy]
    rw [hTruncSelfZero, sub_zero] at hg
    have hn2 : norm2 (J.Y X) ^ 2 ≤ 100 * sc.e * sc.T := le_trans (le_abs_self _) hg
    have hETPowSixLeOne : sc.e * sc.T ^ 6 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right he (by positivity : (0 : ℝ) ≤ sc.T ^ 6)
      rwa [inv_mul_cancel₀ (by positivity)] at this
    have hNormBound : norm2 (J.Y X) ≤ √(100 * sc.e * sc.T) := by
      rw [← Real.sqrt_sq (normOf_nonneg (J.Y X))]; exact Real.sqrt_le_sqrt hn2
    have hHundredLeTSq : (100 : ℝ) ≤ sc.T ^ 2 := by nlinarith
    have key : 100 * sc.e * sc.T * sc.T * sc.T ^ 2 ≤ 1 := by
      calc 100 * sc.e * sc.T * sc.T * sc.T ^ 2 = 100 * (sc.e * sc.T ^ 4) := by ring
        _ ≤ sc.T ^ 2 * (sc.e * sc.T ^ 4) := mul_le_mul_of_nonneg_right hHundredLeTSq (by positivity)
        _ = sc.e * sc.T ^ 6 := by ring
        _ ≤ 1 := hETPowSixLeOne
    calc pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel fun ω => (X ω).val / (q₀ : ℕ) ^ n')
        ≤ |pairing2 (J.Y X) (partitionValue w.A.toEquivariantModel fun ω => (X ω).val / (q₀ : ℕ) ^ n')| := le_abs_self _
      _ ≤ norm2 (J.Y X) * norm2 (partitionValue w.A.toEquivariantModel fun ω => (X ω).val / (q₀ : ℕ) ^ n') := abs_inner_le_norm_mul_norm _ _
      _ ≤ √(100 * sc.e * sc.T) * √sc.T := mul_le_mul hNormBound hPartitionNormLeSqrtT (normOf_nonneg _) (Real.sqrt_nonneg _)
      _ = √(100 * sc.e * sc.T * sc.T) := (Real.sqrt_mul (mul_nonneg (mul_nonneg (by norm_num) he0) hTPos.le) _).symm
      _ ≤ √((1 / sc.T) ^ 2) := Real.sqrt_le_sqrt (by
          rw [div_pow, one_pow, le_div_iff₀ (by positivity)]; exact key)
      _ = 1 / sc.T := Real.sqrt_sq (by positivity)
  · have hBalance : ScalingGridBounds cS sc g := ScalingGridBounds.mono (le_max_left _ _) hApply
    have hTSixLeBeta : sc.T ^ 6 ≤ g.β := hHarmonicBalanceSix.2.2.2.1
    have hOneLeBetaT : 1 ≤ g.β * sc.T := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 6 := one_le_pow₀ (by linarith)
      nlinarith
    have hYNonneg : 0 ≤ sc.Y := by linarith [sc.seven_le_Y]
    have hPowLeQPow : sc.Y ^ sc.n * (g.β * sc.T) ^ (cS * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeBetaT
        (Nat.mul_le_mul_right _ (le_max_left _ _))) (pow_nonneg hYNonneg _)) hLow
    obtain ⟨sc', L, G₀, e₀, ε₀, κ, hStructure, evalSup, hAdmissible, hq, hLNEq, hk, hT', hN1, hN2, hβ, heBound, hKappaPos, hκ, hSmallBound, hω, hn, hlo,
      hY, hRescaleCondition2, hee, hErrorControl, hRescaleBound2, hMeasurable2, hnorm, hUniformControl, J', hJ'⟩ :=
      hS w sc g hBalance q₀ hq₀ Lp t hTowerBound hpos hJoin k hPowLeQPow hInd
    subst hk
    subst hq
    have hLNPos : 0 < L.n := hLNEq ▸ hpos
    have hnBound : L.n ≤ n' := hLNEq ▸ hn'
    have hLogQPowLeT : Real.log (((L.q₀ : ℕ) : ℝ) ^ (2 * L.b * L.n + L.b₀)) ≤ sc.T := by
      simpa [Nat.cast_pow] using hLogQZeroPowLeT
    have hReduceNondeg : Uniform2 (project2 (L.M 0) (L.largeRecursionAtLevel 0)) := L.reduce_level_nondegenerate (Nat.zero_le _)
    have hQPos : 0 < (L.q₀ : ℕ) := L.q₀.2.pos
    have hLogCardLeT : Real.log (Fintype.card (ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n')))) ≤ sc.T := by
      rw [ZMod.card]
      refine le_trans (Real.log_le_log (by positivity) ?_) hLogQPowLeT
      exact_mod_cast Nat.pow_le_pow_right hQPos (Nat.sub_le _ _)
    have hLoc : Loc fun ω =>
        (((project2 (L.M 0) (L.largeRecursionAtLevel 0) ω).val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))) := by
      obtain ⟨I, hI⟩ := hReduceNondeg.1
      refine ⟨I, ?_⟩
      intro x y h
      simp only [hI h]
    have hLogBound := le_trans (entropy_le_log_card hLoc) hLogCardLeT
    have hMain := hRAux w sc sc' g Lp t L G₀ e₀ ε₀ hAdmissible hT' hN1 hN2 hβ heBound hLNPos hLogQPowLeT hStructure evalSup hnorm n' hnBound hNPrimeBound κ hKappaPos
      hκ (fun k _ hkLt => hUniformControl _ _ hLoc hLogBound _ _ _ (L.reduce_level_nondegenerate hkLt.le))
    obtain ⟨J₁, hJ₁⟩ := Setup2.VanishingWeights.of_le_params w J hω hn hlo hY hRescaleCondition2 hee hErrorControl hRescaleBound2 hMeasurable2
    have hst : (t.trunc t.n).toBoundedStep = (t.trunc L.n).toBoundedStep := by rw [hLNEq]
    have hTransfer := gram_partition_le w (hst ▸ J₁) J' hX hReduceNondeg
      (fun x => ((x.val / (L.q₀ : ℕ) ^ n' : ℕ) : ZMod ((L.q₀ : ℕ) ^ (2 * L.b * L.n + L.b₀ - n'))))
      (le_trans hLogCardLeT hRescaleCondition2)
    rw [Setup2.VanishingWeights.transport_Y_eq, hJ₁, hJ'] at hTransfer
    rw [partition_digit_quotient_eq _ hNPrimeBound X]
    calc _ ≤ _ := hTransfer
      _ ≤ 1 / (2 * sc.T) + 1 / (2 * sc.T) := add_le_add (by rw [inner_comm]; exact hMain) hSmallBound
      _ = 1 / sc.T := by field_simp; ring

end ZeroEstimates
