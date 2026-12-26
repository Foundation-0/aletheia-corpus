/- Reading edition
Assuming band approximants exist, shows the Gram pairing of a shifted cell with the
partition element of its shift coordinate is at most T^(−c1) for suitable parameters.
-/

module

public import P.Zeta.S.ShiftedBandApproximantGramDecay
public import P.Zeta.M.ModulusRoundingCoupling
public import P.Zeta.I.InversePowerEntropyErrorBounds
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.D.DigitTruncationGramBound
public import P.ZeroEstimates.C.ConeShiftInvarianceAndReductionError
public import P.ZeroEstimates.H.HarmonicBalanceCongruenceLemmas

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SelectedCoordinatePairs

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

set_option maxHeartbeats 800000 in
theorem gram_shifted_cell_partition_small (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → IsDecreasingProfile m a → (∀ j μ, a j μ ≤ 1) → g.IsBandConstant a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.schemeTensor i) →
    ∀ (q : ℕ) [NeZero q], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q →
    ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
    ∀ (J : w.VanishingWeights sc Q a) (B : SampleDomain → ZMod Q) (X : SampleDomain → ZMod q), Uniform2 (pair2 B X) →
      pairing2 (J.Y (shift2 B (lift2 X))) (partitionValue w.A.toEquivariantModel B) ≤ (sc.T ^ c₁)⁻¹ := by
  obtain ⟨baseExp, hE⟩ := ShiftedBandDecay.shifted_band_gram_le_inv_pow hS (c₁ + 1)
  refine ⟨baseExp + 4 * (c₁ + 5) + 2, ?_⟩
  intro w sc g hR hG q₀ hq₀ hQ0LeT l L hlLeL hJoin a m hm hst hLeOne hon hsupp q _ hq Q _ hQ hLogQ J B X hBX
  haveI : NeZero q₀ := ⟨hq₀.ne_zero⟩
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hc : 4 * (c₁ + 5) + 1 ≤ baseExp + 4 * (c₁ + 5) + 2 := by omega
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ (baseExp + 4 * (c₁ + 5) + 2) := one_le_pow₀ hOneLeT
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hqPowLeQ : (q₀ : ℝ) ^ m ≤ q := le_trans (le_mul_of_one_le_right (by positivity) hOneLeTPow) hq
  have hqPowLeQNat : q₀ ^ m ≤ q := by exact_mod_cast hqPowLeQ
  have hs0 : 0 < q / q₀ ^ m := Nat.div_pos hqPowLeQNat (pow_pos hq₀.pos m)
  haveI : NeZero (q / q₀ ^ m) := ⟨hs0.ne'⟩
  obtain ⟨X', hPairBX, hPairAux⟩ := ModulusRounding2.exists_nondegenerate_truncated_pair (d := q₀ ^ m) (s := q / q₀ ^ m) hqPowLeQNat rfl hBX
  have hqLeQ : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right hQPos.le (one_le_pow₀ hOneLeT)) hQ
  have hMulDivLeQ : q₀ ^ m * (q / q₀ ^ m) ≤ Q := by
    have : q₀ ^ m * (q / q₀ ^ m) ≤ q := Nat.mul_div_le q (q₀ ^ m)
    have hq' : q ≤ Q := by exact_mod_cast hqLeQ
    omega
  have hPowTLeQ : ((q₀ ^ m : ℕ) : ℝ) * sc.T ^ baseExp ≤ Q := by
    rw [Nat.cast_pow]
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (by omega)) (by positivity)) (hq.trans hqLeQ)
  have hEApplied := hE w sc g (ScaleConditions2.mono (by omega) hR)
    (le_trans (pow_le_pow_right₀ (by
      obtain ⟨⟨-, -⟩, -, -, hTPowLeBeta, -⟩ := hR
      have hOneLeBeta : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ hOneLeT) hTPowLeBeta
      exact one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT) (by omega)) hG)
    q₀ hq₀ hQ0LeT l L hlLeL hJoin a m hm hst hLeOne hon hsupp (q / q₀ ^ m) Q (by rw [← Nat.cast_pow]; exact hPowTLeQ) hMulDivLeQ
    hLogQ J B X' hPairBX
  obtain ⟨hBLoc, hXLoc, hBXIndep⟩ := nondegenerate_pair_iff.1 hBX
  obtain ⟨-, hFirstCoord, hIndepBX2⟩ := nondegenerate_pair_iff.1 hPairBX
  have hY := (Indep.shearMatrix hBLoc hBXIndep fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have hY' := (Indep.shearMatrix hBLoc hIndepBX2 fun x : ZMod (q₀ ^ m * (q / q₀ ^ m)) =>
    Equiv.addRight (((x.val : ℤ)) : ZMod Q)).1
  have he := hR.1.1
  have hTPowCompare : (sc.T ^ (4 * (c₁ + 5) + 1)) ≤ sc.T ^ (baseExp + 4 * (c₁ + 5) + 2) := pow_le_pow_right₀ hOneLeT (by omega)
  have hInvPowLe : (sc.T ^ (baseExp + 4 * (c₁ + 5) + 2))⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ :=
    inv_anti₀ (by positivity) hTPowCompare
  have hRatioLeInv : ((q₀ ^ m : ℕ) : ℝ) / q ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := by
    refine le_trans ?_ hInvPowLe
    rw [Nat.cast_pow, div_le_iff₀ hQPos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hq
  have hK1 : (1 : ℝ) ≤ sc.T ^ (4 * (c₁ + 5) + 1) := one_le_pow₀ hOneLeT
  have hRatioLeQuarter : ((q₀ ^ m : ℕ) : ℝ) / q ≤ 1 / 4 := by
    refine hRatioLeInv.trans ?_
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (le_trans hHundredLeT (le_self_pow₀ hOneLeT (by omega))))
  have hDiffProbLe : prob (fun ω => lift2 (shift2 B (lift2 X)) ω ≠ lift2 (shift2 B (lift2 X')) ω) ≤ ((q₀ ^ m : ℕ) : ℝ) / q := by
    refine le_trans (ZeroEstimates.probability_mono fun ω h => ?_) hPairAux
    intro hc
    apply h
    simp only [lift2, shift2] at hc ⊢
    rw [hc]
  have hdist := Setup2.VanishingWeights.dist_le_of_disagreement w J J hY hY' hRatioLeQuarter hDiffProbLe
  have hNormLeSqrt : norm2 (partitionValue w.A.toEquivariantModel B) ≤ Real.sqrt sc.T := by
    have := ZeroEstimates.normFromZero_partition_le_sqrt w.A.toEquivariantModel hBLoc (fun x => x) (T := sc.T) (by linarith)
    simpa using this
  have hab := abs_inner_sub_le_norm_mul_dist (partitionValue w.A.toEquivariantModel B) (J.Y (shift2 B (lift2 X))) (J.Y (shift2 B (lift2 X')))
  rw [inner_comm (partitionValue _ _) (J.Y _), inner_comm (partitionValue _ _) (J.Y _)] at hab
  have hDistNonneg : 0 ≤ dist (J.Y (shift2 B (lift2 X))) (J.Y (shift2 B (lift2 X'))) := dist_nonneg
  have hmul := mul_le_mul hNormLeSqrt hdist hDistNonneg (Real.sqrt_nonneg _)
  have hLeAbsBound := (le_abs_self _).trans hab
  have hELeInvPow : sc.e ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (by omega)))
  have he0 : 0 ≤ sc.e := sc.tPowInvPos.le
  have hTauLeE : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith [sc.power_bound, one_div_le_one_div_of_le (by norm_num) hOneLeT]
    have h0 : 0 ≤ sc.e / sc.T := by positivity
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tauBound2
      _ ≤ sc.e / sc.T := pow_le_of_le_one h0 h1 (by norm_num)
      _ ≤ sc.e := div_le_self he0 hOneLeT
  have hx0 : 0 ≤ 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ := by
    have := sc.tauPos; positivity
  have hxK : 2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by
    have h1 : sc.e ≤ (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ := he.trans hInvPowLe
    have h2 : (sc.T ^ (4 * (c₁ + 5) + 1))⁻¹ = (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ := by
      rw [pow_succ, mul_inv]
    have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hHundredLeT
    have h4 : 0 ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ := by positivity
    have h5 : (sc.T ^ (4 * (c₁ + 5)))⁻¹ * sc.T⁻¹ ≤ (sc.T ^ (4 * (c₁ + 5)))⁻¹ * (1 / 100) :=
      mul_le_mul_of_nonneg_left h3 h4
    linarith
  have hnum := EntropyErrorBounds.conditional_entropy_error_le_inv_pow2 hHundredLeT he0 hELeInvPow hx0 hxK
  calc pairing2 (J.Y (shift2 B (lift2 X))) (partitionValue w.A.toEquivariantModel B)
      ≤ pairing2 (J.Y (shift2 B (lift2 X'))) (partitionValue w.A.toEquivariantModel B) +
        norm2 (partitionValue w.A.toEquivariantModel B) * dist (J.Y (shift2 B (lift2 X))) (J.Y (shift2 B (lift2 X'))) := by linarith [hLeAbsBound]
    _ ≤ (sc.T ^ (c₁ + 1))⁻¹ + Real.sqrt sc.T * (20 * sc.e + 20 * entropyScale (2 * (((q₀ ^ m : ℕ) : ℝ) / q) + 2 * sc.τ) sc.T) :=
        add_le_add hEApplied hmul
    _ ≤ (sc.T ^ c₁)⁻¹ := hnum

end ZetaTheory.SelectedCoordinatePairs
