/- Reading edition
Shows that a downward closed predicate failing beyond r holds at ν exactly when ν is below
the number of indices under r satisfying it, and identifies thresholded shifted unit
families.
-/

module

public import P.Zeta.S.SplitProfileApproximationData
public import P.Zeta.S.SmallIndexThresholdCounts
public import P.Zeta.D.DyadicGridProfileLayers
public import P.Zeta.W.WeightProfileSupportBounds
public import P.Zeta.S.SelectedThresholdProfileConcentration

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.Sieve.ThresholdCounting

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.SieveParams ZetaTheory.SieveParams.IntegralDifferentialLift ZetaTheory.SieveParams.towerOutputBound

open Classical

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
  {q q₁ : ℕ} [NeZero q] [NeZero q₁] {stepFamily : Φ × Fin (r + 1) → WeightSystem} {k₀ : ℤ}
  {D R o ν lo U δ δ₁ S Λ e : ℝ}

theorem iff_lt_card_filter_of_downward {p : ℕ → Prop} [DecidablePred p] {r : ℕ} (hp : ∀ a b, a ≤ b → p b → p a)
    (hr : ∀ ν, r ≤ ν → ¬ p ν) (ν : ℕ) : p ν ↔ ν < ((Finset.range r).filter p).card := by
  have hex : ∃ m, ¬ p m := ⟨r, hr r le_rfl⟩
  obtain ⟨m, key, hmLeR⟩ : ∃ m, (∀ n, p n ↔ n < m) ∧ m ≤ r := by
    refine ⟨Nat.find hex, fun n => ⟨fun hn => ?_, fun hn => not_not.mp (Nat.find_min hex hn)⟩,
      Nat.find_min' hex (hr r le_rfl)⟩
    by_contra hlt
    push_neg at hlt
    exact Nat.find_spec hex (hp _ _ hlt hn)
  have hS : (Finset.range r).filter p = Finset.range m := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, key]
    omega
  rw [hS, Finset.card_range, key]

theorem threshold_unit_family_eq {h₀ : ℕ} (hN : ParameterSet h η β r k₀) (φ : Φ) (i : Fin (r + 1)) (l : Fin (segmentDegree β r + 1))
    (lv : Fin (2 ^ h₀)) :
    binaryDyadicLayers h₀ (shiftedUnitFamily (Φ := Φ) (β := β) (r := r) h η) (((φ, i), l), lv) =
      WeightSystem.indicatorBelow (fun k => thresholdCount η β r h₀ (l, lv) k - i) := by
  have hl : (l : ℕ) ≤ segmentDegree β r := Nat.lt_succ_iff.mp l.isLt
  have hNBound := withinBounds_unitMonomialSupport hN hl
  rw [unit_profile_eq_unit_scale hN.h_pos] at hNBound
  funext j k
  have key := iff_lt_card_filter_of_downward
    (p := fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * shiftedSegmentWeights 1 η β r (l : ℕ) ν k) (r := r)
    (fun a b hab hb => le_trans hb (mul_le_mul_of_nonneg_left (hNBound.1 k hab) zero_le))
    (fun ν hν hp => by
      have h0 := hNBound.2.2.1 ν k hν
      simp only [h0, mul_zero, nonpos_iff_eq_zero] at hp
      exact (by positivity : ((lv : ℕ) : ℝ≥0) + 1 ≠ 0) hp)
    ((i : ℕ) + j)
  have hd : thresholdCount η β r h₀ (l, lv) k =
      ((Finset.range r).filter fun ν => ((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * shiftedSegmentWeights 1 η β r (l : ℕ) ν k).card := by
    unfold thresholdCount
    congr 1
  have e : (((lv : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * shiftedSegmentWeights 1 η β r (l : ℕ) ((i : ℕ) + j) k) ↔
      j < thresholdCount η β r h₀ (l, lv) k - i := by
    rw [hd]
    exact key.trans (by omega)
  rw [← unit_profile_eq_unit_scale hN.h_pos] at e
  simp only [binaryDyadicLayers, shiftedUnitFamily, WeightSystem.indicatorBelow]
  exact if_congr e rfl rfl

end ZetaTheory.SieveParams.Sieve.ThresholdCounting
