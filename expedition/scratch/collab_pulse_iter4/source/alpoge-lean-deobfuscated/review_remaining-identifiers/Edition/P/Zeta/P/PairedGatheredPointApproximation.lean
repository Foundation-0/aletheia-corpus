/- Reading edition
Shows that the box sum of two gathered points at the same depth satisfies the combined
approximation conditions for their paired profiles and integer lifts.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem.PairedPointGathering
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem is_good_combined_point_gather_pair {m q q' : ℕ} [NeZero q] [NeZero q'] {a a' : GaloisWeightFamily L} (ha : ShiftChainCondition w sc c B m a)
    (ha' : ShiftChainCondition w sc c B m a') (hq : IsAdmissibleExtension w sc m q) (hq' : IsAdmissibleExtension w sc m q') {X : SampleDomain → ResidueVector w.D q}
    {Y : SampleDomain → ResidueVector w.D q'} (hX : Uniform2 X) (hY : Uniform2 Y) :
    w.IsGoodCombinedPoint (InfiniteDepthScaling.depth sc m) (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2)
      ![w.galoisIntegerLift 1 X, w.galoisIntegerLift 1 Y] (R.evalOrZero a q X ⊞₂ R.evalOrZero a' q' Y) := by
  haveI instNeZero2 : ∀ i : Fin 2, NeZero (![q, q'] i) := by
    intro i
    fin_cases i
    · simpa using (inferInstance : NeZero q)
    · simpa using (inferInstance : NeZero q')
  let liftPair : ∀ i : Fin 2, SampleDomain → ResidueVector w.D (![q, q'] i) :=
    Fin.cases (motive := fun i => SampleDomain → ResidueVector w.D (![q, q'] i)) X
      (Fin.cases (motive := fun i => SampleDomain → ResidueVector w.D (![q, q'] i.succ)) Y fun j => j.elim0)
  have hT : (Fintype.card (Fin 2) : ℝ) ≤ sc.T := by
    have := sc.hundred_le_T
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have h := R.hApproximation8 (ν := Fin 2) m ![a, a'] ![q, q'] liftPair (fun _ => 1) hT
    (fun i => by fin_cases i <;> assumption) (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption) (fun _ => le_rfl)
  have hSmulEq : (fun p : Fin 2 × (L ≃ₐ[ℚ] L) => (fun _ : Fin 2 => (1 : ℝ≥0)) p.1 • ![a, a'] p.1 p.2) =
      fun p : Fin 2 × (L ≃ₐ[ℚ] L) => ![a, a'] p.1 p.2 := by
    funext p
    exact one_smul _ _
  have hGenEq : (fun i => w.galoisIntegerLift 1 (liftPair i)) = ![w.galoisIntegerLift 1 X, w.galoisIntegerLift 1 Y] := by
    funext i
    fin_cases i <;> rfl
  have hSumEq : coneSum Finset.univ (fun i : Fin 2 => (fun _ : Fin 2 => (1 : ℝ≥0)) i • R.evalOrZero (![a, a'] i) (![q, q'] i) (liftPair i)) =
      R.evalOrZero a q X ⊞₂ R.evalOrZero a' q' Y := by
    rw [DigitPartitions.finsetBoxSum_split_pair]
    simp only [one_smul]
    rfl
  rw [hSmulEq, hGenEq, hSumEq] at h
  exact h

end ZetaTheory.RealizationSystem.PairedPointGathering
