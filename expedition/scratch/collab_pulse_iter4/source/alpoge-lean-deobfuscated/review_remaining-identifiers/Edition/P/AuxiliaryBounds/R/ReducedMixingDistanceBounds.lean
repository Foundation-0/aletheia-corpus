/- Reading edition
Bounds distances between folded sums by sums of distances, bounds the number of reduction
residues, and controls the distance between reduced mixed rows of combined and separated
variables.
-/

module

public import P.AuxiliaryBounds.T.TransvectionMismatchProbability
public import P.AuxiliaryBounds.B.BoundedConjugateResidueRepresentatives
public import P.AuxiliaryBounds.I.IndependentPartitionMixtures

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReducedMixing
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 ZeroEstimates.Field.Quantitative2.LowerBound ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem dist_foldr_le_sum {K : Type} [Field K] {W : EquivariantModel K} {ι : Type} (l : List ι)
    (u v : ι → W.M.F) :
    dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤
      (l.map fun i => dist (u i) (v i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

private theorem dist_finset_box_sum_le_sum_dist3 {K : Type} [Field K] {W : EquivariantModel K} {ι : Type} (s : Finset ι)
    (u v : ι → W.M.F) : dist (coneSum s u) (coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold coneSum
  rw [← Finset.sum_map_toList]
  exact dist_foldr_le_sum _ _ _

private theorem reductionRange_finite_card_le {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L}
    {p : Place2 L} {κ : Type} [Fintype κ] [DecidableEq κ] (K : PrimePowerSetup w c cF sc g cardBound σ p κ) :
    Finite p.1.ι.range ∧ (Nat.card p.1.ι.range : ℝ) ≤ sc.T := by
  obtain ⟨C, _, _, _, _, _, hcard, h2, hT, _⟩ := BoundedResidueRepresentatives.exists_bounded_residue_reps K
  have he : Nat.card p.1.ι.range = Fintype.card C := by
    rw [← hcard]
    exact (Nat.card_congr (RingHom.quotientKerEquivRange p.1.ι).toEquiv).symm
  refine ⟨Nat.finite_of_card_ne_zero (by omega), ?_⟩
  rw [he]
  exact hT

theorem dist_reduced_mixRows_le {w : Setup2 L} {c cF : ℕ} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {cardBound : ℝ} {σ : L ≃ₐ[ℚ] L} {p : Place2 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : PrimePowerSetup w c cF sc g cardBound σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {AlgNumbers : ν → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {tolerance2 : ℝ}
    {Λ : w.StructuralData sc ν AlgNumbers a tolerance2} {X : ∀ γ, SampleDomain → ResidueVector w.D (AlgNumbers γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → SampleDomain → ResidueVector w.D ω} (hG : GoodConfiguration K AlgNumbers a Λ X pos ω W) (t : κ → ℝ≥0) :
    dist (mixRows (w.A.res p.1.P) (fun α => residueLiftMap p (transvectSelectedRows w X pos W (pos α))) t)
      (mixRows (w.A.res p.1.P) (fun α o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) t) ≤
        ∑ α, (t α : ℝ) * (2 * entropyScale (sc.τ / 4) sc.T) := by
  obtain ⟨hfin, hRangeBound⟩ := reductionRange_finite_card_le K
  letI : Fintype p.1.ι.range := Fintype.ofFinite _
  have hLogRangeCardLeT : Real.log (Fintype.card p.1.ι.range) ≤ sc.T := by
    rw [Fintype.card_eq_nat_card]
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans hRangeBound
  have hTPos : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_T]
  have hEDivTLeOne : sc.e / sc.T ≤ 1 := by
    rw [div_le_one hTPos]
    have h1 : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; linarith [sc.hundred_le_T]
    linarith [sc.power_bound, sc.hundred_le_T]
  have hτ1 : sc.τ ≤ 1 := sc.tLe.trans (pow_le_one₀ (div_nonneg sc.tPowInvPos.le hTPos.le) hEDivTLeOne)
  have hτ2 : sc.τ / 4 ≤ 1 / 2 := by linarith
  have hV : Loc (fun o => ((fun γ => X γ o), (fun α => W α o))) := hG.nondegeneratePair.1
  have hLocOfDependsOnXW : ∀ {Δ : Type} (Z : SampleDomain → Δ), (∀ o o', (∀ γ, X γ o = X γ o') → (∀ α, W α o = W α o') → Z o = Z o') →
      Loc Z := fun Z hDependsOnXW => hV.of_determined fun o o' h => by
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    exact hDependsOnXW o o' (fun γ => congrFun h₁ γ) (fun α => congrFun h₂ α)
  unfold mixRows
  refine (dist_finset_box_sum_le_sum_dist3 _ _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [MetricCone.dist_smul_smul]
  refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
  let Z₁ : SampleDomain → p.1.ι.range := fun o => ⟨residueLiftMap p (transvectSelectedRows w X pos W (pos α)) o, ⟨_, rfl⟩⟩
  let Z₂ : SampleDomain → p.1.ι.range := fun o => ⟨residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o,
    ⟨w.galoisIntegerLift 1 (X (pos α)) o + w.galoisIntegerLift 1 (W α) o, map_add _ _ _⟩⟩
  have e₁ : partitionValue (w.A.res p.1.P) (residueLiftMap p (transvectSelectedRows w X pos W (pos α))) = partitionValue (w.A.res p.1.P) Z₁ :=
    partitionElement_eq_of_refines (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  have e₂ : partitionValue (w.A.res p.1.P) (fun o => residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o) = partitionValue (w.A.res p.1.P) Z₂ :=
    partitionElement_eq_of_refines (fun o o' h => congrArg Subtype.val h) (fun o o' h => Subtype.ext h)
  rw [e₁, e₂]
  have hpr : prob (fun o => Z₁ o ≠ Z₂ o) ≤ sc.τ / 4 := by
    have e : (fun o => Z₁ o ≠ Z₂ o) =
        fun o => residueLiftMap p (transvectSelectedRows w X pos W (pos α)) o ≠ residueLiftMap p (X (pos α)) o + residueLiftMap p (W α) o :=
      funext fun o => propext (not_congr Subtype.ext_iff)
    rw [e]
    exact prob_transvect_ne_sum_le hG α
  refine partition_dist_le_of_disagreement _ (hLocOfDependsOnXW Z₁ fun o o' hX hW => ?_) (hLocOfDependsOnXW Z₂ fun o o' hX hW => ?_) hpr hτ2 hLogRangeCardLeT
  · have hs : transvectSelectedRows w X pos W (pos α) o = transvectSelectedRows w X pos W (pos α) o' := by
      unfold transvectSelectedRows
      split
      · simp only [Setup2.shiftByIntegralVector, Setup2.galoisIntegerLift, hX, hW]
      · exact hX _
    apply Subtype.ext
    simp only [Z₁, residueLiftMap, Setup2.galoisIntegerLift, hs]
  · apply Subtype.ext
    simp only [Z₂, residueLiftMap, Setup2.galoisIntegerLift, hX, hW]

end ZeroEstimates.Field.Quantitative2.LowerBound.GlobalEstimates.ReducedMixing
