/- Reading edition
Constructs an extension of an integer grading whose transformed upper tails equal a
prescribed decreasing family satisfying complementarity and binomial substitution
conditions.
-/

module

public import P.PrimeCoordinates.G.GradedSL2ModelData
public import P.Auxiliary.G.GradedJetSpaceOfSaturatedFamilies
import P.PrimeCoordinates.U.UnipotentFlagBinomialConjugates

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace LocalModels Matrix
variable {K : Type} [Field K] [Infinite K] {M : FiniteRankModel.{0} K}

omit [Infinite K] in
theorem exists_grading_extension_of_complements (G : IntegerGrading M) (P : ℤ → M.Sub Unit) (anti : Antitone P)
    (c₁ : ∀ i, IsCompl (P i) (G.lowerTail i))
    (c₂ : ∀ i, IsCompl (P i) (G.upperTail (-i)))
    (k₁ : ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) 0 n)) ≤ P (j - n))
    (k₂ : ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K 1 1 n)) ≤ P (j - n)) :
    ∃ S : GradedSL2Data M, S.toIntegerGrading = G ∧ (∀ i, (G.upperTail i).mapEnd (S.u 1) = P i) ∧
      ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, IsSplitAlong (P i) (G.lowerTail i) T) →
        (∀ i, IsSplitAlong (P i) (G.upperTail (-i)) T) → S.BoundedTensorSublattice T := by
  have hl : ∀ i, G.reverseShift.lowerTail i = G.upperTail (-i) := GradedSystem.reverse_lowerTail G
  obtain ⟨U, u, hu⟩ := GradedSystem.exists_rounded_family G anti c₁ k₁
  obtain ⟨V, v, hVSpec⟩ := GradedSystem.exists_rounded_family G.reverseShift anti (fun i => hl i ▸ c₂ i) fun n j => by
    rw [GradedSystem.reverse_diagonal]; convert k₂ n j using 4; simp only [binomialSequence]; ring_nf
  refine ⟨⟨G, U, V, u, v, hu.zero, hVSpec.zero, hu.deg, fun i l => ?_, hu.low, hu.up, fun β i l => ?_,
    fun β i j h => ?_, hu.add, hVSpec.add, fun i => by rw [hu.flag, ← G.reverse_upperTail, hVSpec.flag]⟩, rfl, hu.flag,
    fun T hπ h₁ h₂ => ⟨hπ, fun l => ⟨hu.diagonal_equalizer_stable T hπ h₁ l, hVSpec.diagonal_equalizer_stable T (fun _ => hπ _) (hl · ▸ h₂ _) l⟩⟩⟩
  · have := hVSpec.deg (-i - l - 1) l; dsimp only [IntegerGrading.reverseShift] at this; ring_nf at this ⊢; exact this
  · have := hVSpec.low β (-i - l - 1) l; dsimp only [IntegerGrading.reverseShift] at this; ring_nf at this ⊢; exact this
  · have := hVSpec.up β (-i - 1) (-j - 1) (by omega); dsimp only [IntegerGrading.reverseShift] at this; ring_nf at this
    exact this

end AuxiliaryTheory.PrimeCoordinates
