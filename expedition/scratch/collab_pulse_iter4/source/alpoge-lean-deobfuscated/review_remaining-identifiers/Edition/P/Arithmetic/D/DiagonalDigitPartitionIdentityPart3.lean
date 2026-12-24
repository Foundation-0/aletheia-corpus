/- Reading edition
Proves that iterated digit prepending recovers the partition element on the diagonal by
separating the independent first digit and remaining digits.
-/

import P.Arithmetic.P.PreliminaryComparisonPrinciplesPart2

open scoped NNReal
noncomputable section
namespace ArithmeticCore.E.PreliminaryApproximation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p}

private theorem slot_compression_down_nondegenerate_indep {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    Uniform2 (slotCompression p 0 ∘ L) ∧ Uniform2 (down3 p j ∘ L) ∧ Indep (slotCompression p 0 ∘ L) (down3 p j ∘ L) :=
  nondegenerate_pair_iff.1 (DigitPartitionGeometry.nondegenerate_comp_bijective hL (digit_zero_down_bijective j))

private theorem partition_eq_first_digit_box_tail {j : ℕ} {L : SampleDomain → ZMod (p ^ (j + 1))} (hL : Uniform2 L) :
    partitionValue W L = partitionValue W (slotCompression p 0 ∘ L) ⊞₂ partitionValue W (down3 p j ∘ L) := by
  rw [← (partitionElement_pair_of_indep (slot_compression_down_nondegenerate_indep hL).2.2).1]
  exact partitionElement_eq_of_refines (fun _ _ e => (digit_zero_down_bijective j).1 e) fun _ _ e => by simp only [pair2, Function.comp, e]

private theorem iterated_prepend_diagonal {D : WeightedSupportSystem W} {η l : ℝ} (L : OrderedLevels D η l) :
    ∀ j (E : SampleDomain → ZMod (p ^ j)), Uniform2 E → prependedLevelFunction L j j E = partitionValue W E
  | 0, E, _ => by
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    rw [show prependedLevelFunction L 0 0 = L.G 0 from rfl, L.zero]
    exact ((partitionElement_eq_of_refines (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl).trans (partitionElement_const ())).symm
  | j + 1, E, hE => by
    rw [partition_eq_first_digit_box_tail hE, ← iterated_prepend_diagonal L j _ (slot_compression_down_nondegenerate_indep hE).2.1]
    rfl

theorem diagonal_identity : DiagonalPartitionIdentity := by
  intro p _ _ W _ j l η D L E hE
  exact iterated_prepend_diagonal L j E hE

end ArithmeticCore.E.PreliminaryApproximation
