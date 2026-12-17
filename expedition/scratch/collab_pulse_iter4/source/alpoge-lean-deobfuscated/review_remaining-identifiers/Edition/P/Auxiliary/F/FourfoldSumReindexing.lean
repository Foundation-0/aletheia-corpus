/- Reading edition
Rewrites a sum over dependent four-coordinate assignments as an iterated quadruple sum. It
then begins a statement about sign tables indexed by power-of-two sets whose conclusion is
truncated in the excerpt.
-/

module

public import P.Auxiliary.D.DyadicApproximationsBySignNetworksPart2
public import P.Auxiliary.F.FourCycleContractionApproximation

@[expose] public section

open Finset

namespace AuxiliaryTheory.ProductExpansion.CycleContraction
open SignedSumProduct

private theorem sum_pi_fin_four_eq {β : Fin 4 → Type} [∀ e, Fintype (β e)]
    (f : β 0 → β 1 → β 2 → β 3 → ℤ) :
    ∑ y : ∀ e, β e, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  iterate 4
    rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun _ _ => ?_
  rw [Fintype.sum_unique]
  rfl

theorem cycle_contraction_is_sign_network {X : Type} {p q : ℕ}
    (T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ q) → SignType) :
    IsSignNetwork (CellSide := fun _ => X) fourCycleEndpoints ![p, p, q, q] (cycleContraction T) := by
  refine ⟨fun v x y => T v x (![y 0, y 0, y 1, y 1] v) (![y 2, y 3, y 3, y 2] v),
    fun v x y y' h => ?_, fun x => ?_⟩
  · fin_cases v
    · simp [h 0 ⟨false, rfl⟩, h 2 ⟨false, rfl⟩]
    · simp [h 0 ⟨true, rfl⟩, h 3 ⟨false, rfl⟩]
    · simp [h 1 ⟨false, rfl⟩, h 3 ⟨true, rfl⟩]
    · simp [h 1 ⟨true, rfl⟩, h 2 ⟨true, rfl⟩]
  · simp only [cycleContraction, Fin.prod_univ_four]
    exact (sum_pi_fin_four_eq (β := fun e => Fin (2 ^ ![p, p, q, q] e)) fun a b c d =>
      (T 0 (x 0) a c : ℤ) * T 1 (x 1) a d * T 2 (x 2) b d * T 3 (x 3) b c).symm

end AuxiliaryTheory.ProductExpansion.CycleContraction
