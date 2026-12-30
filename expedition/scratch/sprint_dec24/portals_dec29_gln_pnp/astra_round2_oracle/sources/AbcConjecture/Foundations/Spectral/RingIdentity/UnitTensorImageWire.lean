module

public import AbcConjecture.Foundations.DiagonalArgument.RatedStatements
public import AbcConjecture.Foundations.Spectral.RingIdentity.Terms

@[expose] public section

open Finset

namespace AbcFoundations.Spectral.RingId
open Diagonal

private theorem sum_pi_four {β : Fin 4 → Type} [∀ e, Fintype (β e)] (f : β 0 → β 1 → β 2 → β 3 → ℤ) :
    ∑ y : ∀ e, β e, f (y 0) (y 1) (y 2) (y 3) = ∑ a, ∑ b, ∑ c, ∑ d, f a b c d := by
  let e : (∀ e, β e) ≃ β 0 × β 1 × β 2 × β 3 :=
    { toFun := fun y => (y 0, y 1, y 2, y 3)
      invFun := fun w => Fin.cons w.1 (Fin.cons w.2.1 (Fin.cons w.2.2.1 (Fin.cons w.2.2.2 finZeroElim)))
      left_inv := fun y => funext fun i => by fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem isSignTensorNetworkContractionWire_contract {X : Type} {p q : ℕ} (T : Fin 4 → X → Fin (2 ^ p) → Fin (2 ^ q) → SignType) :
    IsSignTensorNetworkContractionWire (Leg := fun _ => X) side ![p, p, q, q] (contract T) := by
  refine ⟨fun v x y => T v x (![y 0, y 0, y 1, y 1] v) (![y 2, y 3, y 3, y 2] v), fun v x y y' h => ?_, fun x => ?_⟩
  · fin_cases v
    · simp [h 0 ⟨false, rfl⟩, h 2 ⟨false, rfl⟩]
    · simp [h 0 ⟨true, rfl⟩, h 3 ⟨false, rfl⟩]
    · simp [h 1 ⟨false, rfl⟩, h 3 ⟨true, rfl⟩]
    · simp [h 1 ⟨true, rfl⟩, h 2 ⟨true, rfl⟩]
  · simp only [Fin.prod_univ_four]
    exact (sum_pi_four (β := fun e => Fin (2 ^ ![p, p, q, q] e)) fun i i' k k' =>
      (T 0 (x 0) i k : ℤ) * T 1 (x 1) i k' * T 2 (x 2) i' k' * T 3 (x 3) i' k).symm

end AbcFoundations.Spectral.RingId
