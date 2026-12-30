module

public import AbcConjecture.NumberFields.Effective.FiltrationSteps.NormalIntervals

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace AbcNumberFields.E.Steps
open AbcFoundations AbcFoundations.Heights AbcFoundations.WittJets HCone ValLat

def WordReductionOffFewPrimes : Prop := ∀ (A : Arith) (d : Degree A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ) (x : LatticeWord α),
  x.All (fun a => A.Word (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ nAt x * (4 + nAt x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      d1 (A.red P (x.eval f)) (x.eval V) ≤ sumAt (fun a => d1 (A.red P (f a)) (V a)) x + nAt x * η

theorem reduction_markov_of (r2 : R2) (m2 : M2) : WordReductionOffFewPrimes := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := m2 A d α f D η x hx hη
  exact ⟨B, hB, fun P hPB V => (r2 A d P α f V x (LatticeWord.All.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P hPB))⟩

end AbcNumberFields.E.Steps
