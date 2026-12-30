import AbcConjecture.NumberFields.Effective.PolynomialLifts.StatementPrimeReadings

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
open AbcFoundations AbcFoundations.JetTheory AbcFoundations.JetTheory.LocalCut HCone

theorem boxPeel : BoxPeel := by
  intro p _ _ W _ σ Γ _ _ Z x s i hZ hx hi
  obtain ⟨𝒦, h𝒦, hmem, -⟩ := N_flat hZ hx
  rw [← finsetBoxSum_insert h𝒦 (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end AbcNumberFields.E.LiftsP
