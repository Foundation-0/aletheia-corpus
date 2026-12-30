module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
import AbcConjecture.Foundations.Places.FiberBounds.Contact.Fiber
import AbcConjecture.Foundations.Places.FiberBounds.Contact.TorsionSum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Degree
variable {A : Arith} (d : Degree A)

theorem contactLaw : ∀ᶠ C in atTop, d.ContactLaw C := by
  obtain ⟨C₀, hC₀⟩ := d.gamRedLaw.exists
  filter_upwards [eventually_ge_atTop (C₀ + 96)] with C hC k E h₀
  exact ⟨Contact.evalZeroTorsion E, Contact.evalZeroTorsion_nonneg E, Contact.sum_evalZeroTorsion_le_of_deg_Gamma d E hC₀ hC h₀,
    fun u ℓ z' R' hu hoff fin hz => Contact.le_b_fib d E ℓ h₀ hu hoff fin hz⟩

end Degree
end AbcFoundations
