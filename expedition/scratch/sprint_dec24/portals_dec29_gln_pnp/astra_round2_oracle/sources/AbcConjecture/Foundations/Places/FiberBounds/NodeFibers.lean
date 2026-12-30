module

public import AbcConjecture.Foundations.Places.FiberBounds.SectionHeight
import AbcConjecture.Foundations.Places.FiberBounds.NodeFibers.Sum

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Degree
variable {A : Arith} (d : Degree A)

theorem nodeLaw : ∀ᶠ C in atTop, d.NodeLaw C := by
  obtain ⟨C₀, h₀, gam⟩ := ((eventually_ge_atTop 0).and d.gamRedLaw).exists
  filter_upwards [eventually_ge_atTop (16 * C₀ + 416)] with C hC k E p hp
  exact ⟨Arith.fin_h_fib E.toData E.fin (NodeFibers.cast_ne_zero ℚ hp), NodeFibers.node_bounds d E h₀ gam hC hp⟩

end Degree
end AbcFoundations
