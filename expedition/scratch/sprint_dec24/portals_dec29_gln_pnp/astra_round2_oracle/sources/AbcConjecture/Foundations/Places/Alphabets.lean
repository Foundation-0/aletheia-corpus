module

public import AbcConjecture.Foundations.Places.Alphabets.BitApproximants
import AbcConjecture.Foundations.Places.BitsToNames.Towers

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

theorem ModelOn.exists_name (m : ModelOn Bit) : Nonempty (ModelOn Name) :=
  ⟨⟨m.M, m.mass, BitsToIndicesExtension.limitFiltration m, BitsToIndicesExtension.length_colSpan_limitFiltration_move m, BitsToIndicesExtension.chainNormal_limitFiltration m, BitsToIndicesExtension.limitFiltration_add m, BitsToIndicesExtension.productLaw_limitFiltration m,
    fun ℓ => BitsToIndicesExtension.limSys (m.Δ ℓ), BitsToIndicesExtension.towers_lim m⟩⟩

end AbcFoundations
