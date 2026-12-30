import Mathlib
import ZilberPink.Siegel.LieAlgebraStatements
import ZilberPink.Siegel.WeaklySpecial.ComplexStructure
import ZilberPink.Siegel.WeaklySpecial.RationalSubspaces
import ZilberPink.Siegel.WeaklySpecial.BoundedModel
import ZilberPink.Siegel.WeaklySpecial.TangentSlice.HodgeFrame
import ZilberPink.Siegel.WeaklySpecial.TangentSlice.SliceRealParts
import ZilberPink.Siegel.WeaklySpecial.TangentSlice.Intertwining
import ZilberPink.Siegel.WeaklySpecial.TangentSlice.PositiveForm
import ZilberPink.Siegel.WeaklySpecial.TangentSlice.SliceRank
set_option autoImplicit false

namespace SiegelZilberPink

theorem L7_holds : L7 := by
  intro g τ₀ h
  refine ⟨fun s hs => ⟨SymplecticAnti.isSymplecticLie_sliceRealPart h hs, SymplecticAnti.sliceRealPart_mem_anti_of_mem_siegel h s⟩,
    fun Y hY hS => SymplecticAnti.existsUnique_sliceRealPart h hY hS, fun s hs => ⟨Intertwine.complexStructure_siegelChartInverse_mul h hs,
      PositiveForm.siegelQuadForm_mul_posDef h hs⟩, fun 𝔩 h𝔩 => SliceRank.slice_facts 𝔩 h𝔩 ?_⟩
  intro Y hY hS
  exact (SymplecticAnti.existsUnique_sliceRealPart h hY hS).exists

end SiegelZilberPink
