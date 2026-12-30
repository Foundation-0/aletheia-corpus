import Mathlib
import ZilberPink.Siegel.SiegelMethodStatements
set_option autoImplicit false

namespace SiegelZilberPink

theorem goodLevelOfParts_holds : GoodLevelOfParts := by
  intro hBase hRed hRay g
  obtain ⟨c, hc, hmove⟩ := hRed g
  obtain ⟨c', η, hc', hc'c, hη, hray⟩ := hRay g c hc
  obtain ⟨M₀, hM₀, hlev⟩ := hBase g c' hc'
  refine ⟨M₀, hM₀, fun M hM hdvd => ?_⟩
  obtain ⟨h4, 𝒯, hbase⟩ := hlev M hM hdvd
  exact ⟨𝒯, hM, h4, c, c', η, hc', hc'c, hη, hmove, hray, hbase⟩

end SiegelZilberPink
