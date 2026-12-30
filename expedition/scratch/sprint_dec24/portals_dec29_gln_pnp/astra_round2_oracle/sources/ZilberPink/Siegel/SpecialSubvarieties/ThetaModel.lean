import Mathlib
import ZilberPink.Siegel.ModularFormStatements
import ZilberPink.Siegel.AuxiliaryStatements
set_option autoImplicit false

theorem SiegelZilberPink.WeaklySpecialDomains.thetaConstantsGiveModel_of_nonvanishing : SiegelZilberPink.A2 → SiegelZilberPink.MOD := by
  intro hA2 g M 𝒯 hL
  obtain ⟨-, -, -, hne, -⟩ := hA2 g M 𝒯 hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  exact ⟨hne, hB.chi, fun x _ hT hP => hB.image x hT hP⟩
