import ZilberPink.SiegelEffective.ClassicalForms.Corollaries
import ZilberPink.SiegelEffective.OptimalSubvarieties.Main

set_option autoImplicit false
namespace SiegelEffective.Y

theorem uniform : Uniform := uniform_of fx SiegelZilberPinkAssembly.zilberPink (SiegelZilberPinkAssembly.galoisMarkingExists_of_open ⟨⟩) SiegelEffective.uniform
theorem effective (good : EffectiveGoodLevel) (e : SiegelEffective.Effective) : Effective := effective_of fx SiegelZilberPinkAssembly.zilberPink good e

end SiegelEffective.Y
