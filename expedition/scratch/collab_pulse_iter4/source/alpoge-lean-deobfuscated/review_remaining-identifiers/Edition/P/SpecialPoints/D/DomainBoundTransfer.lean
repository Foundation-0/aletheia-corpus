/- Reading edition
Defines transfer of integrality domain bounds through a growth function and states that
growth, an admissible theta choice, and two further hypotheses together yield this
transfer.
-/

import P.SpecialPoints.U.UniformThetaTransportRequirements
import P.SpecialPoints.S.SchemePeriodBoundAssembly
import P.PureShimura.P.PrimeReductionStatementsAndAssembly

set_option autoImplicit false
namespace PureShimuraBounds2
open PureShimura2
def X.transfersDomainBound (F : ℕ → ℕ) (S : Scheme2) : Prop := ∀ D U₀ R, LatticeExpressionJoinBound.boundedSubspaceWithPrime R D U₀ → Setup6.ParameterBoundsSetup S D U₀ (F R)
theorem J.transfers_domain_bound {F : J.Sc} {S : Scheme2} (b : LatticeExpressionJoinBound.uniformPrimeForSubspacePoints) (g : MonotoneWithAckermannLowerBound F) (n : ExplicitInequalities2 F S) (a : X.EffectiveConductorInertiaBound F S) (o : X.UniformPrimeReductionWitnessBound F S) : X.transfersDomainBound F S := fun D U₀ R h => by
  obtain ⟨r₀, l, _, r2, hRSpec⟩ := b R D U₀ h
  obtain ⟨-, hPhaseFinite, E, ⟨s, -, p, al, -⟩, r, -, q⟩ := h
  have k := n.nm D 3 R s (J.logT_three s.1)
  exact ⟨⟨hPhaseFinite, E, p, al, r, q⟩, J.budget (J.isBoundedDatum_mono s (J.le_ground_apply g R)), ⟨k.r, k.ζ⟩, a D R s ⟨E, p, al⟩, r₀, l.trans (J.le_ground_apply g R), _, r2, hRSpec,
    o D R r₀ s ⟨E, p, al⟩ r2 l⟩
end PureShimuraBounds2
