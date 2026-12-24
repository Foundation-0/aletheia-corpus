/- Reading edition
Transfers previously established bounds and Galois extension properties to the local
valuation setting, using that the valuation of p is strictly less than one.
-/

import P.PureShimura.S.SenOperatorFrameworkStatements
import P.PureShimura.C.ContinuousGaloisExtensionOverClosedFields

set_option autoImplicit false
namespace PureShimura2.MainAssembly2.ValuedFieldModels
open PureShimura2.uniformHeightOrSubspace

theorem exists_separating_element3 : GaloisSeparatingElementExists := fun _ ν K b r hp add7 lt hK iso hb r1 => DiscriminantPrimeFactorBound.exists_separating_element3 ν K b r hp add7 lt hK iso hb r1
theorem norm_prime_lt_one3 {p : ℕ} [Fact p.Prime] (u : AdicBranch.Upper p) : u.v.ν p < 1 :=
  u.v.hp.2.trans_lt (inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 u.v.hp.1.one_lt))
theorem is_galois_of_algebraic_alg_closed : GaloisActionOnDomainPoints := fun p _ u => by
  obtain ⟨g1, g2, hSpec⟩ := DiscriminantPrimeFactorBound.is_galois_of_algebraic_alg_closed u.v.ν u.K u.W u.v.add7 (norm_prime_lt_one3 u) u.hW u.torsion_bound_of_projection_inputs
    (fun a ha h => (u.exists_poly_derivation_extends.1 a ha h).trans_eq u.v.hp.2.symm) u.den
  have g : ∀ σ : AdicBranch.IsIntegralAutomorph, (∀ a ∈ u.K, σ a = a) → ∃ τ ∈ u.G ∅, ∀ a, IsAlgebraic u.K a → τ a = σ a := fun σ h =>
    (g1 σ h).imp fun τ t => ⟨⟨t.1, fun a ha => (t.2 a (isAlgebraic_algebraMap (⟨a, ha⟩ : u.K))).trans (h a ha),
      fun _ e => (Finset.notMem_empty _ e).elim⟩, t.2⟩
  refine ⟨g, fun z => ?_, hSpec⟩
  obtain ⟨σ, s1, s2⟩ := g2 z
  exact (g σ s1).imp fun τ t => ⟨t.1, fun i ζ e => (t.2 ζ (s2 i ζ e).1).trans (s2 i ζ e).2⟩

end PureShimura2.MainAssembly2.ValuedFieldModels
