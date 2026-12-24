/- Reading edition
Assembles counting prerequisites and preliminaries into the explicit inequalities, and
bounds an iterated growth constant by an Ackermann value.
-/

import P.Arithmetic.M.MainAtlasBoundsAssembly
import P.Arithmetic.C.ComputableGrowthBoundsAssemblyPart2
import P.Vojta.C.ComputabilityOfGrowthAmplification
import P.Vojta.W.WedgeSumsViaDeterminants
import P.Vojta.D.DerivationDeterminantPairing
import P.Vojta.D.DerivationBasisFromDifferentialRank
import P.Vojta.N.NonzeroIntegralPrimitiveElement

namespace ArithmeticCore.Complete2
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2

theorem counting_prerequisites : CountingPrerequisites where
  wedge := wedge_sum_collapse
  evaluation := det_pairing_exists
  basis := derivation_basis_exists
  primal := exists_integral_primitive_element
  dual := LogJacobianBounds.dual_derivations_exist
  alg_of_size_finite_card_le2 := HeightTransfer2.alg_of_size_count_of_lift
  transfer := HeightTransfer2.valuation_to_absolute_value_reduction
  sections := V.Bounded2.ExplicitInequalities2.coordinate_bound_of_relation_polys
  hRegular41 := computable_amplify_growth

theorem explicit_inequalities_of_preliminaries (s : Preliminaries) : ExplicitInequalities2 :=
  explicit_atlas_bounds_holds counting_prerequisites s ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.intermediate_growth_bound ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.combined_computable_growth_bound

theorem effective_bound_le_ack (g : ℕ) : weakAckermannBound g ≤ ack 16 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have hIterBound : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ i b, jump2^[i] Main7.weakAckermannBound b ≤ (ack (13 + i))^[5] b := fun i => by
    induction i with
    | zero => exact hIterBound _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact amplify_growth_le_ack_succ_iterate (by omega) ih
  rw [Nat.add_comm g]
  exact (all 2 g).trans (iterate_ack_le_ack_succ 15 5 g)

end ArithmeticCore.Complete2
