/- Reading edition
Bounds iterated growth jumps by Ackermann functions and derives uniform pair height, sharp
discriminant, and logarithmic form counting statements from explicit inequalities.
-/

import P.Arithmetic.M.MainEffectiveHeightAssembly
import P.Arithmetic.G.GaussianRankOfRegularForms
import P.Arithmetic.G.GaussianRankChartConstruction
import P.Arithmetic.P.PairHeightBoundsFromGaussianCharts
import P.Arithmetic.L.LangVojtaBoundsFromPairHeightsPart2
import P.Arithmetic.R.RegularFormsFromLangVojta
import P.Arithmetic.N.NormalizedTupleHeightCount
import P.Arithmetic.N.NonexceptionalPointCountFromHeights
import P.Arithmetic.P.PairHeightConsequences
import P.Arithmetic.C.ComputableGrowthBoundsAssemblyPart2
import P.Vojta.J.JumpIterateComputableBoundsPart2

namespace ArithmeticCore.ExplicitBoundAssembly
open ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.EffectiveDerivationBounds ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds

theorem counting_prerequisites : EffectiveDerivationBounds.CountingPrerequisites where
  pole := LogJacobianBounds.exists_pole_valuation
  dual := LogJacobianBounds.dual_derivations_exist
  ext := LogJacobianBounds.derivation_eq_zero_of_basis
  alg_of_size_finite_card_le2 := HeightTransfer2.alg_of_size_count_of_lift
  root := HeightTransfer2.heightTransfer_holds
  minpoly := HeightTransfer2.minpoly_size_of_box_estimates
  factor := HeightTransfer2.bounded_factorization_of_root_bound
  logDeriv6 := HeightTransfer2.algebraic_derivative_growth_reduction TensorValuationExtension.simple_root_log_derivative_bound TensorValuationExtension.separated_root_coeff_bound TensorValuationExtension.nearest_root_critical_point
  hRegular41 := computable_amplify_growth

theorem iterate_jump_le_ack (i g : ℕ) : jump2^[i] weakAckermannBound g ≤ ack (14 + i) (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have hIterBound : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ b, jump2^[i] weakAckermannBound b ≤ (ack (13 + i))^[5] b := by
    induction i with
    | zero => exact hIterBound _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact amplify_growth_le_ack_succ_iterate (by omega) ih
  rw [Nat.add_comm g, show 14 + i = 13 + i + 1 by omega]
  exact (all g).trans (iterate_ack_le_ack_succ _ 5 g)

theorem weak_effective_bound_le_ack (g : ℕ) : weakEffectiveBound g ≤ ack 17 (g + 5) := iterate_jump_le_ack 3 g

theorem jump_weak_effective_bound_le_ack (g : ℕ) : logFormConstant g ≤ ack 18 (g + 5) := by
  have h := iterate_jump_le_ack (3 + 1) g
  rw [Function.iterate_succ_apply'] at h
  exact h

open EffectiveHeights in
theorem explicit_inequalities (s : DerivationHeightSteps) : EffectiveDerivationBounds.ExplicitInequalities2 ∧ ComputableLogFormHeightBounds :=
  have l := exists_pow_eval_lower_bound HeightTransfer2.alg_of_size_count_of_lift HeightTransfer2.valuation_to_absolute_value_reduction V.Bounded2.ExplicitInequalities2.coordinate_bound_of_relation_polys computable_amplify_growth
    regular_gaussian_rank_bound bounded_charts_of_height_transfer lifted_pair_height_bounds lifted_lang_vojta_bounds2 bombieri_lang_of_lang_vojta lifted_normalized_point_count nonexceptional_count_of_height_bounds
  have h := explicit_atlas_bounds_holds counting_prerequisites s (l.1 intermediate_growth_bound) (l.2 combined_computable_growth_bound) intermediate_growth_bound combined_computable_growth_bound
  ⟨h, computable_bounds_of_explicit_inequalities intermediate_growth_bound combined_computable_growth_bound h⟩

theorem explicit_statements_of_inequalities (h : EffectiveDerivationBounds.ExplicitInequalities2) : StatementData.UniformModelPairHeightConjecture ∧ StatementData.SharpDiscriminantPairHeightBound ∧ StatementData.LogFormHeightCountingBound :=
  ⟨uniform_pair_height_of_linear _ h.1.2.2.1, sharp_discriminant_of_shifted _ h.2.2.1, log_form_counting_of_lang _ h.1.2.2.2⟩

end ArithmeticCore.ExplicitBoundAssembly
