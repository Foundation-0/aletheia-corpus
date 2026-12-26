/- Reading edition
Establishes growth comparisons for factorial-weighted counts and Ackermann-type bounds,
and that a finite product of reals at least one is at least one.
-/

import P.SpecialSubvarieties.T.ThetaDataAxiomsAndReductions
import P.SpecialPoints.T.ThetaCharacterModularDescent
import P.SpecialPoints.R.RationalHeightArithmetic
import P.SpecialPoints.R.RootsOfBoundedIntegerPolynomials
import P.MixedShimura.E.ExplicitImaginaryPartGrowthBounds
import P.SpecialSubvarieties.F.FactorialLevelDivisibility
import P.MixedShimura.T.ThetaCoordinateTransport
import P.Shimura.C.ComplexRepresentationsAndFrameTransport
import P.Shimura.M.MixedShimuraInputPackages

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MvPolynomial
open MixedShimura3 hiding LayeredIndex
open Siegel2 (CoordinateFamily LayeredIndex SymplecticIndex siegelProof thetaConstantAtLevel GradingRep admissibleFamilies)
open MixedShimura2 (co siegelBlockMatrices hSignSq tau2 PreservesUpper UpperIndex)
open GrowthBounds (E Le ScaleAtLeast65536 le_E_succ_of_Le le_E_one_of_Le le_E_of_le)
open PureShimuraBounds2.B
variable {g M R : ℕ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem exists_uniform_bound8 (l : GradingRep g M 𝒯) {U} (hU : U ∈ 𝒯) (m : ℕ) : ∃ K : ℝ, ∀ τ ∈ siegelProof g,
    (‖∏ c ∈ U, thetaConstantAtLevel M τ c‖ * ‖thetaConstantAtLevel M τ‖ ^ m) ^ 4 * (τ.map im).det ^ (4 ^ g + m) ≤ K := by
  choose K h using fun i => cusp_product_bounded l hU (isHomogeneous_X_pow (R := ℂ) i m)
  refine ⟨∑ i, |K i|, fun τ t => ?_⟩
  have : Nonempty (LayeredIndex g M) := ⟨fun _ => ⟨0, l.1⟩⟩
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖thetaConstantAtLevel M τ i‖
  rw [le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) (norm_le_pi_norm _ i)]
  simpa only [map_mul, map_prod, map_pow, eval_X, norm_mul, norm_pow] using (h i τ t).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
theorem le_factorial_bound (h : g ≤ R) (m : M ≤ R) : Le 20 R (8 * M ^ 2 * (Fintype.card (LayeredIndex g M)).factorial) := by
  rw [show Fintype.card (LayeredIndex g M) = M ^ (g + g) by simp]
  exact .mul (.mul .discriminant_estimates_le_bound (.pow (.pairSub m) .discriminant_estimates_le_bound)) (.factorial3 (.pow (.pairSub m) (.add (.pairSub h) (.pairSub h))))
theorem ackermann_bound_ne_zero_le {b : ℕ} (h : g ≤ R) (m : b ≤ R) : MixedShimura2.UniformizationLift.coordinateBound g b ≠ 0 ∧ Le 30 R (MixedShimura2.UniformizationLift.coordinateBound g b) :=
  have c : ∀ {j}, Le j R b := .pairSub m
  have f : Le 10 R ((1 + 2 * (b + 4 ^ g * b)) * b) := .mul (.add .discriminant_estimates_le_bound (.mul .discriminant_estimates_le_bound (.add c (.mul (.pow .discriminant_estimates_le_bound (.pairSub h)) c)))) c
  ⟨by unfold MixedShimura2.UniformizationLift.coordinateBound; positivity,
    .add f.mono (.mul .discriminant_estimates_le_bound (.add (.add (.add .discriminant_estimates_le_bound (.mul .discriminant_estimates_le_bound (.add c c))) (.add .discriminant_estimates_le_bound (.mul .discriminant_estimates_le_bound c))) (.mul c (.add .discriminant_estimates_le_bound f.mono))))⟩
theorem one_le_prod_of_one_le5 {ι : Type} (s : Finset ι) {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun i _ => h i

end ShimuraComponentBounds.IsProductDecomp
