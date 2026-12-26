/- Reading edition
Restates at the root level that closure under coordinates implies closure under polynomial
growth, assembling theta data from a period lattice map for the mixed coordinate model
framework.
-/

import P.Shimura.M.MixedDomainCoordinateModelObligations
import P.Shimura.A.AutomorphicFormsFromTaggedFunctions

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.all false
noncomputable section
namespace MixedShimura3.EmbeddingCompatibility
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MixedShimura3.LocalUniformization
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic siegelProof hcLe2 coefficientNorm2 periodGraphQuotient periodGraphInclusion)
open Siegel2.AnalyticUniformization (upperTriangularCoords sym)
open MixedShimura2 (toSubmodule2 scaledBoxBudget LieBlockAlgebraStatement MixedCoordinateStatement ComplexStructureEquivariance local_rules tau2 lowerUnit hSignSq siegelBlockMatrices IsPowerProductForm ReducedFourVertexData e3)
variable {n : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {χ χ' : Vec2 n ℚ} {φ φ' : Vec2 n ℂ → ℂ}
variable (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D)
include idealUnit h₀
variable {g r : ℕ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲) (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs)
include a x
omit h₀ in
theorem _root_.MixedCoordinateModels.coordinate_closed_implies_growth_closed {level8 : ℕ} : MixedCoordinateModels.CoordinateClosedImpliesGrowthClosed level8 := fun g M _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, hTSpec⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → Vec2 n ℚ, (∀ i, TaggedIndex D μ₀ (χ i) fun μ => MixedDatum.stateAt 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (TaggedIndex.degree_le_of_bounded_shear (coord_tagged_character idealUnit h₀ e a x M) (𝒟.α i.1) _).mul (theta_tagged_trivial idealUnit h₀ e a x (b.holomorphic i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.hML2 g r).2.2.1 𝔲 _).1 ((e.hyPolar.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => character_pairing_eq e v y
    simp only [ratCastVec_rat, lieEmbed_rat, q, central_block_of_block_matrix] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (TaggedIndex.sum2 (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, MixedDatum.stateAt 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (TaggedIndex.c _).mul (TaggedIndex.degree_le_of_bounded_shear G β β.support)).exists_weight_zero_form idealUnit h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], hTSpec⟩
end MixedShimura3.EmbeddingCompatibility
end
