/- Reading edition
Constructs a linear embedding of the domain vectors into block matrices, proves bracket
and grading compatibility, invariance under unipotent and automorphism actions, and
definability of frame entries.
-/

import P.Shimura.P.PolynomialGrowthAlgebraEstimates
import P.Shimura.T.ThreeStepGradingProjectors
import P.Shimura.L.LocalCoordinateChartsOnPeriodDomain
import P.Shimura.M.MixedShimuraInputPackages

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura3.EmbeddingCompatibility
open Matrix Complex PureShimura2 PureShimura2.L MixedShimura3.S MixedShimura3.LocalUniformization
open Siegel2 (SymplecticIndex MatrixFamily CoordinateFamily IsInfinitesimallySymplectic siegelProof hcLe2 coefficientNorm2 periodGraphQuotient periodGraphInclusion)
open Siegel2.AnalyticUniformization (upperTriangularCoords sym)
open MixedShimura2 (toSubmodule2 scaledBoxBudget LieBlockAlgebraStatement MixedCoordinateStatement ComplexStructureEquivariance local_rules tau2 lowerUnit hSignSq siegelBlockMatrices IsPowerProductForm ReducedFourVertexData e3)
section
variable {ι a b : Type} {R : Subalgebra ℂ (ι → ℂ)} {F : ι → Matrix a b ℂ}
theorem hMax2 (h : scaleFactor6 R F) : weights5 R F := fun i j => h (entryLinearMap ℂ ℂ i j)
theorem weights5.of_matrix_entries [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (h : weights5 R F) : scaleFactor6 R F :=
  scaleFactor6.stack (E := b → ℂ) fun i => .stack fun j => .of_scalar_mem (h i j)
end
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ μ s ξ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲) {F : Frame2 D μ₀}
section
variable (R : Type) [Field R] [CharZero R] {R' : Type} [Field R'] [CharZero R']
def scalarExtensionRepresentation : Vec2 n R →ₗ[R] MatrixFamily (g + r) R := Fintype.linearCombination R fun i => hqMem3 R (e.ρ (Pi.single i 1))
variable {R}
theorem lieEmbed_rat (x : Vec2 n ℚ) : scalarExtensionRepresentation e ℚ x = e.ρ x := by
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  simp [scalarExtensionRepresentation, Fintype.linearCombination_apply, ratCastMatrix_rat]
theorem lieEmbed_map (f : R →+ R') (x : Vec2 n R) : (scalarExtensionRepresentation e R x).map f = scalarExtensionRepresentation e R' (f ∘ x) := by
  ext; simp [scalarExtensionRepresentation, Fintype.linearCombination_apply, Matrix.sum_apply, hqMem3, mul_comm (x _), ← Rat.smul_def, mul_comm (f _), map_rat_smul]
theorem lieEmbed_ratCast (x : Vec2 n ℚ) : scalarExtensionRepresentation e R (splitting_map R x) = hqMem3 R (e.ρ x) := lieEmbed_rat e x ▸ (lieEmbed_map e (Rat.castHom R).toAddMonoidHom x).symm
theorem lieEmbed_bracket (x y : Vec2 n R) : scalarExtensionRepresentation e R (ad D.L R x *ᵥ y) = scalarExtensionRepresentation e R x * scalarExtensionRepresentation e R y - scalarExtensionRepresentation e R y * scalarExtensionRepresentation e R x := sum_ad_smul_eq_commutator _ (fun i j => by
  rw [← ratCastMatrix_mul2, ← ratCastMatrix_mul2, ← show ∀ P Q : MatrixFamily (g + r) ℚ, hqMem3 R (P - Q) = hqMem3 R P - hqMem3 R Q from map_sub (Rat.castHom R).mapMatrix,
    ← (e.monoElt _).2.2, ← lieEmbed_ratCast]
  exact congrArg (scalarExtensionRepresentation e R) (funext fun k => by simp [splitting_map, ad, Pi.single_apply])) x y
theorem alpha_ad_mulVec (x y : Vec2 n R) : hqMem3 R e.α *ᵥ ad D.L R x *ᵥ y = ad B.D.L R (hqMem3 R e.α *ᵥ x) *ᵥ hqMem3 R e.α *ᵥ y := by
  rw [mulVec_mulVec, mulVec_mulVec, show hqMem3 R e.α * ad D.L R x = ad B.D.L R (hqMem3 R e.α *ᵥ x) * hqMem3 R e.α from
    matrix_ext_of_map_dual_eq fun φ => by rw [map_rat_matrix_mul, map_dual_mul_ratCast, S.functional_comp_ad_mulVec, S.functional_comp_ad_mulVec, dual_comp_ratCast_mulVec, (e.monoElt _).2.1]]
theorem inj {x : Vec2 n R} (h : scalarExtensionRepresentation e R x = 0) (h' : hqMem3 R e.α *ᵥ x = 0) : x = 0 := eq_zero_of_dual_comp fun φ => e.inj.2.1 _
  ((lieEmbed_rat e _).symm.trans ((lieEmbed_map e φ.toAddMonoidHom x).symm.trans (by rw [h]; exact Matrix.map_zero _ φ.map_zero)))
  (by rw [← dual_comp_ratCast_mulVec, h']; exact funext fun _ => φ.map_zero)
theorem lieEmbed_grading (x : Vec2 n R) : scalarExtensionRepresentation e R (W D R *ᵥ x) = scalarExtensionRepresentation e R x * toSubmodule2 1 0 0 0 - toSubmodule2 1 0 0 0 * scalarExtensionRepresentation e R x := by
  rw [W, lieEmbed_bracket, lieEmbed_ratCast, e.inj.2.2.1, show hqMem3 R (-MixedShimura2.lowerRightBlock2 g r) = -toSubmodule2 1 0 0 0 from (map_neg (Rat.castHom R).mapMatrix _).trans
    (congrArg _ ((toSubmodule2_map (Rat.castHom R) _ _ _ _).trans (by simp))), neg_mul, mul_neg, neg_sub_neg]
theorem top {s : Vec2 n R} (h : s ∈ G D R 2) (x : Vec2 n R) : ad D.L R s *ᵥ x ∈ G D R 2 := by
  rw [← exists_scaled_trace_projection (D := D) x, mulVec_add, mulVec_add, ad_grade_two_one_eq_zero h (proj_one_mul_vec_mem_grade_one x), ad_grade_two_two_eq_zero h (rho_inv_mul_rho x), add_zero, add_zero]
  exact ad_mem_grade_add h (proj_zero_mul_vec_mem_grade_zero x)
end
theorem hHalfBound (h : s ∈ G D ℂ 2) : harm D.L (1 + ad D.L ℂ s) ∧ (1 + ad D.L ℂ s) * (1 + ad D.L ℂ (-s)) = 1 := by
  have z : ∀ u ∈ G D ℂ 2, ad D.L ℂ u * ad D.L ℂ s = 0 := fun u m => matrix_ext_of_mul_vec fun v => by rw [← mulVec_mulVec, ad_grade_two_two_eq_zero m (top h v), zero_mulVec]
  refine ⟨fun x => ?_, by rw [ad_neg, add_mul, mul_add, mul_add, mul_neg (ad D.L ℂ s), z s h]; simp⟩
  rw [add_mulVec, one_mulVec, ad_add, add_mul (ad D.L ℂ x), mul_add (ad D.L ℂ (_ *ᵥ _)), z _ (top h x), ad_bracket_eq_commutator]
  noncomm_ring
theorem aut_preserves_and_inverse {a : SquareMatrix n ℝ} (h : IsAut2 D μ₀ a) : harm D.L (local_rules a) ∧ local_rules a * local_rules a⁻¹ = 1 := by
  refine ⟨fun x => ?_, by rw [← of_real_matrix_mul2, mul_nonsing_inv _ h.1.isUnit]; exact Matrix.map_one _ ofReal_zero ofReal_one⟩
  have k : ∀ u, local_rules a * ad D.L ℂ (permutationTags u) = ad D.L ℂ (local_rules a *ᵥ permutationTags u) * local_rules a := fun u => by
    rw [local_rules, ← complexify_mulVec2, ad_complexify, ad_complexify]; exact (of_real_matrix_mul2 _ _).symm.trans ((congrArg local_rules (h.2.1 u)).trans (of_real_matrix_mul2 _ _))
  rw [show x = permutationTags (re ∘ x) + I • permutationTags (im ∘ x) from funext fun i => by simp [permutationTags, mul_comm I], mulVec_add, mulVec_smul, ad_add, ad_add,
    ad_smul, ad_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, k, k]
theorem survives {a a' : SquareMatrix n ℂ} (h : harm D.L a ∧ a * a' = 1) (f : IsAdaptedFrame2 D μ₀ μ F) (m : a' *ᵥ μ ∈ hermitianDomain2 D μ₀) :
    IsAdaptedFrame2 D μ₀ (a' *ᵥ μ) (aᵀ * of F :) := by
  refine ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (det_transpose a ▸ isUnit_det_of_right_inverse h.2)).trans f.2.2⟩
  change _ * (aᵀ * of F) = -(aᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, h.1, mulVec_mulVec, h.2, one_mulVec, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem point2 (m : μ ∈ hermitianDomain2 D μ₀) : (e.σ μ).1 ∈ siegelBlockMatrices g r ∧ (e.σ μ).2 ∈ B.D.X ∧ permutationTags (e.σ μ).2 = I • hqMem3 ℂ e.α *ᵥ μ ∧
    MixedShimura2.inducedMap (e.σ μ).1 = (2 * I) • scalarExtensionRepresentation e ℂ μ := have := (e.pt μ _).1 ⟨m, rfl⟩; ⟨this.1.1, this.1.2, this.2⟩
variable (l : coefficientNorm2) (M : LieBlockAlgebraStatement) (hwLe : ComplexStructureEquivariance) (idealUnit : domainAutomorphismProperties) (h₀ : μ₀ ∈ periodPoints2 D)
include idealUnit h₀ in
theorem nsmul_eq_zero_of_mem_kernel (f : IsAdaptedFrame2 D μ₀ μ F) {x} (h : (of F)ᵀ *ᵥ x = 0) : ∃ z, x = ad D.L ℂ μ *ᵥ z + z := by
  obtain ⟨a, s, ha, hs, q⟩ := ((idealUnit n D μ₀ h₀).2.1 μ f.1).2.1
  have i : local_rules a * (1 + ad D.L ℂ s) * ((1 + ad D.L ℂ (-s)) * local_rules a⁻¹) = 1 := by
    rw [mul_assoc, ← mul_assoc (1 + _), (hHalfBound hs).2, one_mul, (aut_preserves_and_inverse ha).2]
  have k : (ad D.L ℂ μ + 1).rank = (ad D.L ℂ μ₀ + 1).rank := by
    rw [← rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_right_inverse i), ← rank_mul_eq_right_of_isUnit_det _ (ad D.L ℂ μ₀ + 1)
      (isUnit_det_of_right_inverse i), add_mul, mul_add _ (ad D.L ℂ μ₀), (aut_preserves_and_inverse ha).1.mul (hHalfBound hs).1 μ₀, one_mul, mul_one, q]
    rfl
  have d := (of F)ᵀ.mulVecLin.finrank_range_add_finrank_ker
  have b := (ad D.L ℂ μ₀ + 1).rank_le_width
  obtain ⟨z, e⟩ := (Submodule.eq_of_le_of_finrank_le (S₁ := LinearMap.range (ad D.L ℂ μ + 1).mulVecLin) (S₂ := LinearMap.ker (of F)ᵀ.mulVecLin)
    (by
      rintro _ ⟨z, rfl⟩
      change (of F)ᵀ *ᵥ _ *ᵥ z = 0
      rw [mulVec_mulVec, Matrix.mul_add, show (of F)ᵀ * ad D.L ℂ μ = -(of F)ᵀ by
        rw [← transpose_neg, ← f.2.1, transpose_mul, transpose_transpose], Matrix.mul_one, neg_add_cancel, zero_mulVec]) (by
      rw [← Matrix.rank, rank_transpose, f.2.2, Module.finrank_fin_fun] at d
      rw [← Matrix.rank, k]
      have : complexDimension2 D μ₀ = n - (ad D.L ℂ μ₀ + 1).rank := rfl
      omega)).ge h
  exact ⟨z, by rw [← e, mulVecLin_apply, add_mulVec, one_mulVec]⟩
include l M hwLe
theorem imag_part_invariant_aut {a} (ha : IsAut2 D μ₀ a) (m : μ ∈ hermitianDomain2 D μ₀) : (hSignSq (e.σ (local_rules a *ᵥ μ)).1).map im = (hSignSq (e.σ μ).1).map im := by
  have k : ∀ μ ∈ hermitianDomain2 D μ₀, scalarExtensionRepresentation e ℝ (ad D.L ℝ (im ∘ ((2 * I) • μ)) *ᵥ (re ∘ ((2 * I) • μ))) = toSubmodule2 0 0 0 ((4 : ℝ) • (hSignSq (e.σ μ).1).map im) :=
    fun μ m => by
      rw [← im_re_commutator_eq_central_block l M hwLe (point2 e m).1, (point2 e m).2.2.2, ← map_smul, lieEmbed_bracket]
      exact congrArg₂ (fun P Q => P * Q - Q * P) (lieEmbed_map e imAddGroupHom _).symm (lieEmbed_map e reAddGroupHom _).symm
  have z : hqMem3 ℝ e.α *ᵥ (im ∘ ((2 * I) • μ)) = 0 := funext fun i => by
    simpa [permutationTags, hqMem3, mulVec, dotProduct, mul_left_comm _ (2 : ℝ), ← Finset.mul_sum] using congrArg im (congrFun (point2 e m).2.2.1 i).symm
  have c : ∀ f : ℂ →ₗ[ℝ] ℝ, f ∘ ((2 * I) • local_rules a *ᵥ μ) = a *ᵥ (f ∘ ((2 * I) • μ)) := fun f => by
    rw [← mulVec_smul]
    generalize (2 * I) • μ = ν
    exact funext fun i => by simp [local_rules, mulVec, dotProduct, ← real_smul]
  have k' := k _ (ha.2.2.2.le ⟨μ, m, rfl⟩)
  erw [c imLm, c reLm, ← harm.monoElt ha.2.1, ha.2.2.1 _ (sub_eq_zero.1 (inj e ?_ ?_)), k μ m] at k'
  · have := congrArg centralBlock2 k'
    rw [central_block_of_block_matrix, central_block_of_block_matrix] at this
    exact smul_right_injective _ (by norm_num) this.symm
  · erw [map_sub, map_smul, lieEmbed_grading, k μ m, degree4.2 (by rw [central_block_of_block_matrix])]
    simp
  · erw [mulVec_sub, mulVec_smul, alpha_ad_mulVec, alpha_ad_mulVec e (im ∘ _), z]
    simp [ad_zero]
include idealUnit h₀
theorem shift (m : μ ∈ hermitianDomain2 D μ₀) (h : s ∈ G D ℂ 2) : let x := e.σ ((1 + ad D.L ℂ s) *ᵥ μ)
    x.2 = (e.σ μ).2 ∧ tau2 x.1 = tau2 (e.σ μ).1 ∧ lowerUnit x.1 = lowerUnit (e.σ μ).1 ∧ hSignSq x.1 = hSignSq (e.σ μ).1 + centralBlock2 (scalarExtensionRepresentation e ℂ s) := by
  have d := ((idealUnit n D μ₀ h₀).2.1 μ m).1
  refine ⟨funext fun i => ?_, graph_shift_components l M hwLe (point2 e m).1 (point2 e (d s h)).1 ?_⟩
  · have k : ∀ s ∈ G D ℂ 2, ((e.σ ((1 + ad D.L ℂ s) *ᵥ μ)).2 i : ℂ) = (e.σ μ).2 i + I * (hqMem3 ℂ e.α *ᵥ ad D.L ℂ s *ᵥ μ) i := fun s h => by
      have := (point2 e (d s h)).2.2.1
      conv_rhs at this => rw [add_mulVec, one_mulVec, mulVec_add, smul_add, ← (point2 e m).2.2.1]
      exact congrFun this i
    have a := congrArg im (k _ ((G D ℂ 2).smul_mem I h))
    conv_rhs at a => rw [ad_smul, smul_mulVec, mulVec_smul]
    have b := congrArg re (k s h)
    simp only [Pi.smul_apply, smul_eq_mul, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im] at a b
    linarith
  · rw [← degree4.1 ((lieEmbed_grading e s).symm.trans ((congrArg _ h).trans (map_smul _ _ _))), (point2 e (d s h)).2.2.2, (point2 e m).2.2.2, add_mulVec, one_mulVec,
      map_add, lieEmbed_bracket, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
theorem adapted_frame_eigenspace_and_projection_identities (f : IsAdaptedFrame2 D μ₀ μ F) (x : ad D.L ℂ μ₀ *ᵥ ξ = -ξ) (c : ℂ) (h : (of F)ᵀ *ᵥ (c • μ₀ + ξ) = 0) :
    let H := MixedShimura2.inducedMap (e.σ μ₀).1; let X := (2 * I) • scalarExtensionRepresentation e ℂ ξ; let y := (e.σ μ).2; let y₁ := (e.σ μ₀).2
    (H + I • 1) * X = 0 ∧ (MixedShimura2.inducedMap (e.σ μ).1 - I • 1) * (c • (H + I • 1) + X) = 0 ∧
      (B.D.pm y * B.D.pm y₁ + (1 - B.D.pm y) * (1 - B.D.pm y₁)) *ᵥ hqMem3 ℂ e.α *ᵥ ξ = (c * I) • B.D.pm y *ᵥ permutationTags y₁ := by
  intro H X y y₁
  obtain ⟨z, q⟩ := nsmul_eq_zero_of_mem_kernel idealUnit h₀ f h
  obtain ⟨a1, a2, a3, hPointSpec⟩ := point2 e f.1
  obtain ⟨b1, b2, hPointModel, hPointEval⟩ := point2 e (mem_connectedComponentIn h₀)
  obtain ⟨c1, c2⟩ := left_right_eigenvalues_of_commutator (X := X) (complex_structure_eigenvalue_identities hwLe b1).1 (by
    rw [hPointEval, smul_mul_assoc, mul_smul_comm _ X, ← smul_sub, mul_smul_comm, smul_mul_assoc, ← smul_sub, ← lieEmbed_bracket, x, map_neg, smul_neg, smul_neg,
      neg_smul])
  refine ⟨by rw [add_mul, c1, smul_one_mul, neg_smul, neg_add_cancel], hLower8 (complex_structure_eigenvalue_identities hwLe a1).1 (complex_structure_eigenvalue_identities hwLe b1).1 (isUnit_graph_sum l M hwLe a1 b1) c2 ?_, ?_⟩
  · rw [← shifted_commutator_vanishes_between_factors (complex_structure_eigenvalue_identities hwLe a1).1 (scalarExtensionRepresentation e ℂ z), hPointEval, smul_comm, ← map_smul _ c, ← smul_add, ← map_add, q, map_add, lieEmbed_bracket]
    congr 2
    rw [hPointSpec, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub]
  · have w : B.D.complexAdjoint y₁ *ᵥ hqMem3 ℂ e.α *ᵥ ξ = -I • hqMem3 ℂ e.α *ᵥ ξ := by
      rw [Datum2.complexAdjoint, hPointModel, ad_smul, smul_mulVec, ← alpha_ad_mulVec, x, mulVec_neg, smul_neg, neg_smul]
    have p : B.D.pm y₁ *ᵥ hqMem3 ℂ e.α *ᵥ ξ = hqMem3 ℂ e.α *ᵥ ξ := by
      rw [Datum2.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w, mulVec_smul, w]
      match_scalars; simp; norm_num
    have p' : I • B.D.pm y *ᵥ hqMem3 ℂ e.α *ᵥ (c • μ₀ + ξ) = 0 := by
      rw [q, mulVec_add, alpha_ad_mulVec, ← mulVec_smul, smul_add, ← smul_mulVec, ← ad_smul, ← a3, mulVec_add, mulVec_mulVec _ (B.D.pm y)]
      erw [(negStep.adjoint_mul_projections a2).2.1]
      rw [smul_mulVec, mulVec_smul, neg_smul, neg_add_cancel]
    rw [smul_eq_zero_iff_right I_ne_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at p'
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (B.D.pm y₁), one_mulVec, p, sub_self, mulVec_zero, add_zero, hPointModel,
      mulVec_smul, smul_smul, mul_assoc, I_mul_I, mul_neg_one, neg_smul]
    exact eq_neg_of_add_eq_zero_right p'
theorem frame_entries_definable (ch : N.BoundedFrobeniusPrime) (hNSpec10 : N.domainAutomorphismProperties) : let R := embed2 {z : Vec2 n ℂ × Frame2 D μ₀ | IsAdaptedFrame2 D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2
    weights5 R (fun z => (e.σ z.1).1) ∧ scaleFactor6 R fun z => B.D.co B.D.y₀ (e.σ z.1).2 := by
  intro R
  obtain ⟨b1, b2, -⟩ := point2 e (mem_connectedComponentIn h₀)
  have b := Module.finBasisOfFinrankEq ℂ (LinearMap.ker (ad D.L ℂ μ₀ + 1).mulVecLin) (n := complexDimension2 D μ₀)
    (Nat.eq_sub_of_add_eq' ((LinearMap.finrank_range_add_finrank_ker _).trans (Module.finrank_fin_fun ℂ)))
  obtain ⟨A, hA⟩ := toLin'.surjective ((Submodule.subtype _).comp b.equivFun.symm.toLinearMap)
  have eA : ∀ c, A *ᵥ c = b.equivFun.symm c := LinearMap.congr_fun hA
  have a1 : ∀ c, ad D.L ℂ μ₀ *ᵥ A *ᵥ c = -(A *ᵥ c) := fun c => eq_neg_of_add_eq_zero_left (by
    rw [eA]; simpa only [LinearMap.mem_ker, mulVecLin_apply, add_mulVec, one_mulVec] using (b.equivFun.symm c).2)
  have dt := fun y m => (((ch B.D).1 _ b2).2 y m).2.2.1
  have u : ∀ z : Vec2 n ℂ × Frame2 D μ₀, IsAdaptedFrame2 D μ₀ z.1 z.2 → ((of z.2)ᵀ * A).det ≠ 0 := fun z f d => by
    obtain ⟨c, ne, q⟩ := exists_mulVec_eq_zero_iff.2 d
    obtain ⟨p1, p2, hPSpec⟩ := adapted_frame_eigenspace_and_projection_identities e l M hwLe idealUnit h₀ f (a1 c) 0 (by rwa [zero_smul, zero_add, mulVec_mulVec])
    rw [zero_smul, zero_add] at p2
    rw [zero_mul, zero_smul] at hPSpec
    have := inj e ((smul_eq_zero_iff_right (mul_ne_zero two_ne_zero I_ne_zero)).1 ((isUnit_graph_sum l M hwLe (point2 e f.1).1 b1).mul_right_eq_zero.1
      (by rw [← sub_add_add_cancel (MixedShimura2.inducedMap _) (MixedShimura2.inducedMap _) (I • 1), add_mul, p2, p1, add_zero]))) (eq_zero_of_mulVec_eq_zero (dt _ (point2 e f.1).2.1) hPSpec)
    exact ne (b.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext ((eA c).symm.trans this)))
  have hTransposeReg : scaleFactor6 R fun z => (of z.2)ᵀ := weights5.of_matrix_entries fun i j => coord_mem_rational_algebra (j, i)
  obtain ⟨η, v⟩ : ∃ η : Vec2 n ℂ × Frame2 D μ₀ → Vec2 (complexDimension2 D μ₀) ℂ, ∀ z, IsAdaptedFrame2 D μ₀ z.1 z.2 → ((of z.2)ᵀ * A) *ᵥ η z = (of z.2)ᵀ *ᵥ (-μ₀) :=
    ⟨fun z => ((of z.2)ᵀ * A)⁻¹ *ᵥ (of z.2)ᵀ *ᵥ (-μ₀), fun z f => by rw [mulVec_mulVec, mul_nonsing_inv _ (u z f).isUnit, one_mulVec]⟩
  have rep_mul_eta_eq : scaleFactor6 R η := .solve ((hMax2 hTransposeReg).mul (hMax2 (.const A))).of_matrix_entries (hTransposeReg.bilinear (.const (-μ₀)) toLin'.toLinearMap) fun z f => ⟨u z f, v z f⟩
  have k := fun z (f : IsAdaptedFrame2 D μ₀ z.1 z.2) => adapted_frame_eigenspace_and_projection_identities e l M hwLe idealUnit h₀ f (a1 (η z)) 1 (by
    rw [one_smul, mulVec_add, mulVec_mulVec, v z f, mulVec_neg, add_neg_cancel])
  let V := fun z => (MixedShimura2.inducedMap (e.σ μ₀).1 + I • 1 + (2 * I) • scalarExtensionRepresentation e ℂ (A *ᵥ η z)) * periodGraphInclusion (e.σ μ₀).1
  have hVMatrix : weights5 R V := (hMax2 ((scaleFactor6.const _).add (rep_mul_eta_eq.ratio_scalar_descends ((2 * I) • scalarExtensionRepresentation e ℂ ∘ₗ A.mulVecLin)))).mul (hMax2 (.const _))
  refine ⟨fun i j => scaleFactor6.solve (M := fun z => (V z).toRows₂ᵀ) (b := fun z => (V z).toRows₁ i) (η := fun z => (e.σ z.1).1 i)
    (weights5.of_matrix_entries fun p q => hVMatrix (.inr q) p) (.stack fun p => .of_scalar_mem (hVMatrix (.inl i) p)) (fun z f => ?_) (LinearMap.proj j),
    coord_mem_of_change_basepoint ch hNSpec10 b2 (mem_connectedComponentIn B.D.mem) (fun z f => (point2 e f.1).2.1)
      (.solve (.const 1) (rep_mul_eta_eq.ratio_scalar_descends ((hqMem3 ℂ e.α).mulVecLin ∘ₗ A.mulVecLin)) fun z f => ⟨by simp, ?_⟩)⟩
  · exact row hwLe (point2 e f.1).1 b1 (k z f).1 (by simpa only [one_smul] using (k z f).2.1) i
  · have := (k z f).2.2
    rw [one_mul] at this
    rw [one_mulVec, Datum2.co, ← mulVec_smul, ← this, mulVec_mulVec, nonsing_inv_mul _ (dt _ (point2 e f.1).2.1).isUnit, one_mulVec]
    rfl
end MixedShimura3.EmbeddingCompatibility
