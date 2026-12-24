/- Reading edition
Assembles analytic and algebraic inputs to prove existence of Jacobi-type coefficient data
with bounded weights for a family of period maps.
-/

import P.SpecialSubvarieties.F.FactorialAndAckermannEstimates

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

theorem filteredWindow (lv : F.CanonicalHeights2) (go : ZilberPink3.UniformThetaBoundsAndRelations) (intCast_mulVec_eq : ApproximableFamilyFromKillingTrace) (sp : BoundedDiagonalTorsion) (hThetaChar2 : ThetaCharacterExists) (mu : GradingLevelBounds) : AnalyticCurveStatement := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R hFormula cs hIgnoreExtra q0 ratToReal bal hMPos
  have G := (go g' M (hMPos.mono (by norm_num) le_add_self)).good
  have l := G.grading_rep
  obtain ⟨hBoundedD, hScaleChain, -⟩ : PureShimuraBounds2.isBoundedDatum B.D R := hFormula.2.2.1.1
  replace hBoundedD : ScaleAtLeast65536 R := hBoundedD
  obtain ⟨R', h⟩ := exists_nat_ge ‖B.D.y₀‖
  have hBoundedSum : IsBoundedApproximation B.D (R + R') := ⟨hBoundedD.mono le_self_add, ⟨hScaleChain.1.trans le_self_add, fun i j k => (hScaleChain.2 i j k).trans (Int.ofNat_le.2 le_self_add)⟩,
    _, mem_connectedComponentIn B.D.mem, fun i => (norm_le_pi_norm _ i).trans (h.trans (Nat.cast_le.2 le_add_self))⟩
  obtain ⟨_, -, hc⟩ := intCast_mulVec_eq B.D g' m c _ hBoundedSum ⟨cs.1.trans le_self_add, cs.2.1.trans le_self_add,
    fun _ _ _ => heightAtMost_mono (cs.2.2.1 _ _ _) le_self_add, fun _ _ _ => heightAtMost_mono (cs.2.2.2 _ _ _) le_self_add⟩ q τ q0 bal hIgnoreExtra
  obtain ⟨y, u, tr, -⟩ := sp _ _ hBoundedSum
  obtain ⟨𝒥, hJSpec⟩ := hThetaChar2 _ _ _ _ _ _ y u hc tr
  have ms := fun y u => (hIgnoreExtra y u).1.1
  obtain ⟨C, C0, hC⟩ := theta_char_norm_identity hJSpec ms
  have hRBound := le_factorial_bound (cs.1.trans (le_self_add : R ≤ R + M)) le_add_self
  have hMu := (mu g' M _ l).1
  have M0 := hMPos.1
  have hFactPos : 0 < 8 * M ^ 2 * (Fintype.card (LayeredIndex g' M)).factorial := by positivity
  have hFactEven : Even (8 * M ^ 2 * (Fintype.card (LayeredIndex g' M)).factorial) := ((show Even 8 from ⟨4, rfl⟩).mul_right _).mul_right _
  generalize 8 * M ^ 2 * (Fintype.card (LayeredIndex g' M)).factorial = b at hRBound hMu hFactPos hFactEven
  replace hBoundedD := hBoundedD.mono (le_self_add : R ≤ R + M)
  have k : ∀ y ∈ B.D.X, ‖𝒥 y ^ b‖ ^ 2 * EntrywiseAnalyticAt.blockMinGram B.D y ^ (2 * q * b) = (C * ((τ y).map im).det) ^ b := fun y u => by
    rw [norm_pow, pow_right_comm, pow_mul, ← mul_pow, (hC y u).2]
  refine ⟨2 * b, le_E_one_of_Le hBoundedD (.mul .discriminant_estimates_le_bound hRBound.mono), 2 * q * b, le_E_one_of_Le hBoundedD (.mul (.mul .discriminant_estimates_le_bound (.pairSub (ratToReal.trans le_self_add))) hRBound.mono),
    fun y => 𝒥 y ^ b, ⟨⟨by positivity, by positivity, (HasLocalProductExpansion.holomorphic _).pow_mem hJSpec.holomorphic.1 b, fun i => holomorphic_comp_period hJSpec ms (u := (thetaConstantAtLevel M · i)) (G.base.holomorphic i)⟩,
      ?_, ?_, fun y₁ u₁ => ?_⟩, ms⟩
  · rintro δ ⟨δ', v, t⟩
    refine ⟨HasLocalProductExpansion.isAut_unipotent_real lv t.1, fun y u => ?_⟩
    obtain ⟨s, -, hs⟩ := ((Siegel2.theta_level_group_properties _ M _ l).1 δ').1 v _ (ms y u)
    exact ⟨s, (congrArg (thetaConstantAtLevel M) (t.2 y u)).trans hs, theta_char_transform hJSpec ms l (hMPos.dvd_of_le (by norm_num) (le_E_of_le 9 (by omega))) hFactEven hMu v t u hs⟩
  · obtain ⟨C₁, _, _, _, -, -, -, -, s⟩ := intermediate_bounds_of_final_bound l
    refine ⟨(C₁ / C) ^ b, fun y u => (one_le_pow₀ (n := b) (s _ (ms y u)).1).trans_eq ?_⟩
    rw [k y u, show 2 * (2 * b) = 4 * b by ring, pow_mul, ← mul_pow, ← mul_pow, mul_left_comm _ C, ← mul_assoc (C₁ / C),
      div_mul_cancel₀ _ C0.ne']
  · obtain ⟨U, hU, u⟩ := G.base.ratIndicator _ (ms _ u₁)
    refine ⟨_, le_E_one_of_Le hBoundedD (.pow .discriminant_estimates_le_bound (.pairSub (cs.1.trans le_self_add))), _, Siegel4.ThetaModularProducts.isHomogeneous_prod_vars l hU, by simpa only [map_prod, eval_X] using u,
      fun j => (exists_uniform_bound8 l hU j).elim fun K hK => ⟨(C ^ (4 ^ g' + j) * K) ^ b, fun y u => ?_⟩⟩
    have := (ms y u).2.det_pos
    rw [k y u, ← mul_assoc 2, pow_mul, pow_right_comm (C * _), ← mul_pow, mul_pow C, mul_left_comm]
    simp only [map_prod, eval_X]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (hK _ (ms y u)) (by positivity)) b

end ShimuraComponentBounds.IsProductDecomp
