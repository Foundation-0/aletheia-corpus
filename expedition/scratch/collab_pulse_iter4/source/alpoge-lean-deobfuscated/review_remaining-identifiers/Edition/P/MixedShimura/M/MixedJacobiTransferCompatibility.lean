/- Reading edition
Combines structural inputs and zero locus descent to show the lift from mixed points to
the Siegel space is transfer compatible with Jacobi polynomials and their orbit relation.
-/

import P.MixedShimura.J.JacobiDescentAndMixedTransfer
import P.SpecialSubvarieties.O.OptimalityTransferUnderMaps

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.ProjectiveTransfer
open Matrix Complex Siegel2 MvPolynomial ZilberPink3.ProjectiveTransfer
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem mixed_transfer_compatible (H : FiniteCoords) (hRegimeBound : JacobiRealModelStatement) (hGridInvariance : MumfordTateAlgebraStatement) (hAtZero3 : AuxiliaryResults15) (hNonEmptyStep : ConjugationTransportStatement) (tr : ProjectedTransportBound) (b1 : hBOne) (hb : isBoundedMeasurable2) (quadratic_limit_of_bounded_defect : MonomialCoordinateCompatibility) (hSpecial3 : ClosedZeroLocusOfGrowthBound)
    (mixed_chart_statement_of_inputs : SpecialSetClassification) (f2 : JacobiZeroLocusStatement H) {g n M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))} (G : Good g M c 𝒯) (hPos13 : 0 < N)
    (hNDvdM : N ∣ M) (D : AsympMonotone g (n + 1) M (hENondegenerate2 n))
    (sp : F.Spec (siegelBlockMatrices g (n + 1)) D.θ D.SpecialSet2 D.toFamily2 D.KernelTestBounds (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (SubFamily g)}
    (hN : ∀ γ : SubFamily g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) : transferCompatible (univ2 g n) (siegelBlockMatrices g (n + 1)) D.θ signMatrix D.SpecialSet2
      (jacobiPolynomialFunctions Γ n) (IsJacobiSpecial Γ) (jacobiOrbitRel Γ) {Y | Y ⊆ univ2 g n ∧ D.SpecialSet2 (up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y)} := by
  have hbStep := hb g (n + 1) M c 𝒯 G
  obtain ⟨u1, 𝔥, T, v1, v2, v3, -⟩ := mixed_chart_statement_of_inputs g n M c 𝒯 G D
  have hPredMem := fun p (h : p ∈ univ2 g n) => (lift_mem_and_project_lift H hRegimeBound h).1
  have hPairProp := fun p (a : p ∈ univ2 g n) q (b : q ∈ univ2 g n) =>
    exists_fixedTorus_of_theta_rel (Γ := Γ) H hRegimeBound hGridInvariance hbStep D b1 (fun γ₀ h => hN γ₀ (CongruenceAndGaloisLifting.matrix_congr_of_dvd (hNDvdM.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ univ2 g n, ∀ Y' ⊆ univ2 g n, up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y = up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y' →
      hull2 (jacobiOrbitRel Γ) Y ⊆ hull2 (jacobiOrbitRel Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (jacobiOrbitRel_iff_exists_fixedTorus H hRegimeBound (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨hPredMem p (a hp), p, hp, proportional_refl _⟩
    obtain ⟨δ, y, rfl⟩ := hPairProp p' (b hp') p (a hp) k
    exact ⟨p', hp', (jacobiOrbitRel_iff_exists_fixedTorus H hRegimeBound (b hp')).2 ⟨_, mul_mem x y, (actOnMixedPoint_mul H hRegimeBound y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, chartData2 𝔥 B v₀ L w₀ ⊆ univ2 g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine transfer_compatible_of_group_action hAtZero3.hNSucc hAtZero3.hBinaryInput tr (R := jacobiOrbitRel Γ) (a := ua) (Γ := baseForm H Γ n) (σ := signMatrix) (θ := D.θ)
    (hAtZero3.hFieldInput _ _ _ _ _ D.model).1 (hAtZero3.hDyadicTheta _ _ _ _ _ _ _ _ _ D.model sp).1 D.model.ne
    hPredMem ⟨𝔥, T, v1, v2, v3⟩
    (fun p a => ⟨by rw [ua, CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound, (lift_mem_and_project_lift H hRegimeBound a).2], fun γ b => ⟨(action_mem_and_exists_diagonal_shift H hRegimeBound b a).1,
      fun δ d => actOnMixedPoint_mul H hRegimeBound b d a⟩⟩) (fun p a q => jacobiOrbitRel_iff_exists_fixedTorus H hRegimeBound a) (fun γ a W cl => ?_) ?_ hPairProp
    (fun f hf => ⟨zeroLocus_jacobiPoly_closed H hAtZero3.hThetaExtension hGridInvariance b1 hSpecial3 quadratic_limit_of_bounded_defect hRegimeBound G hbStep D hPos13 hN hNDvdM hf, fun γ a p b => jacobiPoly_zero_invariant H hRegimeBound hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ univ2 g n ∧ D.SpecialSet2 (up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have k : F.Closed2 (siegelBlockMatrices g (n + 1)) D.coordForm {T ∈ siegelBlockMatrices g (n + 1) | act2 γ.1 T ∈ W} :=
      closed_of_separating_functions (fun _ h => h.1) fun T t hCover => by
        obtain ⟨f', x, y, w⟩ := exists_separator_of_closed cl (H.arithmetic_action_mem a.1.1 t) fun c => hCover ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((quadratic_limit_of_bounded_defect g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert dropUnit hPredMem k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := action_mem_and_exists_diagonal_shift H hRegimeBound a hp
    have m := H.arithmetic_action_mem a.1.1 (hPredMem p hp)
    exact (mem_closed_of_proportional cl m (hPredMem _ x) ((theta_rel_iff_exists_group_slot H hGridInvariance D m (hPredMem _ x)).2 ⟨1, one_mem _, t, by
      rw [CongruenceAndGaloisLifting.arithmeticAction_one_apply H.routing_lower_bound, e, action_add_slot_of_fixesLow H a.1.1 (hPredMem p hp)]⟩)).trans (and_iff_right (hPredMem p hp)).symm
  · obtain ⟨S, nm⟩ := hbStep.fin
    obtain ⟨S', x, y⟩ := exists_finite_coset_reps_in_subgroup (Γ := baseForm H Γ n) (Γ₁ := degree_closure_realization g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := action_mem_and_exists_diagonal_shift H hRegimeBound (mul_mem (inv_mem h.2.1) a) hp
    exact (theta_rel_iff_exists_group_slot H hGridInvariance D (hPredMem p hp) (hPredMem _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (action_mem_and_exists_diagonal_shift H hRegimeBound x (hY hp)).1, ?_⟩⟩
    have hGammaMem := ((H.rho_inv_mul_rho g _).2.2.1 γ x.1.1).1
    obtain ⟨kPrime, j⟩ := ParabolicLieAlgebraBounds.exists_conj_image (ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing hGammaMem) 𝔨
    obtain ⟨-, hAdjoint, -, hStep2⟩ := hNonEmptyStep g _ _ hGammaMem
    obtain ⟨-, hLower, hWeightedMul, -⟩ := (hStep2 𝔨 kPrime j).2.2 T' a.1
    refine ⟨kPrime, _, hLower a, (ParabolicLieAlgebraBounds.conj_le_iff (ParabolicLieAlgebraBounds.det_isUnit_of_lowFixing hGammaMem) (hAdjoint _) j).1 b, ?_⟩
    rw [upperSet_action_image H hRegimeBound hGridInvariance hbStep D x hY, e, ← saturation_arithmetic_action_image H hbStep x.1.1 fun _ h => h.1, ← hWeightedMul,
      show act2 γ.1 = rationalSymplecticAction (intToRat γ.1) from funext (arithmetic_action_of_mem _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨chartData2 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (siegelBlockMatrices g (n + 1)) D.θ signMatrix Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := up_preimage_eq_of_subset hPredMem (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end MixedShimura2.ProjectiveTransfer
