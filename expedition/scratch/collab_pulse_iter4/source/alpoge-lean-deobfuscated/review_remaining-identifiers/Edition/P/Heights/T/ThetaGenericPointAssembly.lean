/- Reading edition
Parametrizes theta values holomorphically up to nonzero scalars and shows that generic
lattice points land in every nonempty open set. Combines these with stated hypotheses to
prove a final statement.
-/

import P.Heights.P.PeriodRepresentationsAndHeightTransfer
import P.Heights.G.GenericComplexPoints
import P.Heights.S.SchemePointSectionEvaluation
import P.Heights.S.SchemeChartsAndAnalyticPeriodChanges
import P.AdditionalResults.T.ThetaAnalyticityAndTranslations
import P.AdditionalResults.L.LevelFourThetaParametrization
set_option autoImplicit false

namespace CanonicalHeights2.P.GenericComplexPoints
open CategoryTheory AlgebraicGeometry Filter Matrix Transcendence.K PeriodLatticeRealization PeriodLatticeRealization.PolyIntegerPoints PeriodLatticeRealization.UniformExplicitBoundsForm

theorem exists_differentiable_level_four_theta_lift {G : ℕ} {W : Matrix (Fin G) (Fin G) ℂ} (sg : CellAssignment W) : ∃ (π : V (Fin G) ≃L[ℝ] (Fin G → ℂ)) (Y : (Fin G → ℂ) → LayeredIndex (Fin G) 4 → ℂ), Differentiable ℂ Y ∧
    (∀ b, levelFourTheta W b ≠ 0 ∧ ∃ s : ℂ, s ≠ 0 ∧ levelFourTheta W b = s • Y (π b)) ∧ ∀ a, ∃ b, trivialAbelianVariety 4 W a = levelFourTheta W b := by
  obtain ⟨Λ, -, hTSpec⟩ := ThetaArithmetic.T.exists_level_four_parametrization sg
  obtain ⟨π, hπ⟩ := sg.exists_differential_equiv_rat
  have hFormEq : ∀ v, levelFourTheta W v = scaledTranslatedThetaChar 4 W v := fun v => _root_.funext (theta_const_eq_translate sg _)
  have hFormNe : ∀ v, levelFourTheta W v ≠ 0 := fun v => trivialAbelianVariety_ne_zero sg ⟨2, rfl⟩ four_ne_zero (((4 : ℕ) : ℝ) • v)
  exact ⟨π, thetaLevel 4 W, hTSpec.diff, fun v => ⟨hFormNe v, _, left_ne_zero_of_smul (((hFormEq v).trans (sg.shifted_eq_exp_smul 4 v)).symm.trans_ne (hFormNe v)), ((hFormEq v).trans (sg.shifted_eq_exp_smul 4 v)).trans (by rw [hπ])⟩,
    fun a => ⟨((4 : ℕ) : ℝ)⁻¹ • a, congrArg (trivialAbelianVariety 4 W) (smul_inv_smul₀ (Nat.cast_ne_zero.2 four_ne_zero) a).symm⟩⟩

theorem dense_torsion {K : Ground2} {A : ArithmeticCore.AbelianHeights2.AbelianVariety2 K} {e : Q →+* ℂ} {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {j : V (Fin g) →+ diagonalEqualizer.stepFiber.KernelTestBounds (mollify A) e} (t : diagonalEqualizer.stepFiber.ExplicitRepresentation (mollify A) Ω j) :
    ∃ (L : V (Fin g) →ₗ[ℝ] Fin g → ℂ) (q : (Fin g → ℂ) → Prop), Function.Surjective L ∧ (∀ᶠ w in residual _, q w) ∧
      ∀ a, q (L a) → ∀ O : A.toOver.left.Opens, Nonempty O → ⊤ ≤ (j a).schemeHom ⁻¹ᵁ O := by
  obtain ⟨U, t₀, u, N, x, dt, hj⟩ := t.exp
  obtain ⟨π, hπ⟩ := t.sg.exists_differential_equiv_rat
  have := countable_algebraicClosure_rat
  have := A.proper
  refine ⟨(N.mulVecLin.restrictScalars ℝ).comp π.toLinearEquiv.toLinearMap, _, Function.Surjective.comp (g := N.mulVec) (CanonicalHeights2.P.SchemeChartsAndPeriods.exists_mulVec_eq_of_det_ne_zero dt) π.surjective,
    gen A.toOver.hom (e.comp (algebraMap K Q)) (fun w => (u w).schemeHom) (fun P h => (x.surj (Additive.ofMul (Over.homMk P h))).imp fun w r => congrArg Hypotheses.CoordinateFamily.schemeHom r)
      (fun w U s => Hypotheses.ev (u w).schemeHom U s) (fun w U s h => ?_) (fun U s => x.holomorphic U s), fun a h => ?_⟩
  · exact (show Hypotheses.ev (u w).schemeHom U s = CanonicalHeights2.P.RepresentsEmbeddingCoordinates.ev _ h s from dif_pos h).symm ▸ CanonicalHeights2.P.RepresentsEmbeddingCoordinates.preimage_basic_open_iff_ev_ne_zero _ h s
  · rw [hj, ← hπ]
    exact h
end CanonicalHeights2.P.GenericComplexPoints

open CanonicalHeights2.P.GenericComplexPoints Transcendence.K PeriodLatticeRealization PeriodLatticeRealization.UniformExplicitBoundsForm ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm in
theorem CanonicalHeights2.P.cast_val_of_dvd (snd : CanonicalHeights2.EquivariantPeriodProjectionAndLift) (pl : ArithmeticCore.AbelianHeights2.Semistable2.GenericPointCorrespondence) : CanonicalHeights2.PeriodRepresentationOfChartBounds := by
  intro K _ A m c s f n n0 fr dep add eqn
  let _ := s.e.toAlgebra
  obtain ⟨χ, up, h1, h2, h3⟩ := snd K A m c s
  obtain ⟨π, Y, d, hY, hp⟩ := exists_differentiable_level_four_theta_lift s.hFinMod.sg
  obtain ⟨L, q, hLin, hq, hL⟩ := dense_torsion s.emb.tr
  have := countable_algebraicClosure_rat
  obtain ⟨z, ⟨z0, hzVal⟩, hzSpec⟩ := both (L.comp (χ.comp π.symm.toLinearEquiv.toLinearMap)) (hLin.comp (h2.comp π.symm.surjective))
    (indicator2 CanonicalHeights2.Q (Y := fun z => Y z ∘ f) (fun i => differentiable_pi.1 d (f i)) fun P k h z => fr P k h fun a => by
      obtain ⟨b, e⟩ := hp a
      obtain ⟨-, r, -, e'⟩ := hY b
      rw [e, e']
      exact (eval_smul_of_isHomogeneous3 h r (Y (π b) ∘ f)).trans (mul_eq_zero_of_right _ (z _))) hq
  obtain ⟨-, r, hr, e⟩ := hY (π.symm z)
  rw [π.apply_symm_apply] at e
  obtain ⟨ξ, hξ⟩ := (pl K ℂ A (base_proof K)).2.2.1 (s.j (χ (π.symm z))) (hL _ hzSpec)
  have e' : coordinateRatio5 (levelFourTheta s.W) f (π.symm z) = fun i => (Y z ∘ f) (some i) / (Y z ∘ f) none := funext fun i =>
    (congrArg₂ (· / ·) (congrFun e _) (congrFun e _)).trans (mul_div_mul_left _ _ hr)
  exact ⟨{
    p := levelFourTheta s.W
    down := s.j.comp χ.toAddMonoidHom
    up := up
    f := f
    le := s.le
    ne := n0
    prime_cast_ne_zero2 := fun b => (hY b).1
    down_up := h1
    galoisStable := fun σ h => (h3 σ h).1
    mapAdd := fun σ h => (h3 σ h).2.1
    imageCompat := fun σ h => (h3 σ h).2.2.1
    mapBase := fun σ h => (h3 σ h).2.2.2
    addition_certificate_holds := add
    dependent := dep
    equations := eqn
    generic2 := ⟨π.symm z, ξ, (congrFun e _).trans_ne (mul_ne_zero hr z0), e'.symm ▸ hzVal, hξ⟩ }⟩
