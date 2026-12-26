/- Reading edition
Verifies the pullback filtration's step formula, generic fibers, degree and extended
degree bounds, and local pairing inequality. It also shows the rational map has finite
fibers and preserves Gram values and the norm from zero.
-/

module
public import P.Zeta.R.RationalMapPullbackOfFiltrations
public import P.Auxiliary.L.LocalPairingContinuityAndIntegration
public import P.Auxiliary.L.LocalPairingsOfGeneratedFiltrations
public import P.Auxiliary.I.IntegratedDegreeOfFiltrations
public import P.Auxiliary.I.IntegratedDegreeLinearityAndIntegrability
public import P.Auxiliary.J.JointMeasureTranslationAndIndicators
public import P.Auxiliary.F.FiltrationPairingAndOpposites

@[expose] public section

open Polynomial Filter MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ZetaTheory.WeightedSupport2
open AuxiliaryTheory AuxiliaryTheory.LocalModels AuxiliaryTheory.PrimeCoordinates MetricCone

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (f g : (ZMod p)[X]) (hfg : IsCoprime f g)
  (hδ : 1 ≤ pairDegree f g)

theorem pullbackFiltration_step (ξ : FrobeniusProjectiveFiltration p M) (a : ℝ) :
    (pullbackFiltration f g hfg hδ ξ).step a = pullbackApprox f g hfg hδ (ξ.step a) := by
  simp [pullbackFiltration]

theorem genericFiber_pullbackFiltration (ξ : FrobeniusProjectiveFiltration p M) (s : OnePoint (PrimeFieldClosure p)) :
    (pullbackFiltration f g hfg hδ ξ).eval2 s = ξ.eval2 (projectiveMapOverClosure f g s) := by
  ext a
  simp only [ProjectiveFiltration.eval2, pullbackFiltration_step]
  rfl

theorem extendedDegree_pullbackFiltration_le (ξ : FrobeniusProjectiveFiltration p M) :
    (pullbackFiltration f g hfg hδ ξ).extendedDegree ≤ (pairDegree f g : ℝ≥0∞) * ξ.extendedDegree := by
  simp only [ProjectiveFiltration.extendedDegree, pullbackFiltration_step]
  rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
  exact lintegral_mono fun a => degree_pullbackApprox_le f g hfg hδ _

theorem hasFiniteDegree_pullbackFiltration {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) : (pullbackFiltration f g hfg hδ ξ).HasFiniteDegree2 :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ) (extendedDegree_pullbackFiltration_le f g hfg hδ ξ)

theorem degree_pullbackFiltration_le {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) : (pullbackFiltration f g hfg hδ ξ).degree4 ≤ pairDegree f g * ξ.degree4 := by
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hξ)
    (extendedDegree_pullbackFiltration_le f g hfg hδ ξ)
  simpa [ProjectiveFiltration.degree4, ENNReal.toReal_mul] using h

theorem localPairing_pullbackFiltration {ξ : FrobeniusProjectiveFiltration p M} (hξ : ξ.HasFiniteDegree2) (s : OnePoint (PrimeFieldClosure p)) (z : M.F) :
    (ramificationOrder f g s : ℝ) * ProjectiveFiltration.localPairing (projectiveMapOverClosure f g s) z ξ ≤ ProjectiveFiltration.localPairing s ((ramificationOrder f g s : ℝ≥0) • z) (pullbackFiltration f g hfg hδ ξ) := by
  have hl := PairingRestriction.integrable_centered_localPairing ξ (projectiveMapOverClosure f g s) z
  have hr := PairingRestriction.integrable_centered_localPairing (pullbackFiltration f g hfg hδ ξ) s ((ramificationOrder f g s : ℝ≥0) • z)
  have key : ∀ a, Filtration2.degreeIntegrand (fun S => (ramificationOrder f g s : ℝ) * ApproximableFamily.localPairing (projectiveMapOverClosure f g s) z S) ξ a =
      (ramificationOrder f g s : ℝ) * Filtration2.degreeIntegrand (ApproximableFamily.localPairing (projectiveMapOverClosure f g s) z) ξ a := by
    intro a
    simp only [Filtration2.degreeIntegrand]
    split_ifs <;> ring
  have hl' : Integrable (Filtration2.degreeIntegrand (fun S => (ramificationOrder f g s : ℝ) * ApproximableFamily.localPairing (projectiveMapOverClosure f g s) z S) ξ) :=
    (hl.const_mul (ramificationOrder f g s : ℝ)).congr (ae_of_all _ fun a => (key a).symm)
  have htop : (ramificationOrder f g s : ℝ) * ApproximableFamily.localPairing (projectiveMapOverClosure f g s) z (⊤ : ApproximableFamily (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) M) =
      ApproximableFamily.localPairing s ((ramificationOrder f g s : ℝ≥0) • z) (⊤ : ApproximableFamily (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) M) := by
    rw [PairingRestriction.local_pairing_top, PairingRestriction.local_pairing_top, Filtration2.degree_smul]
    simp
  unfold ProjectiveFiltration.localPairing
  rw [← Filtration2.integratedDegree_const_mul, Filtration2.integratedDegree_eq_integral hl', Filtration2.integratedDegree_eq_integral hr]
  refine integral_mono hl' hr fun a => ?_
  have h1 := localPairing_pullbackApprox f g hfg hδ (ξ.step a) s z
  simp only [Filtration2.degreeIntegrand, pullbackFiltration_step]
  split_ifs <;> linarith

include hfg hδ in
theorem targetPolynomial_lift_ne_zero (t : OnePoint (PrimeFieldClosure p)) : targetPolynomial t (liftPoly12 f) (liftPoly12 g) ≠ 0 := by
  intro h0
  have hc : IsCoprime (liftPoly12 f) (liftPoly12 g) := hfg.map (Polynomial.mapRingHom (algebraMap (ZMod p) (PrimeFieldClosure p)))
  have hF : (liftPoly12 f).natDegree = f.natDegree := natDegree_map _
  have hG : (liftPoly12 g).natDegree = g.natDegree := natDegree_map _
  have hNatDegZero : (liftPoly12 f).natDegree = 0 ∧ (liftPoly12 g).natDegree = 0 := by
    induction t using OnePoint.rec with
    | infty =>
      have hZero10 : liftPoly12 f = 0 := h0
      rw [hZero10] at hc ⊢
      exact ⟨natDegree_zero, natDegree_eq_zero_of_isUnit (isCoprime_zero_left.1 hc)⟩
    | coe w =>
      have hZero10 : liftPoly12 g - C w * liftPoly12 f = 0 := h0
      have hGEqCMulF : liftPoly12 g = C w * liftPoly12 f := sub_eq_zero.1 hZero10
      have hu : IsUnit (liftPoly12 f) := hc.isUnit_of_dvd' (dvd_refl _) ⟨C w, by rw [hGEqCMulF, mul_comm]⟩
      have hNatDegFZero := natDegree_eq_zero_of_isUnit hu
      refine ⟨hNatDegFZero, ?_⟩
      rw [hGEqCMulF]
      exact Nat.le_zero.1 (hNatDegFZero ▸ natDegree_C_mul_le w _)
  have : pairDegree f g = 0 := by
    unfold pairDegree
    rw [← hF, ← hG, hNatDegZero.1, hNatDegZero.2]
    rfl
  omega

include hfg hδ in
theorem finite_preimage_singleton (t : OnePoint (PrimeFieldClosure p)) : (projectiveMapOverClosure f g ⁻¹' {t}).Finite := by
  have hq := targetPolynomial_lift_ne_zero f g hfg hδ t
  refine (((Polynomial.finite_setOf_isRoot hq).image ((↑) : PrimeFieldClosure p → OnePoint (PrimeFieldClosure p))).insert
    OnePoint.infty).subset ?_
  intro s hs
  induction s using OnePoint.rec with
  | infty => exact Set.mem_insert _ _
  | coe v =>
    refine Set.mem_insert_of_mem _ ⟨v, ?_, rfl⟩
    have hs' : projectiveRatio ((liftPoly12 f).eval v) ((liftPoly12 g).eval v) = t := hs
    show (targetPolynomial t (liftPoly12 f) (liftPoly12 g)).IsRoot v
    induction t using OnePoint.rec with
    | infty =>
      unfold projectiveRatio at hs'
      split_ifs at hs' with h
      · exact h
      · exact absurd hs' (OnePoint.coe_ne_infty _)
    | coe w =>
      unfold projectiveRatio at hs'
      split_ifs at hs' with h
      · exact absurd hs' (OnePoint.infty_ne_coe _)
      · have hw : (liftPoly12 g).eval v / (liftPoly12 f).eval v = w := OnePoint.coe_injective hs'
        show (liftPoly12 g - C w * liftPoly12 f).eval v = 0
        rw [eval_sub, eval_mul, eval_C, ← hw, div_mul_cancel₀ _ h, sub_self]

include hfg hδ in
theorem tendsto_cofinite2 : Tendsto (projectiveMapOverClosure f g) cofinite cofinite :=
  Tendsto.cofinite_of_finite_preimage_singleton fun t => finite_preimage_singleton f g hfg hδ t

theorem gram_constantLift_pullbackFiltration (ξ : FrobeniusProjectiveFiltration p M) (u : M.F) :
    pairing2 (ProjectiveFiltration.constantLift _ u) (pullbackFiltration f g hfg hδ ξ) = pairing2 (ProjectiveFiltration.constantLift _ u) ξ := by
  haveI : Infinite (OnePoint (PrimeFieldClosure p)) := Infinite.of_injective _ OnePoint.coe_injective
  have h1 := ProjectiveFiltration.tendsto_gram_genericFiber (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) u) (pullbackFiltration f g hfg hδ ξ)
  have h2 := (ProjectiveFiltration.tendsto_gram_genericFiber (ProjectiveFiltration.constantLift (FrobeniusData.iterateFrobenius2 (PrimeFieldClosure p) p) u) ξ).comp (tendsto_cofinite2 f g hfg hδ)
  simp only [genericFiber_pullbackFiltration, ProjectiveFiltration.genericFiber_constantLift, Function.comp_def] at h1 h2
  exact tendsto_nhds_unique h1 h2

theorem normFromZero_pullbackFiltration (ξ : FrobeniusProjectiveFiltration p M) : norm2 (pullbackFiltration f g hfg hδ ξ) = norm2 ξ := by
  unfold pullbackFiltration
  exact (Filtration2.inner_le_map_and_norm_map _ _ _ ξ ξ).2

end ZetaTheory.WeightedSupport2
