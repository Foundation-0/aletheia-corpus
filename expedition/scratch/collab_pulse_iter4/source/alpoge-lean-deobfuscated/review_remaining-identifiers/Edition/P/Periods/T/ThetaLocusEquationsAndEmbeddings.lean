/- Reading edition
Characterizes the theta locus by homogeneous equations, tests relations using finitely
many Fourier coefficients, and proves embedding compatibility and computability of the
complexity bound.
-/

import P.AdditionalResults.C.ConeMembershipFromHomogeneousEquations
import P.AdditionalResults.F.FiniteFourierTestsAndScalarExtension
import P.Periods.T.ThetaConstantFourierExpansion
import P.Periods.F.FormalThetaPrimitiveRootChange
import P.Periods.F.FiniteThetaConstantSystems
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

open Transcendence.K ArithmeticCore.AbelianHeights2 MvPolynomial HeightConstants

private theorem level_ne_zero_of_le {g M : ℕ} (h : reductionConstant g ≤ M) : M ≠ 0 :=
  (lt_of_lt_of_le (by unfold reductionConstant; positivity) h).ne'

private theorem map_aeval_powerSeries {K L σ ι : Type} [CommRing K] [CommRing L] (i : K →+* L)
    (a : ι → MvPowerSeries σ K) (H : MvPolynomial ι K) :
    aeval (fun c => MvPowerSeries.map i (a c)) (MvPolynomial.map i H) = MvPowerSeries.map i (aeval a H) := by
  induction H using MvPolynomial.induction_on with
  | C x => simp [MvPowerSeries.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p c hp => simp only [map_mul, hp, map_X, aeval_X]

theorem thetaCone_iff_homogeneous_vanishing : ThetaLocusHomogeneousCriterion := by
  intro g M hL h₄ p
  refine ⟨fun hp => ⟨?_, fun G _ h => h p hp⟩, fun ⟨⟨χ, hχ, h₀⟩, h⟩ => ?_⟩
  · obtain ⟨τ, hτ, c, c₀, rfl⟩ := hp
    obtain ⟨χ, hχ, h₀⟩ := exists_nonvanishing_quarter_cover theta_first_jet_translation_law exists_nonzero_theta_level_two (level_ne_zero_of_le hL) h₄ hτ
    refine ⟨χ, hχ, fun b => mul_ne_zero c₀ ?_⟩
    rw [theta_constant_eq_phase_mul_char hτ.1]
    exact mul_ne_zero (PiIExponential.ex_ne_zero _) (h₀ b)
  · obtain ⟨S, _, X, o, -, -, cone, hConeSpec, proper, -⟩ := exists_theta_constant_system hL h₄
    rw [← cone] at h ⊢
    exact X.mem_cone_of_homogeneous_relations hConeSpec (proper χ hχ) h₀ h

theorem vanishing_iff_jet_coeffs_zero : ThetaRelationCoefficientCriterion := by
  intro g M hL h₄ k G hG
  obtain ⟨S, _, X, o, dom, ne, cone, -, -, value, lin⟩ := exists_theta_constant_system hL h₄
  rw [← cone]
  refine X.vanishes_on_cone_iff_low_coeffs_eq_zero ne (o := o) (fun b => ?_)
    (fun s b => (lin s b).imp fun _ => Exists.imp fun _ h ξ _ => h ξ) hG
  simp only [dom, value]
  exact hasFourierExpansion_thetaConstant (level_ne_zero_of_le hL) b

theorem theta_locus_embedding_compatibility : ThetaLocusEmbeddingCompatibility := by
  rintro g M hL h₄ K _ i s ⟨ζ, hζ⟩
  have hM := level_ne_zero_of_le hL
  have := NeZero.mk (pow_ne_zero 2 hM)
  have prim := isPrimitiveRoot_level_sq_exp hM
  obtain ⟨n, -, hn⟩ := (hζ.map_of_injective i.injective).eq_pow_of_pow_eq_one prim.pow_eq_one
  rw [← map_pow] at hn
  obtain ⟨σ, ε, hε, hTwistSpec, twist⟩ := formal_theta_change_primitive_root hM h₄ prim
    (((hn ▸ prim).of_map_of_injective i.injective).map_of_injective s.injective)
  have ε₀ : ∀ c, ε c ≠ 0 := fun c e => by simpa [e, hM] using hε c
  refine ⟨σ, ε, hε, fun y hy => ⟨fun c => (ε (σ.symm c))⁻¹ * s (y (σ.symm c)), ?_, fun c => by simp [ε₀]⟩⟩
  obtain ⟨⟨χ, hχ, h₀⟩, -⟩ := (thetaCone_iff_homogeneous_vanishing g M hL h₄ _).1 hy
  refine (thetaCone_iff_homogeneous_vanishing g M hL h₄ _).2 ⟨⟨σ ∘ χ, hTwistSpec χ hχ, fun c => by simpa [ε₀] using h₀ c⟩, fun G hG h => ?_⟩
  have hom : (aeval (fun c => (C (ε (σ.symm c))⁻¹ * X (σ.symm c) : MvPolynomial _ ℂ)) G).IsHomogeneous
      (algebraic_dependence_degree (thetaLocusComplexityBound g M)) := by
    simpa using hG.aeval _ fun c => isHomogeneous_C_mul_X (ε (σ.symm c))⁻¹ (σ.symm c)
  have key := eval_eq_zero_of_truncation_base_change s (a := formalThetaConstant M (ζ ^ n)) (y := y)
    (n := thetaLocusComplexityBound g M ^ 3 * algebraic_dependence_degree (thetaLocusComplexityBound g M)) (fun H hH hd => ?_) hom fun d hd => ?_
  · rw [← key, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe, ← AlgHom.comp_apply,
      comp_aeval]
    simp
  · have e := (vanishing_iff_jet_coeffs_zero g M hL h₄ _ _ (hH.map i)).2 (fun d h' => by
      rw [← hn, ← funext (map_formal_theta_series i _), map_aeval_powerSeries, MvPowerSeries.coeff_map, hd d h', map_zero]) _ hy
    rw [eval_map, ← eval₂_comp] at e
    exact (map_eq_zero i).1 e
  · rw [← (vanishing_iff_jet_coeffs_zero g M hL h₄ _ _ hG).1 h d hd, ← AlgHom.comp_apply, comp_aeval]
    congr 3
    funext c
    rw [map_mul, aeval_C, aeval_X, map_formal_theta_series, twist, MvPowerSeries.algebraMap_apply, ← mul_assoc, ← map_mul]
    simp [ε₀]

private theorem computable_theta_complexity_comp {α : Type} [Primcodable α] {g M : α → ℕ} (hg : Computable g)
    (hM : Computable M) : Computable fun x => thetaLocusComplexityBound (g x) (M x) := by
  unfold thetaLocusComplexityBound
  fun_prop

theorem computable_theta_locus_complexity : Computable₂ thetaLocusComplexityBound :=
  computable_theta_complexity_comp Computable.fst Computable.snd

end PeriodLatticeRealization
