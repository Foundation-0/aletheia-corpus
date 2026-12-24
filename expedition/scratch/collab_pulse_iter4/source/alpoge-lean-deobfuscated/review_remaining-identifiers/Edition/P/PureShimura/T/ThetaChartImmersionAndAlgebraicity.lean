/- Reading edition
Proves that coordinate normalization preserves an injective derivative under a scaling
hypothesis and combines chart and rank estimates to establish algebraicity and dimension
of saturated Lie domains.
-/

import P.PureShimura.T.ThetaChartAlgebraicityCriterion
import P.PureShimura.A.ArithmeticActionsOnLieDomains
import P.PureShimura.A.ArithmeticQuotientAxiomChain

set_option autoImplicit false
noncomputable section
namespace PureShimura2
open Matrix Complex MvPolynomial
open Siegel2 (NonzeroScalarProportional EventuallyOnPositiveMultiples HasTranscendenceDegreeAtMost partitionEntropy ex)
namespace PrimeFiltrationFamily
open Siegel2.F

theorem exists_normalized_chart_immersion {m : ℕ} {κ : Type} [Fintype κ] {g : (Fin m → ℂ) → κ → ℂ} {r : ℝ} (hRPos9 : 0 < r) {c₀ : κ}
    (d : DifferentiableOn ℂ g (Metric.ball 0 r)) (h0 : g 0 c₀ ≠ 0)
    (i : Function.Injective (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) 0)) :
    ∃ r' ≤ r, 0 < r' ∧ (∀ w ∈ Metric.ball 0 r', g w c₀ ≠ 0) ∧
      DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 r') ∧
      Function.Injective (fderiv ℂ (fun w c => g w c / g w c₀) 0) := by
  have d0 := d.differentiableAt (Metric.ball_mem_nhds 0 hRPos9)
  have hDiffCoord := differentiableAt_pi.1 d0 c₀
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (hDiffCoord.continuousAt.eventually_ne h0)
  have nz : ∀ w ∈ Metric.ball (0 : Fin m → ℂ) (min r ε), g w c₀ ≠ 0 := fun w h =>
    he w (Metric.ball_subset_ball (min_le_right _ _) h)
  have d1 := differentiableOn_pi.1 (d.mono (Metric.ball_subset_ball (min_le_left r ε)))
  have d2 : DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 (min r ε)) :=
    differentiableOn_pi.2 fun c => ((d1 c).mul ((d1 c₀).inv nz)).congr fun _ _ => div_eq_mul_inv _ _
  have nb := Metric.ball_mem_nhds (0 : Fin m → ℂ) (lt_min hRPos9 e0)
  refine ⟨_, min_le_left _ _, lt_min hRPos9 e0, nz, d2, (injective_iff_map_eq_zero _).2 fun v hWitness => ?_⟩
  have e1 := ((hDiffCoord.hasFDerivAt.smul (d2.differentiableAt nb).hasFDerivAt).congr_of_eventuallyEq (f₁ := g)
    (Filter.mem_of_superset nb fun w h => funext fun c => (mul_div_cancel₀ _ (nz w h)).symm)).fderiv
  let τ : (Fin (m + 1) → ℂ) →L[ℂ] Fin m → ℂ := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
  have e2 : HasFDerivAt (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) _ 0 :=
    ((hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin (m + 1)) (0 : Fin (m + 1) → ℂ)).const_add (1 : ℂ)).smul
      (HasFDerivAt.comp (g := g) 0 d0.hasFDerivAt τ.hasFDerivAt)
  rw [e2.fderiv] at i
  have z := (injective_iff_map_eq_zero _).1 i (Fin.cons (-(fderiv ℂ (fun w => g w c₀) 0 v / g 0 c₀)) v) (by
    have t : ∀ a : ℂ, τ (Fin.cons a v) = v := fun a => rfl
    funext c
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, t, e1]
    simp [hWitness, show Fin.tail (0 : Fin (m + 1) → ℂ) = 0 from rfl]
    field_simp
    ring)
  exact funext fun j => congrFun z j.succ

theorem curve_valuation_ratio_cases (fill : Siegel2.AlgebraicLocusFromLocalCharts) (hCover35 : Siegel2.DominatesNineAckIterates) (k1_2 : AdjointPairs) (k2 : OperatorAnticommutators) (tensor2 : ModelDimensionFormula) (lv : F.CanonicalHeights2) (overflow_le_bucket_capacity : F.SpecialLieStructure) (energyBounds : F.SubvarietyBasicProperties) (map_arithmeticAction2 : F.LieDomainTransportByIsomorphism)
    (fieldInput2 : F.LocalFinitenessAndTranslateLifting) (ch : HasLocalProductExpansion.PeriodCoordinateTopology) (ho : HasLocalProductExpansion.HolomorphicFunctionAxioms) (hEmbedding5 : HasLocalProductExpansion.LocalWeakSpecialCharts) (lo : HasLocalProductExpansion.LocalLogApproximationAndSeparation) (rk : F.ThetaQuotientDependence) : ThetaAlgebraicityFromTorsion := by
  intro D M κ _ θ 𝒯 m0 hSetup b U y o
  have hForallGamma : ∀ γ ∈ D.level2 M, IsAut2 D.L D.y₀ γ := fun γ h => (((lv D M).1 γ).1 h).1
  have sub : orbitSet (D.level2 M) (D.subspaceSlice U y) ⊆ D.X := by rintro _ ⟨γ, h, x, hx, rfl⟩; exact arithmetic_action_mem_domain (hForallGamma γ h) hx.1
  have pa : ∀ γ ∈ D.level2 M, ∀ x ∈ D.X, NonzeroScalarProportional (θ x) (θ (act2 γ x)) := fun γ h x hx =>
    (b.sep x hx _ (arithmetic_action_mem_domain (hForallGamma γ h) hx)).2 ⟨γ, h, rfl⟩
  have st : ∀ γ ∈ D.level2 M, ∀ x ∈ orbitSet (D.level2 M) (D.subspaceSlice U y), act2 γ x ∈ orbitSet (D.level2 M) (D.subspaceSlice U y) := by
    rintro γ h _ ⟨δ, h', x, hx, rfl⟩
    exact ⟨γ * δ, mul_mem h h', x, hx, (arithmeticAction_mul_apply _ _ _).symm⟩
  have hOrbitProjEq : ∀ c₀, ∀ z ∈ orbitSet (D.level2 M) (D.subspaceSlice U y), θ z c₀ ≠ 0 → ∃ x ∈ D.subspaceSlice U y, θ x c₀ ≠ 0 ∧ embed2 θ c₀ z = embed2 θ c₀ x := by
    rintro c₀ _ ⟨γ, h, x, hx, rfl⟩ z0
    obtain ⟨s, s0, e⟩ := pa γ h x hx.1
    exact ⟨x, hx, fun h => z0 (by rw [e, Pi.smul_apply, h, smul_zero]), funext fun c => by
      rw [embed2, e]; exact mul_div_mul_left _ _ s0⟩
  obtain ⟨k, -, hFullProp⟩ := b.full
  have hCoordFormProp : ∀ f ∈ coordForm θ, D.IsHolomorphicAtIdentity f ∧ ((∀ x ∈ D.subspaceSlice U y, f x = 0) → ∀ x ∈ orbitSet (D.level2 M) (D.subspaceSlice U y), f x = 0) := by
    rintro _ ⟨j, P, hP, -, rfl⟩
    refine ⟨((hFullProp j _).2 ⟨P, hP, fun _ _ => rfl⟩).1.1, ?_⟩
    rintro h _ ⟨γ, a, x, hx, rfl⟩
    obtain ⟨s, -, e⟩ := pa γ a x hx.1
    change eval _ P = 0
    rw [e, eval_smul_of_isHomogeneous6 hP]; exact mul_eq_zero_of_right _ (h x hx)
  refine level_locus_subvariety_and_dim fill hCover35 k1_2 k2 tensor2 b.model sub ⟨y, subset_arithmetic_saturation _ _ (mem_own_lie_domain o.1)⟩
    (fun f a f' a' h => ((overflow_le_bucket_capacity D U y o).2.2.2.2.2.2.2.1 f f' (hCoordFormProp f a).1 (hCoordFormProp f' a').1 fun x hx =>
      h x (subset_arithmetic_saturation _ _ hx)).imp (hCoordFormProp f a).2 (hCoordFormProp f' a').2) (fun z hz x hx p => ?_) (fun c₀ q => ?_)
    (fun c₀ T hT x hx h => ?_) ?_
  · obtain ⟨δ, h, rfl⟩ := (b.sep z (sub hz) x hx).1 p
    exact st δ h z hz
  · obtain ⟨R, a, h⟩ := rk D M κ θ 𝒯 m0 hSetup b U y c₀ o q
    refine ⟨R, a, mem_chart_vanishing_ideal_iff.2 fun z hz z0 => ?_⟩
    obtain ⟨x, hx, x0, e⟩ := hOrbitProjEq c₀ z hz z0
    rw [e]; exact h x hx x0
  · have p0 := norm_pos_iff.2 h
    obtain ⟨K, kX, hKCompact, hK⟩ := lo D M κ θ 𝒯 m0 hSetup b (‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1)) (by positivity)
    have hRatioMulLt : ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) * ‖x‖ ^ T.card < ‖∏ i ∈ T, x i‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one _) p0
    generalize ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) = ε at hK hRatioMulLt
    have sc : IsCompact (K ∩ orbitSet (D.level2 M) (D.subspaceSlice U y)) := by
      have := hKCompact.inter_right ((((fieldInput2 D U y o).1 K kX hKCompact).subset
        (Set.sep_subset _ fun Z => ∃ γ ∈ D.level2 M, Z = act2 γ '' D.subspaceSlice U y)).isClosed_sUnion (by
          rintro _ ⟨-, γ, a, rfl⟩
          rw [(translateWitt lv map_arithmeticAction2 (hForallGamma γ a) o).2.1]; exact isClosed_lie_domain (ch D).2.2.1))
      convert this using 1
      refine Set.ext fun v => and_congr_right fun hWitness => ⟨?_, ?_⟩
      · rintro ⟨γ, a, w, hw, rfl⟩
        exact ⟨_, ⟨⟨⟨γ, hForallGamma γ a, rfl⟩, _, ⟨w, hw, rfl⟩, hWitness⟩, γ, a, rfl⟩, w, hw, rfl⟩
      · rintro ⟨_, ⟨-, γ, a, rfl⟩, w, hw, rfl⟩
        exact ⟨γ, a, w, hw, rfl⟩
    have := isCompact_iff_compactSpace.1 sc
    have hThetaCont : ∀ c, Continuous fun p : ↥(K ∩ orbitSet (D.level2 M) (D.subspaceSlice U y)) × (κ → ℂ) => θ p.1 c := fun c =>
      (((ho D).2.1 _ (b.holomorphic c).1).1.mono fun v hWitness => kX hWitness.1).restrict.comp continuous_fst
    have hClosedImage := isClosedMap_snd_of_compactSpace _
      (isClosed_eq (continuous_pi hThetaCont) ((hThetaCont c₀).smul continuous_snd))
    have op : IsOpen {z : κ → ℂ | ε * ‖z‖ ^ T.card < ‖∏ i ∈ T, z i‖} := isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨⟨v, _⟩, e, rfl⟩ := closure_minimal (by
      rintro _ ⟨h1, z, ⟨hz, z0⟩, rfl⟩
      have hThetaEqSmul : θ z = θ z c₀ • embed2 θ c₀ z := funext fun c => (mul_div_cancel₀ _ z0).symm
      obtain ⟨δ, a, v, hWitness, rfl⟩ := hK T hT z (sub hz) (by
        have pr : ∏ i ∈ T, θ z i = θ z c₀ ^ T.card * ∏ i ∈ T, embed2 θ c₀ z i := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => congrFun hThetaEqSmul i
        rw [pr, congrArg norm hThetaEqSmul, norm_smul, mul_pow, norm_mul, norm_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity))
      obtain ⟨s, s0, e⟩ := pa δ a v (kX hWitness)
      have := st _ (inv_mem a) _ hz
      rw [← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply] at this
      refine ⟨(⟨v, hWitness, this⟩, embed2 θ c₀ (act2 δ v)), smul_right_injective _ s0 ?_, rfl⟩
      change s • θ v = s • θ v c₀ • embed2 θ c₀ (act2 δ v)
      rw [smul_smul, ← e]
      exact hThetaEqSmul.trans (congrArg (· • embed2 θ c₀ (act2 δ v)) (congrFun e c₀))) hClosedImage (op.inter_closure ⟨hRatioMulLt, hx⟩)
    have e' : θ v = θ v c₀ • _ := e
    have v0 : θ v c₀ ≠ 0 := fun z => b.model.ne v (kX v.2.1) (by rw [e', z, zero_smul])
    exact ⟨v, ⟨v.2.2, v0⟩, funext fun c => by rw [embed2, congrFun e' c]; exact mul_div_cancel_left₀ _ v0⟩
  · rintro c₀ _ ⟨z, ⟨hz, z0⟩, rfl⟩
    obtain ⟨x, hx, x0, e⟩ := hOrbitProjEq c₀ z hz z0
    obtain ⟨o', em⟩ := (energyBounds D U y o).1 x hx
    obtain ⟨r, Φ, hRPos9, p0, mem, hPhiProp, inj⟩ := hEmbedding5 D M κ θ 𝒯 m0 hSetup b U x o'
    rw [lie_domain_eq_of_admissible hx.2] at mem
    rw [← p0] at e x0
    rw [← em]
    obtain ⟨r', le, p, nz, d, i⟩ := exists_normalized_chart_immersion (g := fun w => θ (Φ w)) hRPos9
      (differentiableOn_pi.2 fun c => hPhiProp _ (b.holomorphic c).1) x0 (inj 1 one_ne_zero)
    exact ⟨_, r', p, e.symm, d, i, fun w h =>
      ⟨Φ w, ⟨subset_arithmetic_saturation _ _ (mem w (Metric.ball_subset_ball le h)), nz w h⟩, rfl⟩⟩
end PrimeFiltrationFamily

end PureShimura2
