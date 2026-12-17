/- Reading edition
Chooses coordinates inverting injective linear maps with norm control and bounds vectors
by their image under derivatives with large determinant using Cauchy estimates.
-/

import P.PureShimura.H.HolomorphicMatrixFamilyBounds
import P.PureShimura.A.ArithmeticAutomorphismsOfDomain
import P.PureShimura.W.WronskianJacobianDeterminants

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura2.GeometricPointStabilizers.bigN
open Matrix Complex Metric Filter Topology PureShimura2.L PureShimura2.Z.Lattice5
open PureShimura2.EntrywiseAnalyticAt (hasFamilySizeWithAdvice)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
variable {D : Datum2}

theorem exists_coords_with_norm_bound {M κ : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Fintype κ] (S : Submodule ℂ M) {e : ℕ}
    (h : Module.finrank ℂ S = e) (Λ : M →ₗ[ℂ] κ → ℂ) (inj : ∀ ξ ∈ S, Λ ξ = 0 → ξ = 0) :
    ∃ I : Fin e → κ, ∀ τ, ∃ ξ ∈ S, Λ ξ ∘ I = τ ∧ ‖Λ ξ‖ ≤ e * ‖τ‖ := by
  let b := (Module.finBasisOfFinrankEq ℂ S h).equivFun.symm
  have k : ∀ v, LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap) *ᵥ v = Λ (b v) := fun v => LinearMap.toMatrix'_mulVec _ v
  obtain ⟨I, hI⟩ := exists_row_restriction_with_norm_bound (LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap)) fun v z =>
    b.map_eq_zero_iff.1 (Subtype.ext (inj _ (b v).2 ((k v).symm.trans z)))
  refine ⟨I, fun τ => ?_⟩
  obtain ⟨v, a⟩ := hI τ
  rw [k] at a
  exact ⟨_, (b v).2, a⟩

theorem exists_theta_chart (c : ThetaCoordinateChange D) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : Vec2 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ) (ε K : ℝ), 0 < ε ∧ 0 < K ∧
    DifferentiableOn ℂ Φ (ball (toFun2 1) ε) ∧ (∀ h ∈ ball (toFun2 1) ε, ‖Φ h - c.cd D.y₀‖ ≤ K * ‖h - toFun2 1‖) ∧
    (∀ Z, fderiv ℂ Φ (toFun2 1) (toFun2 (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, hasFamilySizeWithAdvice D h → toFun2 (h.map ofReal) ∈ ball (toFun2 1) ε → c.pt (Φ (toFun2 (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := EntrywiseAnalyticAt.P.base_point_mem_domain (D := D)
  obtain ⟨F, hFSpec, hFProp⟩ := FunctionalTranscendence.BoundedDomainChart.left c
  obtain ⟨Φ, hPhiAnalytic, hPhiSpec, k⟩ := hbMem D _ m0 _ m0
  replace hPhiAnalytic : AnalyticAt ℂ Φ (toFun2 1) := hPhiAnalytic
  have hEventually : ∀ᶠ g in 𝓝 (toFun2 (1 : SquareMatrix D.n ℂ)), N.isAutomorphismMatrix D g → ∃ y ∈ Set.univ, N.movesTo D g D.y₀ y ∧ D.co D.y₀ y = Φ g := k _ univ_mem
  have hFPhiEq : ∀ᶠ g in 𝓝 (toFun2 (1 : SquareMatrix D.n ℂ)), ∀ h, hasFamilySizeWithAdvice D h → toFun2 (h.map ofReal) = g → F (Φ g) = c.cd (h *ᵥ D.y₀) := hEventually.mono fun g a h r e => by
    subst e
    obtain ⟨y, -, hyMem, hyEq⟩ := a (map_ofReal r.1)
    rw [← hyEq, EntrywiseAnalyticAt.Y.eq_mulVec_of_movesTo_real hyMem]
    exact hFProp _ (r.2 _ m0)
  have a2 : AnalyticAt ℂ (fun g => F (Φ g)) (toFun2 1) := (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends F _).comp hPhiAnalytic
  have e1 : F (Φ (toFun2 1)) = c.cd D.y₀ := (hFPhiEq.self_of_nhds 1 ⟨N.ComplexStructureProjections.one_mem8, fun y hy => by rwa [one_mulVec]⟩
    (congrArg toFun2 (Matrix.map_one _ ofReal_zero ofReal_one))).trans (by rw [one_mulVec])
  obtain ⟨K, K0, hK⟩ := Asymptotics.isBigO_iff'.1 a2.differentiableAt.isBigO_sub
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (a2.eventually_analyticAt.and (hK.and hFPhiEq))
  refine ⟨fun g => F (Φ g), F ∘ₗ (D.pm D.y₀).mulVecLin, ε, K, ε0, K0, fun g hg => (hε g hg).1.differentiableAt.differentiableWithinAt,
    fun g hg => e1 ▸ (hε g hg).2.1, fun Z => ⟨?_, ?_⟩, fun h r hg => ?_⟩
  · have := ((LinearMap.toContinuousLinearMap F).hasFDerivAt.comp (toFun2 1) hPhiAnalytic.differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (· (toFun2 (ad D.L ℂ Z))) this).trans (congrArg F (hPhiSpec Z rfl))
  · obtain ⟨w, hw⟩ := FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top c cayley_param_bijection lie_domain_chart_structure Z
    show c.B *ᵥ F (D.pm D.y₀ *ᵥ Z) = _
    rw [← hw, hFSpec]
  · exact (congrArg c.pt ((hε _ hg).2.2 h r rfl)).trans (c.bij.2 _ (r.2 _ m0)).2.1

theorem composeLeft {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {n : ℕ} {δ K L ε r W : ℝ} {H A : E → SquareMatrix n ℂ} (h : StructuralData δ K H 1 A) (δ0 : 0 < δ) {Φ : (Fin n → Fin n → ℂ) → F} {v : F}
    (ε0 : 0 < ε) (hLPos10 : 0 < L) (d : DifferentiableOn ℂ Φ (ball (toFun2 1) ε)) (l : ∀ g ∈ ball (toFun2 1) ε, ‖Φ g - v‖ ≤ L * ‖g - toFun2 1‖)
    {U : F → G} (hrZeroCond : 0 < r) (u : DifferentiableOn ℂ U (ball v r)) (generatedLieSubmodule : 0 < W) (hWidthBound : δ⁻¹ ≤ W) (periodVector3 : 2 * K / δ * ε⁻¹ ≤ W)
    (cube_apply_eq_zero : L * (2 * K / δ) * r⁻¹ ≤ W) : (∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ toFun2 (H z) ∈ ball (toFun2 1) ε ∧ Φ (toFun2 (H z)) ∈ ball v r) ∧
      DifferentiableOn ℂ (fun z => U (Φ (toFun2 (H z)))) (ball 0 W⁻¹) ∧
        ∀ w, fderiv ℂ (fun z => U (Φ (toFun2 (H z)))) 0 w = fderiv ℂ U v (fderiv ℂ Φ (toFun2 1) (toFun2 (A w))) := by
  obtain ⟨f1, f2, hDelta0⟩ := h.coordinateTransformDerivatives δ0
  have s : ∀ {z : E} {k e : ℝ}, z ∈ ball (0 : E) W⁻¹ → 0 < e → k * e⁻¹ ≤ W → k * ‖z‖ < e := fun {z k e} hz e0 a => by
    rw [mul_inv_le_iff₀ e0] at a
    rw [mem_ball_zero_iff, ← mul_one W⁻¹, lt_inv_mul_iff₀ generatedLieSubmodule] at hz
    exact (mul_le_mul_of_nonneg_right a (norm_nonneg z)).trans_lt (by rw [mul_right_comm]; exact mul_lt_of_lt_one_left e0 hz)
  have m : ∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ toFun2 (H z) ∈ ball (toFun2 1) ε ∧ Φ (toFun2 (H z)) ∈ ball v r := fun z hz => by
    have a1 : ‖z‖ < δ := (one_mul _).symm.trans_lt (s hz δ0 (by rwa [one_mul]))
    have a2 := f2 z (mem_ball_zero_iff.2 a1)
    have a3 := mem_ball_iff_norm.2 (a2.trans_lt (s hz ε0 periodVector3))
    exact ⟨a1, a3, mem_ball_iff_norm.2 (((l _ a3).trans (mul_le_mul_of_nonneg_left a2 hLPos10.le)).trans_lt
      ((mul_assoc _ _ _).symm.trans_lt (s hz hrZeroCond cube_apply_eq_zero)))⟩
  refine ⟨m, u.comp (d.comp (f1.mono fun z hz => mem_ball_zero_iff.2 (m z hz).1) fun z hz => (m z hz).2.1) fun z hz => (m z hz).2.2,
    fun w => ?_⟩
  have e1 : toFun2 1 = toFun2 (H 0) := by rw [h.zero]
  have e2 : v = Φ (toFun2 (H 0)) := by
    have := l _ (mem_ball_self ε0)
    rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
    rw [← e1, this]
  have d1 := (f1.differentiableAt (ball_mem_nhds _ δ0)).hasFDerivAt
  have d2 := (d.differentiableAt (ball_mem_nhds _ ε0)).hasFDerivAt
  have d3 := (u.differentiableAt (ball_mem_nhds _ hrZeroCond)).hasFDerivAt
  rw [← hDelta0]
  generalize fderiv ℂ U v = U' at d3 ⊢
  generalize fderiv ℂ Φ (toFun2 1) = Φ' at d2 ⊢
  rw [e1] at d2
  rw [e2] at d3
  exact congrArg (· w) (HasFDerivAt.comp (f := fun z => Φ (toFun2 (H z))) 0 d3 (HasFDerivAt.comp (f := fun z => toFun2 (H z)) 0 d2 d1)).fderiv

theorem norm_le_of_det_fderiv_bound {N : ℕ} {U : (Fin N → ℂ) → Fin N → ℂ} {v : Fin N → ℂ} {E : ℝ} (hKPow : 1 ≤ E) (u : DifferentiableOn ℂ U (ball v E⁻¹))
    (b : ∀ z ∈ ball v E⁻¹, ‖U z‖ ≤ 3) (d : E⁻¹ ≤ ‖(fderiv ℂ U v).det‖) (w : Fin N → ℂ) :
    ‖w‖ ≤ E * (N * (N.factorial * (6 * E) ^ N) * ‖fderiv ℂ U v w‖) := by
  have hEPos : 0 < E := one_pos.trans_le hKPow
  have s := norm_fderiv_le (inv_pos.2 hEPos) u b
  have k := norm_det_mul_le (M := LinearMap.toMatrix' (fderiv ℂ U v).toLinearMap) (x := 6 * E) (by linarith) (fun i j =>
    (norm_le_pi_norm (fderiv ℂ U v (Pi.single j 1)) i).trans (((fderiv ℂ U v).le_opNorm _).trans (by
      rw [Pi.norm_single, norm_one, mul_one]; exact s.trans_eq (by rw [div_inv_eq_mul]; norm_num)))) w
  rw [LinearMap.det_toMatrix', LinearMap.toMatrix'_mulVec, Fintype.card_fin] at k
  rw [← inv_mul_le_iff₀ hEPos]
  exact (mul_le_mul_of_nonneg_right d (norm_nonneg w)).trans k

end PureShimura2.GeometricPointStabilizers.bigN
