/- Reading edition
Expresses directional derivatives through holomorphic chart coordinates, tracks how
arithmetic group elements transform them via a Jacobian determinant, and concludes that
Wronskian determinants of automorphic sections are again automorphic of raised weight.
-/

import Mathlib
import P.PureShimura.M.ModularJetAlgebraStatementFramework
import P.PureShimura.W.WronskianJacobianDeterminants
import P.PureShimura.C.CayleyParametrizationOfDomain
import P.PureShimura.C.CayleyChartComplexProjectors
import P.PureShimura.S.Sl2FrameCoordinatesAndEigenvalues
import P.MixedShimura.A.AlgebraicGermAndMatrixSpanReductions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.Auxiliary56
open Matrix MvPolynomial Filter Topology

section Derivation2
variable {D : Datum2}

theorem invFunOn_chart_line (ch : FunctionalTranscendence.ThetaCoordinateChange D) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) {w : Fin ch.N → ℂ} {s : ℂ} (h : ch.cd y + s • w ∈ ch.Ω) :
    Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) = ch.pt (ch.cd y + s • w) := by
  have e : D.co D.y₀ y + s • (ch.B *ᵥ w) = D.co D.y₀ (ch.pt (ch.cd y + s • w)) := by
    rw [FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec ch h, mulVec_add, mulVec_smul, (ch.bij.2 y hy).2.2]
  have hx := Function.invFunOn_pos (f := D.co D.y₀) (s := D.X) ⟨_, (ch.bij.1 _ h).1, e.symm⟩
  set x := Function.invFunOn (D.co D.y₀) D.X (D.co D.y₀ y + s • (ch.B *ᵥ w)) with hxDef
  have h1 : ch.B *ᵥ ch.cd x = ch.B *ᵥ (ch.cd y + s • w) := by
    rw [(ch.bij.2 x hx.1).2.2, hx.2, e, FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec ch h]
  have h2 := ch.op.2.2.2.1 h1
  rw [← (ch.bij.2 x hx.1).2.1, h2]

theorem directional_deriv_eq_chart_line (ch : FunctionalTranscendence.ThetaCoordinateChange D) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) (f : Vec2 D.n ℝ → ℂ) :
    W.directionalDeriv D (ch.B *ᵥ w) f y = deriv (fun s : ℂ => f (ch.pt (ch.cd y + s • w))) 0 := by
  unfold W.directionalDeriv
  apply Filter.EventuallyEq.deriv_eq
  have hc : ContinuousAt (fun s : ℂ => ch.cd y + s • w) 0 := by fun_prop
  have h0 : ch.Ω ∈ 𝓝 ((fun s : ℂ => ch.cd y + s • w) 0) := by
    simpa using ch.op.1.mem_nhds (ch.bij.2 y hy).1
  filter_upwards [hc.preimage_mem_nhds h0] with s hs
  rw [invFunOn_chart_line ch hy hs]

theorem deriv_line_eq_fderiv3 {N : ℕ} {F : (Fin N → ℂ) → ℂ} {u : Fin N → ℂ} (hF : DifferentiableAt ℂ F u) (w : Fin N → ℂ) :
    deriv (fun s : ℂ => F (u + s • w)) 0 = fderiv ℂ F u w := by
  have hl : HasDerivAt (fun s : ℂ => u + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add u
  have hF' : HasFDerivAt F (fderiv ℂ F u) ((fun s : ℂ => u + s • w) 0) := by simpa using hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℂ) hl).deriv

theorem directional_deriv_eq_fderiv_chart (ch : FunctionalTranscendence.ThetaCoordinateChange D) {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (w : Fin ch.N → ℂ) {f : Vec2 D.n ℝ → ℂ}
    (hf : DifferentiableAt ℂ (fun v => f (ch.pt v)) (ch.cd y)) :
    W.directionalDeriv D (ch.B *ᵥ w) f y = fderiv ℂ (fun v => f (ch.pt v)) (ch.cd y) w := by
  rw [directional_deriv_eq_chart_line ch hy]; exact deriv_line_eq_fderiv3 hf w

theorem exists_chart_preimages (ch : FunctionalTranscendence.ThetaCoordinateChange D) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) {β : Fin (W.domainComplexDimension D) → Vec2 D.n ℂ} (hβ : W.ExpansionTermIndex D β) :
    ∃ ω : Fin (W.domainComplexDimension D) → Fin ch.N → ℂ, ∀ a, ch.B *ᵥ ω a = β a :=
  ⟨fun a => (FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top ch hc ce (β a)).choose, fun a => (FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top ch hc ce (β a)).choose_spec.trans (hβ.2 a)⟩

theorem directional_deriv_holomorphic_leibniz (ch : FunctionalTranscendence.ThetaCoordinateChange D) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (analyticity_and_normal_sums : MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums) {β : Fin (W.domainComplexDimension D) → Vec2 D.n ℂ}
    (hβ : W.ExpansionTermIndex D β) (a : Fin (W.domainComplexDimension D)) (f g : Vec2 D.n ℝ → ℂ) (κ : ℂ) (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) :
    D.IsHolomorphicAtIdentity (W.directionalDeriv D (β a) f) ∧ ∀ y ∈ D.X, W.directionalDeriv D (β a) (f * g) y = f y * W.directionalDeriv D (β a) g y + g y * W.directionalDeriv D (β a) f y ∧
      ∀ u, Set.EqOn u (κ • f + g) D.X → W.directionalDeriv D (β a) u y = κ * W.directionalDeriv D (β a) f y + W.directionalDeriv D (β a) g y := by
  obtain ⟨ω, hω⟩ := exists_chart_preimages ch hc ce hβ
  have hfHolo := (FunctionalTranscendence.BoundedDomainChart.holomorphic ch analyticity_and_normal_sums f).1 hf
  have hgHolo := (FunctionalTranscendence.BoundedDomainChart.holomorphic ch analyticity_and_normal_sums g).1 hg
  rw [← hω a]
  refine ⟨(FunctionalTranscendence.BoundedDomainChart.holomorphic ch analyticity_and_normal_sums _).2 ?_, fun y hy => ⟨?_, fun u hu => ?_⟩⟩
  · have e : Set.EqOn (fun v => fderiv ℂ (fun v => f (ch.pt v)) v (ω a))
        (fun v => W.directionalDeriv D (ch.B *ᵥ ω a) f (ch.pt v)) ch.Ω := fun v hWitness => by
      have hv' := ch.bij.1 v hWitness
      dsimp only
      rw [directional_deriv_eq_fderiv_chart ch hv'.1 (ω a) (by rw [hv'.2]; exact (hfHolo v hWitness).differentiableAt), hv'.2]
    exact (analyticOnNhd_congr ch.op.1 e).1
      (fun v m => ((ContinuousLinearMap.apply ℂ ℂ (ω a)).analyticAt _).comp (hfHolo.fderiv v m))
  · have hfy := hfHolo _ (ch.bij.2 y hy).1
    have hgy := hgHolo _ (ch.bij.2 y hy).1
    rw [directional_deriv_eq_fderiv_chart ch hy _ (f := f * g) (hfy.mul hgy).differentiableAt, directional_deriv_eq_fderiv_chart ch hy _ hgy.differentiableAt,
      directional_deriv_eq_fderiv_chart ch hy _ hfy.differentiableAt,
      show (fun v => (f * g) (ch.pt v)) = (fun v => f (ch.pt v)) * (fun v => g (ch.pt v)) from rfl,
      (hfy.differentiableAt.hasFDerivAt.mul hgy.differentiableAt.hasFDerivAt).fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, (ch.bij.2 y hy).2.1]
  · have hfy := hfHolo _ (ch.bij.2 y hy).1
    have hgy := hgHolo _ (ch.bij.2 y hy).1
    have hU : (fun v => u (ch.pt v)) =ᶠ[𝓝 (ch.cd y)] fun v => κ * f (ch.pt v) + g (ch.pt v) := by
      filter_upwards [ch.op.1.mem_nhds (ch.bij.2 y hy).1] with v hWitness
      rw [hu (ch.bij.1 v hWitness).1]; rfl
    have hd := (hfy.differentiableAt.hasFDerivAt.const_mul κ).add hgy.differentiableAt.hasFDerivAt
    have hU' := hd.congr_of_eventuallyEq hU
    rw [directional_deriv_eq_fderiv_chart ch hy _ (f := u) hU'.differentiableAt, hU'.fderiv, directional_deriv_eq_fderiv_chart ch hy _ hfy.differentiableAt,
      directional_deriv_eq_fderiv_chart ch hy _ hgy.differentiableAt]
    simp [smul_eq_mul]

theorem ad_re_im_of_eigen_neg_I {ξ : Vec2 D.n ℂ} (h : D.complexAdjoint D.y₀ *ᵥ ξ = -Complex.I • ξ) :
    ad D.L ℝ D.y₀ *ᵥ FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.realPartLm D.n ξ = FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.imLinearMap D.n ξ ∧ ad D.L ℝ D.y₀ *ᵥ FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.imLinearMap D.n ξ = -FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.realPartLm D.n ξ := by
  have e := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.eq_re_add_I_im2 ξ
  set a := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.realPartLm D.n ξ
  set b := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.imLinearMap D.n ξ
  have h1 : D.complexAdjoint D.y₀ *ᵥ ξ = permutationTags (ad D.L ℝ D.y₀ *ᵥ a) + Complex.I • permutationTags (ad D.L ℝ D.y₀ *ᵥ b) := by
    conv_lhs => rw [e]
    rw [mulVec_add, mulVec_smul, Datum2.complexAdjoint, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ad_ofReal_mulVec_ofReal, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ad_ofReal_mulVec_ofReal]
  have h2 : -Complex.I • ξ = permutationTags b + Complex.I • permutationTags (-a) := by
    conv_lhs => rw [e]
    ext j
    simp only [permutationTags, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, Complex.ofReal_neg]
    linear_combination (-(b j : ℂ)) * Complex.I_mul_I
  rw [h, h2] at h1
  have r1 := congrArg (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.realPartLm D.n) h1
  have r2 := congrArg (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.imLinearMap D.n) h1
  rw [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.re_ofReal_add_I, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.re_ofReal_add_I] at r1
  rw [FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.im_ofReal_add_I, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.im_ofReal_add_I] at r2
  exact ⟨r1.symm, by rw [← r2]⟩

theorem two_chart_dim_le_rank (ch : FunctionalTranscendence.ThetaCoordinateChange D) : 2 * ch.N ≤ (ad D.L ℝ D.y₀).rank := by
  let φ : (Fin ch.N → ℂ) →ₗ[ℝ] Vec2 D.n ℝ := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.realPartLm D.n ∘ₗ (ch.B.mulVecLin.restrictScalars ℝ)
  have hφ : ∀ u, φ u = FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.realPartLm D.n (ch.B *ᵥ u) := fun u => rfl
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [hφ] at hu
    obtain ⟨h1, -⟩ := ad_re_im_of_eigen_neg_I (FunctionalTranscendence.WronskianJacobian.adjoint_mulVec_basis_eq_neg_I ch u)
    rw [hu, mulVec_zero] at h1
    have e := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.eq_re_add_I_im2 (ch.B *ᵥ u)
    rw [hu, ← h1] at e
    apply ch.op.2.2.2.1
    rw [e, mulVec_zero]
    ext j; simp [permutationTags]
  have hle : LinearMap.range φ ≤ LinearMap.range (ad D.L ℝ D.y₀).mulVecLin := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨-, h2⟩ := ad_re_im_of_eigen_neg_I (FunctionalTranscendence.WronskianJacobian.adjoint_mulVec_basis_eq_neg_I ch u)
    exact ⟨-FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.imLinearMap D.n (ch.B *ᵥ u), by rw [Matrix.mulVecLin_apply, mulVec_neg, h2, neg_neg]; rfl⟩
  have := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hinj, finrank_real_of_complex, Module.finrank_fin_fun] at this
  exact this

theorem chart_preimages_linIndep_card (ch : FunctionalTranscendence.ThetaCoordinateChange D) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) {β : Fin (W.domainComplexDimension D) → Vec2 D.n ℂ} (hβ : W.ExpansionTermIndex D β)
    {ω : Fin (W.domainComplexDimension D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) : LinearIndependent ℂ ω ∧ W.domainComplexDimension D = ch.N := by
  have li : LinearIndependent ℂ ω := by
    refine LinearIndependent.of_comp ch.B.mulVecLin ?_
    have : ch.B.mulVecLin ∘ ω = β := funext fun a => hω a
    rw [this]; exact hβ.1
  refine ⟨li, le_antisymm ?_ ?_⟩
  · simpa using li.fintype_card_le_finrank
  · have := two_chart_dim_le_rank ch
    change ch.N ≤ (ad D.L ℝ D.y₀).rank / 2
    omega

theorem det_cons_transform {m N : ℕ} (x x' t : Fin (m + 1) → ℂ) (l l' : Fin (m + 1) → (Fin N → ℂ) →L[ℂ] ℂ)
    (ω : Fin m → Fin N → ℂ) (C : Matrix (Fin m) (Fin m) ℂ) (μ : (Fin N → ℂ) →L[ℂ] ℂ)
    (A : (Fin N → ℂ) →L[ℂ] (Fin N → ℂ)) (hx : ∀ r, x' r = t r * x r)
    (hl : ∀ r u, l' r (A u) = t r * (l r u + x r * μ u)) (hC : ∀ a, A (∑ b, C b a • ω b) = ω a) :
    (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det =
      (∏ r, t r) * (of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det * C.det := by
  have key : (of fun r => Fin.cons (x' r) fun a => l' r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) =
      diagonal t * ((of fun r => Fin.cons (x r) fun a => l r (ω a) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) *
        FunctionalTranscendence.WronskianJacobian.matrixBlock 1 (fun q => ∑ b, μ (ω b) * C b q) C) := by
    ext r j
    rw [diagonal_mul, mul_apply, Fin.sum_univ_succ]
    refine Fin.cases ?_ (fun q => ?_) j
    · simp [FunctionalTranscendence.WronskianJacobian.matrixBlock, hx]
    · simp only [FunctionalTranscendence.WronskianJacobian.matrixBlock, of_apply, Fin.cons_zero, Fin.cons_succ]
      rw [← hC q, hl]
      simp only [map_sum, map_smul, smul_eq_mul, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by ring
  rw [key, det_mul, det_mul, det_diagonal, FunctionalTranscendence.WronskianJacobian.det_matrixBlock, one_mul]
  ring

theorem castIntegralMatrix_eq_map (γ : IntGL D.n) : HermitianTransfer.B.hgZero2 ℂ γ = γ.1.map (Int.cast : ℤ → ℂ) := rfl

theorem analyticAt_factor_chart (ch : FunctionalTranscendence.ThetaCoordinateChange D) (γ : IntGL D.n) {v : Fin ch.N → ℂ} (h : v ∈ ch.Ω) :
    AnalyticAt ℂ (fun v => D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt v)) v := by
  have a : FunctionalTranscendence.MatrixAnalyticity.AnalyticMatrixAt ℂ (fun v => ad D.L ℂ (ch.B *ᵥ v)) v := .ad D.L (FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends ch.B.mulVecLin v)
  refine (((((FunctionalTranscendence.MatrixAnalyticity.AnalyticMatrixAt.const (D.bracket2 D.y₀ * HermitianTransfer.B.hgZero2 ℂ γ)).mul (((FunctionalTranscendence.MatrixAnalyticity.AnalyticMatrixAt.const 1).add a).add
    (a.exists_lattice_matrix_factorization.smul (2 : ℂ)⁻¹))).mul (.const (D.bracket2 D.y₀))).add (.const (1 - D.bracket2 D.y₀))).det.congr
      ((ch.op.1.eventually_mem h).mono fun x hx => ?_))
  beta_reduce
  rw [Datum2.idx5, FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec ch hx, Datum2.e2]

theorem nat_mul_pow_pred_eq {J : ℂ} (hIndexJ : J ≠ 0) (m : ℕ) : (m : ℂ) * J ^ (m - 1) = J ^ m * ((m : ℂ) / J) := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.add_sub_cancel, pow_succ]; field_simp

theorem fderiv_automorphy_chain (ch : FunctionalTranscendence.ThetaCoordinateChange D) {γ : IntGL D.n} (g : IsAut2 D.L D.y₀ γ) {v : Fin ch.N → ℂ} (hWitness : v ∈ ch.Ω)
    {G : (Fin ch.N → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G ch.Ω) (m : ℕ)
    (hTransform19 : ∀ u ∈ ch.Ω, G (ch.cd (act2 γ (ch.pt u))) = D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt u) ^ m * G u) (u : Fin ch.N → ℂ) :
    fderiv ℂ G (ch.cd (act2 γ (ch.pt v))) (fderiv ℂ (fun v => ch.cd (act2 γ (ch.pt v))) v u) =
      D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt v) ^ m * fderiv ℂ G v u +
        G v * ((m : ℂ) * D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt v) ^ (m - 1)) * fderiv ℂ (fun v => D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt v)) v u := by
  have m1 := (ch.bij.2 _ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms g (ch.bij.1 v hWitness).1)).1
  have hIndexJ := analyticAt_factor_chart ch γ hWitness
  have e := (HasFDerivAt.comp (g := G) (f := fun v => ch.cd (act2 γ (ch.pt v))) v
    (hG _ m1).differentiableAt.hasFDerivAt (ch.holomorphic γ g v hWitness).differentiableAt.hasFDerivAt).unique
      (((hIndexJ.differentiableAt.hasFDerivAt.pow m).mul (hG v hWitness).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
        ((ch.op.1.eventually_mem hWitness).mono fun x hx => hTransform19 x hx))
  have := congrArg (· u) e
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.smul_apply,
    smul_eq_mul, nsmul_eq_mul] at this
  rw [this]; ring

theorem exists_jacobian_matrix_det_eq_factor (ch : FunctionalTranscendence.ThetaCoordinateChange D) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) {β : Fin (W.domainComplexDimension D) → Vec2 D.n ℂ} (hβ : W.ExpansionTermIndex D β)
    {ω : Fin (W.domainComplexDimension D) → Fin ch.N → ℂ} (hω : ∀ a, ch.B *ᵥ ω a = β a) {γ : IntGL D.n} (g : IsAut2 D.L D.y₀ γ)
    {v : Fin ch.N → ℂ} (hWitness : v ∈ ch.Ω) :
    ∃ C : Matrix (Fin (W.domainComplexDimension D)) (Fin (W.domainComplexDimension D)) ℂ,
      (∀ a, fderiv ℂ (fun v => ch.cd (act2 γ (ch.pt v))) v (∑ b, C b a • ω b) = ω a) ∧
        C.det = D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt v) := by
  obtain ⟨li, hN⟩ := chart_preimages_linIndep_card ch hc ce hβ hω
  let omegaLinearCombination : (Fin (W.domainComplexDimension D) → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ) := Fintype.linearCombination ℂ ω
  have inj : Function.Injective omegaLinearCombination := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro u hu
    rw [Fintype.linearCombination_apply] at hu
    funext a
    exact Fintype.linearIndependent_iff.1 li u hu a
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hN])).1 inj
  let e : (Fin (W.domainComplexDimension D) → ℂ) ≃ₗ[ℂ] (Fin ch.N → ℂ) := LinearEquiv.ofBijective omegaLinearCombination ⟨inj, surj⟩
  have he : ∀ u, e u = ∑ b, u b • ω b := fun u => by
    show Fintype.linearCombination ℂ ω u = _
    rw [Fintype.linearCombination_apply]
  set A := fderiv ℂ (fun v => ch.cd (act2 γ (ch.pt v))) v with hA
  have j := FunctionalTranscendence.WronskianJacobian.base_scale_input ch hc ce hWitness g
  rw [LinearMap.det_toMatrix'] at j
  have hd : LinearMap.det (A : (Fin ch.N → ℂ) →ₗ[ℂ] (Fin ch.N → ℂ)) ≠ 0 := right_ne_zero_of_mul_eq_one j
  let linEquiv := LinearMap.equivOfDetNeZero _ hd
  have hAEquiv : ∀ z, A z = linEquiv z := fun z => rfl
  let linMap : (Fin (W.domainComplexDimension D) → ℂ) →ₗ[ℂ] (Fin (W.domainComplexDimension D) → ℂ) :=
    (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (linEquiv.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (e : (Fin (W.domainComplexDimension D) → ℂ) →ₗ[ℂ] _)
  refine ⟨LinearMap.toMatrix' linMap, fun a => ?_, ?_⟩
  · have h0 : e (Pi.single a 1) = ω a := by
      rw [he]; simp [Pi.single_apply]
    have h1 := he (linMap (Pi.single a 1))
    simp only [LinearMap.toMatrix'_apply]
    rw [← h1, hAEquiv]
    simp [linMap, h0]
  · have hMapEq : linMap = (e.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ (linEquiv.symm : (Fin ch.N → ℂ) →ₗ[ℂ] _) ∘ₗ
        (e.symm.symm : (Fin (W.domainComplexDimension D) → ℂ) →ₗ[ℂ] _) := by rw [LinearEquiv.symm_symm]
    rw [LinearMap.det_toMatrix', hMapEq, LinearMap.det_conj, LinearEquiv.det_coe_symm]
    exact (eq_inv_of_mul_eq_one_left j).symm

theorem wronskian_det_isAutomorphic (ch : FunctionalTranscendence.ThetaCoordinateChange D) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (fr : Lie.AnalyticFrameCoordinates) (analyticity_and_normal_sums : MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums)
    {β : Fin (W.domainComplexDimension D) → Vec2 D.n ℂ} (hβ : W.ExpansionTermIndex D β) (Γ : Subgroup (IntGL D.n)) (hΓ : Γ ≤ D.level2 3) (w k : ℕ)
    (s : Vec2 D.n ℝ → Fin (W.domainComplexDimension D + 1) → ℂ) (f : Vec2 D.n ℝ → ℂ) (i : Fin (W.domainComplexDimension D + 1))
    (hs : ∀ j, GeometricPointStabilizers.isAutomorphicOfWeight D Γ w (s · j)) (hf : GeometricPointStabilizers.isAutomorphicOfWeight D Γ (w * k) f) :
    GeometricPointStabilizers.isAutomorphicOfWeight D Γ (w * (k + W.domainComplexDimension D) + 1) (fun y => ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.directionalDeriv D (β a) (s · j) y :
      Fin (W.domainComplexDimension D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.directionalDeriv D (β a) f y)).det) := by
  obtain ⟨ω, hω⟩ := exists_chart_preimages ch hc ce hβ
  let G : Fin (W.domainComplexDimension D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then f (ch.pt u) else s (ch.pt u) r
  let X : Fin (W.domainComplexDimension D + 1) → (Fin ch.N → ℂ) → ℂ := fun r u => if r = i then (k : ℂ) * G r u else G r u
  have hGi : G i = fun u => f (ch.pt u) := funext fun u => if_pos rfl
  have hGOther : ∀ r, r ≠ i → G r = fun u => s (ch.pt u) r := fun r h => funext fun u => if_neg h
  have hGAnalytic : ∀ r, AnalyticOnNhd ℂ (G r) ch.Ω := fun r => by
    by_cases h : r = i
    · subst h; rw [hGi]; exact (FunctionalTranscendence.BoundedDomainChart.holomorphic ch analyticity_and_normal_sums _).1 hf.1.1
    · rw [hGOther r h]; exact (FunctionalTranscendence.BoundedDomainChart.holomorphic ch analyticity_and_normal_sums (s · r)).1 (hs r).1.1
  have hDetEval : ∀ y ∈ D.X, ((Matrix.of fun j => (Fin.cons (s y j) fun a => W.directionalDeriv D (β a) (s · j) y :
      Fin (W.domainComplexDimension D + 1) → ℂ)).updateRow i (Fin.cons (k * f y) fun a => W.directionalDeriv D (β a) f y)).det =
      (of fun r => Fin.cons (X r (ch.cd y)) fun a => fderiv ℂ (G r) (ch.cd y) (ω a) :
        Matrix (Fin (W.domainComplexDimension D + 1)) (Fin (W.domainComplexDimension D + 1)) ℂ).det := by
    intro y hy
    have hBijSpec := (ch.bij.2 y hy).1
    congr 1
    ext r l
    rw [updateRow_apply]
    by_cases h : r = i
    · subst h
      rw [if_pos rfl]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, hGi, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, directional_deriv_eq_fderiv_chart ch hy _ (f := f) ((hGAnalytic r _ hBijSpec).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun hGi u).symm)), hGi]
    · rw [if_neg h]
      refine Fin.cases ?_ (fun a => ?_) l
      · simp [X, hGOther r h, h, (ch.bij.2 y hy).2.1]
      · simp only [of_apply, Fin.cons_succ]
        rw [← hω a, directional_deriv_eq_fderiv_chart ch hy _ (f := (s · r)) ((hGAnalytic r _ hBijSpec).differentiableAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun u => (congrFun (hGOther r h) u).symm)), hGOther r h]
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · obtain ⟨𝓗, h1, h2, -, -⟩ := FunctionalTranscendence.BoundedDomainChart.nat_mod2 hc ce fr analyticity_and_normal_sums D ch
    have m : ∀ r, G r ∈ 𝓗 := fun r => by
      refine (h1 _).2 ?_
      by_cases h : r = i
      · subst h; rw [hGi]
        exact FunctionalTranscendence.WronskianJacobian.mem_polynomialGrowth_of_eqOn hf.1 fun y hy => congrArg f (ch.bij.2 y hy).2.1
      · rw [hGOther r h]
        exact FunctionalTranscendence.WronskianJacobian.mem_polynomialGrowth_of_eqOn (hs r).1 fun y hy => congrArg (s · r) (ch.bij.2 y hy).2.1
    let derivMatrix : Matrix (Fin (W.domainComplexDimension D + 1)) (Fin (W.domainComplexDimension D + 1)) 𝓗 := of fun r =>
      Fin.cons (if r = i then (k : 𝓗) * ⟨G r, m r⟩ else ⟨G r, m r⟩) fun a => ⟨fun u => fderiv ℂ (G r) u (ω a), h2 _ (m r) (ω a)⟩
    refine FunctionalTranscendence.WronskianJacobian.mem_polynomialGrowth_of_eqOn ((h1 _).1 derivMatrix.det.2) fun y hy => ?_
    rw [hDetEval y hy]
    refine Eq.trans (congrArg det (Matrix.ext fun r l => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (ch.cd y)).comp 𝓗.val.toRingHom) derivMatrix).symm
    refine Fin.cases ?_ (fun a => rfl) l
    by_cases h : r = i
    · simp [derivMatrix, X, h]
    · simp [derivMatrix, X, h]
  · have g := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence (hΓ hγ)
    obtain ⟨v, hWitness, rfl⟩ : ∃ v ∈ ch.Ω, ch.pt v = y := ⟨_, (ch.bij.2 y hy).1, (ch.bij.2 y hy).2.1⟩
    have hy' := (ch.bij.1 v hWitness).1
    have m1 := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms g hy'
    have hLeftNeZero : D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt v) ≠ 0 := left_ne_zero_of_mul_eq_one (FunctionalTranscendence.WronskianJacobian.base_scale_input ch hc ce hWitness g)
    obtain ⟨C, hC, hBound⟩ := exists_jacobian_matrix_det_eq_factor ch hc ce hβ hω g hWitness
    have hChartAction : ∀ u ∈ ch.Ω, ch.pt (ch.cd (act2 γ (ch.pt u))) = act2 γ (ch.pt u) := fun u hu =>
      (ch.bij.2 _ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.arithmeticAction_mem_of_terms g (ch.bij.1 u hu).1)).2.1
    beta_reduce
    rw [hDetEval _ m1, hDetEval _ hy', (ch.bij.1 v hWitness).2, ← castIntegralMatrix_eq_map]
    rw [det_cons_transform (x := fun r => X r v) (x' := fun r => X r (ch.cd (act2 γ (ch.pt v))))
      (t := fun r => if r = i then D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt v) ^ (w * k) else D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt v) ^ w)
      (l := fun r => fderiv ℂ (G r) v) (l' := fun r => fderiv ℂ (G r) (ch.cd (act2 γ (ch.pt v)))) (ω := ω) (C := C)
      (μ := ((w : ℂ) / D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt v)) • fderiv ℂ (fun v => D.idx5 (HermitianTransfer.B.hgZero2 ℂ γ) (ch.pt v)) v)
      (A := fderiv ℂ (fun v => ch.cd (act2 γ (ch.pt v))) v) ?_ ?_ hC, hBound, Fin.prod_univ_succAbove _ i]
    · simp only [if_pos, Fin.succAbove_ne, if_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · intro r
      by_cases h : r = i
      · subst h; simp only [X, G, if_pos, hChartAction v hWitness, hf.2 γ hγ _ hy', ← castIntegralMatrix_eq_map]; ring
      · simp only [X, G, if_neg h, hChartAction v hWitness, (hs r).2 γ hγ _ hy', ← castIntegralMatrix_eq_map]
    · intro r u
      by_cases h : r = i
      · subst h
        have e := fderiv_automorphy_chain ch g hWitness (hGAnalytic r) (w * k) (fun u hu => by
          rw [hGi]; simp only [hChartAction u hu, hf.2 γ hγ _ (ch.bij.1 u hu).1, ← castIntegralMatrix_eq_map]) u
        simp only [if_pos]
        rw [e, nat_mul_pow_pred_eq hLeftNeZero, hGi]
        simp only [X, if_pos, hGi, _root_.smul_apply, smul_eq_mul, Nat.cast_mul]
        field_simp
        try ring
      · have e := fderiv_automorphy_chain ch g hWitness (hGAnalytic r) w (fun u hu => by
          rw [hGOther r h]; simp only [hChartAction u hu, (hs r).2 γ hγ _ (ch.bij.1 u hu).1, ← castIntegralMatrix_eq_map]) u
        simp only [if_neg h]
        rw [e, nat_mul_pow_pred_eq hLeftNeZero]
        simp only [X, if_neg h, _root_.smul_apply, smul_eq_mul]
        field_simp
        try ring

end Derivation2

theorem section_improvement_of_inputs (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (analyticity_and_normal_sums : MixedShimura2.AnalyticUniformization.AnalyticityAndNormalSums) (fr : Lie.AnalyticFrameCoordinates) : ModularDerivationStatement := by
  intro D β hβ
  obtain ⟨ch⟩ := FunctionalTranscendence.MatrixAnalyticity.ex hc ce analyticity_and_normal_sums D
  exact ⟨fun a f g κ hf hg => directional_deriv_holomorphic_leibniz ch hc ce analyticity_and_normal_sums hβ a f g κ hf hg,
    fun Γ hΓ w k s f i hs hf => wronskian_det_isAutomorphic ch hc ce fr analyticity_and_normal_sums hβ Γ hΓ w k s f i hs hf⟩

theorem section_improvement_holds : ModularDerivationStatement := section_improvement_of_inputs PureShimura2.L.cayley_param_bijection PureShimura2.L.lie_domain_chart_structure MixedShimura2.AnalyticUniformization.Q.analyticity_and_normal_sums PureShimura2.L.analytic_frame_coordinates_exist

end PureShimura2.Auxiliary56
