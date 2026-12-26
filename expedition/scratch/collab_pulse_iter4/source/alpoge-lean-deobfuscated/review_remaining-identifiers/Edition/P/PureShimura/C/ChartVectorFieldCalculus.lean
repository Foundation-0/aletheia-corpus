/- Reading edition
Defines chart vector fields from the Lie algebra action, computes their derivatives, Lie
brackets and action on lifted functions, and relates chart analyticity, yielding the
valuation model criterion.
-/

import P.PureShimura.A.AutomorphyFactorDerivativesAlongCurves
import P.PureShimura.J.JetCorrespondenceAlgebra

set_option autoImplicit false
noncomputable section
namespace PureShimura2.scaleFactor5.ChartVectorFieldCalculus
open Matrix Complex Filter Topology
open PureShimura2.N (isAutomorphismMatrix movesTo domainAutomorphismProperties BoundedFrobeniusPrime)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff mul_mem12 isAutomorphismMatrix_inv left_auxiliary_condition_proof)
open PureShimura2.EntrywiseAnalyticAt.P (base_point_mem_domain chart2 E automorphyFactor_mul2 SingleStepContraction)
open PureShimura2.FunctionalTranscendence.MatrixAnalyticity (ratio_scalar_descends)
variable {D : Datum2} {x y y' : Vec2 D.n ℝ} {ξ η Z : Vec2 D.n ℂ} {G : SquareMatrix D.n ℂ} {f : ComplexFunction2 D} {k : ℕ} {φ : Vec2 D.n ℂ → ℂ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {a b K P P' Q Q' g g' M : Matrix κ κ ℂ}
theorem degree_blockSum_ge (c : b * a = a * b) (h0 : b ^ 3 = 0) (h1 : (a + b) ^ 3 = 0) (h2 : (a - b) ^ 3 = 0) : a * (a * b) = 0 := by
  have c' : ∀ X, b * (a * X) = a * (b * X) := fun X => by rw [← mul_assoc, c, mul_assoc]
  simp only [pow_three, mul_add, add_mul, mul_sub, sub_mul, c, c'] at h0 h1 h2
  linear_combination (norm := module) (6 : ℂ)⁻¹ • h1 - (6 : ℂ)⁻¹ • h2 - (3 : ℂ)⁻¹ • h0
theorem fixed_iff_of_transpose_intertwine (u : K.det ≠ 0) (hP : Pᵀ * K = K * P') (hQ : Qᵀ * K = K * Q') (hg : gᵀ * K = K * g') :
    Q * (g * P) = g * P ↔ P' * g' * Q' = P' * g' := by
  have e1 : (g * P)ᵀ * K = K * (P' * g') := by rw [transpose_mul, mul_assoc, hg, ← mul_assoc, hP, mul_assoc]
  have e2 : (Q * (g * P))ᵀ * K = K * (P' * g' * Q') := by rw [transpose_mul, mul_assoc, hQ, ← mul_assoc, e1, mul_assoc]
  exact ⟨fun h => N.ComplexStructureProjections.cancel_left_of_det_ne_zero u (by rw [← e2, ← e1, h]), fun h => transpose_injective (N.ComplexStructureProjections.cancel_right_of_det_ne_zero u (by rw [e2, e1, h]))⟩
theorem trace_conj_of_contraction (h : SingleStepContraction P Q g) (k : P * (M * P) = M * P) : (Q * (g * M * g⁻¹)).trace = (P * M).trace := by
  have e : g * M * g⁻¹ * Q = g * P * (M * P) * g⁻¹ * Q := by
    rw [mul_assoc g P, k, mul_assoc _ g⁻¹, mul_assoc _ g⁻¹, ← mul_assoc g, mul_assoc _ P, h.b]
  rw [trace_mul_comm, e, trace_mul_comm, ← mul_assoc, ← mul_assoc Q, h.a, trace_mul_comm, mul_assoc g,
    nonsing_inv_mul_cancel_left _ _ h.u, k, trace_mul_comm]
end
theorem transpose_proj_killing (y : Vec2 D.n ℝ) : (D.bracket2 y)ᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * D.pm y := by
  have := congrArg transpose (N.ComplexStructureProjections.transpose_minusProj_mul_killing (permutationTags y))
  rw [transpose_mul, transpose_mul, transpose_transpose, L.killing_matrix_transpose] at this
  exact this.symm
theorem proj_ad_proj_of_kernel (hy : y ∈ D.X) (h : D.pm y *ᵥ Z = 0) : D.bracket2 y * (ad D.L ℂ Z * D.bracket2 y) = ad D.L ℂ Z * D.bracket2 y :=
  (fixed_iff_of_transpose_intertwine (L.killing_det_ne_zero D.mem) (transpose_proj_killing y) (transpose_proj_killing y) ((L.ad_transpose_killing Z).trans (mul_neg _ _).symm)).2 (by
    rw [mul_neg, neg_mul]
    exact congrArg _ (N.ComplexStructureProjections.proj_ad_proj_of_proj_annihilates (N.ComplexStructureProjections.ResidueVector hy) h))
theorem hDualDerivations (σ : ℂ →+* ℂ) (a : isAutomorphismMatrix D G) (m : SingleStepContraction ((D.bracket2 y).map σ) (D.bracket2 y') G) :
    (D.pm y).map σ * G⁻¹ * D.pm y' = (D.pm y).map σ * G⁻¹ ∧ D.pm y' * G * (D.pm y).map σ = D.pm y' * G := by
  have s : (killingMatrix2 D.L ℂ).map σ = killingMatrix2 D.L ℂ := Matrix.ext fun _ _ => map_intCast σ _
  have p : ((D.bracket2 y).map σ)ᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * (D.pm y).map σ := by
    rw [← s, ← Matrix.map_mul, ← transpose_proj_killing, Matrix.map_mul]; rfl
  have u := mul_nonsing_inv _ a.1
  have k : ∀ g g' : SquareMatrix D.n ℂ, isAutomorphismMatrix D g → g * g' = 1 → gᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * g' := fun g g' a e =>
    ((congrArg (· * g') (N.ComplexStructureProjections.killing_invariant_of_automorphism a)).symm.trans (by rw [mul_assoc, e, mul_one])).symm
  exact ⟨(fixed_iff_of_transpose_intertwine (L.killing_det_ne_zero D.mem) p (transpose_proj_killing y') (k _ _ a u)).1 m.a,
    (fixed_iff_of_transpose_intertwine (L.killing_det_ne_zero D.mem) (transpose_proj_killing y') p (k _ _ (isAutomorphismMatrix_inv a u) (nonsing_inv_mul _ a.1))).1 m.b⟩
theorem pm_mulVec_eq_zero_iff_and_trace_eq (σ : ℂ →+* ℂ) (hy : y ∈ D.X) (a : isAutomorphismMatrix D G) (m : SingleStepContraction ((D.bracket2 y).map σ) (D.bracket2 y') G) (Z : Vec2 D.n ℂ) :
    (D.pm y *ᵥ Z = 0 ↔ D.pm y' *ᵥ G *ᵥ (σ ∘ Z) = 0) ∧
      (D.pm y *ᵥ Z = 0 → σ (D.bracket2 y * ad D.L ℂ Z).trace = (D.bracket2 y' * ad D.L ℂ (G *ᵥ (σ ∘ Z))).trace) := by
  obtain ⟨d1, d2⟩ := hDualDerivations σ a m
  refine ⟨⟨fun h => ?_, fun h => funext fun i => σ.injective ?_⟩, fun h => ?_⟩
  · rw [mulVec_mulVec, ← d2, ← mulVec_mulVec, map_mulVec_comp, h]
    exact (congrArg _ (funext fun _ => map_zero σ)).trans (mulVec_zero _)
  · have := congrArg (· *ᵥ G *ᵥ (σ ∘ Z)) d1
    simp only [← mulVec_mulVec, h, mulVec_zero] at this
    rw [mulVec_mulVec _ G⁻¹, nonsing_inv_mul _ a.1, one_mulVec, map_mulVec_comp] at this
    exact (congrFun this i).symm.trans (map_zero σ).symm
  · rw [← mul_nonsing_inv_cancel_right G (ad D.L ℂ (G *ᵥ _)) a.1, ← a.2, ad_map_ringHom,
      trace_conj_of_contraction m (by rw [← Matrix.map_mul, ← Matrix.map_mul, proj_ad_proj_of_kernel hy h]), ← Matrix.map_mul]
    exact map_sum σ _ _
theorem fderiv_div_pow {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {u j : F → ℂ} {p : F} (hu : DifferentiableAt ℂ u p)
    (hj : DifferentiableAt ℂ j p) (n : j p ≠ 0) (W : F) :
    fderiv ℂ (fun q => u q / j q ^ k) p W = (fderiv ℂ u p W - k * (fderiv ℂ j p W / j p) * u p) / j p ^ k := by
  have := (hu.hasFDerivAt.mul (((hasDerivAt_pow k (j p)).inv (pow_ne_zero k n)).comp_hasFDerivAt p hj.hasFDerivAt)).fderiv
  refine (DFunLike.congr_fun this W).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, Pi.inv_apply]
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    field_simp
    ring

variable (D) in
def tau2 : Vec2 D.n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
  (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulLeft ℂ (D.bracket2 D.y₀) ∘ₗ L.adLinear D.L ℂ)
variable (K : LocalAlgebraicChart D)
def mulVecCLM : Vec2 D.n ℂ →L[ℂ] Fin K.N → ℂ := LinearMap.toContinuousLinearMap K.A.mulVecLin
theorem V_apply (z : ℂ × Vec2 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    K.V z p = (p.1 * (z.1 - tau2 D (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)), mulVecCLM K (D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2)) := rfl
theorem proj_basepoint_B_mulVec (v : Fin K.N → ℂ) : D.pm D.y₀ *ᵥ K.B *ᵥ v = K.B *ᵥ v := by rw [mulVec_mulVec, K.op.2.2.2.2]
theorem B_unitA_eq_proj (Z : Vec2 D.n ℂ) : K.B *ᵥ mulVecCLM K Z = D.pm D.y₀ *ᵥ Z := (mulVec_mulVec _ _ _).trans (by rw [K.exists_fourth_roots.2])
theorem unitA_B_mulVec (v : Fin K.N → ℂ) : mulVecCLM K (K.B *ᵥ v) = v := (mulVec_mulVec v K.A K.B).trans (by rw [K.exists_fourth_roots.1, one_mulVec])
theorem ground_dominates_ack_iterates (h : D.pm D.y₀ *ᵥ Z = 0) : mulVecCLM K Z = 0 := by rw [← unitA_B_mulVec K (mulVecCLM K Z), B_unitA_eq_proj, h, map_zero]
theorem pm_mulVec_neg_of_fixed (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.pm D.y₀ *ᵥ (-ξ) = -ξ := by rw [mulVec_neg, h]
omit K in
theorem ad_mulVec_eq_zero_of_fixed2 (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : ad D.L ℂ ξ *ᵥ η = 0 := by
  rw [← k, mulVec_mulVec]
  exact (congrArg (· *ᵥ η) (N.ComplexStructureProjections.ad_mul_minusProj_eq_zero (N.ComplexStructureProjections.ResidueVector base_point_mem_domain) h)).trans (zero_mulVec _)
theorem vectorField_analyticAt (z : ℂ × Vec2 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) : AnalyticAt ℂ (K.V z) p :=
  have b : AnalyticAt ℂ (fun q : ℂ × (Fin K.N → ℂ) => D.e2 (-(K.B *ᵥ q.2)) *ᵥ z.2) p :=
    vector_mem_analyticAt_iff.1 ((HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 ((ratio_scalar_descends K.B.mulVecLin _).comp analyticAt_snd)).neg2).modularAction (HasPolynomialCoordinates.const _))
  (analyticAt_fst.mul (analyticAt_const.sub (((tau2 D).analyticAt _).comp b))).prod (((mulVecCLM K).analyticAt _).comp b)
theorem vectorField_on_B_image (a : ℂ) (v : Fin K.N → ℂ) (p : ℂ × (Fin K.N → ℂ)) : K.V (a, K.B *ᵥ v) p = (p.1 * a, v) := by
  rw [V_apply, exp_mulVec_fixed_of_proj (pm_mulVec_neg_of_fixed (proj_basepoint_B_mulVec K _)) (proj_basepoint_B_mulVec K _), unitA_B_mulVec, show tau2 D (K.B *ᵥ v) = 0 from
    (congrArg trace (proj_mul_ad_eq_zero (proj_basepoint_B_mulVec K v))).trans (trace_zero _ _), sub_zero]
theorem derivative_hat_formula (z : ℂ × Vec2 D.n ℂ) (s : ℂ) {v : Fin K.N → ℂ} (h : DifferentiableAt ℂ (fun v => f (K.pt v)) v) :
    coordWeight K.V z (K.hat k f) (s, v) = s ^ k * (k * z.1 * f (K.pt v) + (fderiv ℂ (fun v => f (K.pt v)) v
      (mulVecCLM K (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2)) - k * tau2 D (D.e2 (-(K.B *ᵥ v)) *ᵥ z.2) * f (K.pt v))) := by
  have := (((hasDerivAt_pow k s).comp_hasFDerivAt (s, v) (hasFDerivAt_fst (𝕜 := ℂ) (p := (s, v)))).mul
    (h.hasFDerivAt.comp (s, v) (hasFDerivAt_snd (𝕜 := ℂ) (p := (s, v))))).fderiv
  refine (DFunLike.congr_fun this _).trans ?_
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Function.comp, V_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  cases k
  · simp
  · rw [Nat.add_sub_cancel]
    ring
theorem chainDim_formula (hy : y ∈ D.X) (h : DifferentiableAt ℂ (fun v => f (K.pt v)) (K.cd y)) : K.directionalDerivative11 k Z f y =
    fderiv ℂ (fun v => f (K.pt v)) (K.cd y) (mulVecCLM K (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z)) -
      k * tau2 D (D.e2 (-(K.B *ᵥ K.cd y)) *ᵥ Z) * f y := by
  rw [LocalAlgebraicChart.directionalDerivative11, derivative_hat_formula K _ _ h, (K.bij.2 y hy).2.1]; simp
theorem tendsto_pt_nhdsWithin2 (hy : y ∈ D.X) : Tendsto K.pt (𝓝 (K.cd y)) (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2
  ⟨(K.hAnalytic2.1 _ (K.bij.2 y hy).1).continuousAt.tendsto.mono_right (le_of_eq (congrArg 𝓝 (K.bij.2 y hy).2.1)),
    (K.op.1.eventually_mem (K.bij.2 y hy).1).mono fun v h => (K.bij.1 v h).1⟩
theorem DegreeCompatible.point2 (h : DegreeCompatible φ f y) (hy : y ∈ D.X) : (fun v => f (K.pt v)) =ᶠ[𝓝 (K.cd y)] fun v => φ (K.B *ᵥ v) := by
  filter_upwards [(tendsto_pt_nhdsWithin2 K hy).eventually h.2, K.op.1.eventually_mem (K.bij.2 y hy).1] with v a b
  rw [a, ← (K.bij.2 _ (K.bij.1 v b).1).2.2, (K.bij.1 v b).2]
theorem chartAnalytic_iff_analyticAt (hy : y ∈ D.X) : isChartAnalyticAt D f y ↔ AnalyticAt ℂ (fun v => f (K.pt v)) (K.cd y) :=
  have e : ∀ x ∈ D.X, mulVecCLM K (D.co D.y₀ x) = K.cd x := fun x h => by rw [← (K.bij.2 x h).2.2, unitA_B_mulVec]
  ⟨fun ⟨_, h⟩ => (h.1.comp_of_eq (ratio_scalar_descends K.B.mulVecLin _) (K.bij.2 y hy).2.2).congr (DegreeCompatible.point2 K h hy).symm,
    fun h => ⟨_, h.comp_of_eq ((mulVecCLM K).analyticAt _) (e y hy), eventually_nhdsWithin_of_forall fun x hx =>
      congrArg f ((congrArg K.pt (e x hx)).trans (K.bij.2 x hx).2.1).symm⟩⟩
theorem analyticAt_hat (hy : y ∈ D.X) (h : isChartAnalyticAt D f y) (s : ℂ) : AnalyticAt ℂ (K.hat k f) (s, K.cd y) :=
  (analyticAt_fst.pow k).mul (((chartAnalytic_iff_analyticAt K hy).1 h).comp_of_eq analyticAt_snd rfl)
theorem chartAnalytic_of_hat_analytic (hy : y ∈ D.X) {s : ℂ} (n : s ≠ 0) (h : AnalyticAt ℂ (K.hat k f) (s, K.cd y)) : isChartAnalyticAt D f y :=
  (chartAnalytic_iff_analyticAt K hy).2 ((analyticAt_const.mul (h.comp_of_eq (analyticAt_const.prod analyticAt_id) rfl)).congr
    (.of_forall fun v => inv_mul_cancel_left₀ (pow_ne_zero k n) (f (K.pt v))))
theorem derivative_hat_eventually (hy : y ∈ D.X) (h : isChartAnalyticAt D f y) (s : ℂ) (z : ℂ × Vec2 D.n ℂ) :
    coordWeight K.V z (K.hat k f) =ᶠ[𝓝 (s, K.cd y)] K.hat k ((k * z.1) • f + K.directionalDerivative11 k z.2 f) := by
  filter_upwards [continuousAt_snd.tendsto.eventually (((chartAnalytic_iff_analyticAt K hy).1 h).eventually_analyticAt.and
    (K.op.1.eventually_mem (K.bij.2 y hy).1))] with q ⟨a, b⟩
  obtain ⟨m, e⟩ := K.bij.1 _ b
  rw [LocalAlgebraicChart.hat, Pi.add_apply, chainDim_formula K m (e.symm ▸ a.differentiableAt), e]
  exact derivative_hat_formula K z q.1 a.differentiableAt
theorem base_matrix_eq_and_mul_eq_one : D.bracket2 D.y₀ = K.B.map star * K.A.map star ∧ K.A.map star * K.B.map star = 1 := by
  refine ⟨Eq.trans ?_ ((congrArg (·.map (starRingEnd ℂ)) K.exists_fourth_roots.2.symm).trans (Matrix.map_mul (f := starRingEnd ℂ))),
    (Matrix.map_mul (f := starRingEnd ℂ)).symm.trans
    ((congrArg (·.map (starRingEnd ℂ)) K.exists_fourth_roots.1).trans (Matrix.map_one _ (map_zero _) (map_one _)))⟩
  rw [Datum2.bracket2, Datum2.pm, N.ComplexStructureProjections.ad_ofReal_eq_map, show (ad D.L ℝ D.y₀).map ofReal ^ 2 = (ad D.L ℝ D.y₀ ^ 2).map ofReal from
    (map_pow ofRealHom.mapMatrix _ 2).symm]
  ext i j
  simp only [Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_sub, conj_I,
    conj_ofReal, map_inv₀, map_ofNat]
  ring
theorem matrixPointMap_eq_det (G : SquareMatrix D.n ℂ) (y : Vec2 D.n ℝ) : D.idx5 G y = (K.A.map star * G * E D y * K.B.map star).det := by
  rw [Datum2.idx5, (base_matrix_eq_and_mul_eq_one K).1, show ∀ (A : Matrix (Fin K.N) _ ℂ) (B : Matrix _ (Fin K.N) ℂ), B * A * G * E D y * (B * A) + (1 - B * A) =
    1 + B * ((A * G * E D y * B - 1) * A) from fun A B => by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, Matrix.one_mul]
      abel, det_one_add_mul_comm, Matrix.mul_assoc (_ - 1), (base_matrix_eq_and_mul_eq_one K).2, mul_one, add_sub_cancel]
theorem chainDim_mem_growth (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (h : f ∈ D.polynomialGrowthFunctions) : K.directionalDerivative11 k Z f ∈ D.polynomialGrowthFunctions := by
  obtain ⟨𝓗, m, d, c, a⟩ := hFinMod D K.toThetaCoordinateChange
  have cg : ∀ f f' : ComplexFunction2 D, f ∈ D.polynomialGrowthFunctions → (∀ y ∈ D.X, f' y = f y) → f' ∈ D.polynomialGrowthFunctions := fun f f' ⟨⟨φ, a, b⟩, C, k, c⟩ e =>
    ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ c y hy⟩
  have F : (fun v => f (K.pt v)) ∈ 𝓗 := (m _).2 (cg _ _ h fun y hy => congrArg f (K.bij.2 y hy).2.1)
  have b : HasPolynomialCoordinates 𝓗 fun v => D.e2 (-(K.B *ᵥ v)) *ᵥ Z := (HasPolynomialCoordinates.e2 (HasPolynomialCoordinates.neg2 (v := fun v => K.B *ᵥ v) fun i =>
    left_auxiliary_condition_proof (fun j => 𝓗.algebraMap_mem (K.B i j)) c)).modularAction (HasPolynomialCoordinates.const _)
  have l : ∀ (v : Fin K.N → ℂ), v = ∑ i, v i • Pi.single i (1 : ℂ) := fun v => by ext j; simp [Pi.single_apply]
  refine cg _ _ ((m _).1 (sub_mem (left_auxiliary_condition_proof (f := fun i v => mulVecCLM K (D.e2 (-(K.B *ᵥ v)) *ᵥ Z) i)
    (fun i => left_auxiliary_condition_proof (fun j => 𝓗.algebraMap_mem (K.A i j)) b) fun i => d _ F (Pi.single i 1)) (mul_mem (mul_mem
      (𝓗.algebraMap_mem k) (left_auxiliary_condition_proof b fun i => 𝓗.algebraMap_mem (tau2 D (Pi.single i 1)))) F))) fun y hy => ?_
  rw [chainDim_formula K hy ((a f).1 h.1 _ (K.bij.2 y hy).1).differentiableAt, l (mulVecCLM K _), map_sum, congrArg (tau2 D) (right_independent_of_basis_change _), map_sum]
  simp [(K.bij.2 y hy).2.1]

variable (idealUnit : domainAutomorphismProperties)
include idealUnit
theorem empty2 (h : D.pm D.y₀ *ᵥ ξ = ξ) : ad D.L ℂ ξ ^ 3 = 0 := ((idealUnit D).2.2 _ base_point_mem_domain).2.1 _ h
theorem fderiv_vectorField (z : ℂ × Vec2 D.n ℂ) (p q : ℂ × (Fin K.N → ℂ)) {b : Vec2 D.n ℂ} (hb : D.e2 (-(K.B *ᵥ p.2)) *ᵥ z.2 = b) :
    fderiv ℂ (K.V z) p q = (q.1 * (z.1 - tau2 D b) + p.1 * tau2 D (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b),
      -mulVecCLM K (ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b)) := by
  have c : ad D.L ℂ (K.B *ᵥ q.2) * ad D.L ℂ (K.B *ᵥ p.2) = ad D.L ℂ (K.B *ᵥ p.2) * ad D.L ℂ (K.B *ᵥ q.2) := by
    rw [← sub_eq_zero, ← L.ad_bracket_eq_commutator, ad_mulVec_eq_zero_of_fixed2 (proj_basepoint_B_mulVec K _) (proj_basepoint_B_mulVec K _), L.ad_zero]
  have t := degree_blockSum_ge c (empty2 idealUnit (proj_basepoint_B_mulVec K _)) (by rw [← L.ad_add, ← mulVec_add, empty2 idealUnit (proj_basepoint_B_mulVec K _)])
    (by rw [← L.ad_sub, ← mulVec_sub, empty2 idealUnit (proj_basepoint_B_mulVec K _)])
  obtain ⟨w, hw⟩ : ∃ w, ∀ s : ℂ, D.e2 (-(K.B *ᵥ (p.2 + s • q.2))) *ᵥ z.2 = b + s • (s • w - ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b) := by
    refine ⟨((2 : ℂ)⁻¹ • ad D.L ℂ (K.B *ᵥ q.2) ^ 2) *ᵥ z.2, fun s => ?_⟩
    rw [← hb, mulVec_mulVec z.2, ← smul_mulVec, ← sub_mulVec, ← smul_mulVec, ← add_mulVec]
    congr 1
    simp only [Datum2.e2, mulVec_add, mulVec_smul, L.ad_neg, L.ad_add, L.ad_smul, sq, mul_neg, neg_mul, neg_neg, mul_add, add_mul,
      mul_smul_comm, smul_mul_assoc, mul_one, c, EntrywiseAnalyticAt.P.mul_mul_of_mul_eq c, mul_assoc, t]
    module
  generalize ad D.L ℂ (K.B *ᵥ q.2) *ᵥ b = r at hw ⊢
  refine (N.ComplexStructureProjections.coordinateTransformDerivatives (c := K.V z p) (ψ := fun s => (q.1 * (z.1 - tau2 D (b + s • (s • w - r))) - p.1 * tau2 D (s • w - r),
    mulVecCLM K (s • w - r))) (vectorField_analyticAt K z p).differentiableAt (by fun_prop) fun s => ?_).trans (by simp)
  rw [V_apply, V_apply, Prod.snd_add, Prod.smul_snd, hw, hb]
  refine Prod.ext ?_ (by simp)
  simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, map_add, map_smul]
  ring
theorem lieBracket_vectorField (u z : ℂ × Vec2 D.n ℂ) (p : ℂ × (Fin K.N → ℂ)) :
    VectorField.lieBracket ℂ (K.V u) (K.V z) p = -K.V (0, ad D.L ℂ u.2 *ᵥ z.2) p := by
  have a := (idealUnit D).1 _ (empty2 idealUnit (pm_mulVec_neg_of_fixed (proj_basepoint_B_mulVec K p.2)))
  rw [VectorField.lieBracket, fderiv_vectorField K idealUnit z p _ rfl, fderiv_vectorField K idealUnit u p _ rfl, V_apply, V_apply, V_apply, L.harm.monoElt a.2]
  generalize D.e2 _ *ᵥ u.2 = a
  generalize D.e2 _ *ᵥ z.2 = b
  have q : ∀ a, D.pm D.y₀ *ᵥ D.pm D.y₀ *ᵥ a = D.pm D.y₀ *ᵥ a := fun a => by rw [← B_unitA_eq_proj K a, proj_basepoint_B_mulVec]
  have z : ∀ a, D.pm D.y₀ *ᵥ (a - D.pm D.y₀ *ᵥ a) = 0 := fun a => by rw [mulVec_sub, q, sub_self]
  have e : ad D.L ℂ a *ᵥ b = ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b) + ad D.L ℂ (D.pm D.y₀ *ᵥ a) *ᵥ b -
      ad D.L ℂ (D.pm D.y₀ *ᵥ b) *ᵥ a := by
    rw [L.ad_sub, sub_mulVec, mulVec_sub, mulVec_sub, ad_mulVec_eq_zero_of_fixed2 (q a) (q b), L.ad_mul_vec_antisymm a (_ *ᵥ b)]
    abel
  have e1 : mulVecCLM K (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := ground_dominates_ack_iterates K (by
    rw [mulVec_mulVec, ← show D.pm D.y₀ * _ * D.pm D.y₀ = D.pm D.y₀ * _ from N.ComplexStructureProjections.proj_ad_proj_of_proj_annihilates (N.ComplexStructureProjections.ResidueVector base_point_mem_domain) (z a),
      ← mulVec_mulVec, z, mulVec_zero])
  have e2 : tau2 D (ad D.L ℂ (a - D.pm D.y₀ *ᵥ a) *ᵥ (b - D.pm D.y₀ *ᵥ b)) = 0 := by
    have k : ∀ A B : SquareMatrix D.n ℂ, D.bracket2 D.y₀ * (B * D.bracket2 D.y₀) = B * D.bracket2 D.y₀ →
        (D.bracket2 D.y₀ * (A * B)).trace = (A * D.bracket2 D.y₀ * (B * D.bracket2 D.y₀)).trace := fun A B h => by
      rw [trace_mul_comm, mul_assoc, mul_assoc, h]
    show (D.bracket2 D.y₀ * ad D.L ℂ _).trace = 0
    rw [L.ad_bracket_eq_commutator, mul_sub, trace_sub, k _ _ (proj_ad_proj_of_kernel base_point_mem_domain (z a)), k _ _ (proj_ad_proj_of_kernel base_point_mem_domain (z b)), trace_mul_comm, sub_self]
  simp only [B_unitA_eq_proj]
  rw [e, map_sub, map_add, map_sub, map_add, e1, e2]
  exact Prod.ext (by simp only [Prod.fst_sub, Prod.fst_neg]; ring) (by simp only [Prod.snd_sub, Prod.snd_neg]; abel)

variable (ch : BoundedFrobeniusPrime)
include ch
theorem trace_functional_at_chart (hy : y ∈ D.X) : tau2 D (D.e2 (-D.co D.y₀ y) *ᵥ Z) = la D Z (D.co D.y₀ y) := by
  have i := e2_neg_coord_mul_E_eq_one ch hy
  show (D.bracket2 D.y₀ * ad D.L ℂ _).trace = _
  rw [L.harm.ad_mulVec_eq_conj (isAutomorphismMatrix_inv (chart2 ch idealUnit hy).1 (mul_eq_one_comm.1 i)).2 i, ← mul_assoc, ← mul_assoc,
    EntrywiseAnalyticAt.P.hDistLe6 base_point_mem_domain (pm_mulVec_neg_of_fixed (pm_mulVec_coord_eq ch hy)), la, ← mul_assoc, trace_mul_comm _ (D.bracket2 D.y₀), ← mul_assoc, ← mul_assoc, EntrywiseAnalyticAt.P.digitCombo_idempotent base_point_mem_domain]
theorem chainDim_of_degreeCompatible (hy : y ∈ D.X) (h : DegreeCompatible φ f y) : K.directionalDerivative11 k Z f y = T D k Z φ (D.co D.y₀ y) := by
  have e := (K.bij.2 y hy).2.2
  have d := (e ▸ h.1.differentiableAt.hasFDerivAt :).comp (K.cd y)
    (LinearMap.toContinuousLinearMap K.B.mulVecLin).hasFDerivAt
  rw [chainDim_formula K hy ((chartAnalytic_iff_analyticAt K hy).1 ⟨_, h⟩).differentiableAt, (h.point2 K hy).fderiv_eq, T, V, ← B_unitA_eq_proj K, ← trace_functional_at_chart idealUnit ch hy,
    h.self hy, ← e]
  exact congrArg (· - _) (DFunLike.congr_fun d.fderiv _)
omit K in
theorem valuation_criterion_of_bound (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) : valuationModelCriterion := fun D K => by
  refine ⟨vectorField_analyticAt K, fun p => ⟨⟨fun u z => ?_, fun c z => ?_⟩, fun v => (vectorField_on_B_image K 0 v p).trans (by rw [mul_zero])⟩,
    fun u z p F a => ?_, fun _ _ _ => chainDim_mem_growth K hFinMod, fun y hy => ⟨fun g => matrixPointMap_eq_det K g y, fun s => ⟨fun Z h => ?_,
      fun k f => ⟨fun n => ⟨fun h => analyticAt_hat K hy h s, chartAnalytic_of_hat_analytic K hy n⟩, fun h => derivative_hat_eventually K hy h s⟩⟩⟩⟩
  · simp only [V_apply, Prod.fst_add, Prod.snd_add, mulVec_add, map_add, Prod.mk_add_mk]
    exact Prod.ext (by ring) rfl
  · simp only [V_apply, Prod.smul_fst, Prod.smul_snd, mulVec_smul, map_smul, Prod.smul_mk, smul_eq_mul]
    exact Prod.ext (by ring) rfl
  · refine (VectorField.fderiv_apply_lieBracket a.contDiffAt le_top (vectorField_analyticAt K z p).differentiableAt
      (vectorField_analyticAt K u p).differentiableAt).symm.trans ?_
    rw [lieBracket_vectorField K idealUnit, map_neg]; rfl
  · obtain ⟨c1, c2⟩ := pm_mulVec_eq_zero_iff_and_trace_eq (RingHom.id ℂ) base_point_mem_domain (chart2 ch idealUnit hy).1 (EntrywiseAnalyticAt.P.chart_single_step_contraction ch idealUnit hy) (D.e2 (-D.co D.y₀ y) *ᵥ Z)
    rw [show E D y *ᵥ (RingHom.id ℂ ∘ (D.e2 (-D.co D.y₀ y) *ᵥ Z)) = Z from (mulVec_mulVec Z (E D y) (D.e2 (-D.co D.y₀ y))).trans (by
      rw [mul_eq_one_comm.1 (e2_neg_coord_mul_E_eq_one ch hy), one_mulVec])] at c1 c2
    rw [V_apply, V_apply, (K.bij.2 y hy).2.2, ground_dominates_ack_iterates K (c1.2 h), ← c2 (c1.2 h), mulVec_zero, map_zero, map_zero, sub_zero, zero_sub]
    rfl
omit ch K in
theorem basePointMap_eq_of_rel (hy : y ∈ D.X) (a : isAutomorphismMatrix D G) (t : movesTo D G y y') : modularAction D G y = y' :=
  (((idealUnit D).2.2 _ hy).2.2.2 _ _ a t).1 _ (Classical.epsilon_spec ⟨y', t⟩)
omit K in
theorem hcLe2 (hbMem : N.AdaptedValuationEstimates) : torsionLevelFromThreeBounds := fun D K G a y hy y' t => by
  have t1 : Tendsto (fun b : SquareMatrix D.n ℂ × Vec2 D.n ℝ => b.1 * E D b.2) (𝓝 G ×ˢ 𝓝[D.X] y) (𝓝 (G * E D y)) :=
    tendsto_fst.mul (((HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 analyticAt_id)).hAnalytic2.continuousAt.tendsto.comp (tendsto_coord_nhdsWithin ch hy)).comp tendsto_snd)
  refine ⟨basePointMap_eq_of_rel idealUnit hy a t, fun O hO => ?_, ?_, fun k f ⟨φ, h⟩ => ?_⟩
  · obtain ⟨Ψ, -, -, q⟩ := exists_analytic_coordinate_lift ch idealUnit hbMem (mul_mem12 a (chart2 ch idealUnit hy).1) ((rel_iff_mul_base_point ch idealUnit hy a).1 t)
    filter_upwards [t1.eventually (q O hO), tendsto_snd.eventually eventually_mem_nhdsWithin] with b r m a'
    obtain ⟨z, o, s, -⟩ := r (mul_mem12 a' (chart2 ch idealUnit m).1)
    rw [← rel_iff_mul_base_point ch idealUnit m a'] at s
    rw [basePointMap_eq_of_rel idealUnit m a' s]
    exact ⟨s, o⟩
  · have c : Continuous fun M : SquareMatrix D.n ℂ => D.idx5 M D.y₀ := ((((continuous_const.mul continuous_id).mul continuous_const).mul
      continuous_const).add continuous_const).matrix_det
    rw [automorphyFactor_eq_at_basepoint]
    exact ((c.tendsto _).comp t1).congr fun b => (automorphyFactor_eq_at_basepoint _ _).symm
  obtain ⟨ψ, p1, p2, hPsiSpec⟩ := act2 ch idealUnit hbMem hy a t
  have e : ψ (D.co D.y₀ y) = D.co D.y₀ y' := by
    obtain ⟨z, -, s, e⟩ := (p2 _ univ_mem).self_of_nhdsWithin hy
    rw [← e, ← basePointMap_eq_of_rel idealUnit hy a s, basePointMap_eq_of_rel idealUnit hy a t]
  have j := analyticAt_automorphyFactor (p := D.co D.y₀ y) ((BoundedEntries.const G).mul (HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 analyticAt_id))) D.y₀
  have n := automorphyFactor_ne_zero2 ch idealUnit hy a t
  have n' := (automorphyFactor_eq_at_basepoint G y).symm.trans_ne n
  have u := h.1.comp_of_eq p1 e
  have R : DegreeCompatible (fun ξ => φ (ψ ξ) / D.idx5 (G * D.e2 ξ) D.y₀ ^ k) (weightedPullback D G k f) y := ⟨u.div (j.pow k) (pow_ne_zero k n'), by
    filter_upwards [p2 _ h.2, self_mem_nhdsWithin] with x ⟨z, hOneLeZ2, hzMem10, hzEq4⟩ hx
    rw [weightedPullback, basePointMap_eq_of_rel idealUnit hx a hzMem10, ← hzEq4, ← automorphyFactor_eq_at_basepoint]
    exact congrArg (· / _) hOneLeZ2⟩
  refine ⟨⟨_, R⟩, fun Z => ?_⟩
  have d : fderiv ℂ (fun ξ => φ (ψ ξ)) (D.co D.y₀ y) (V D Z (D.co D.y₀ y)) =
      fderiv ℂ φ (D.co D.y₀ y') (V D (G *ᵥ Z) (D.co D.y₀ y')) := by
    rw [← (hPsiSpec Z).1, ← e]
    exact DFunLike.congr_fun (fderiv_comp _ ((congrArg (DifferentiableAt ℂ φ) e).mpr h.1.differentiableAt) p1.differentiableAt) _
  rw [chainDim_of_degreeCompatible K idealUnit ch hy R, weightedPullback, basePointMap_eq_of_rel idealUnit hy a t, chainDim_of_degreeCompatible K idealUnit ch t.1 h, T, T, fderiv_div_pow (u := fun ξ => φ (ψ ξ))
    (j := fun ξ => D.idx5 (G * D.e2 ξ) D.y₀) u.differentiableAt j.differentiableAt n', d, (hPsiSpec Z).2, ← automorphyFactor_eq_at_basepoint, e,
    mul_div_cancel_right₀ _ n]
  ring

end PureShimura2.scaleFactor5.ChartVectorFieldCalculus
