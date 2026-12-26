/- Reading edition
Computes determinants of block matrices and scaled local matrices, proves Killing form
skew-symmetry under adjoint maps, and assembles a determinant identity for arithmetic
actions into a bounded Wronskian power expansion.
-/

import P.PureShimura.B.BoundedDomainChartGrowth

set_option autoImplicit false
noncomputable section
namespace PureShimura2.FunctionalTranscendence.WronskianJacobian
open Matrix Complex Filter Topology HermitianTransfer.B PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial PureShimura2.FunctionalTranscendence.MatrixAnalyticity PureShimura2.FunctionalTranscendence.BoundedDomainChart

section
variable {N : ℕ}
def matrixBlock (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of (Fin.cons (Fin.cons a r) fun p => Fin.cons 0 (M p))
lemma det_matrixBlock (a : ℂ) (r : Fin N → ℂ) (M : Matrix (Fin N) (Fin N) ℂ) : (matrixBlock a r M).det = a * M.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun p _ => by
    rw [show matrixBlock a r M p.succ 0 = 0 from rfl, mul_zero, zero_mul], add_zero]
  exact congrArg (· * M.det) (one_mul a)
def augmentedFunctionalMatrix (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  of fun i => Fin.cons (x i) fun p => l i (Pi.single p 1)
lemma localMatrix_mul_matrixBlock (x : Fin (N + 1) → ℂ) (l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ) (a : ℂ) (r : Fin N → ℂ)
    (M : Matrix (Fin N) (Fin N) ℂ) :
    augmentedFunctionalMatrix x l * matrixBlock a r M = of fun i => Fin.cons (x i * a) fun q => x i * r q + l i (M *ᵥ Pi.single q 1) := by
  ext i j
  rw [mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ((congrArg _ (Finset.sum_eq_zero fun p _ => mul_zero _)).trans (add_zero _))
    (fun q => congrArg (x i * r q + ·) ?_) j
  rw [pi_eq_sum_univ' (M *ᵥ Pi.single q 1), map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul, mulVec_single_one]
  exact mul_comm _ _
lemma det_localMatrix_scale {x x' : Fin (N + 1) → ℂ} {l l' : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {s : ℂ} {μ : (Fin N → ℂ) → ℂ}
    {M : Matrix (Fin N) (Fin N) ℂ} (a : ∀ i, x' i = s * x i) (b : ∀ i w, l' i (M *ᵥ w) = s * l i w + x i * μ w) :
    (augmentedFunctionalMatrix x' l').det * M.det = s ^ (N + 1) * (augmentedFunctionalMatrix x l).det := by
  have : augmentedFunctionalMatrix x' l' * matrixBlock 1 0 M = augmentedFunctionalMatrix x l * matrixBlock s (fun q => μ (Pi.single q 1)) (s • 1) := by
    rw [localMatrix_mul_matrixBlock, localMatrix_mul_matrixBlock]
    refine congrArg of (funext fun i => congrArg₂ _ (by rw [a, mul_one, mul_comm]) (funext fun q => ?_))
    rw [b, smul_mulVec, one_mulVec, map_smul, Pi.zero_apply, mul_zero, zero_add, add_comm, smul_eq_mul]
  have := congrArg det this
  rw [det_mul, det_mul, det_matrixBlock, det_matrixBlock, one_mul, det_smul, det_one, mul_one, Fintype.card_fin] at this
  rw [this]; ring
end

variable {D : Datum2}
variable (D) in
def bounded_generated_field_properties : Vec2 D.n ℂ →ₗ[ℂ] Vec2 D.n ℂ →ₗ[ℂ] ℂ := toBilin' (killingMatrix2 D.L ℂ)
lemma killingForm_mulVec_mulVec (S T : SquareMatrix D.n ℂ) (x y : Vec2 D.n ℂ) : bounded_generated_field_properties D (S *ᵥ x) (T *ᵥ y) = x ⬝ᵥ (Sᵀ * killingMatrix2 D.L ℂ * T) *ᵥ y := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  exact toBilin'_apply' _ _ _
lemma killingForm_ad_skew (a x y : Vec2 D.n ℂ) : bounded_generated_field_properties D x (ad D.L ℂ a *ᵥ y) = -bounded_generated_field_properties D (ad D.L ℂ a *ᵥ x) y := by
  have e := killingForm_mulVec_mulVec 1 (ad D.L ℂ a) x y
  have e' := killingForm_mulVec_mulVec (ad D.L ℂ a) 1 x y
  rw [one_mulVec] at e e'
  rw [e, e', transpose_one, one_mul, mul_one, eq_neg_of_add_eq_zero_left (ad_skew_killing a), neg_mulVec, dotProduct_neg, neg_neg]
lemma killingForm_projector_adjoint (y : Vec2 D.n ℝ) (x x' : Vec2 D.n ℂ) : bounded_generated_field_properties D x (D.pm y *ᵥ x') = bounded_generated_field_properties D (D.bracket2 y *ᵥ x) x' := by
  simp only [holoProj_mulVec_eq, antiholoProj_mulVec_eq, Datum2.complexAdjoint, map_smul, map_sub, map_add, map_neg, killingForm_ad_skew, LinearMap.smul_apply, LinearMap.add_apply,
    LinearMap.neg_apply, smul_eq_mul]
  ring
lemma complexify_intCast_mulVec (γ : IntGL D.n) (y : Vec2 D.n ℝ) : permutationTags (hgZero2 ℝ γ *ᵥ y) = hgZero2 ℂ γ *ᵥ permutationTags y := funext fun i => by
  simp [permutationTags, mulVec, dotProduct]
lemma mem_polynomialGrowth_of_eqOn {f f' : Vec2 D.n ℝ → ℂ} (h : f ∈ D.polynomialGrowthFunctions) (e : ∀ y ∈ D.X, f' y = f y) : f' ∈ D.polynomialGrowthFunctions :=
  let ⟨⟨φ, a, b⟩, C, k, d⟩ := h
  ⟨⟨φ, a, fun y hy => (e y hy).trans (b y hy)⟩, C, k, fun y hy => e y hy ▸ d y hy⟩

variable (c : ThetaCoordinateChange D) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility)
lemma adjoint_mulVec_basis_eq_neg_I (w : Fin c.N → ℂ) : D.complexAdjoint D.y₀ *ᵥ c.B *ᵥ w = -I • c.B *ᵥ w := by
  rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact adjoint_holoProj_eigen D.mem _
include hc ce

lemma span_bounded_elements_eq_top (x : Vec2 D.n ℂ) : ∃ w, c.B *ᵥ w = D.pm D.y₀ *ᵥ x := by
  have e := adjoint_holoProj_eigen D.mem x
  generalize D.pm D.y₀ *ᵥ x = ξ at *
  obtain ⟨t, t0, h⟩ := ((show Tendsto (fun t : ℝ => t • realPartLm _ ξ) (𝓝 0) (𝓝 0) from
    Continuous.tendsto' (by fun_prop) _ _ (zero_smul _ _)).eventually (eventually_mem_of_mem_pp D.mem (zero_mem_ball D.mem))).exists_gt
  have h := h (Submodule.smul_mem _ _ (re_mem_pp_of_eigen e).1)
  have := (c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)).2.2.trans ((ce D _ basePoint_mem).2.2 _ h).1
  rw [← map_smul, (re_mem_pp_of_eigen (L := D.L) (J := D.y₀) (ξ := t • ξ) (by
    rw [mulVec_smul, show ad D.L ℂ (permutationTags D.y₀) *ᵥ ξ = _ from e, smul_comm])).2] at this
  exact ⟨t⁻¹ • _, by rw [mulVec_smul, this, inv_smul_smul₀ t0.ne']⟩

variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω)
include h
lemma pair2 {u : Vec2 D.n ℂ} (e : D.complexAdjoint (c.pt v) *ᵥ u = I • u) (w : Fin c.N → ℂ) :
    bounded_generated_field_properties D u (permutationTags (fderiv ℝ c.pt v w)) = I * bounded_generated_field_properties D u (c.B *ᵥ w) := by
  have k := congrArg (bounded_generated_field_properties D u) (biquadratic_eval_difference_bounds hc ce c.B (c.hAnalytic2.1 v h).differentiableAt
    ((c.op.1.eventually_mem h).mono fun x hx => ⟨(c.bij.1 x hx).1, coord_pt_eq_mulVec c hx⟩) rfl w)
  have r := (rel hc ce basePoint_mem (c.bij.1 v h).1).2
  rw [coord_pt_eq_mulVec c h] at r
  have z : ad D.L ℂ _ *ᵥ u = 0 := w0 (E := (D.complexAdjoint (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I
    (ResidueVector (mem_periodPoints_of_mem_domain (c.bij.1 v h).1)) (shift r) e
  have e : ad D.L ℂ (permutationTags (c.pt v)) *ᵥ u = I • u := e
  rw [ad_eq_ad_linear, map_sub, sub_mulVec, ← ad_eq_ad_linear, ← ad_eq_ad_linear, e, sub_eq_zero] at z
  rw [ad_mul_vec_antisymm (c.B *ᵥ w)] at k
  simp only [map_add, map_sub, map_neg, map_smul, killingForm_ad_skew, ← z, e, LinearMap.smul_apply, smul_eq_mul] at k
  linear_combination (I / 2) * k + (bounded_generated_field_properties D u (permutationTags (fderiv ℝ c.pt v w)) - I * bounded_generated_field_properties D u (c.B *ᵥ w)) * I_mul_I

lemma eventual_base_mem {η : Vec2 D.n ℂ} (e : D.complexAdjoint D.y₀ *ᵥ η = I • η) :
    D.complexAdjoint (c.pt v) *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • D.e2 (c.B *ᵥ v) *ᵥ η := by
  have r := (rel hc ce basePoint_mem (c.bij.1 v h).1).2
  rw [coord_pt_eq_mulVec c h] at r
  have s := shift (adjoint_mulVec_basis_eq_neg_I c v)
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ η = 0 :=
    cube_apply_eq_zero (E := (D.complexAdjoint D.y₀).mulVecLin) (W := (ad D.L ℂ (c.B *ᵥ v)).mulVecLin) negI_mul_negI (ResidueVector D.mem) s η
  have e : ad D.L ℂ (permutationTags D.y₀) *ᵥ η = I • η := e
  refine k1_2 (E := (D.complexAdjoint (c.pt v)).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (ResidueVector (mem_periodPoints_of_mem_domain (c.bij.1 v h).1))
    (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, ad_eq_ad_linear (_ - _), map_sub, map_add, map_smul, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.complexAdjoint (c.pt v) *ᵥ _)) ?_
  simp only [← ad_eq_ad_linear, Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module

theorem base_scale_input {γ : IntGL D.n} (g : IsAut2 D.L D.y₀ γ) : D.idx5 (hgZero2 ℂ γ) (c.pt v) *
    (LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (act2 γ (c.pt v))) v).toLinearMap).det = 1 := by
  obtain ⟨m1, hPreimageMem, -⟩ := c.bij.2 _ (arithmeticAction_mem_of_terms g (c.bij.1 v h).1)
  have e1 := (HasFDerivAt.comp (g := c.pt) (f := fun v => c.cd (act2 γ (c.pt v))) v
    (c.hAnalytic2.1 _ m1).differentiableAt.hasFDerivAt
    ((c.holomorphic γ g v h).differentiableAt.hasFDerivAt.restrictScalars ℝ)).unique
      (((LinearMap.toContinuousLinearMap (hgZero2 ℝ γ).mulVecLin).hasFDerivAt.comp v
        (c.hAnalytic2.1 v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
          ((c.op.1.eventually_mem h).mono fun x hx => (c.bij.2 _ (arithmeticAction_mem_of_terms g (c.bij.1 x hx).1)).2.1))
  generalize hA : LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (act2 γ (c.pt v))) v).toLinearMap = A
  have e2 : ∀ w, fderiv ℝ c.pt (c.cd (act2 γ (c.pt v))) (A *ᵥ w) = hgZero2 ℝ γ *ᵥ fderiv ℝ c.pt v w := fun w => by
    rw [← hA, LinearMap.toMatrix'_mulVec]; exact congrArg (· w) e1
  have hEigenImpl : ∀ η w, D.complexAdjoint D.y₀ *ᵥ η = I • η →
      bounded_generated_field_properties D (hgZero2 ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = bounded_generated_field_properties D η (c.B *ᵥ w) := fun η w e => by
    have f := eventual_base_mem c hc ce h e
    have p := pair2 c hc ce m1 (u := hgZero2 ℂ γ *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (by
      rw [hPreimageMem, Datum2.complexAdjoint, act2, complexify_intCast_mulVec, mulVec_mulVec, ← cast_matrix_intertwines_ad g, ← mulVec_mulVec, ← mulVec_smul]
      exact congrArg _ f) (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := w0 (E := (D.complexAdjoint D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) negI_mul_negI
      (ResidueVector D.mem) (shift (adjoint_mulVec_basis_eq_neg_I c v)) (adjoint_mulVec_basis_eq_neg_I c w)
    have z' : ∀ x, bounded_generated_field_properties D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← killingForm_ad_skew, z, map_zero]
    rw [e2, complexify_intCast_mulVec, killingForm_mulVec_mulVec, cast_matrix_preserves_killing g, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((pair2 c hc ce h f w).symm.trans p)]
    simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨G, hG⟩ : ∃ G, G = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * G = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := span_bounded_elements_eq_top c hc ce x
    rw [hG, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : G * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hG, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.bracket2 D.y₀ * hgZero2 ℂ γ * D.e2 (c.B *ᵥ v) * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀))ᵀ * killingMatrix2 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = killingMatrix2 D.L ℂ := matrix_ext_of_dot_mul_vec fun u x => by
    have b : ∀ s w, bounded_generated_field_properties D (D.bracket2 D.y₀ *ᵥ s) (c.B *ᵥ w) = bounded_generated_field_properties D s (c.B *ᵥ w) := fun s w => by
      rw [← killingForm_projector_adjoint, holoProj_eq_self_of_eigen (adjoint_mulVec_basis_eq_neg_I c w)]
    have a := hEigenImpl _ (G *ᵥ x) (adjoint_antiholoProj_eigen D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← killingForm_mulVec_mulVec, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = bounded_generated_field_properties D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, killingForm_projector_adjoint, positive_proj_eq_self_of_eigen_I (adjoint_antiholoProj_eigen D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [Datum2.idx5, coord_pt_eq_mulVec c h]
  exact mul_right_cancel₀ (killing_det_ne_zero D.mem) (this.trans (one_mul _).symm)

omit h c in
theorem bounded_wronskian_power_expansion (hFinMod : DefiningMatrixHeightBound) : BoundedWronskianPowerExpansion := fun D c M k f hf => by
  obtain ⟨𝓗, h1, h2, -, h3⟩ := hFinMod D c
  have m : ∀ i, (fun v => f i (c.pt v)) ∈ 𝓗 := fun i =>
    (h1 _).2 (mem_polynomialGrowth_of_eqOn (hf i).1 fun y hy => congrArg (f i) (c.bij.2 y hy).2.1)
  have hAnalytic2 : ∀ i, AnalyticOnNhd ℂ (fun v => f i (c.pt v)) c.Ω := fun i => (h3 _).1 (hf i).1.1
  refine ⟨?_, fun γ hγ y hy => ?_⟩
  · let W : Matrix (Fin (c.N + 1)) (Fin (c.N + 1)) 𝓗 :=
      of fun i => Fin.cons ⟨_, m i⟩ fun p => ⟨_, h2 _ (m i) (Pi.single p 1)⟩
    refine mem_polynomialGrowth_of_eqOn ((h1 _).1 W.det.2) fun y hy => Eq.trans (congrArg det (Matrix.ext fun i j => ?_))
      (RingHom.map_det ((Pi.evalRingHom _ (c.cd y)).comp 𝓗.val.toRingHom) W).symm
    exact Fin.cases (congrArg (f i) (c.bij.2 y hy).2.1.symm) (fun _ => rfl) j
  have g := isAut_of_mem_congruence hγ
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have hAnalyticPow : AnalyticAt ℂ (fun v => D.idx5 (hgZero2 ℂ γ) (c.pt v) ^ k) v := by
    have a : AnalyticMatrixAt ℂ (fun v => ad D.L ℂ (c.B *ᵥ v)) v := .ad D.L (ratio_scalar_descends c.B.mulVecLin v)
    refine ((((((AnalyticMatrixAt.const (D.bracket2 D.y₀ * hgZero2 ℂ γ)).mul (((AnalyticMatrixAt.const 1).add a).add (a.exists_lattice_matrix_factorization.smul (2 : ℂ)⁻¹))).mul
      (.const (D.bracket2 D.y₀))).add (.const (1 - D.bracket2 D.y₀))).det.congr
        ((c.op.1.eventually_mem h).mono fun x hx => ?_)).pow k :)
    beta_reduce
    rw [Datum2.idx5, coord_pt_eq_mulVec c hx, Datum2.e2]
  have e := det_localMatrix_scale (x := fun i => f i (c.pt v)) (x' := fun i => f i (act2 γ (c.pt v)))
    (l := fun i => fderiv ℂ (fun v => f i (c.pt v)) v)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd (act2 γ (c.pt v))))
    (μ := fderiv ℂ (fun v => D.idx5 (hgZero2 ℂ γ) (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ (fun v => c.cd (act2 γ (c.pt v))) v).toLinearMap)
    (fun i => (hf i).2 γ hγ _ hy) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) (f := fun v => c.cd (act2 γ (c.pt v))) v
        (hAnalytic2 i _ (c.bij.2 _ (arithmeticAction_mem_of_terms g hy)).1).differentiableAt.hasFDerivAt
        (c.holomorphic γ g v h).differentiableAt.hasFDerivAt).unique
          ((hAnalyticPow.differentiableAt.hasFDerivAt.mul (hAnalytic2 i v h).differentiableAt.hasFDerivAt).congr_of_eventuallyEq
            ((c.op.1.eventually_mem h).mono fun x hx => (congrArg (f i) (c.bij.2 _ (arithmeticAction_mem_of_terms g (c.bij.1 x hx).1)).2.1).trans
              ((hf i).2 γ hγ _ (c.bij.1 x hx).1))))
  have j := base_scale_input c hc ce h g
  beta_reduce
  rw [(c.bij.1 v h).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc]
  exact ((congrArg _ e.symm).trans ((mul_left_comm _ _ _).trans ((congrArg _ j).trans (mul_one _)))).symm

end PureShimura2.FunctionalTranscendence.WronskianJacobian
