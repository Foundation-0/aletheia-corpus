/- Reading edition
Defines exponential transport matrices built from nilpotent adjoint actions and derivative
data, proves cube-nilpotence and Killing compatibility identities, and shows the resulting
frame transforms equivariantly under a group element.
-/

import P.SpecialPoints.L.LocalBoundedAnalyticCalculus
import P.SpecialPoints.P.ProjectorFrameInvertibility
import P.PureShimura.J.JacobianWronskianAndAutomorphy

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
open PureShimura2 PureShimura2.L Matrix Complex Filter Topology
open PureShimura2.FunctionalTranscendence (base_scale_input fderiv_eq_jacobian_mulVec)
open PureShimura2.scaleFactor5.ChartVectorFieldCalculus (proj_basepoint_B_mulVec empty2)
variable {D : Datum2} (K : scaleFactor5.LocalAlgebraicChart D) (t : Fin K.N → (Fin K.N → ℂ) → ℂ) (e Ψ : SquareMatrix D.n ℂ) (v : Fin K.N → ℂ)

def jacobianDerivativeContraction : Fin K.N → ℂ := ∑ i, hNoPrimeFactor (base_scale_input t) v ((base_scale_input t v)⁻¹ᵀ i) i
def correctionVector : Vec2 D.n ℂ := killingLift K *ᵥ (2 : ℂ) • jacobianDerivativeContraction K t v
def correctedActionMatrix : SquareMatrix D.n ℂ := D.e2 (K.B *ᵥ v) * D.e2 (correctionVector K t v)
def inverseTransport : SquareMatrix D.n ℂ := D.e2 (-correctionVector K t v) * D.e2 (-(K.B *ᵥ v))
def transformedJacobianFrame : ComplexColumnMatrix D (Fin K.N) := D.e2 (K.B *ᵥ v) * (killingLift K * (base_scale_input t v)ᵀ)
def zetaD := augmentedFrameMatrix K e (correctedActionMatrix K t v) (base_scale_input t v) (base_scale_input t v)⁻¹
def secondDerivData := dualFrameMatrix K e Ψ (correctedActionMatrix K t v) (inverseTransport K t v) (base_scale_input t v) (base_scale_input t v)⁻¹
def SampleDomain (r : Fin K.N) := secondDerivData K t e Ψ v * hNoPrimeFactor (zetaD K t e) v ((base_scale_input t v)⁻¹ᵀ r)
variable {t e Ψ v} {d : Fin K.N → ℂ}
omit K in
theorem e2_neg_mul_self {x : Vec2 D.n ℂ} (h : ad D.L ℂ x ^ 3 = 0) : D.e2 x * D.e2 (-x) = 1 := by
  rw [pow_three] at h
  simp only [Datum2.e2, ad_neg, pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, h, mul_zero]
  module
theorem ad_cube_eq_zero (u : Fin K.N → ℂ) : ad D.L ℂ (killingLift K *ᵥ u) ^ 3 = 0 := matrix_ext_of_dot_mul_vec fun a b => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact congrArg _ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.cube_apply_eq_zero (E := (D.complexAdjoint D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ResidueVector D.mem)
    (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.shift (complex_structure_lift_eigen_I K u)) b)
theorem ad_mul_kill_eq_zero (u : Fin K.N → ℂ) : ad D.L ℂ (killingLift K *ᵥ u) * killingLift K = 0 ∧ K.A * ad D.L ℂ (killingLift K *ᵥ u) = 0 := by
  have a : ad D.L ℂ (killingLift K *ᵥ u) * killingLift K = 0 := by
    have := mul_mul_of_mul_eq (EntrywiseAnalyticAt.P.exists_fourth_roots EntrywiseAnalyticAt.P.base_point_mem_domain (complex_structure_lift_eigen_I K u)) (killingLift K)
    rwa [conj_proj_mul_lift, Matrix.zero_mul] at this
  refine ⟨a, ?_⟩
  rw [← lift_transpose_mul_killing, Matrix.mul_assoc, ← neg_neg (killingMatrix2 D.L ℂ * _), ← ad_transpose_killing, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, a]
  simp
theorem transport_mul_proj_eq : correctedActionMatrix K t v * killingLift K = D.e2 (K.B *ᵥ v) * killingLift K ∧ K.A * inverseTransport K t v = K.A * D.e2 (-(K.B *ᵥ v)) := by
  obtain ⟨a, b⟩ := ad_mul_kill_eq_zero K ((2 : ℂ) • jacobianDerivativeContraction K t v)
  refine ⟨?_, ?_⟩
  · rw [correctedActionMatrix, Matrix.mul_assoc]; congr 1
    simp only [Datum2.e2, correctionVector, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, a, Matrix.mul_zero, smul_zero, add_zero]
  · rw [inverseTransport, ← Matrix.mul_assoc]; congr 1
    simp only [Datum2.e2, correctionVector, sq, ad_neg, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, neg_mul_neg, Matrix.mul_neg, mul_mul_of_mul_eq b, b,
      Matrix.zero_mul, smul_zero, add_zero, neg_zero]
theorem differentiableAt_ad_and_fderiv : EntrywiseDifferentiableAt (fun w => ad D.L ℂ (K.B *ᵥ w)) v ∧ hNoPrimeFactor (fun w => ad D.L ℂ (K.B *ᵥ w)) v d = ad D.L ℂ (K.B *ᵥ d) := by
  have h := fun i j => (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp ((adLinear D.L ℂ).comp K.B.mulVecLin))).hasFDerivAt
    (x := v)
  exact ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => congrArg (· d) (h i j).fderiv⟩
theorem normalized_derivative_equivariant {f : (Fin K.N → ℂ) → Fin K.N → ℂ} (hfDiff : DifferentiableAt ℂ f v) (dt : ∀ b, DifferentiableAt ℂ (t b) (f v))
    (i : ∀ᶠ w in 𝓝 v, ∀ b, t b (f w) = t b w) (n : (base_scale_input t v).det ≠ 0) (n' : (base_scale_input t (f v)).det ≠ 0) {ι : Type} {z : SquareMatrix D.n ℂ}
    {A : (Fin K.N → ℂ) → ComplexColumnMatrix D ι} (a : EntrywiseDifferentiableAt A v) (a' : EntrywiseDifferentiableAt A (f v)) (h : ∀ᶠ w in 𝓝 v, A (f w) = z * A w) (r : Fin K.N) :
    hNoPrimeFactor A (f v) ((base_scale_input t (f v))⁻¹ᵀ r) = z * hNoPrimeFactor A v ((base_scale_input t v)⁻¹ᵀ r) := by
  have c : base_scale_input t (f v) *ᵥ fderiv ℂ f v ((base_scale_input t v)⁻¹ᵀ r) = base_scale_input t v *ᵥ (base_scale_input t v)⁻¹ᵀ r := funext fun b => by
    rw [← fderiv_eq_jacobian_mulVec, ← fderiv_eq_jacobian_mulVec, ← EventuallyEq.fderiv_eq (f₁ := fun w => t b (f w)) (i.mono fun w k => k b), fderiv_fun_comp v (dt b) hfDiff]
    rfl
  have c' := congrArg ((base_scale_input t (f v))⁻¹ *ᵥ ·) c
  simp only [← transpose_mul_apply_eq_mul_vec, mul_nonsing_inv _ n.isUnit, mul_one] at c'
  rw [mulVec_mulVec, nonsing_inv_mul _ n'.isUnit, one_mulVec] at c'
  rw [← c', ← matrixFderiv_comp a' hfDiff, matrixDeriv_congr_eventually h, ((EntrywiseDifferentiableAt.const z).mul a).2, matrixDeriv_const, Matrix.zero_mul, zero_add]
variable (idealUnit : N.domainAutomorphismProperties)
include idealUnit
theorem e2_mem_and_mul_neg_eq_one : harm D.L (D.e2 (K.B *ᵥ v)) ∧ D.e2 (K.B *ᵥ v) * D.e2 (-(K.B *ᵥ v)) = 1 :=
  ⟨((idealUnit D).1 _ (empty2 idealUnit (proj_basepoint_B_mulVec K v))).2, e2_neg_mul_self (empty2 idealUnit (proj_basepoint_B_mulVec K v))⟩
theorem point2 (m : CentralProjectionAndInverse e Ψ) (n : (base_scale_input t v).det ≠ 0) : CoordinateFamily e (correctedActionMatrix K t v) (inverseTransport K t v) (base_scale_input t v) (base_scale_input t v)⁻¹ := by
  have a := m.e2 (x := K.B *ᵥ v) (by rw [mulVec_mulVec, (m.annihilates_chart_matrices K).2.1, zero_mulVec])
  have b := m.e2 (x := correctionVector K t v) (by rw [correctionVector, mulVec_mulVec, (m.annihilates_chart_matrices K).1, zero_mulVec])
  exact ⟨(e2_mem_and_mul_neg_eq_one K idealUnit).1.mul ((idealUnit D).1 _ (ad_cube_eq_zero K _)).2, by
    rw [correctedActionMatrix, inverseTransport, mul_assoc, mul_mul_of_mul_eq (e2_neg_mul_self (x := correctionVector K t v) (ad_cube_eq_zero K _)), one_mul, (e2_mem_and_mul_neg_eq_one K idealUnit).2], nonsing_inv_mul _ n.isUnit,
    by rw [correctedActionMatrix, mul_mul_of_mul_eq a.1, b.1], by rw [correctedActionMatrix, mul_assoc, b.2, a.2]⟩
theorem e2_mul_vec_derivative : EntrywiseDifferentiableAt (fun w => D.e2 (K.B *ᵥ w)) v ∧ hNoPrimeFactor (fun w => D.e2 (K.B *ᵥ w)) v d = D.e2 (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
  have c : ad D.L ℂ (K.B *ᵥ d) * ad D.L ℂ (K.B *ᵥ v) = ad D.L ℂ (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
    rw [← sub_eq_zero, ← ad_bracket_eq_commutator, scaleFactor5.ChartVectorFieldCalculus.ad_mulVec_eq_zero_of_fixed2 (proj_basepoint_B_mulVec K _) (proj_basepoint_B_mulVec K _), ad_zero]
  have z := scaleFactor5.ChartVectorFieldCalculus.degree_blockSum_ge c (empty2 idealUnit (proj_basepoint_B_mulVec K _)) (by rw [← ad_add, ← mulVec_add, empty2 idealUnit (proj_basepoint_B_mulVec K _)])
    (by rw [← ad_sub, ← mulVec_sub, empty2 idealUnit (proj_basepoint_B_mulVec K _)])
  obtain ⟨a, a'⟩ := differentiableAt_ad_and_fderiv K (v := v) (d := d)
  obtain ⟨b, b'⟩ := a.mul a (d := d)
  have h := fun i j => (((a i j).hasFDerivAt.const_add ((1 : SquareMatrix D.n ℂ) i j)).fun_add ((b i j).hasFDerivAt.const_mul (2 : ℂ)⁻¹))
  simp only [Datum2.e2, sq]
  refine ⟨fun i j => (h i j).differentiableAt, Eq.trans (b := hNoPrimeFactor (fun w => ad D.L ℂ (K.B *ᵥ w)) v d + (2 : ℂ)⁻¹ •
    hNoPrimeFactor (fun w => ad D.L ℂ (K.B *ᵥ w) * ad D.L ℂ (K.B *ᵥ w)) v d) (Matrix.ext fun i j => congrArg (· d) (h i j).fderiv) ?_⟩
  rw [b', a', c, add_mul, add_mul, one_mul, smul_mul_assoc, mul_assoc, z]
  module
theorem frame_matrix_derivative (a : EntrywiseDifferentiableAt (base_scale_input t) v) : EntrywiseDifferentiableAt (transformedJacobianFrame K t) v ∧ hNoPrimeFactor (transformedJacobianFrame K t) v d =
    D.e2 (K.B *ᵥ v) * (ad D.L ℂ (K.B *ᵥ d) * (killingLift K * (base_scale_input t v)ᵀ) + killingLift K * (hNoPrimeFactor (base_scale_input t) v d)ᵀ) := by
  obtain ⟨b, b'⟩ := (EntrywiseDifferentiableAt.const (killingLift K)).mul (B := fun w => (base_scale_input t w)ᵀ) (d := d) fun i j => a j i
  obtain ⟨c, c'⟩ := (e2_mul_vec_derivative K idealUnit (d := d)).1.mul b (d := d)
  refine ⟨c, c'.trans ?_⟩
  rw [b', (e2_mul_vec_derivative K idealUnit).2, matrixDeriv_const, Matrix.zero_mul, zero_add, Matrix.mul_add, Matrix.mul_assoc]; rfl
theorem corrected_action_basepoint_eq_sum (a : EntrywiseDifferentiableAt (base_scale_input t) v) (n : (base_scale_input t v).det ≠ 0) :
    correctedActionMatrix K t v *ᵥ permutationTags D.y₀ = (-2 * I) • ∑ i, (hNoPrimeFactor (transformedJacobianFrame K t) v ((base_scale_input t v)⁻¹ᵀ i))ᵀ i := by
  have b : ∑ i, (hNoPrimeFactor (transformedJacobianFrame K t) v ((base_scale_input t v)⁻¹ᵀ i))ᵀ i = D.e2 (K.B *ᵥ v) *ᵥ ((I / 2) • permutationTags D.y₀ + killingLift K *ᵥ jacobianDerivativeContraction K t v) := by
    rw [← diag_bracket_sum_eq_half_I K (nonsing_inv_mul _ n.isUnit), jacobianDerivativeContraction, mulVec_sum, ← Finset.sum_add_distrib, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(frame_matrix_derivative K idealUnit a).2]; rfl
  have c : ad D.L ℂ (correctionVector K t v) *ᵥ permutationTags D.y₀ = -I • correctionVector K t v := by rw [ad_mul_vec_antisymm, neg_smul]; exact congrArg _ (complex_structure_lift_eigen_I K _)
  rw [b, correctedActionMatrix, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  rw [Datum2.e2, sq, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, c, mulVec_smul, ad_mulVec_self, correctionVector, mulVec_smul]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem frame_transpose_killing_eq : (transformedJacobianFrame K t v)ᵀ * killingMatrix2 D.L ℂ = base_scale_input t v * (K.A * D.e2 (-(K.B *ᵥ v))) := by
  have := congrArg (· * D.e2 (-(K.B *ᵥ v))) ((e2_mem_and_mul_neg_eq_one K idealUnit (v := v)).1.killingMatrix2 (e2_mem_and_mul_neg_eq_one K idealUnit).2)
  simp only [mul_assoc, (e2_mem_and_mul_neg_eq_one K idealUnit).2, mul_one] at this
  simp only [transformedJacobianFrame, transpose_mul, transpose_transpose, Matrix.mul_assoc, this, mul_mul_of_mul_eq (lift_transpose_mul_killing K)]
variable (ch : N.BoundedFrobeniusPrime)
include ch
theorem projection_relation {y : Vec2 D.n ℝ} (hy : y ∈ D.X) (x : Vec2 D.n ℂ) : (D.bracket2 y *ᵥ x = x ↔ ∃ u, correctedActionMatrix K t (K.cd y) *ᵥ killingLift K *ᵥ u = x) ∧
    (D.pm y *ᵥ x = 0 ↔ K.A *ᵥ inverseTransport K t (K.cd y) *ᵥ x = 0) := by
  have i := (e2_mem_and_mul_neg_eq_one K idealUnit (v := K.cd y)).2
  have m := EntrywiseAnalyticAt.P.chart_single_step_contraction ch idealUnit hy
  have c := (scaleFactor5.ChartVectorFieldCalculus.pm_mulVec_eq_zero_iff_and_trace_eq (RingHom.id ℂ) EntrywiseAnalyticAt.P.base_point_mem_domain (EntrywiseAnalyticAt.P.chart2 ch idealUnit hy).1 m (D.e2 (-D.co D.y₀ y) *ᵥ x)).1
  simp only [mulVec_mulVec _ (correctedActionMatrix K t _), mulVec_mulVec _ K.A, transport_mul_proj_eq K]
  rw [(K.bij.2 y hy).2.2] at i ⊢
  refine ⟨⟨fun h => ⟨(K.Bᵀ * killingMatrix2 D.L ℂ) *ᵥ ((EntrywiseAnalyticAt.P.E D y)⁻¹ * D.bracket2 y) *ᵥ x, ?_⟩, fun ⟨u, h⟩ => ?_⟩, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_assoc, lift_mul_killing_eq_conj_proj, mulVec_mulVec, mul_assoc, m.b, mul_mul_of_mul_eq (mul_nonsing_inv _ m.u), one_mul, h]
  · rw [← h, ← conj_proj_mul_lift, ← Matrix.mul_assoc, mulVec_mulVec, mul_mul_of_mul_eq m.a]
  · rw [RingHom.coe_id, Function.id_comp, mulVec_mulVec x (EntrywiseAnalyticAt.P.E D y), i, one_mulVec] at c
    rw [← c, ← mulVec_mulVec]
    exact ⟨fun h => by rw [← A_mul_proj_eq_self, ← mulVec_mulVec, h, mulVec_zero], fun h => by rw [← K.exists_fourth_roots.2, ← mulVec_mulVec, h, mulVec_zero]⟩
omit ch in
theorem frame_equivariant_under_gamma (hcLe2 : scaleFactor5.torsionLevelFromThreeBounds) {τ : Fin K.N → Vec2 D.n ℝ → ℂ} {γ : IntGL D.n} (g : IsAut2 D.L D.y₀ γ) (i : ∀ b, ∀ x ∈ D.X, τ b (act2 γ x) = τ b x)
    (hWitness : v ∈ K.Ω) (a : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) v)
    (a' : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) (K.cd (act2 γ (K.pt v)))) :
    transformedJacobianFrame K (fun b w => τ b (K.pt w)) (K.cd (act2 γ (K.pt v))) = EntrywiseAnalyticAt.domainActionMatrix D γ * transformedJacobianFrame K (fun b w => τ b (K.pt w)) v := by
  obtain ⟨witness, -, hProp⟩ := EntrywiseAnalyticAt.P.integral_automorph_props g
  obtain ⟨hy, ev⟩ := K.bij.1 v hWitness
  have hy' := (hProp _ hy).1
  have u := mul_nonsing_inv _ witness.1
  have k : (transformedJacobianFrame K (fun b w => τ b (K.pt w)) (K.cd (act2 γ (K.pt v))))ᵀ * killingMatrix2 D.L ℂ * EntrywiseAnalyticAt.domainActionMatrix D γ =
      (transformedJacobianFrame K (fun b w => τ b (K.pt w)) v)ᵀ * killingMatrix2 D.L ℂ := by
    rw [frame_transpose_killing_eq K idealUnit, frame_transpose_killing_eq K idealUnit]
    refine Matrix.ext_iff_mulVec.2 fun x => funext fun b => ?_
    have c := ((hcLe2 D K _ witness _ hy _ (hProp _ hy)).2.2.2 0 (τ b) ((scaleFactor5.ChartVectorFieldCalculus.chartAnalytic_iff_analyticAt K hy').2 (a' b))).2 x
    have q : (fun w => scaleFactor5.weightedPullback D (EntrywiseAnalyticAt.domainActionMatrix D γ) 0 (τ b) (K.pt w)) =ᶠ[𝓝 v] fun w => τ b (K.pt w) := by
      filter_upwards [K.op.1.mem_nhds hWitness] with w hw
      have hx := (K.bij.1 w hw).1
      rw [scaleFactor5.weightedPullback, (hcLe2 D K _ witness _ hx _ (hProp _ hx)).1, i b _ hx, pow_zero, div_one]
    rw [scaleFactor5.ChartVectorFieldCalculus.chainDim_formula K hy (by rw [ev]; exact ((a b).congr q.symm).differentiableAt), ev, q.fderiv_eq, Nat.cast_zero, zero_mul, zero_mul, sub_zero, scaleFactor5.weightedPullback,
      (hcLe2 D K _ witness _ hy _ (hProp _ hy)).1, scaleFactor5.ChartVectorFieldCalculus.chainDim_formula K hy' (a' b).differentiableAt] at c
    simp only [← mulVec_mulVec, ← fderiv_eq_jacobian_mulVec]
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, div_one] at c
    exact c.symm
  replace k := k.trans (congrArg (_ * ·) (harm.killingMatrix2 witness.2 u).symm)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul] at k
  have := congrArg (fun X : Matrix (Fin K.N) (Fin D.n) ℂ => X * ((EntrywiseAnalyticAt.domainActionMatrix D γ)⁻¹ * (killingMatrix2 D.L ℂ)⁻¹)) k
  simp only [Matrix.mul_assoc, mul_mul_of_mul_eq u, one_mul, k1_2, Matrix.mul_one] at this
  exact transpose_injective this

end PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
