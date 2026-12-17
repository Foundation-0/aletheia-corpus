/- Reading edition
Proves transformation laws for chart jets and Wronskians under scaling, pullbacks, and
rational slash operators, then establishes level-M automorphy and congruence equivariance
for twisted Wronskians.
-/

import P.PureShimura.D.DifferentialRingAndWronskianSpecs
import P.PureShimura.P.PolynomialRelationsAmongAnalyticFunctions
import P.PureShimura.A.AutomorphismsAndHolomorphicCharts
import P.PureShimura.T.ThetaCoefficientsAndJacobiDeterminant
import P.PureShimura.A.ArithmeticActionsOnLieDomains

set_option autoImplicit false
noncomputable section
namespace PureShimura2.heightSubmodule.P
open Matrix Complex Filter Topology HermitianTransfer.B PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab PureShimura2.H
open PureShimura2.LinearGroup (chartJetDet SL)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.FunctionalTranscendence.WronskianJacobian (matrixBlock bounded_generated_field_properties det_matrixBlock killingForm_projector_adjoint killingForm_ad_skew killingForm_mulVec_mulVec adjoint_mulVec_basis_eq_neg_I)
variable {D : Datum2} (c : ThetaCoordinateChange D) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : ProjectiveThetaImageInvariance) {x y : Vec2 D.n ℝ} {g : SquareMatrix D.n ℝ} {α β : SquareMatrix D.n ℚ} {k : ℕ}
  {f f' : Vec2 D.n ℝ → ℂ} {F F' : Fin (c.N + 1) → Vec2 D.n ℝ → ℂ}

theorem aevalTower_congr (e : ∀ x ∈ D.X, f x = f' x) (hy : y ∈ D.X) : aevalTower_aeval_scaled c f y = aevalTower_aeval_scaled c f' y := by
  have : (fun v => f (c.pt v)) =ᶠ[𝓝 (c.cd y)] fun v => f' (c.pt v) :=
    (c.op.1.eventually_mem (c.bij.2 y hy).1).mono fun v h => e _ (c.bij.1 v h).1
  rw [aevalTower_aeval_scaled, aevalTower_aeval_scaled, e y hy, this.fderiv_eq]
theorem derivationMatrix_det_factor (F : Fin (c.N + 1) → Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : chartJetDet c F y = (of fun i => aevalTower_aeval_scaled c (F i) y).det := rfl
theorem wronskian_congr_on_domain (e : ∀ i, ∀ x ∈ D.X, F i x = F' i x) (hy : y ∈ D.X) : chartJetDet c F y = chartJetDet c F' y :=
  congrArg det (congrArg of (funext fun i => aevalTower_congr c (e i) hy))
theorem hZero5 (h : D.EquivariantBasisChanges D α) : hasFamilySizeWithAdvice D (realMatrix α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.basis_change_bijective_surjective h).1.1), L.realMatrix_mul_ad_eq_ad_mul h.2.2⟩, h.2.2.2⟩
theorem realMatrix_map_ofReal2 (α : SquareMatrix D.n ℚ) : (realMatrix α).map ofReal = ratMatrixToComplex α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem action_mem_domain (h : D.EquivariantBasisChanges D α) (hx : x ∈ D.X) : modularAction D α x ∈ D.X := h.2.2.2 x hx
theorem action_mul4 (α β : SquareMatrix D.n ℚ) (x : Vec2 D.n ℝ) : modularAction D (α * β) x = modularAction D α (modularAction D β x) :=
  (congrArg (· *ᵥ x) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem ratMatrixCast_mul (α β : SquareMatrix D.n ℚ) : ratMatrixToComplex (α * β) = ratMatrixToComplex α * ratMatrixToComplex β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem slash_of_integral_eq (γ : IntGL D.n) : exists_lattice_matrix_factorization (castMap2 γ) k f = EntrywiseAnalyticAt.certificateBoxes D γ k f := funext fun x =>
  congrArg₂ (fun a b => f a / D.idx5 b x ^ k) (congrFun (PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast γ) x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem automorphic_of_tuple_coord {M : ℕ} {κ : Type} {θ : Vec2 D.n ℝ → κ → ℂ} (w : HasLocalProductExpansion.LaurentPoly D M θ k) (i : κ) : D.IsAutomorphicForm M k fun x => θ x i :=
  mul_one k ▸ (w.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
theorem automorphic_pow {M : ℕ} (h : D.IsAutomorphicForm M k f) (n : ℕ) : D.IsAutomorphicForm M (n * k) fun x => f x ^ n :=
  ⟨(relMatrix D).pow_mem h.1 n, fun γ i y hy => by simp only [h.2 γ i y hy]; ring⟩
theorem hRowEq {ι β : Type} [DecidableEq ι] (P : β → Prop) {F : ι → β} {f : β} (h : ∀ i, P (F i)) (h' : P f) (j i : ι) :
    P (Function.update F j f i) := (Function.forall_update_iff _ fun _ f => P f).2 ⟨h', fun _ _ => h _⟩ i
theorem mul_eq_add_pred_mul {k j : ℕ} (h : 0 < k) : k * j = j + (k - 1) * j := by
  rw [← one_add_mul, Nat.add_sub_cancel' (show 1 ≤ k from h)]
theorem automorphic_wronskian (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) {M : ℕ} (h : ∀ i, D.IsAutomorphicForm M k (F i)) : D.IsAutomorphicForm M ((c.N + 1) * k + 1) (chartJetDet c F) := wo D c M k F h

section
include cn
theorem spliceComm (a : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) : D.idx5 (g.map ofReal) y ≠ 0 ∧
    ∀ g', D.idx5 (g' * g.map ofReal) y = D.idx5 g' (g *ᵥ y) * D.idx5 (g.map ofReal) y :=
  ((cn D).1 _ (automorphism_map_of_real a.1) y hy _ (((cn D).2.1 _ a).2 y hy)).imp_right And.left
theorem det_ne_zero_of_equivariant (h : D.EquivariantBasisChanges D α) (hy : y ∈ D.X) : D.idx5 (ratMatrixToComplex α) y ≠ 0 := realMatrix_map_ofReal2 α ▸ (spliceComm cn (hZero5 h) hy).1
theorem map_mul_sq (h : D.EquivariantBasisChanges D β) (hx : x ∈ D.X) : exists_lattice_matrix_factorization (α * β) k f x = exists_lattice_matrix_factorization β k (exists_lattice_matrix_factorization α k f) x := by
  have := (spliceComm cn (hZero5 h) hx).2 (ratMatrixToComplex α)
  rw [realMatrix_map_ofReal2] at this
  rw [exists_lattice_matrix_factorization, exists_lattice_matrix_factorization, exists_lattice_matrix_factorization, action_mul4, ratMatrixCast_mul, this, mul_pow, div_div]; rfl
theorem slash_eq_of_invariant {M : ℕ} {γ : IntGL D.n} (h : D.IsAutomorphicForm M k f) (i : γ ∈ D.level2 M) (hx : x ∈ D.X) : EntrywiseAnalyticAt.certificateBoxes D γ k f x = f x := by
  rw [EntrywiseAnalyticAt.certificateBoxes, h.2 γ i x hx]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (finite_coord_valuations_below_one cn (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i) hx).1)
end

include hc ce
theorem base_scale_input (a : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) {A : SquareMatrix c.N ℂ} (e : D.pm (g *ᵥ y) * c.B * A = g.map ofReal * (D.pm y * c.B)) :
    D.idx5 (g.map ofReal) y * A.det = 1 := by
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have u := automorphism_map_of_real a.1
  have ga := automorphism_comm_adjoint a.1 (c.pt v)
  generalize g.map ofReal = g' at *
  have hEigenImpl : ∀ η w, D.complexAdjoint D.y₀ *ᵥ η = I • η →
      bounded_generated_field_properties D (g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = bounded_generated_field_properties D η (c.B *ᵥ w) := fun η w e0 => by
    have f := FunctionalTranscendence.WronskianJacobian.eventual_base_mem c hc ce h e0
    have f' : D.complexAdjoint (g *ᵥ c.pt v) *ᵥ g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η := by
      rw [mulVec_mulVec, ← ga, ← mulVec_mulVec, f, mulVec_smul]
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.w0 (E := (D.complexAdjoint D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.negI_mul_negI
      (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.ResidueVector D.mem) (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.shift (adjoint_mulVec_basis_eq_neg_I c v)) (adjoint_mulVec_basis_eq_neg_I c w)
    have z' : ∀ x, bounded_generated_field_properties D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← killingForm_ad_skew, z, map_zero]
    have h1 : D.pm (g *ᵥ c.pt v) *ᵥ c.B *ᵥ A *ᵥ w = g' *ᵥ D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
      rw [mulVec_mulVec, mulVec_mulVec, e]; simp only [← mulVec_mulVec]
    have h2 : ∀ s t, bounded_generated_field_properties D (g' *ᵥ s) (g' *ᵥ t) = bounded_generated_field_properties D s t := fun s t => by
      rw [killingForm_mulVec_mulVec, L.harm.killingMatrix2 u.2 (mul_nonsing_inv _ u.1)]; exact (toBilin'_apply' _ _ _).symm
    rw [← FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.positive_proj_eq_self_of_eigen_I f', ← killingForm_projector_adjoint, h1, h2, killingForm_projector_adjoint, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.positive_proj_eq_self_of_eigen_I f]
    simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨G, g2, g1⟩ := survives c hc ce base_point_mem_domain
  rw [c.op.2.2.2.2] at g1 g2
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.bracket2 D.y₀ * g' * D.e2 (c.B *ᵥ v) * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀))ᵀ * killingMatrix2 D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = killingMatrix2 D.L ℂ := matrix_ext_of_dot_mul_vec fun u x => by
    have b : ∀ s w, bounded_generated_field_properties D (D.bracket2 D.y₀ *ᵥ s) (c.B *ᵥ w) = bounded_generated_field_properties D s (c.B *ᵥ w) := fun s w => by
      rw [← killingForm_projector_adjoint, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.holoProj_eq_self_of_eigen (adjoint_mulVec_basis_eq_neg_I c w)]
    have a := hEigenImpl _ (G *ᵥ x) (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.adjoint_antiholoProj_eigen D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← killingForm_mulVec_mulVec, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = bounded_generated_field_properties D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, killingForm_projector_adjoint, FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.positive_proj_eq_self_of_eigen_I (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.adjoint_antiholoProj_eigen D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [Datum2.idx5, FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c h]
  exact mul_right_cancel₀ (killing_det_ne_zero D.mem) (this.trans (one_mul _).symm)

theorem exists_jet_transform_mul_comp (a : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) : ∃ T : SquareMatrix c.N ℂ, D.idx5 (g.map ofReal) y * T.det = 1 ∧
    D.pm (g *ᵥ y) * c.B * T = g.map ofReal * (D.pm y * c.B) ∧ ∀ h, D.IsHolomorphicAtIdentity h → ∃ r, ∀ f, D.IsHolomorphicAtIdentity f →
      aevalTower_aeval_scaled c (fun x => h x * f (g *ᵥ x)) y = aevalTower_aeval_scaled c f (g *ᵥ y) ᵥ* matrixBlock (h y) r (h y • T) := by
  obtain ⟨G, g1, g2⟩ := survives c hc ce (a.2 y hy)
  obtain ⟨m1, hmEq, -⟩ := c.bij.2 y hy
  have hShift := shiftDerivation c hc ce a m1 (G := G) (by rw [hmEq]; exact g1)
  rw [hmEq] at hShift
  have e : D.pm (g *ᵥ y) * c.B * (G * (g.map ofReal * (D.pm y * c.B))) = g.map ofReal * (D.pm y * c.B) := by
    rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← automorphism_comm_projection a.1]
    exact ext_iff_mulVec.2 fun w => by simp only [← mulVec_mulVec, projection_idempotent2 hy]
  generalize G * (g.map ofReal * (D.pm y * c.B)) = T at hShift e
  have d := fun f (a : D.IsHolomorphicAtIdentity f) y hy => (((holomorphic_iff_chart c).1 a).differentiableAt (c.op.1.mem_nhds (c.bij.2 y hy).1)).hasFDerivAt
  refine ⟨T, base_scale_input c hc ce a hy e, e, fun h o => ⟨fun q => fderiv ℂ (fun v => h (c.pt v)) (c.cd y) (Pi.single q 1), fun f o' => ?_⟩⟩
  refine Eq.trans ?_ (congrFun (FunctionalTranscendence.WronskianJacobian.localMatrix_mul_matrixBlock (fun _ => f (g *ᵥ y))
    (fun _ => fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y))) _ _ _) 0).symm
  have b := (d h o y hy).mul (HasFDerivAt.comp (g := fun v => f (c.pt v)) (c.cd y)
    (by rw [hmEq]; exact d f o' _ (a.2 y hy)) hShift)
  rw [aevalTower_aeval_scaled, (b.congr_of_eventuallyEq (f₁ := fun v => h (c.pt v) * f (g *ᵥ c.pt v)) ((c.op.1.eventually_mem m1).mono fun v hvMem => by
    simp only [Pi.mul_apply, Function.comp, (c.bij.2 _ (a.2 _ (c.bij.1 v hvMem).1)).2.1])).fderiv, mul_comm]
  refine congrArg (Fin.cons _) (funext fun q => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp, hmEq, (c.bij.2 _ (a.2 y hy)).2.1, smul_mulVec, map_smul]
  exact add_comm _ _

theorem wronskian_mul_comp_eq (a : hasFamilySizeWithAdvice D g) (hy : y ∈ D.X) (o : D.IsHolomorphicAtIdentity f) (o' : ∀ i, D.IsHolomorphicAtIdentity (F i)) :
    chartJetDet c (fun i x => f x * F i (g *ᵥ x)) y * D.idx5 (g.map ofReal) y = f y ^ (c.N + 1) * chartJetDet c F (g *ᵥ y) := by
  obtain ⟨T, j, -, h⟩ := exists_jet_transform_mul_comp c hc ce a hy
  obtain ⟨r, h⟩ := h f o
  rw [derivationMatrix_det_factor, derivationMatrix_det_factor, show (of fun i => aevalTower_aeval_scaled c (fun x => f x * F i (g *ᵥ x)) y) =
    (of fun i => aevalTower_aeval_scaled c (F i) (g *ᵥ y)) * matrixBlock (f y) r (f y • T) from funext fun i => h _ (o' i), det_mul, det_matrixBlock, det_smul,
    Fintype.card_fin]
  linear_combination f y ^ (c.N + 1) * (of fun i => aevalTower_aeval_scaled c (F i) (g *ᵥ y)).det * j

include cn
theorem wronskian_mul (hy : y ∈ D.X) (o : D.IsHolomorphicAtIdentity f) (o' : ∀ i, D.IsHolomorphicAtIdentity (F i)) :
    chartJetDet c (fun i x => f x * F i x) y = f y ^ (c.N + 1) * chartJetDet c F y := by
  have := wronskian_mul_comp_eq c hc ce (g := 1) ⟨⟨by simp, by simp⟩, by simp⟩ hy o o'
  rw [Matrix.map_one _ ofReal_zero ofReal_one, matrixPointMap_one cn hy, mul_one] at this
  simpa only [one_mulVec] using this
omit hc ce in
theorem holomorphic_inv_factor_pow (h : D.EquivariantBasisChanges D α) (k : ℕ) : D.IsHolomorphicAtIdentity fun x => 1 / D.idx5 (ratMatrixToComplex α) x ^ k :=
  holomorphic_div_pow (f := fun _ => 1) ((relMatrix D).one_mem).1 (matrixPointMap_mem_polyGrowth cn _).1 (fun _ => det_ne_zero_of_equivariant cn h) k
theorem wronskian_slash_eq (h : D.EquivariantBasisChanges D α) (hy : y ∈ D.X) (o : ∀ i, D.IsHolomorphicAtIdentity (F i)) :
    chartJetDet c (fun i => exists_lattice_matrix_factorization α k (F i)) y = exists_lattice_matrix_factorization α ((c.N + 1) * k + 1) (chartJetDet c F) y := by
  have := wronskian_mul_comp_eq c hc ce (hZero5 h) hy (holomorphic_inv_factor_pow cn h k) o
  have j := det_ne_zero_of_equivariant cn h hy
  rw [realMatrix_map_ofReal2] at this
  rw [wronskian_congr_on_domain c (F := fun i => exists_lattice_matrix_factorization α k (F i)) (F' := fun i x => 1 / D.idx5 (ratMatrixToComplex α) x ^ k * F i (realMatrix α *ᵥ x))
    (fun i x _ => (one_div_mul_eq_div _ _).symm) hy,
    eq_div_of_mul_eq j this, exists_lattice_matrix_factorization, pow_succ _ (_ * k), pow_mul', _root_.one_div_pow, one_div_mul_eq_div, div_div]
  rfl

omit hc ce cn in
theorem exists_level_wronskian_automorphic (lv : PureShimura2.F.CanonicalHeights2) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (sl : SL) {C : D.ThetaFamilyData} (w : HasLocalProductExpansion.LaurentPoly D 3 (C.θ 3) k) (h : D.EquivariantBasisChanges D α) : ∃ M, 0 < M ∧ 3 ∣ M ∧
    (∀ i, D.IsAutomorphicForm M k (exists_lattice_matrix_factorization α k (exceptionRateNNReal C i))) ∧ ∀ a, D.IsAutomorphicForm M (k * ((c.N + 1) * k + 1)) (wronskianProductTerm C c k α a) := by
  obtain ⟨M, p, s⟩ := (sl D α h).1 3 three_pos
  have a1 : ∀ i, D.IsAutomorphicForm (3 * M) k (exceptionRateNNReal C i) := fun i => homogeneousCoeffs_of_level_dvd lv (dvd_mul_right _ _) (automorphic_of_tuple_coord w i)
  have a2 : ∀ i, D.IsAutomorphicForm (3 * M) k (exists_lattice_matrix_factorization α k (exceptionRateNNReal C i)) := fun i => homogeneousCoeffs_of_level_dvd lv (dvd_mul_left _ _) (s k (exceptionRateNNReal C i) (automorphic_of_tuple_coord w i))
  refine ⟨3 * M, by positivity, dvd_mul_right _ _, a2, fun a => ?_⟩
  have a3 : ∀ i, D.IsAutomorphicForm (3 * M) k ((exceptionRateNNReal C ∘ a.1) i) := fun i => a1 (a.1 i)
  have := homogeneous_mul (automorphic_wronskian c wo (hRowEq _ a3 (a2 a.2.2) a.2.1)) (automorphic_pow (automorphic_wronskian c wo a3) (k - 1))
  rw [mul_eq_add_pred_mul w.1]
  unfold wronskianProductTerm
  exact this

omit c in
theorem bounded_growth (lv : PureShimura2.F.CanonicalHeights2) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (sl : SL) : TwistedWronskianAutomorphy := fun D C c k w α h a => by
  obtain ⟨M, -, -, a1, a2⟩ := exists_level_wronskian_automorphic c lv wo sl w h
  refine ⟨(a2 a).1, fun γ i x hx => ⟨?_, ?_⟩⟩
  · refine congrArg (· * _) (wronskian_congr_on_domain c (fun j y hy => ?_) hx)
    rcases eq_or_ne j a.2.1 with rfl | n
    · rw [Function.update_self, Function.update_self, map_mul_sq cn h hy, slash_of_integral_eq, exists_lattice_matrix_factorization, exists_lattice_matrix_factorization,
        slash_eq_of_invariant cn (f := exceptionRateNNReal C a.2.2) (automorphic_of_tuple_coord w _) i (action_mem_domain h hy)]
    · rw [Function.update_of_ne n, Function.update_of_ne n]
  have g := (lv D 3).2 γ (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence i)
  have t : ∀ i, ∀ y ∈ D.X, exceptionRateNNReal C i y = exists_lattice_matrix_factorization (castMap2 γ) k (exceptionRateNNReal C i) y := fun j y hy => by
    rw [slash_of_integral_eq]; exact (slash_eq_of_invariant cn (automorphic_of_tuple_coord w j) i hy).symm
  have e1 := wronskian_slash_eq c hc ce cn (k := k) (F := exceptionRateNNReal C ∘ a.1) g hx fun _ => (automorphic_of_tuple_coord w _).1.1
  have e2 := wronskian_slash_eq c hc ce cn (k := k) (F := Function.update (exceptionRateNNReal C ∘ a.1) a.2.1 (exists_lattice_matrix_factorization α k (exceptionRateNNReal C a.2.2))) g hx
    ((Function.forall_update_iff _ fun _ f => D.IsHolomorphicAtIdentity f).2 ⟨(a1 _).1.1, fun _ _ => (automorphic_of_tuple_coord w _).1.1⟩)
  rw [wronskianProductTerm, (wronskian_congr_on_domain c (F := exceptionRateNNReal C ∘ a.1) (fun j => t (a.1 j)) hx).trans e1, (wronskian_congr_on_domain c (F := Function.update (exceptionRateNNReal C ∘ a.1) a.2.1
    (exists_lattice_matrix_factorization (α * castMap2 γ) k (exceptionRateNNReal C a.2.2))) (fun j y hy => ?_) hx).trans e2, slash_of_integral_eq, slash_of_integral_eq, EntrywiseAnalyticAt.certificateBoxes, EntrywiseAnalyticAt.certificateBoxes,
    EntrywiseAnalyticAt.certificateBoxes, wronskianProductTerm, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, ← mul_one_add, Nat.add_sub_cancel' (show 1 ≤ k from w.1), mul_comm k]
  rcases eq_or_ne j a.2.1 with rfl | n
  · rw [Function.update_self, Function.update_self, map_mul_sq cn g hy]
  · rw [Function.update_of_ne n, Function.update_of_ne n]; exact t _ y hy

end PureShimura2.heightSubmodule.P
