/- Reading edition
Defines Wronskian-type determinants of sections in local charts and proves vanishing for
proportional derivatives, Jacobian transformation laws, flow chart behaviour, and
continuity of determinants.
-/

import P.PureShimura.C.ComplexComboNormEstimates
import P.PureShimura.W.WronskianJacobianDeterminants

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.H
open Matrix Complex Filter Topology HermitianTransfer.B PureShimura2.FunctionalTranscendence.HasBoundedAnnihilatingPolynomial PureShimura2.FunctionalTranscendence.BoundedDomainChart PureShimura2.FunctionalTranscendence.WronskianJacobian
open FunctionalTranscendence (ThetaCoordinateChange)
open EntrywiseAnalyticAt (BoundedEquationFamily SideFactorFamily)
open N (isAutomorphismMatrix movesTo)
open N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff mul_mem12 killing_invariant_of_automorphism)
open EntrywiseAnalyticAt.Y (chosenPoint movesTo_movedPoint sigma_equivariant chosenPoint_eq rational_action_mul norm_ex_div_two_mul)
open Siegel2 (ex)
open scoped N.NilpotentOrbitDegeneration
variable {D : Datum2} {y : Vec2 D.n ℝ} {g : SquareMatrix D.n ℂ} {M k : ℕ}

theorem scaling_zero_iff_components : Lie.Comparison2 := L.cayley_param_bijection
theorem lie_property : Lie.PeriodDomainCompatibility := L.lie_domain_chart_structure
theorem guardedPhi : SideFactorFamily := EntrywiseAnalyticAt.Y.guardedPhi selectCoordinateBlock idealUnit hbMem dist_sq_le_of_segment
theorem hasDerivAt_mulVec_const (A : SquareMatrix D.n ℂ) {Y : ℝ → Vec2 D.n ℂ} {Y' : Vec2 D.n ℂ} (h : HasDerivAt Y Y' 0) : HasDerivAt (fun t => A *ᵥ Y t) (A *ᵥ Y') 0 :=
  ((LinearMap.toContinuousLinearMap A.mulVecLin).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
theorem deriv_eigen_pairing_zero {Y W : ℝ → Vec2 D.n ℂ} {Y' W' u : Vec2 D.n ℂ} (a : HasDerivAt Y Y' 0) (b : HasDerivAt W W' 0) (hy : y ∈ D.X) (z : Y 0 = permutationTags y)
    (r : ∀ᶠ t in 𝓝 0, ad D.L ℂ (Y t) *ᵥ W t = I • W t) (e : ad D.L ℂ (permutationTags y) *ᵥ u = I • u) : bounded_generated_field_properties D u W' = 0 := by
  have d : HasDerivAt (fun t => ad D.L ℂ (Y t) *ᵥ W t) (ad D.L ℂ (Y 0) *ᵥ W' + ad D.L ℂ Y' *ᵥ W 0) 0 := by
    simp only [ad, sum_mulVec, smul_mulVec, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pi.1 a i).fun_smul (hasDerivAt_mulVec_const _ b)
  have k := congrArg (bounded_generated_field_properties D u) (d.unique ((b.fun_const_smul I).congr_of_eventuallyEq r))
  have hPhiZero8 := r.self_of_nhds
  rw [z] at hPhiZero8 k
  have z' : ad D.L ℂ (W 0) *ᵥ u = 0 := w0 (E := (D.complexAdjoint y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (ResidueVector (mem_periodPoints_of_mem_domain hy)) (shift hPhiZero8) e
  rw [ad_mul_vec_antisymm Y'] at k
  simp only [map_add, map_neg, map_smul, killingForm_ad_skew, z', e, LinearMap.smul_apply, smul_eq_mul, map_zero, LinearMap.zero_apply] at k
  linear_combination (I / 2) * k + bounded_generated_field_properties D u W' * I_mul_I
theorem det_zero_of_proportional {N : ℕ} {x : Fin (N + 1) → ℂ} {l : Fin (N + 1) → (Fin N → ℂ) →L[ℂ] ℂ} {n : Fin N → ℂ} {μ : ℂ} (z : n ≠ 0)
    (h : ∀ i, l i n = x i * μ) : (augmentedFunctionalMatrix x l).det = 0 :=
  exists_mulVec_eq_zero_iff.1 ⟨Fin.cons (-μ) n, fun e => z (funext fun p => congrFun e p.succ), funext fun i => by
    rw [mulVec, dotProduct, Fin.sum_univ_succ]
    change x i * -μ + ∑ p, l i (Pi.single p 1) * n p = 0
    rw [mul_neg, ← h, neg_add_eq_zero]
    conv_lhs => rw [pi_eq_sum_univ' n, map_sum]
    exact Finset.sum_congr rfl fun p _ => (map_smul _ _ _).trans (mul_comm _ _)⟩

variable (c : ThetaCoordinateChange D)
def wronskianDet2 (f : Fin (c.N + 1) → Vec2 D.n ℝ → ℂ) (y : Vec2 D.n ℝ) : ℂ :=
  (augmentedFunctionalMatrix (fun i => f i y) fun i => fderiv ℂ (fun v => f i (c.pt v)) (c.cd y)).det
theorem differentiableAt_chart_comp {f : Vec2 D.n ℝ → ℂ} (h : D.IsHolomorphicAtIdentity f) {v : Fin c.N → ℂ} (m : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => f (c.pt v)) v :=
  ((EntrywiseAnalyticAt.P.holomorphic_iff_chart c).1 h).differentiableAt (c.op.1.mem_nhds m)
section
variable {v : Fin c.N → ℂ} (h : v ∈ c.Ω) (a : isAutomorphismMatrix D g) {φ : (Fin c.N → ℂ) → Fin c.N → ℂ} (d : DifferentiableAt ℂ φ v)
  (t : ∀ᶠ x in 𝓝 v, φ x ∈ c.Ω ∧ movesTo D g (c.pt x) (c.pt (φ x)))
include h a d t
theorem automorphy_mul_jacobian_det : D.idx5 g (c.pt v) * (LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap).det = 1 := by
  obtain ⟨m1, t0⟩ := t.self_of_nhds
  generalize hA : LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap = A
  have e2 : ∀ u w, D.complexAdjoint (c.pt (φ v)) *ᵥ u = I • u →
      bounded_generated_field_properties D u (permutationTags (fderiv ℝ c.pt (φ v) (A *ᵥ w))) = bounded_generated_field_properties D u (g *ᵥ permutationTags (fderiv ℝ c.pt v w)) := fun u w e => by
    have l : HasDerivAt (fun t : ℝ => v + t • w) w 0 := by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    have x : HasDerivAt (fun t : ℝ => permutationTags (c.pt (v + t • w))) (permutationTags (fderiv ℝ c.pt v w)) 0 :=
      (LinearMap.toContinuousLinearMap (complexifyLinear D.n)).hasFDerivAt.comp_hasDerivAt 0
        ((c.hAnalytic2.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 l (by simp))
    have y : HasDerivAt (fun t : ℝ => permutationTags (c.pt (φ (v + t • w)))) (permutationTags (fderiv ℝ c.pt (φ v) (A *ᵥ w))) 0 := by
      rw [← hA, LinearMap.toMatrix'_mulVec]
      exact (LinearMap.toContinuousLinearMap (complexifyLinear D.n)).hasFDerivAt.comp_hasDerivAt 0
        (((c.hAnalytic2.1 _ m1).differentiableAt.hasFDerivAt.comp v (d.hasFDerivAt.restrictScalars ℝ)).comp_hasDerivAt_of_eq 0 l (by simp))
    rw [← sub_eq_zero, ← map_sub]
    refine deriv_eigen_pairing_zero y (y.fun_sub (hasDerivAt_mulVec_const g x)) t0.1 (by simp) (((show Tendsto (fun t : ℝ => v + t • w) (𝓝 0) (𝓝 v) by
      simpa using l.continuousAt.tendsto).eventually t).mono fun s q => ?_) e
    have := adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain q.2.1) (permutationTags (c.pt (φ (v + s • w))) - g *ᵥ permutationTags (c.pt (v + s • w)))
    rwa [q.2.2] at this
  have hEigenImpl : ∀ η w, D.complexAdjoint D.y₀ *ᵥ η = I • η →
      bounded_generated_field_properties D (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = bounded_generated_field_properties D η (c.B *ᵥ w) := fun η w e => by
    have f := eventual_base_mem c scaling_zero_iff_components lie_property h e
    have f1 := congrArg (· *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (EntrywiseAnalyticAt.P.modularAction (c.bij.1 v h).1 a t0).a
    simp only [← mulVec_mulVec, positive_proj_eq_self_of_eigen_I f] at f1
    have f2 := adjoint_antiholoProj_eigen (mem_periodPoints_of_mem_domain t0.1) (g *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η)
    rw [f1] at f2
    have p := pair2 c scaling_zero_iff_components lie_property m1 f2 (A *ᵥ w)
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := w0 (E := (D.complexAdjoint D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) negI_mul_negI
      (ResidueVector D.mem) (shift (adjoint_mulVec_basis_eq_neg_I c v)) (adjoint_mulVec_basis_eq_neg_I c w)
    have z' : ∀ x, bounded_generated_field_properties D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← killingForm_ad_skew, z, map_zero]
    rw [e2 _ _ f2, killingForm_mulVec_mulVec, killing_invariant_of_automorphism a, ← toBilin'_apply'] at p
    rw [← mul_left_cancel₀ I_ne_zero ((pair2 c scaling_zero_iff_components lie_property h f w).symm.trans p)]
    simp only [Datum2.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨F, hF, -⟩ := left c
  obtain ⟨R, hR⟩ : ∃ R, R = LinearMap.toMatrix' F * D.pm D.y₀ := ⟨_, rfl⟩
  have g1 : c.B * R = D.pm D.y₀ := ext_iff_mulVec.2 fun x => by
    obtain ⟨w, e⟩ := span_bounded_elements_eq_top c scaling_zero_iff_components lie_property x
    rw [hR, ← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← e, hF]
  have g2 : R * c.B = 1 := ext_iff_mulVec.2 fun x => by
    rw [hR, Matrix.mul_assoc, c.op.2.2.2.2, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, hF, one_mulVec]
  have d : (1 + c.B * ((A - 1) * R)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.bracket2 D.y₀ * g * D.e2 (c.B *ᵥ v) * D.bracket2 D.y₀ + (1 - D.bracket2 D.y₀))ᵀ * killingMatrix2 D.L ℂ *
      (1 + c.B * ((A - 1) * R)) = killingMatrix2 D.L ℂ := matrix_ext_of_dot_mul_vec fun u x => by
    have b : ∀ s w, bounded_generated_field_properties D (D.bracket2 D.y₀ *ᵥ s) (c.B *ᵥ w) = bounded_generated_field_properties D s (c.B *ᵥ w) := fun s w => by
      rw [← killingForm_projector_adjoint, holoProj_eq_self_of_eigen (adjoint_mulVec_basis_eq_neg_I c w)]
    have a := hEigenImpl _ (R *ᵥ x) (adjoint_antiholoProj_eigen D.mem u)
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
theorem wronskian_transform {f : Fin (c.N + 1) → Vec2 D.n ℝ → ℂ} (hf : ∀ i, D.IsHolomorphicAtIdentity (f i)) {H : Fin (c.N + 1) → (Fin c.N → ℂ) → ℂ}
    {l : Fin (c.N + 1) → (Fin c.N → ℂ) →L[ℂ] ℂ} (b : ∀ i, HasFDerivAt (H i) (l i) v)
    (e : ∀ i, ∀ᶠ x in 𝓝 v, f i (c.pt (φ x)) = D.idx5 g (c.pt x) ^ k * H i x) :
    wronskianDet2 c f (c.pt (φ v)) = D.idx5 g (c.pt v) ^ ((c.N + 1) * k + 1) * (augmentedFunctionalMatrix (fun i => H i v) l).det := by
  have m := t.self_of_nhds.1
  have q := det_localMatrix_scale (x := fun i => H i v) (x' := fun i => f i (c.pt (φ v))) (l := l)
    (l' := fun i => fderiv ℂ (fun v => f i (c.pt v)) (φ v)) (μ := fderiv ℂ (fun v => D.idx5 g (c.pt v) ^ k) v)
    (M := LinearMap.toMatrix' (fderiv ℂ φ v).toLinearMap) (fun i => (e i).self_of_nhds) fun i w => by
      rw [LinearMap.toMatrix'_mulVec]
      exact congrArg (· w) ((HasFDerivAt.comp (g := fun v => f i (c.pt v)) v (differentiableAt_chart_comp c (hf i) m).hasFDerivAt d.hasFDerivAt).unique
        ((((differentiableAt_chart_comp c (EntrywiseAnalyticAt.P.matrixPointMap_mem_polyGrowth dist_sq_le_of_segment g).1 h).fun_pow k).hasFDerivAt.mul (b i)).congr_of_eventuallyEq (e i)))
  rw [wronskianDet2, (c.bij.1 _ m).2, pow_succ', mul_comm (c.N + 1), pow_mul, mul_assoc, ← q, mul_left_comm, automorphy_mul_jacobian_det c h a d t, mul_one]
end
theorem exists_analytic_flow_map (a : D.NilpotentConeData) (j : Fin a.m) : ∃ φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ, ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
    AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ movesTo D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p)) := by
  obtain ⟨F, -, hF⟩ := left c
  have a0 : ∀ v, isAutomorphismMatrix D (D.e2 (c.B *ᵥ v)) := fun v => (idealUnit D).1 _ (((idealUnit D).2.2 _ basePoint_mem).2.1 _ (holoProj_eq_self_of_eigen (adjoint_mulVec_basis_eq_neg_I c v)))
  refine ⟨fun p => F (D.co D.y₀ (chosenPoint D.y₀ (G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)))), fun p z m => ?_⟩
  obtain ⟨y, t⟩ := exists_related_point (c.bij.1 _ m).1 (a := a) (single_nonneg2 j) p.1 z
  have t' := (rational_action_mul idealUnit basePoint_mem (a0 p.2) (coord_pt_eq_mulVec c m ▸ (((selectCoordinateBlock D).1 _ basePoint_mem).2 _ (c.bij.1 _ m).1).2.1) (isAut_flow _ _ _)).1 t
  refine ⟨((LinearMap.toContinuousLinearMap F).analyticAt _).comp (sigma_equivariant idealUnit hbMem basePoint_mem
    (G := fun p : ℂ × (Fin c.N → ℂ) => G a (Pi.single j 1) p.1 * D.e2 (c.B *ᵥ p.2)) (BoundedEntries.mul
      (fun i l => AnalyticAt.comp (g := fun ζ => G a (Pi.single j 1) ζ i l) (bounded_entries_of_analytic _ _ _ i l) analyticAt_fst)
      (HasPolynomialCoordinates.e2 (vector_mem_analyticAt_iff.2 (((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt _).comp analyticAt_snd))))
    (fun q => mul_mem12 (isAut_flow _ _ _) (a0 _)) t').2.2, ?_⟩
  beta_reduce
  rw [chosenPoint_eq idealUnit basePoint_mem (mul_mem12 (isAut_flow _ _ _) (a0 _)) t', hF y t.1, (c.bij.2 y t.1).2.1]
  exact ⟨(c.bij.2 y t.1).1, t⟩
theorem flow_chart_base_and_deriv {a : D.NilpotentConeData} {j : Fin a.m} {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {φ : ℂ × (Fin c.N → ℂ) → Fin c.N → ℂ}
    (hφ : ∀ p : ℂ × (Fin c.N → ℂ), 0 ≤ p.1.im → p.2 ∈ c.Ω →
      AnalyticAt ℂ φ p ∧ φ p ∈ c.Ω ∧ movesTo D (G a (Pi.single j 1) p.1) (c.pt p.2) (c.pt (φ p))) :
    φ (0, v) = v ∧ ∃ n, n ≠ 0 ∧ HasDerivAt (fun ζ : ℂ => φ (ζ, v)) n 0 := by
  have hx := (c.bij.1 v h).1
  have r : ∀ u : ℝ, c.pt (φ (u, v)) = nilpotentExp (u • frameZeroSet (a.N j)) *ᵥ c.pt v := fun u => by
    rw [← frameVariable_single, ← chosenPoint_eq idealUnit hx (isAut_flow _ _ _) (related_expFlow_point a _ hx u), chosenPoint_eq idealUnit hx (isAut_flow _ _ _) (hφ (u, v) le_rfl h).2.2]
  have hPhiZero8 : φ (0, v) = v := by
    rw [← (c.bij.1 _ (hφ (0, v) le_rfl h).2.1).2, show c.pt (φ (0, v)) = _ from r 0, quadExpMap_mulVec]
    simp [(c.bij.1 v h).2]
  have n := ((hφ (0, v) le_rfl h).1.comp (f := fun ζ : ℂ => (ζ, v)) (analyticAt_id.prod analyticAt_const)).differentiableAt.hasDerivAt
  generalize deriv (φ ∘ fun ζ : ℂ => (ζ, v)) 0 = n' at n
  refine ⟨hPhiZero8, n', fun e => bracket_basis_ne_zero a hx j ?_, n⟩
  have n1 : HasDerivAt (fun u : ℝ => φ (u, v)) n' 0 := hasDerivAt_pi.2 fun l => (hasDerivAt_pi.1 n l).comp_ofReal (z := 0)
  have b := (c.hAnalytic2.1 v h).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 n1 hPhiZero8.symm
  rw [e, map_zero] at b
  simp only [Function.comp_def, r, quadExpMap_mulVec, smul_lie, lie_smul] at b
  simpa using ((((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_smul
    ((hasDerivAt_id' (0 : ℝ)).smul_const _)).fun_const_smul _)).unique b
omit c in
theorem tendsto_det_zero {N : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Θ : Fin (N + 1) → E → ℂ} {p : ℝ → E} {p₀ : E}
    (A : (Fin N → ℂ) →L[ℂ] E) (a : ∀ i, AnalyticAt ℂ (Θ i) p₀) (l : Tendsto p atTop (𝓝 p₀))
    (z : (augmentedFunctionalMatrix (fun i => Θ i p₀) fun i => (fderiv ℂ (Θ i) p₀).comp A).det = 0) :
    Tendsto (fun t => (augmentedFunctionalMatrix (fun i => Θ i (p t)) fun i => (fderiv ℂ (Θ i) (p t)).comp A).det) atTop (𝓝 0) := by
  rw [← z]
  exact (continuous_id.matrix_det.tendsto _).comp (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun s => Fin.cases
    ((a i).continuousAt.tendsto.comp l) (fun s => ((a i).fderiv.continuousAt.clm_apply
      (continuousAt_const (y := A (Pi.single s 1)))).tendsto.comp l) s)

set_option maxHeartbeats 800000 in
theorem wronskian_bounded_equation (M0 : 0 < M) {f : Fin (c.N + 1) → Vec2 D.n ℝ → ℂ} (hf : ∀ i, D.IsAutomorphicForm M k (f i)) : BoundedEquationFamily D ((c.N + 1) * k + 1) (wronskianDet2 c f) := by
  intro a x hx j y hy
  obtain ⟨η, hEtaPos, O, hOOpen, o', -, H⟩ := guardedPhi D M a {x} M0 isCompact_singleton (Set.singleton_subset_iff.2 hx)
  choose Θ a1 a2 _ using fun i => H k (f i) (hf i)
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = x := ⟨_, (c.bij.2 x hx).1, (c.bij.2 x hx).2.1⟩
  obtain ⟨φ, hφ⟩ := exists_analytic_flow_map c a j
  obtain ⟨B, hB⟩ : ∃ B : (Fin c.N → ℂ) →L[ℂ] Vec2 D.n ℂ, ∀ x, B x = c.B *ᵥ x := ⟨LinearMap.toContinuousLinearMap c.B.mulVecLin, fun _ => rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℂ → Fin a.m → ℂ, ∀ ζ, q ζ = fun l => ex (Pi.single (M := fun _ => ℂ) j ζ l / (2 * M)) := ⟨_, fun _ => rfl⟩
  obtain ⟨q₀, h0⟩ : ∃ q₀ : Fin a.m → ℂ, ∀ l, q₀ l = if l = j then 0 else 1 := ⟨_, fun _ => rfl⟩
  have hBVMemO : B v ∈ O := o' ⟨_, rfl, (coord_pt_eq_mulVec c h).trans (hB v).symm⟩
  have hEventuallyMem : ∀ᶠ x in 𝓝 v, x ∈ c.Ω ∧ B x ∈ O := (c.op.1.eventually_mem h).and ((B.continuous.tendsto v).eventually (hOOpen.eventually_mem hBVMemO))
  have hNegEtaLtSingleIm : ∀ ζ : ℂ, 0 ≤ ζ.im → ∀ l, -η < (Pi.single (M := fun _ => ℂ) j ζ l).im := fun ζ z l => by
    by_cases e : l = j
    · rw [e, Pi.single_eq_same]; linarith
    · simp [e, hEtaPos]
  replace a2 : ∀ i x, x ∈ c.Ω ∧ B x ∈ O → ∀ ζ y, 0 ≤ ζ.im → movesTo D (G a (Pi.single j 1) ζ) (c.pt x) y →
      f i y = D.idx5 (G a (Pi.single j 1) ζ) (c.pt x) ^ k * Θ i (q ζ, B x) := fun i x m ζ y z t => by
    rw [flow_single_eq] at t ⊢
    rw [← a2 i _ (c.bij.1 x m.1).1 (by rw [coord_pt_eq_mulVec c m.1, ← hB]; exact m.2) _ y (hNegEtaLtSingleIm ζ z) t, coord_pt_eq_mulVec c m.1, hq, hB, mul_comm]
  have m0 : q₀ ∈ Metric.ball 0 (Real.exp (Real.pi * η / M)) := Metric.closedBall_subset_ball (Real.one_lt_exp_iff.2 (by positivity))
    (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => by rw [h0]; split_ifs <;> simp))
  have lq : ∀ u : ℝ, Tendsto (fun t : ℝ => q (I * t + u)) atTop (𝓝 q₀) := fun u => tendsto_pi_nhds.2 fun l => by
    simp only [hq, h0]
    split_ifs with e
    · rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_ex_div_two_mul M0, e, Pi.single_eq_same, add_im, I_mul_im, ofReal_re, ofReal_im, add_zero]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by positivity))
    · simp [e, ex]
  have hAtZero := lq 0
  simp only [ofReal_zero, add_zero] at hAtZero
  have it : ∀ t : ℝ, 0 ≤ t → 0 ≤ (I * t).im := fun t h => by simpa using h
  have fd : ∀ i, ∀ r ∈ Metric.ball (0 : Fin a.m → ℂ) (Real.exp (Real.pi * η / M)), HasFDerivAt (fun x => Θ i (r, B x))
      ((fderiv ℂ (Θ i) (r, B v)).comp ((0 : _ →L[ℂ] _).prod B)) v := fun i r m =>
    HasFDerivAt.comp (g := Θ i) v (a1 i _ ⟨m, hBVMemO⟩).differentiableAt.hasFDerivAt ((hasFDerivAt_const r v).prodMk B.hasFDerivAt)
  have z : (augmentedFunctionalMatrix (fun i => Θ i (q₀, B v)) fun i => (fderiv ℂ (Θ i) (q₀, B v)).comp ((0 : _ →L[ℂ] _).prod B)).det = 0 := by
    obtain ⟨hPhiZero8, n', n0, n⟩ := flow_chart_base_and_deriv c h hφ
    have μ := ((analyticAt_flow_factor a (Pi.single j 1) 1 (c.pt v) 0).differentiableAt.fun_pow k).hasDerivAt
    have n1 := n.continuousAt.tendsto.comp (continuous_ofReal.tendsto 0)
    rw [hPhiZero8] at n1
    refine det_zero_of_proportional n0 fun i => ((((fd i _ m0).comp_hasDerivAt_of_eq 0 n hPhiZero8.symm).comp_ofReal
      (z := 0)).unique (((μ.const_mul _).comp_ofReal (z := 0)).congr_of_eventuallyEq ((n1.eventually hEventuallyMem).mono fun u m => ?_)))
    replace m : φ (u, v) ∈ c.Ω ∧ B (φ (u, v)) ∈ O := m
    refine tendsto_nhds_unique_of_eventuallyEq ((a1 i (q₀, B (φ (u, v))) ⟨m0, m.2⟩).continuousAt.tendsto.comp
      (hAtZero.prodMk_nhds tendsto_const_nhds)) (((a1 i (q₀, B v) ⟨m0, hBVMemO⟩).continuousAt.tendsto.comp
        ((lq u).prodMk_nhds tendsto_const_nhds)).mul_const _) ((eventually_ge_atTop 0).mono fun t t0 => ?_)
    have t1 := (hφ (u, v) le_rfl h).2.2
    have t2 := (hφ (I * t, _) (it t t0) m.1).2.2
    have hAppliedCondition := (rational_action_mul idealUnit hx (isAut_flow _ _ _) t1 (isAut_flow _ _ _)).1 t2
    rw [← flow_add] at hAppliedCondition
    have e := (a2 i _ m _ _ (it t t0) t2).symm.trans (a2 i v ⟨h, hBVMemO⟩ _ _ (by simpa using t0) hAppliedCondition)
    rw [flow_add, matrixPointMap_mul hx t1, mul_pow, mul_assoc] at e
    simpa only [one_mul, mul_comm, Function.comp] using mul_left_cancel₀ (pow_ne_zero _ (matrixPointMap_ne_zero t1.1 t2)) e
  refine (tendsto_det_zero _ (fun i => a1 i _ ⟨m0, hBVMemO⟩) (hAtZero.prodMk_nhds tendsto_const_nhds) z).congr' ((eventually_ge_atTop 0).mono fun t t0 => ?_)
  have t1 := hφ (I * t, v) (it t t0) h
  have w := wronskian_transform c h (isAut_flow a (Pi.single j 1) (I * t)) (φ := fun x => φ (I * t, x)) (k := k)
    (t1.1.comp (f := fun x => (I * t, x)) (analyticAt_const.prod analyticAt_id)).differentiableAt
    (hEventuallyMem.mono fun x m => (hφ (I * t, x) (it t t0) m.1).2) (fun i => (hf i).1.1) (fun i => fd i _ (hq _ ▸ EntrywiseAnalyticAt.Y.exp_sub_mem M0 (hNegEtaLtSingleIm _ (it t t0))))
    fun i => hEventuallyMem.mono fun x m => a2 i x m _ _ (it t t0) (hφ (I * t, x) (it t t0) m.1).2.2
  beta_reduce
  rw [← chosenPoint_eq idealUnit hx (EntrywiseAnalyticAt.Y.isAutomorphism_e2_shift idealUnit a _) (hy t t0), ← flow_single_eq, chosenPoint_eq idealUnit hx (isAut_flow _ _ _) t1.2.2, w,
    mul_div_cancel_left₀ _ (pow_ne_zero _ (matrixPointMap_ne_zero hx t1.2.2))]

end PureShimura2.SubdataAndModularForms.H
