/- Reading edition
Bounds quadratic norms of complex combinations of adjoint matrices, proves determinant
nonvanishing for small elements, and derives flow existence along preconnected sets toward
the effective tail flow.
-/

import P.PureShimura.U.UnipotentFlowFactorAnalysis

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.H
open Matrix Complex Filter Topology
open W (norm2 realSquareMatrix reindexRat hasBoundedDenominator IsReduced2 IsTrivialOn)
open EntrywiseAnalyticAt (blockMinGram tensor2 domainActionMatrix ProjectiveThetaImageInvariance hasFamilySizeWithAdvice Control BoundedEquationFamily)
open N (isAutomorphismMatrix movesTo)
open N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates analyticAtSubalgebra vector_mem_analyticAt_iff)
open EntrywiseAnalyticAt.Y (chosenPoint movesTo_movedPoint sigma_equivariant chosenPoint_eq rational_action_mul isAutomorphism_e2_shift blockMinGram_mul_norm_sq_eq e2_zero3 matrixPointMap_mem_subalgebra eq_mulVec_of_movesTo_real analyticAt_comp_holomorphic indicatorWeight)
open EntrywiseAnalyticAt.P (finite_coord_valuations_below_one integral_automorph_props base_point_mem_domain)
open U
open scoped N.NilpotentOrbitDegeneration
open EntrywiseAnalyticAt.P (liftToGenericFiber degree4 E chart_single_step_contraction e2_mulVec_basepoint complexify_eq_linear projectors_on_I_eigen)
variable {D : Datum2} {y : Vec2 D.n ℝ}

theorem single_nonneg2 {m : ℕ} (j i : Fin m) : 0 ≤ (Pi.single j 1 : Vec2 m ℝ) i := by by_cases e : i = j <;> simp [e]
def complexQuadForm (y : Vec2 D.n ℝ) (v : Vec2 D.n ℂ) : ℝ := 𝐐[D, y] (re ∘ v) (re ∘ v) + 𝐐[D, y] (im ∘ v) (im ∘ v)
variable (hy : y ∈ D.X)
include hy
theorem normSq_complex_combo_le {A B : SquareMatrix D.n ℝ} {r : ℝ} (a : ∀ u, 𝐐[D, y] (A *ᵥ u) (A *ᵥ u) ≤ r * 𝐐[D, y] u u)
    (b : ∀ u, 𝐐[D, y] (B *ᵥ u) (B *ᵥ u) ≤ r * 𝐐[D, y] u u) (v : Vec2 D.n ℂ) :
    complexQuadForm y ((A.map ofReal + I • B.map ofReal) *ᵥ v) ≤ 4 * r * complexQuadForm y v := by
  have e1 : re ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (re ∘ v) - B *ᵥ (im ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_sub_distrib]
  have e2 : im ∘ ((A.map ofReal + I • B.map ofReal) *ᵥ v) = A *ᵥ (im ∘ v) + B *ᵥ (re ∘ v) := funext fun i => by
    simp [mulVec, dotProduct, Finset.sum_add_distrib]
  rw [complexQuadForm, e1, e2, complexQuadForm]
  linarith [(height_bound_of_offdiag hy).norm_sub_le3 (A *ᵥ (re ∘ v)) (B *ᵥ (im ∘ v)), (height_bound_of_offdiag hy).norm_add_le6 (A *ᵥ (im ∘ v)) (B *ᵥ (re ∘ v)), a (re ∘ v), a (im ∘ v),
    b (re ∘ v), b (im ∘ v)]
theorem normSq_quad_combo_le (Z : Vec2 D.n ℝ) {r σ : ℝ} (s : σ ^ 2 = 1) (a : 𝐐[D, y] Z Z ≤ r) (b : 𝐐[D, y] Z Z ^ 2 ≤ r) (v : Vec2 D.n ℂ) :
    complexQuadForm y (((σ : ℂ) • D.complexAdjoint Z ^ 2 + I • D.complexAdjoint Z) *ᵥ v) ≤ 4 * r * complexQuadForm y v := by
  have := normSq_complex_combo_le hy (A := σ • (ad D.L ℝ Z * ad D.L ℝ Z)) (B := ad D.L ℝ Z) (r := r) (fun u => by
    rw [smul_mulVec, N.A.cartanForm_smul, s, one_mul, ← mulVec_mulVec]
    exact ((height_bound_of_offdiag hy).weightedProductSum Z _).trans ((mul_le_mul_of_nonneg_left ((height_bound_of_offdiag hy).weightedProductSum Z u) ((height_bound_of_offdiag hy).nonneg8 Z)).trans (by
      rw [← mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_right b ((height_bound_of_offdiag hy).nonneg8 u))))
    (fun u => ((height_bound_of_offdiag hy).weightedProductSum Z u).trans (mul_le_mul_of_nonneg_right a ((height_bound_of_offdiag hy).nonneg8 u))) v
  rwa [show (σ • (ad D.L ℝ Z * ad D.L ℝ Z)).map ofReal = (σ : ℂ) • D.complexAdjoint Z ^ 2 by
    rw [sq, N.ComplexStructureProjections.ad_ofReal_eq_map, ← map_ofReal_mul4]; ext; simp, ← N.ComplexStructureProjections.ad_ofReal_eq_map] at this
theorem det_lift_ne_zero_small {Z : Vec2 D.n ℝ} {ν : ℝ} (n : D.n + 1 ≤ ν) (h : 16 * ν ^ 2 * 𝐐[D, y] Z Z < 1) :
    (liftToGenericFiber (D.bracket2 y) (D.e2 ((2 * I) • permutationTags Z))).det ≠ 0 := fun d => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ u, D.bracket2 y *ᵥ D.bracket2 y *ᵥ u = D.bracket2 y *ᵥ u := fun u => by rw [mulVec_mulVec, EntrywiseAnalyticAt.P.digitCombo_idempotent hy]
  rw [liftToGenericFiber, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec] at e
  have e1 := congrArg (D.bracket2 y *ᵥ ·) e
  simp only [mulVec_add, mulVec_sub, pp, sub_self, add_zero, mulVec_zero] at e1
  rw [e1, zero_add, sub_eq_zero] at e
  rw [← e, show D.e2 ((2 * I) • permutationTags Z) = 1 + (2 : ℂ) • (((-1 : ℝ) : ℂ) • D.complexAdjoint Z ^ 2 + I • D.complexAdjoint Z) by
    rw [Datum2.e2, L.ad_smul, smul_pow, mul_pow, I_sq, ← Datum2.complexAdjoint]; push_cast; module, add_mulVec, one_mulVec, mulVec_add, ← e,
    smul_mulVec, mulVec_smul] at e1
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have z := (height_bound_of_offdiag hy).nonneg8 Z
  have q := hodge_self_le_dim (L.mem_periods_of_mem_domain hy)
  have hQZZLe : 𝐐[D, y] Z Z ≤ 1 := by nlinarith [mul_nonneg z (show 0 ≤ ν ^ 2 - 1 by nlinarith)]
  have k1_2 := normSq_quad_combo_le hy Z (σ := -1) (by norm_num) le_rfl (by nlinarith) v
  generalize (((-1 : ℝ) : ℂ) • D.complexAdjoint Z ^ 2 + I • D.complexAdjoint Z) *ᵥ v = u at e1 k1_2
  have k2 := normSq_quad_combo_le hy y (σ := 1) (r := ν ^ 2) (by norm_num) (by nlinarith)
    (pow_le_pow_left₀ ((height_bound_of_offdiag hy).nonneg8 y) (by linarith) 2) u
  rw [show (((1 : ℝ) : ℂ) • D.complexAdjoint y ^ 2 + I • D.complexAdjoint y) *ᵥ u = v by
    rw [show ((1 : ℝ) : ℂ) • D.complexAdjoint y ^ 2 + I • D.complexAdjoint y = (-2 : ℂ) • D.bracket2 y by rw [Datum2.bracket2]; push_cast; module, smul_mulVec]
    linear_combination (norm := module) (-1 : ℂ) • e1] at k2
  have a := (height_bound_of_offdiag hy).nonneg8 (re ∘ v)
  have b := (height_bound_of_offdiag hy).nonneg8 (im ∘ v)
  have hNonpos : complexQuadForm y v ≤ 0 := by
    have := k2.trans (mul_le_mul_of_nonneg_left k1_2 (by positivity))
    nlinarith [add_nonneg a b, show complexQuadForm y v = _ from rfl]
  rw [complexQuadForm] at hNonpos
  exact v0 (funext fun i => Complex.ext (congrFun ((height_bound_of_offdiag hy).eq_zero_of_self_eq_zero (by linarith : 𝐐[D, y] (re ∘ v) (re ∘ v) = 0)) i)
    (congrFun ((height_bound_of_offdiag hy).eq_zero_of_self_eq_zero (by linarith : 𝐐[D, y] (im ∘ v) (im ∘ v) = 0)) i))
variable {a : D.NilpotentConeData} {c : Vec2 a.m ℝ}
theorem norm_flowFactor_eq_det (ζ : ℂ) : ‖automorphyFactor5 a c y ζ‖ = blockMinGram D y * ‖(liftToGenericFiber (D.bracket2 y) (G a c ζ)).det‖ := by
  rw [automorphyFactor5, EntrywiseAnalyticAt.P.matrixPointMap_eq_det_lift, EntrywiseAnalyticAt.P.blockMinGram_eq, ← norm_mul, ← (chart_single_step_contraction selectCoordinateBlock idealUnit hy).det (chart_single_step_contraction selectCoordinateBlock idealUnit hy).degree4, EntrywiseAnalyticAt.P.degree_e2, tensor2]
theorem movesTo_of_preconnected {S : Set ℂ} (p : IsPreconnected S) (z : 0 ∈ S) (h : ∀ ζ ∈ S, automorphyFactor5 a c y (I * (2 * ζ.im : ℝ)) ≠ 0) :
    ∀ ζ ∈ S, ∃ x, movesTo D (G a c ζ) y x := by
  obtain ⟨C, _, b, -⟩ := (dist_sq_le_of_segment D).2.2.2.2
  have cG : Continuous (G a c) := e2_mulVec_basepoint.comp (f := fun ζ : ℂ => a.coordVal (ζ • permutationTags c)) (by simp only [nilpotentSum_smul_eq]; fun_prop)
  have hContinuous : ∀ g, Continuous fun q => D.idx5 (g * G a c q) y := fun g => continuous_iff_continuousAt.2 fun q => (analyticAt_flow_factor a c g y q).continuousAt
  have w : Continuous fun q : ℂ × Vec2 D.n ℝ => permutationTags q.2 - G a c q.1 *ᵥ permutationTags y :=
    (complexify_eq_linear.comp continuous_snd).sub ((cG.comp continuous_fst).matrix_mulVec continuous_const)
  have cl : IsClosed {q : ℂ × Vec2 D.n ℝ | movesTo D (G a c q.1) y q.2} := ((L.cayley_param_bijection _ D.L _ D.mem).2.2.2.1.preimage
    continuous_snd).inter (isClosed_eq ((projectors_on_I_eigen.comp continuous_snd).matrix_mulVec w) w)
  refine p.subset_of_closure_inter_subset (u := {ζ | ∃ x, movesTo D (G a c ζ) y x}) (isOpen_iff_mem_nhds.2 fun ζ ⟨x, t⟩ =>
    (sigma_equivariant idealUnit hbMem hy (bounded_entries_of_analytic a c ζ) (isAut_flow a c) t).1.mono fun q h => ⟨_, h⟩) ⟨0, z, y, (flow_zero a c).symm ▸ N.ComplexStructureProjections.movesTo_one_self hy⟩
    fun ζ ⟨m, s⟩ => ?_
  obtain ⟨u, u1, hTendsto⟩ := mem_closure_iff_seq_limit.1 m
  choose x t using u1
  have l1 : Tendsto (fun i => ‖automorphyFactor5 a c y (I * (2 * (u i).im : ℝ))‖) atTop (𝓝 ‖automorphyFactor5 a c y (I * (2 * ζ.im : ℝ))‖) :=
    ((((hContinuous (tensor2 D y)).comp (f := fun q : ℂ => I * (2 * q.im : ℝ)) (by fun_prop)).tendsto ζ).comp hTendsto).norm
  have p0 := norm_pos_iff.2 (h ζ s)
  have hEventually := ((((((hContinuous 1).tendsto ζ).comp hTendsto).norm.pow 2).const_mul C).div l1 p0.ne').eventually_le_const (lt_add_one _)
  obtain ⟨x', -, φ, hStrictMono, hSubseqTendsto⟩ := tendsto_subseq_of_frequently_bounded (x := x) (Metric.isBounded_closedBall (x := 0))
    ((hEventually.and (l1.eventually_const_lt p0)).mono fun i k => mem_closedBall_zero_iff.2 (le_trans ((le_div_iff₀ k.2).2 (by
      rw [← finiteness_branch_of_auxiliary_results hy (t i), ← mul_assoc]
      simp only [Function.comp, one_mul]
      exact mul_le_mul_of_nonneg_right (b _ (t i).1).2.2.1 (sq_nonneg _))) k.1)).frequently
  exact ⟨x', cl.mem_of_tendsto ((hTendsto.comp hStrictMono.tendsto_atTop).prodMk_nhds hSubseqTendsto) (.of_forall fun i => t (φ i))⟩
theorem exists_related_point (c0 : ∀ j, 0 ≤ c j) (ζ : ℂ) (h : 0 ≤ ζ.im) : ∃ x, movesTo D (G a c ζ) y x :=
  a.pos (ζ • permutationTags c) (fun j => by simpa [permutationTags] using mul_nonneg h (c0 j)) y hy
omit hy

theorem upperRay : effectiveRealTailBounds := fun n => ⟨2048 * (n + 1) ^ 4, by positivity, fun D l a j s y hy s0 h => by
  have n0 : (0 : ℝ) ≤ D.n := D.n.cast_nonneg
  have n1 : (D.n : ℝ) + 1 ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ l
  push_cast at h
  rw [domainPairMatrix_eq_quadForm] at h
  generalize (n : ℝ) + 1 = ν at h n1
  have hNuPos : 0 < ν := by linarith
  have R : 2 * s ≤ 8 * ν * s := by nlinarith
  have T := movesTo_of_preconnected hy (a := a) (c := Pi.single j 1) (convex_halfSpace_im_gt (-(8 * ν * s))).isPreconnected
    (show -(8 * ν * s) < 0 by linarith) fun ζ (m : -(8 * ν * s) < ζ.im) => (le_total 0 ζ.im).elim
      (fun k => (exists_related_point hy (single_nonneg2 j) _ (by simpa using k)).elim fun _ t => flowFactor_ne_zero hy t) fun k => by
        rw [← norm_ne_zero_iff, norm_flowFactor_eq_det hy, G, nilpotentSum_smul_eq, frameVariable_single, show (I * (2 * ζ.im : ℝ)) • permutationTags (frameZeroSet (a.N j)) =
          (2 * I) • permutationTags (ζ.im • frameZeroSet (a.N j)) from funext fun i => by simp only [permutationTags, Pi.smul_apply, smul_eq_mul]; push_cast; ring]
        refine mul_ne_zero (blockMinGram_pos hy).ne' (norm_ne_zero_iff.2 (det_lift_ne_zero_small hy n1 ?_))
        have := mul_le_mul_of_nonneg_right (show ζ.im ^ 2 ≤ (8 * ν * s) ^ 2 by nlinarith)
          (mul_nonneg (sq_nonneg ν) ((height_bound_of_offdiag hy).nonneg8 (frameZeroSet (a.N j))))
        rw [N.A.cartanForm_smul]
        linarith
  have T' : ∀ z : ℂ, -2 * s < z.im → _ := fun z m => movesTo_movedPoint (T z (show -(8 * ν * s) < z.im by linarith))
  refine ⟨fun z => chosenPoint y (G a (Pi.single j 1) z), fun t => ‖automorphyFactor5 a (Pi.single j 1) y (I * (2 * t : ℝ))‖ / blockMinGram D y,
    (tendsto_norm_atTop_imaginary hy j).atTop_div_const (blockMinGram_pos hy), ?_, fun f hf z m => (analyticAt_comp_flow hy (T' z m) hf).differentiableAt.differentiableWithinAt,
    fun z m => ⟨(flow_single_eq a j z).subst (motive := fun g => movesTo D g y _) (T' z m), by
      rw [← flow_single_eq, finiteness_branch_of_auxiliary_results hy (T' z m), div_mul_cancel₀ _ (blockMinGram_pos hy).ne']⟩⟩
  obtain ⟨δ, δ0, e⟩ : ∃ δ : ℝ, 0 < δ ∧ δ * ν = 1 / 4 := ⟨1 / (4 * ν), by positivity, by field_simp⟩
  have hDeltaLe : δ ≤ 1 := by nlinarith
  have k := flowFactor_root_ratio_bound hy T (u := 0) (v := I * (2 * -s : ℝ)) (t := 1 + -δ) (by linarith) (by linarith) fun r m => by
    have m : r.im ≤ -(8 * ν * s) := not_lt.1 m
    have k1_2 := norm_sub_norm_le r (I * (2 * -s : ℝ))
    have k2 := mul_le_mul_of_nonneg_left (((le_neg.1 m).trans (neg_le_abs _)).trans (abs_im_le_norm r)) δ0.le
    rw [norm_mul, norm_I, norm_real, Real.norm_of_nonpos (by linarith), norm_sub_rev] at k1_2
    rw [zero_sub, norm_neg]
    linarith [congrArg (· * s) e]
  rw [norm_flowFactor_zero] at k
  refine (le_div_iff₀ (blockMinGram_pos hy)).2 (le_trans (mul_le_mul_of_nonneg_right (le_trans ?_ (one_add_mul_le_pow (by linarith) _))
    (blockMinGram_pos hy).le) k)
  push_cast
  nlinarith⟩
theorem effective_tail_flow_reduction : realTailBoundsAssembly := fun _ _ _ => upperRay

end PureShimura2.SubdataAndModularForms.H
