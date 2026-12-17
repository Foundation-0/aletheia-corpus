/- Reading edition
Characterizes period points by matrix images, proves composition laws for truncated
adjoint exponentials, and derives analytic descent for periodic matrices with exponential
growth.
-/

import P.SpecialPoints.P.PeriodDomainHeightComparisonStatements
import P.SpecialPoints.P.ProjectiveImageContinuation
import P.PureShimura.A.AdjointEigenspacesAndAnalyticCharts
import P.PureShimura.H.HolomorphicJetOperatorsInCoordinates
import P.PureShimura.E.ExponentialAndLocalTransitivityInputs
import P.PureShimura.T.TripotentProjectorsAndTruncatedExp

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AnalyticDiscComparisons
open PureShimura2 Matrix Complex Metric Filter Topology Function.Periodic
open PureShimura2.N (isAutomorphismMatrix movesTo)
open PureShimura2.N.ComplexStructureProjections (BoundedEntries HasPolynomialCoordinates cartan_form_lie_y negIEigenproj transpose_minusProj_mul_killing cancel_right_of_det_ne_zero)
open PureShimura2.EntrywiseAnalyticAt.P (SingleStepContraction liftToGenericFiber E base_point_mem_domain digitCombo_idempotent mul_mul_of_mul_eq)
open scoped Real
structure PointCountHypotheses : Prop where
  (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (ev : N.MatrixExpFacts) (two_mul_add_one_pow_sq_le_comp : FunctionalTranscendence.PeriodCoordinateTopology)
variable {D : Datum2} {x y y' e : Vec2 D.n ℝ} {A g : SquareMatrix D.n ℂ}

def SubFamily (A : SquareMatrix D.n ℂ) (y : Vec2 D.n ℝ) : Prop := y ∈ D.X ∧ D.bracket2 y * A = A ∧ ∃ u, A * u = D.bracket2 y
theorem SubFamily.translateWitt (h : SubFamily A x) (a : isAutomorphismMatrix D g) (t : movesTo D g x y) : SubFamily (g * A) y := by
  obtain ⟨hx, h, u, k⟩ := h
  have m := EntrywiseAnalyticAt.P.modularAction hx a t
  refine ⟨t.1, by rw [← h, ← mul_assoc g, mul_mul_of_mul_eq m.a], u * (g⁻¹ * D.bracket2 y), ?_⟩
  rw [mul_assoc, mul_mul_of_mul_eq k, m.b, mul_nonsing_inv_cancel_left _ _ m.u]
theorem SubFamily.to (h : SubFamily A x) (a : isAutomorphismMatrix D g) (h' : SubFamily (g * A) y) : movesTo D g x y := by
  obtain ⟨-, h, u, k⟩ := h
  obtain ⟨hy, h', u', k'⟩ := h'
  have s := (a.2 (permutationTags x)).symm
  have q : cartan_form_lie_y (ad D.L ℂ (g *ᵥ permutationTags x)) * g = g * D.bracket2 x := by
    simp only [cartan_form_lie_y, Datum2.bracket2, Datum2.complexAdjoint, sq, neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_assoc, s, mul_mul_of_mul_eq s]
  have t : ∀ {a b}, cartan_form_lie_y (ad D.L ℂ b) * cartan_form_lie_y (ad D.L ℂ a) = cartan_form_lie_y (ad D.L ℂ a) → negIEigenproj (ad D.L ℂ a) * negIEigenproj (ad D.L ℂ b) = negIEigenproj (ad D.L ℂ a) :=
    fun h => transpose_injective (cancel_right_of_det_ne_zero (L.killing_det_ne_zero D.mem) (by rw [transpose_mul, mul_assoc, transpose_minusProj_mul_killing, ← mul_assoc, transpose_minusProj_mul_killing, mul_assoc, h]))
  refine ⟨hy, N.ComplexStructureProjections.plusProj_mulVec_of_eigen_I (N.ComplexStructureProjections.projection_relation (N.ComplexStructureProjections.ResidueVector hy) (t (cancel_right_of_det_ne_zero a.1.ne_zero ?_)) (t ?_))⟩
  · rw [mul_assoc, q, ← k, ← mul_assoc g]; exact mul_mul_of_mul_eq h' u
  · show _ * D.bracket2 y = D.bracket2 y
    rw [← k', mul_assoc g, mul_mul_of_mul_eq q, mul_assoc, mul_mul_of_mul_eq h]
theorem SubFamily.mul (h : SubFamily A y) (d : g.det ≠ 0) : SubFamily (A * g) y :=
  ⟨h.1, mul_mul_of_mul_eq h.2.1 g, h.2.2.elim fun u k => ⟨g⁻¹ * u, by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ d.isUnit, k]⟩⟩
theorem SubFamily.smul (h : SubFamily A y) {t : ℂ} (n : t ≠ 0) : SubFamily (t • A) y :=
  ⟨h.1, by rw [mul_smul_comm, h.2.1], h.2.2.elim fun u k => ⟨t⁻¹ • u, by rw [smul_mul_smul_comm, mul_inv_cancel₀ n, one_smul, k]⟩⟩
theorem period_relation_of_tendsto {l : Filter ℂ} [l.NeBot] {a b : ℂ → Vec2 D.n ℝ} (ha : Tendsto a l (𝓝 x)) (hb : Tendsto b l (𝓝 y)) (m : y ∈ D.X)
    (h : ∀ᶠ s in l, movesTo D g (a s) (b s)) : movesTo D g x y := by
  have c : Continuous (permutationTags : Vec2 D.n ℝ → _) := continuous_pi fun i => continuous_ofReal.comp (continuous_apply i)
  have c2 : Continuous D.bracket2 := by unfold Datum2.bracket2 Datum2.complexAdjoint ad permutationTags; fun_prop
  have finiteness_branch_of_auxiliary_results : Continuous fun p : Vec2 D.n ℝ × Vec2 D.n ℝ => permutationTags p.2 - g *ᵥ permutationTags p.1 :=
    (c.comp continuous_snd).sub ((continuous_const (y := g)).matrix_mulVec (c.comp continuous_fst))
  have hContSnd : Continuous fun p : Vec2 D.n ℝ × Vec2 D.n ℝ => D.bracket2 p.2 := c2.comp continuous_snd
  have := (isClosed_eq (hContSnd.matrix_mulVec finiteness_branch_of_auxiliary_results) finiteness_branch_of_auxiliary_results).mem_of_tendsto (ha.prodMk_nhds hb) (h.mono fun _ u => u.2)
  exact ⟨m, this⟩

def firstStageValue (A : SquareMatrix D.n ℂ) (o : Option (Fin D.n × Fin D.n)) : ℂ :=
  o.elim (liftToGenericFiber (D.bracket2 D.y₀) A).det fun q => (A * (liftToGenericFiber (D.bracket2 D.y₀) A).adjugate) q.1 q.2
theorem chart_coordinate_mem_subalgebra {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {A : X → SquareMatrix D.n ℂ} (h : BoundedEntries 𝓡 A) (o) : (fun s => firstStageValue (A s) o) ∈ 𝓡 := by
  have k : BoundedEntries 𝓡 fun s => liftToGenericFiber (D.bracket2 D.y₀) (A s) := (((BoundedEntries.const _).mul h).mul (BoundedEntries.const _)).add (BoundedEntries.const _)
  let B : SquareMatrix D.n 𝓡 := of fun i j => ⟨_, k i j⟩
  let φ := fun s => (Pi.evalRingHom (fun _ => ℂ) s).comp 𝓡.val.toRingHom
  rcases o with _ | q
  exacts [(congrArg (· ∈ 𝓡) (funext fun s => (φ s).map_det B)).mp B.det.2, h.mul (fun i j => (congrArg (· ∈ 𝓡)
    (funext fun s => congrFun (congrFun ((φ s).map_adjugate B) i) j)).mp (B.adjugate i j).2) q.1 q.2]
theorem e2_add_of_commute_mixed_cubic_zero {Z Z' : Vec2 D.n ℂ} (c : ad D.L ℂ Z * ad D.L ℂ Z' = ad D.L ℂ Z' * ad D.L ℂ Z) (t : ad D.L ℂ Z * ad D.L ℂ Z' * ad D.L ℂ Z' = 0)
    (t' : ad D.L ℂ Z * ad D.L ℂ Z * ad D.L ℂ Z' = 0) : D.e2 (Z + Z') = D.e2 Z * D.e2 Z' :=
  (congrArg L.quadraticExp (L.ad_add _ _)).trans (L.truncExp_add_of_commute c t t')
theorem e2_zero : D.e2 0 = 1 := by rw [Datum2.e2, L.ad_zero]; simp
theorem finiteness_branch_of_auxiliary_results (h : ad D.L ℝ e ^ 3 = 0) : ad D.L ℂ (permutationTags e) * ad D.L ℂ (permutationTags e) * ad D.L ℂ (permutationTags e) = 0 := by
  have := congrArg ofRealHom.mapMatrix h
  rwa [map_pow, map_zero, pow_three', show ofRealHom.mapMatrix _ = _ from (L.ad_complexify e).symm] at this
theorem e2_add_smul_of_ad_cube_zero (h : ad D.L ℝ e ^ 3 = 0) (w z : ℂ) : D.e2 ((w + z) • permutationTags e) = D.e2 (w • permutationTags e) * D.e2 (z • permutationTags e) := by
  rw [add_smul, e2_add_of_commute_mixed_cubic_zero] <;> simp only [L.ad_smul, smul_mul_smul_comm, finiteness_branch_of_auxiliary_results h, smul_zero, mul_comm w z]

variable (H : PointCountHypotheses)
include H
theorem SubFamily.eq (h : SubFamily A y) (h' : SubFamily A y') : y' = y := (((H.idealUnit D).2.2 y h.1).2.2.2 1 y N.ComplexStructureProjections.one_mem8 (N.ComplexStructureProjections.movesTo_one_self h.1)).1 _
  (h.to N.ComplexStructureProjections.one_mem8 ((one_mul A).symm ▸ h'))
theorem chart_matrix_represents_point (h : y ∈ D.X) : SubFamily (E D y * D.bracket2 D.y₀) y :=
  SubFamily.translateWitt ⟨base_point_mem_domain, digitCombo_idempotent base_point_mem_domain, 1, mul_one _⟩ (EntrywiseAnalyticAt.P.chart2 H.ch H.idealUnit h).1 (EntrywiseAnalyticAt.P.chart2 H.ch H.idealUnit h).2.1
theorem real_ceiling_bound (h : ad D.L ℝ e ^ 3 = 0) (m : x ∈ D.X) : movesTo D (D.e2 (permutationTags e)) x (NormedSpace.exp (ad D.L ℝ e) *ᵥ x) :=
  (H.ev.2 D).2 e h ▸ scaleFactor5.ChartVectorFieldCalculus.movesTo_map_ofReal2 ((L.exp_ad_preserves_domain D e).2 x m)
theorem e2_smul_is_aut_of_ad_cube_zero (h : ad D.L ℝ e ^ 3 = 0) (w : ℂ) : isAutomorphismMatrix D (D.e2 (w • permutationTags e)) :=
  (H.idealUnit D).1 _ (by rw [L.ad_smul, smul_pow, pow_three' (ad _ _ _), finiteness_branch_of_auxiliary_results h, smul_zero])
theorem upper_companion (h : ad D.L ℝ e ^ 3 = 0) {w : ℂ} (i : w.im = 0) (m : x ∈ D.X) : ∃ y, movesTo D (D.e2 (w • permutationTags e)) x y :=
  ⟨_, (show permutationTags (w.re • e) = w • permutationTags e from funext fun k => (ofReal_mul _ _).trans (congrArg (· * _) (Complex.ext rfl i.symm))) ▸
    real_ceiling_bound H (by rw [L.ad_smul, smul_pow, h, smul_zero]) m⟩
theorem hermitianDomain2 (D : Datum2) : ∃ (n : ℕ) (K : Db n (Fin D.n × Fin D.n)) (pt : _ → Vec2 D.n ℝ) (B : _ →L[ℂ] Vec2 D.n ℂ),
    (∀ v ∈ K.Ω, pt v ∈ D.X ∧ D.co D.y₀ (pt v) = B v ∧ ContinuousAt pt v) ∧ (∀ y ∈ D.X, ∃ v ∈ K.Ω, pt v = y) ∧
    ∀ A, (TaggedIndex K (firstStageValue A) → SubFamily A (pt (K.Λ (digitIndex (firstStageValue A))))) ∧ ∀ y, A * D.bracket2 D.y₀ = A → SubFamily A y → TaggedIndex K (firstStageValue A) := by
  obtain ⟨c, -⟩ := H.two_mul_add_one_pow_sq_le_comp D
  have pm : ∀ v, D.pm D.y₀ *ᵥ c.B *ᵥ v = c.B *ᵥ v := fun v => by rw [mulVec_mulVec, c.op.2.2.2.2]
  have co : ∀ v ∈ c.Ω, D.co D.y₀ (c.pt v) = c.B *ᵥ v := fun v u => by rw [← (c.bij.2 _ (c.bij.1 v u).1).2.2, (c.bij.1 v u).2]
  obtain ⟨S, hS⟩ := (LinearMap.mulRight ℂ (D.bracket2 D.y₀) ∘ₗ L.adLinear D.L ℂ ∘ₗ c.B.mulVecLin).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun v z => c.op.2.2.2.1 ((AdjointCharts.inj base_point_mem_domain (pm v) fun u w => by
      rw [← AdjointCharts.positive_proj_eq_self_of_eigen_I w, mulVec_mulVec, show ad D.L ℂ (c.B *ᵥ v) * D.bracket2 D.y₀ = 0 from z, zero_mulVec]).trans (mulVec_zero _).symm))
  let K : Db c.N (Fin D.n × Fin D.n) := ⟨c.Ω, fun v q => (D.e2 (c.B *ᵥ v) * D.bracket2 D.y₀) q.1 q.2, LinearMap.toContinuousLinearMap
    (S ∘ₗ LinearMap.mulLeft ℂ (1 - D.bracket2 D.y₀ - D.pm D.y₀) ∘ₗ IsLinearMap.mk' (fun φ => of fun i j => φ (i, j)) ⟨fun _ _ => rfl, fun _ _ => rfl⟩),
    ⟨c.op.1, c.op.2.1, c.op.2.2.1⟩, differentiable_pi.2 fun q v => AnalyticAt.differentiableAt ((N.ComplexStructureProjections.vector_mem_analyticAt_iff.2
      ((LinearMap.toContinuousLinearMap c.B.mulVecLin).analyticAt v)).e2.mul (BoundedEntries.const _) q.1 q.2), fun v =>
    (congrArg S (show _ * (_ * _) = ad D.L ℂ (c.B *ᵥ v) * _ from ext_iff_mulVec.2 fun u => by
      simp only [← mulVec_mulVec]; exact (AdjointCharts.positive_and_zero_proj_exp_ad (AdjointCharts.eigen_neg_I_of_negative_proj_fixed base_point_mem_domain (pm v)) (negStep.proj_mulVec_eigen_I base_point_mem_domain u)).2)).trans (LinearMap.congr_fun hS v)⟩
  refine ⟨_, K, c.pt, LinearMap.toContinuousLinearMap c.B.mulVecLin, fun v u => ⟨(c.bij.1 v u).1, co v u, (c.hAnalytic2.1 v u).continuousAt⟩,
    fun y u => ⟨_, (c.bij.2 y u).1, (c.bij.2 y u).2.1⟩, fun A => ⟨fun ⟨n, v, u, k⟩ => ?_, fun y a ⟨m, b, u, k⟩ => ?_⟩⟩
  · replace n : (liftToGenericFiber (D.bracket2 D.y₀) A).det ≠ 0 := n
    have := (chart_matrix_represents_point H (c.bij.1 v u).1).mul n
    rwa [E, co v u, show D.e2 _ * _ = (liftToGenericFiber (D.bracket2 D.y₀) A).det⁻¹ • (A * adjugate (liftToGenericFiber _ A)) from Matrix.ext fun i j => congrFun k (i, j),
      smul_mul_assoc, mul_assoc, adjugate_mul, mul_smul_comm, mul_one, inv_smul_smul₀ n, ← K.hAnalytic2.2 v, k] at this
  have p := digitCombo_idempotent (D := D) base_point_mem_domain
  have d : (liftToGenericFiber (D.bracket2 D.y₀) A).det ≠ 0 := (isUnit_det_of_right_inverse ((EntrywiseAnalyticAt.P.lift_mul_of_idempotent p A (u * E D y)).symm.trans (EntrywiseAnalyticAt.P.liftToGenericFiber_eq_one (by
    rw [a, mul_mul_of_mul_eq k, mul_assoc, mul_assoc, (EntrywiseAnalyticAt.P.chart_single_step_contraction H.ch H.idealUnit m).a, mul_mul_of_mul_eq (EntrywiseAnalyticAt.P.chart2 H.ch H.idealUnit m).2.2, p])))).ne_zero
  have e1 : E D y * D.bracket2 D.y₀ * liftToGenericFiber (D.bracket2 D.y₀) A = A := by
    rw [liftToGenericFiber, mul_assoc, mul_add, mul_sub, mul_one, p, sub_self, add_zero, mul_assoc, a, mul_mul_of_mul_eq p, show D.bracket2 D.y₀ * A = (E D y)⁻¹ * A by
      rw [← b, mul_mul_of_mul_eq (EntrywiseAnalyticAt.P.projection_mul_identity H.ch H.idealUnit m), mul_assoc], mul_nonsing_inv_cancel_left _ _ (EntrywiseAnalyticAt.P.chart2 H.ch H.idealUnit m).1.1]
  refine ⟨d, _, (c.bij.2 y m).1, funext fun q => congrFun (congrFun (show D.e2 (c.B *ᵥ c.cd y) * D.bracket2 D.y₀ =
    (liftToGenericFiber (D.bracket2 D.y₀) A).det⁻¹ • (A * adjugate (liftToGenericFiber (D.bracket2 D.y₀) A)) from ?_) q.1) q.2⟩
  rw [(c.bij.2 y m).2.2, eq_inv_smul_iff₀ d, ← mul_one (D.e2 _ * _), ← mul_smul_comm, ← mul_adjugate, ← mul_assoc, e1]

theorem scaled_adjoint_product_nonneg : GlobalPositivityFromOnePoint := fun D e h x hx b w i x' hx' => by
  rcases i.eq_or_lt with i | i
  · exact upper_companion H h i.symm hx'
  obtain ⟨n, K, pt, B, d1, d2, d3⟩ := hermitianDomain2 H D
  obtain ⟨v₀, m₀, rfl⟩ := d2 x hx
  obtain ⟨v, m, rfl⟩ := d2 x' hx'
  have k : ∀ v ∈ K.Ω, ∀ w : ℂ, TaggedIndex K (firstStageValue (D.e2 (w • permutationTags e) * (D.e2 (B v) * D.bracket2 D.y₀))) ↔ ∃ y, movesTo D (D.e2 (w • permutationTags e)) (pt v) y := fun v u w =>
    have s : SubFamily (D.e2 (B v) * D.bracket2 D.y₀) (pt v) := (d1 v u).2.1 ▸ chart_matrix_represents_point H (d1 v u).1
    ⟨fun a => ⟨_, s.to (e2_smul_is_aut_of_ad_cube_zero H h w) ((d3 _).1 a)⟩, fun ⟨y, t⟩ => (d3 _).2 y (by rw [mul_assoc, mul_assoc, digitCombo_idempotent base_point_mem_domain]) (s.translateWitt (e2_smul_is_aut_of_ad_cube_zero H h w) t)⟩
  have := propagate_to_upper_half_plane (f := fun q => firstStageValue (D.e2 ((q.2 - I) • permutationTags e) * (D.e2 (B q.1) * D.bracket2 D.y₀))) (chart_coordinate_mem_subalgebra ((HasPolynomialCoordinates.e2 fun i => mul_mem
    (sub_mem snd_mem_poly_algebra ((analyticCoeffPolynomialAlgebra _).algebraMap_mem I)) ((analyticCoeffPolynomialAlgebra _).algebraMap_mem _)).mul ((HasPolynomialCoordinates.e2 fun i => fst_comp_mem_poly_algebra fun v _ =>
      analyticAt_pi_iff.1 (B.analyticAt v) i).mul (BoundedEntries.const _)))) (fun v u τ t => (k v u _).2 (upper_companion H h (sub_eq_zero.2 t) (d1 v u).1)) m₀
    (fun τ t => (k _ m₀ _).2 (b _ (sub_nonneg.2 t))) v m (w + I) (lt_add_of_pos_left _ i)
  exact (k v m w).1 (by simpa only [add_sub_cancel_right] using this)

theorem analytic_descent_of_periodic_matrix (h : ad D.L ℝ e ^ 3 = 0) {m : ℂ → SquareMatrix D.n ℂ} {C : ℝ} {k : ℕ} (a : ∀ z ∈ shiftedUpperHalfPlane2, (∀ i j, DifferentiableAt ℂ (m · i j) z) ∧
      m (z + 1) = m z ∧ m z * D.bracket2 D.y₀ = m z ∧ ∃ y, SubFamily (D.e2 (z • permutationTags e) * m z) y)
    (inducedMap : ∀ z : ℂ, 0 < z.im → ∀ i j, ‖m z i j‖ ≤ C * Real.exp (k * z.im)) : SlotIndex e ∧ ∃ β : ℂ → Vec2 D.n ℝ, Set.MapsTo β qParamDisc D.X ∧
      AnalyticOnNhd ℂ (fun u => D.co D.y₀ (β u)) qParamDisc ∧ ∀ z ∈ shiftedUpperHalfPlane2, SubFamily (m z) (β (qParam 1 z)) := by
  obtain ⟨n, K, pt, B, d1, -, d3⟩ := hermitianDomain2 H D
  choose M hMSpec7 hMEq9 using fun i j => cusp_of_orders_11223 (f := fun z => qParam 1 z ^ k * m z i j) (C := C)
    (fun z u => ((differentiable_qParam z).pow k).mul ((a z u).1 i j)) (fun z u => by
      rw [(a z u).2.1, qParam, qParam, mul_add, add_div, exp_add, ofReal_one, mul_one, div_one (2 * π * I), exp_two_pi_mul_I, mul_one])
    fun z u => by
      rw [norm_mul, norm_pow, norm_qParam, ← Real.exp_nat_mul]
      refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (show _ ≤ -(k * z.im) from ?_)) (norm_nonneg _)).trans ?_
      · rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (by nlinarith [Real.two_le_pi]) k.cast_nonneg
      · rw [Real.exp_neg, inv_mul_le_iff₀' (Real.exp_pos _)]; exact inducedMap z u i j
  have q0 : ∀ z, qParam 1 z ^ k ≠ 0 := fun z => pow_ne_zero k (exp_ne_zero _)
  obtain ⟨f, f1, f2⟩ : ∃ f : ℂ × ℂ → _ → ℂ, (∀ o, (f · o) ∈ analyticCoeffPolynomialAlgebra qParamDisc) ∧ ∀ z ∈ shiftedUpperHalfPlane2, ∀ w, f (qParam 1 z, w) = firstStageValue (qParam 1 z ^ k • (D.e2 (w • permutationTags e) * m z)) :=
    ⟨fun q => firstStageValue (D.e2 (q.2 • permutationTags e) * of fun i j => M i j q.1), chart_coordinate_mem_subalgebra ((HasPolynomialCoordinates.e2 fun i => mul_mem snd_mem_poly_algebra ((analyticCoeffPolynomialAlgebra _).algebraMap_mem _)).mul
      fun i j => fst_comp_mem_poly_algebra (hMSpec7 i j)), fun z u w => congrArg firstStageValue ((congrArg (D.e2 (w • permutationTags e) * ·) (show _ = qParam 1 z ^ k • m z from
        Matrix.ext fun i j => hMEq9 i j z u)).trans (mul_smul_comm _ _ (m z)))⟩
  have g1 : ∀ z ∈ shiftedUpperHalfPlane2, ∀ w, (∀ x ∈ D.X, ∃ y, movesTo D (D.e2 ((w - z) • permutationTags e)) x y) → TaggedIndex K (f (qParam 1 z, w)) := fun z u w t => by
    obtain ⟨y, s⟩ := (a z u).2.2.2
    obtain ⟨y', t⟩ := t y s.1
    have := (s.translateWitt (e2_smul_is_aut_of_ad_cube_zero H h _) t).smul (q0 z)
    rw [← mul_assoc, ← e2_add_smul_of_ad_cube_zero h, sub_add_cancel] at this
    rw [f2 z u w]
    exact (d3 _).2 y' (by rw [smul_mul_assoc, mul_assoc, (a z u).2.2.1]) this
  obtain ⟨F, hFProp, hFNear⟩ := exists_analytic_extension f1 fun z u w i => g1 z u w fun x => upper_companion H h (sub_eq_zero.2 i)
  have g2 : ∀ z ∈ shiftedUpperHalfPlane2, ∀ w, TaggedIndex K (F (qParam 1 z, w)) → SubFamily (D.e2 (w • permutationTags e) * m z) (pt (K.Λ (digitIndex (F (qParam 1 z, w))))) := fun z u w s => by
    obtain ⟨t, t0, intervalProjection2⟩ := (hFProp _ (q_param_mem_disc_iff.2 u) w).2 (exp_ne_zero _)
    rw [intervalProjection2, f2 z u] at s ⊢
    have := ((d3 _).1 ((tagged_smul_iff t0).1 s)).smul (inv_ne_zero (q0 z))
    rwa [inv_smul_smul₀ (q0 z), ← normalized_coords_smul t0] at this
  have hLambdaAnalytic : ∀ w, ∀ x ∈ qParamDisc, TaggedIndex K (F (x, w)) → K.Λ (digitIndex (F (x, w))) ∈ K.Ω ∧ AnalyticAt ℂ (fun x => K.Λ (digitIndex (F (x, w)))) x := fun w x u s =>
    ⟨s.2.elim fun v t => by rw [← t.2, K.hAnalytic2.2]; exact t.1, (K.Λ.analyticAt _).comp (f := fun x => digitIndex (F (x, w)))
      (analyticAt_normalized (f := fun x => F (x, w)) ((hFProp x u w).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl) s.1)⟩
  have h0 : ∀ w : ℂ, 0 ≤ w.im → w ∈ shiftedUpperHalfPlane2 := fun w u => lt_of_lt_of_le (by norm_num) u
  have m0 : (0 : ℂ) ∈ qParamDisc := mem_ball_self (Real.exp_pos _)
  have hEventuallyTagged : ∀ w ∈ shiftedUpperHalfPlane2, ∀ᶠ x in 𝓝 0, TaggedIndex K (F (x, w)) := fun w u => mem_of_superset (ball_mem_nhds 0 (norm_pos_iff.2 (exp_ne_zero _)))
    fun x v => hFNear w u x (mem_ball_zero_iff.1 v)
  have hTendstoAux := fun w u => hLambdaAnalytic w 0 m0 (hEventuallyTagged w u).self_of_nhds
  have hTendstoPt : ∀ w ∈ shiftedUpperHalfPlane2, Tendsto (fun x => pt (K.Λ (digitIndex (F (x, w))))) (𝓝[≠] 0) (𝓝 (pt (K.Λ (digitIndex (F (0, w)))))) := fun w u =>
    ((d1 _ (hTendstoAux w u).1).2.2.tendsto.comp (hTendstoAux w u).2.continuousAt).mono_left nhdsWithin_le_nhds
  have hTaggedProp : ∀ z ∈ shiftedUpperHalfPlane2, TaggedIndex K (F (qParam 1 z, 0)) → SubFamily (m z) (pt (K.Λ (digitIndex (F (qParam 1 z, 0))))) := fun z u s => by
    simpa only [zero_smul, e2_zero, one_mul] using g2 z u 0 s
  have hEProp : SlotIndex e := scaled_adjoint_product_nonneg H D e h _ (d1 _ (hTendstoAux 0 (h0 0 le_rfl)).1).1 fun w i => ⟨_, period_relation_of_tendsto (hTendstoPt 0 (h0 0 le_rfl)) (hTendstoPt w (h0 w i))
    (d1 _ (hTendstoAux w (h0 w i)).1).1 (eventually_nhdsWithin_iff.2 (((hEventuallyTagged 0 (h0 0 le_rfl)).and ((hEventuallyTagged w (h0 w i)).and
      (isOpen_ball.mem_nhds m0))).mono fun x u v => by
        obtain ⟨z, hz, rfl⟩ := jet_block_map_eq_top u.2.2 v
        exact (hTaggedProp z hz u.1).to (e2_smul_is_aut_of_ad_cube_zero H h w) (g2 z hz w u.2.1)))⟩
  have hTaggedZero : ∀ x ∈ qParamDisc, TaggedIndex K (F (x, 0)) := fun x u => (lt_or_ge ‖x‖ ‖qParam 1 0‖).elim (hFNear 0 (h0 0 le_rfl) x) fun v => by
    obtain ⟨z, hz, rfl⟩ := jet_block_map_eq_top u (norm_pos_iff.1 ((norm_pos_iff.2 (exp_ne_zero _)).trans_le v))
    obtain ⟨t, t0, intervalProjection2⟩ := (hFProp _ u 0).2 (exp_ne_zero _)
    rw [intervalProjection2]
    exact (tagged_smul_iff t0).2 (g1 z hz 0 (hEProp _ (sub_nonneg.2 (norm_q_param_le_iff_im_le.1 v))))
  exact ⟨hEProp, fun x => pt (K.Λ (digitIndex (F (x, 0)))), fun x u => (d1 _ (hLambdaAnalytic 0 x u (hTaggedZero x u)).1).1, fun x u =>
    ((B.analyticAt _).comp (hLambdaAnalytic 0 x u (hTaggedZero x u)).2).congr (mem_of_superset (isOpen_ball.mem_nhds u) fun x u =>
      (d1 _ (hLambdaAnalytic 0 x u (hTaggedZero x u)).1).2.1.symm), fun z u => hTaggedProp z u (hTaggedZero _ (q_param_mem_disc_iff.2 u))⟩
end PureShimuraBounds2.HeightSizeComparisons.AnalyticDiscComparisons
