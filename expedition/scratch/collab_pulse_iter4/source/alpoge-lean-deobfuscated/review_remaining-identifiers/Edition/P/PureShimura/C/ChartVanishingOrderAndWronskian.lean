/- Reading edition
Characterizes analytic vanishing orders in local charts via partial derivatives and
relates them through the matrix Cramer map to updated Wronskian determinants to prove a
vanishing-order transfer theorem.
-/

import P.PureShimura.H.HeckeZeroAndThetaComparisonStatements
import P.PureShimura.A.AlgebraicityFromBoundedConjugates
import P.PureShimura.P.ProjectiveThetaClosurePoints
set_option autoImplicit false
noncomputable section

namespace PureShimura2.AlgebraicIdempotentExists.Q
open Matrix Complex Filter Topology Asymptotics Metric
open Transfer4 (IsAdaptedPoint)
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.LinearGroup (chartJetDet sameValueAt_trans sameValueAt_symm congr_refl2 sameValueAt_mul2)
open PureShimura2.LinearGroup.FunctionalRelations (aevalTower_aeval_scaled)
open heightSubmodule.P (derivationMatrix_det_factor wronskian_mul automorphic_wronskian automorphic_of_tuple_coord eq_mul_conj_of_cross_ratio)
open Siegel2 (NonzeroScalarProportional)
variable {N m : ℕ} {φ ψ : (Fin N → ℂ) → ℂ} {v : Fin N → ℂ}

theorem isBigO_fintype_sum {A E ι : Type} [Fintype ι] [SeminormedAddCommGroup E] {l : Filter A} {f : ι → A → E} {g : A → ℝ}
    (h : ∀ i, f i =O[l] g) : (fun w => ∑ i, f i w) =O[l] g :=
  (IsBigO.sum fun i _ => h i).congr_left fun _ => Finset.sum_apply _ _ _
def VanishesToOrder2 (φ : (Fin N → ℂ) → ℂ) (v : Fin N → ℂ) (m : ℕ) : Prop := φ =O[𝓝 v] fun w => ‖w - v‖ ^ m
theorem VanishesToOrder2.mul (h : VanishesToOrder2 φ v m) (c : ContinuousAt ψ v) : VanishesToOrder2 (fun w => ψ w * φ w) v m :=
  ((c.tendsto.isBigO_one ℝ).mul h).congr_right fun _ => one_mul _
theorem VanishesToOrder2.isBetweenAt_of_affine (h : VanishesToOrder2 (fun w => ψ w * φ w) v m) (c : ContinuousAt ψ v) (n : ψ v ≠ 0) : VanishesToOrder2 φ v m :=
  (h.mul (c.inv₀ n)).congr' ((c.eventually_ne n).mono fun _ z => inv_mul_cancel_left₀ z _) .rfl
theorem VanishesToOrder2.vanishesToOrder_of_succ (h : VanishesToOrder2 φ v (m + 1)) : VanishesToOrder2 φ v m := h.trans (((isBigO_refl (fun w => ‖w - v‖ ^ m) _).mul
  ((by fun_prop : ContinuousAt (fun w => ‖w - v‖) v).tendsto.isBigO_one ℝ)).congr (fun _ => (pow_succ _ _).symm) fun _ => mul_one _)
theorem exists_ball_diff_and_order_bound (a : AnalyticAt ℂ φ v) {E : Type} [NormedAddCommGroup E] {g : (Fin N → ℂ) → E}
    (h : g =O[𝓝 v] fun w => ‖w - v‖ ^ m) : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ w ∈ ball v r, DifferentiableAt ℂ φ w ∧
      ∀ ρ, ‖w - v‖ ≤ ρ → ‖g w‖ ≤ C * ρ ^ m := by
  obtain ⟨C, C0, h⟩ := h.exists_pos
  obtain ⟨r, hrZeroCond, b⟩ := Metric.eventually_nhds_iff_ball.1 (h.bound.and a.eventually_analyticAt)
  exact ⟨r, C, hrZeroCond, C0, fun w q => ⟨(b w q).2.differentiableAt, fun ρ l => (b w q).1.trans (mul_le_mul_of_nonneg_left
    ((norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) ((norm_norm _).trans_le l) m)) C0.le)⟩⟩
theorem vanishes_succ_iff_zero_and_partials (a : AnalyticAt ℂ φ v) :
    VanishesToOrder2 φ v (m + 1) ↔ φ v = 0 ∧ ∀ i, VanishesToOrder2 (fun w => fderiv ℂ φ w (Pi.single i 1)) v m := by
  refine ⟨fun h => ⟨h.eq_zero_imp.self_of_nhds (by simp), fun i => ?_⟩, fun ⟨z, h⟩ => ?_⟩
  · obtain ⟨r, C, hrZeroCond, C0, b⟩ := exists_ball_diff_and_order_bound a h
    refine .of_bound (2 * C * 2 ^ (m + 1)) (mem_of_superset (ball_mem_nhds v (half_pos hrZeroCond)) fun w q => ?_)
    refine ((fderiv ℂ φ w).le_opNorm _).trans ?_
    rw [Pi.norm_single, norm_one, mul_one, norm_pow, norm_norm]
    refine ge_of_tendsto (((by fun_prop : Continuous fun ρ : ℝ => 2 * C * 2 ^ (m + 1) * ρ ^ m).tendsto ‖w - v‖).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi ‖w - v‖))) (mem_of_superset (Ioo_mem_nhdsGT (mem_ball_iff_norm.1 q)) fun ρ l => ?_)
    have hRhoPos := (norm_nonneg _).trans_lt l.1
    have s : ∀ u ∈ ball w ρ, ‖u - v‖ ≤ 2 * ρ := fun u e => by
      linarith [norm_sub_le_norm_sub_add_norm_sub u w v, mem_ball_iff_norm.1 e, l.1]
    have t := fun u e => b u (mem_ball_iff_norm.2 ((s u e).trans_lt (by linarith [l.2])))
    refine (norm_fderiv_le_div_of_mapsTo_ball (fun u e => (t u e).1.differentiableWithinAt) (fun u e =>
      mem_closedBall_iff_norm.2 (norm_sub_le_of_le ((t u e).2 _ (s u e)) ((t w (mem_ball_self hRhoPos)).2 _
        (s w (mem_ball_self hRhoPos))))) hRhoPos).trans_eq ?_
    field_simp
    ring
  · have : fderiv ℂ φ =O[𝓝 v] fun w => ‖w - v‖ ^ m := (IsBigO.of_norm_le (g := fun w => ∑ i, ‖fderiv ℂ φ w (Pi.single i 1)‖)
      fun w => ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ => norm_nonneg _) fun u => by
        conv_lhs => rw [pi_eq_sum_univ' u, map_sum]
        rw [Finset.sum_mul]
        exact norm_sum_le_of_le _ fun i _ => by
          rw [map_smul, norm_smul, mul_comm]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)).trans
      (isBigO_fintype_sum fun i => (h i).norm_left)
    obtain ⟨r, C, hrZeroCond, C0, b⟩ := exists_ball_diff_and_order_bound a this
    refine .of_bound C (mem_of_superset (ball_mem_nhds v hrZeroCond) fun w q => ?_)
    have s := closedBall_subset_ball (x := v) (mem_ball_iff_norm.1 q)
    have := (convex_closedBall v ‖w - v‖).norm_image_sub_le_of_norm_fderiv_le (fun u e => (b u (s e)).1)
      (fun u e => (b u (s e)).2 _ (mem_closedBall_iff_norm.1 e)) (mem_closedBall_self (norm_nonneg _))
      (mem_closedBall_iff_norm.2 le_rfl)
    rw [z, sub_zero, mul_assoc, ← pow_succ] at this
    exact this.trans_eq (by rw [norm_pow, norm_norm])

variable {D : Datum2} (c : ThetaCoordinateChange D) (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) {f : Vec2 D.n ℝ → ℂ} {v : Fin c.N → ℂ}
include hc ce in
theorem vanishingOrder_chart_iff (h : v ∈ c.Ω) : IsAdaptedPoint D f (c.pt v) m ↔ VanishesToOrder2 (fun w => f (c.pt w)) v m := by
  obtain ⟨x, e⟩ := c.bij.1 v h
  refine ⟨fun o => (o.comp_tendsto (tendsto_nhdsWithin_iff.2 ⟨(c.hAnalytic2.1 v h).continuousAt, (c.op.1.eventually_mem h).mono
    fun w q => (c.bij.1 w q).1⟩)).trans ((c.hAnalytic2.1 v h).differentiableAt.isBigO_sub.norm_norm.pow m), fun o => ?_⟩
  obtain ⟨F, -, hF⟩ := FunctionalTranscendence.BoundedDomainChart.left c
  have d := ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends (F.restrictScalars ℝ) _).comp (FunctionalTranscendence.MatrixAnalyticity.analyticAt_coord hc ce (mem_connectedComponentIn D.mem)
    x)).differentiableAt.isBigO_sub.norm_norm.pow m
  have t := (c.hAnalytic2.2 _ x).tendsto
  rw [e] at t
  exact ((o.comp_tendsto t).congr' (eventually_mem_nhdsWithin.mono fun y q => congrArg f (c.bij.2 y q).2.1)
    (eventually_mem_nhdsWithin.mono fun y q => congrArg₂ (‖· - ·‖ ^ m) (hF y q).symm ((hF _ x).trans e).symm)).trans
      (d.mono nhdsWithin_le_nhds)
theorem vanishing_order_chart_criteria (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) : VanishingOrderBigOCharacterization := ⟨fun _ c _ _ h _ => vanishingOrder_chart_iff c hc ce h, fun _ _ _ _ => vanishes_succ_iff_zero_and_partials⟩

def map_log_jacobian_det (f : Vec2 D.n ℝ → ℂ) (w : Fin c.N → ℂ) : Fin (c.N + 1) → ℂ :=
  Fin.cons (f (c.pt w)) fun p => fderiv ℂ (fun v => f (c.pt v)) w (Pi.single p 1)
variable {c} {G : Fin (c.N + 1) → Vec2 D.n ℝ → ℂ}
theorem continuousAt_chart_jet (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : Fin (c.N + 1)) : ContinuousAt (fun w => map_log_jacobian_det c f w b) v :=
  Fin.cases a.continuousAt (fun _ => a.fderiv.continuousAt.clm_apply continuousAt_const) b
theorem wronskian_eq_det_chart_jet (h : v ∈ c.Ω) : chartJetDet c G (c.pt v) = (of fun i => map_log_jacobian_det c (G i) v).det := by
  rw [chartJetDet, (c.bij.1 v h).2]; rfl
theorem wronskian_update_eq_cramer (h : v ∈ c.Ω) (a : Fin (c.N + 1)) :
    chartJetDet c (Function.update G a f) (c.pt v) = (of fun i => map_log_jacobian_det c (G i) v)ᵀ.cramer (map_log_jacobian_det c f v) a := by
  rw [wronskian_eq_det_chart_jet h, cramer_transpose_apply]
  exact congrArg det (Function.comp_update (map_log_jacobian_det c · v) G a f)
variable (h : v ∈ c.Ω) (a : AnalyticAt ℂ (fun v => f (c.pt v)) v) (b : ∀ i, AnalyticAt ℂ (fun v => G i (c.pt v)) v)
include h a b
theorem wronskian_update_vanishes_of_succ (o : VanishesToOrder2 (fun w => f (c.pt w)) v (m + 1)) (i : Fin (c.N + 1)) :
    VanishesToOrder2 (fun w => chartJetDet c (Function.update G i f) (c.pt w)) v m := by
  have k : ContinuousAt (fun w => (of fun i => map_log_jacobian_det c (G i) w)ᵀ.adjugate) v := (continuous_id.matrix_adjugate).continuousAt.comp
    (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => continuousAt_chart_jet (b i) j)
  exact (isBigO_fintype_sum fun j => VanishesToOrder2.mul (φ := fun w => map_log_jacobian_det c f w j) (Fin.cases o.vanishesToOrder_of_succ ((vanishes_succ_iff_zero_and_partials a).1 o).2 j)
    (continuousAt_pi.1 (continuousAt_pi.1 k i) j)).congr' ((c.op.1.eventually_mem h).mono fun w q =>
      ((wronskian_update_eq_cramer q i).trans (congrFun (cramer_eq_adjugate_mulVec _ _) i)).symm) .rfl
theorem vanishes_succ_of_wronskian_updates (z : f (c.pt v) = 0) (n : chartJetDet c G (c.pt v) ≠ 0) (o : ∀ i, VanishesToOrder2 (fun w => chartJetDet c (Function.update G i f) (c.pt w)) v m) :
    VanishesToOrder2 (fun w => f (c.pt w)) v (m + 1) := (vanishes_succ_iff_zero_and_partials a).2 ⟨z, fun p => VanishesToOrder2.isBetweenAt_of_affine (ψ := fun w => (of fun i => map_log_jacobian_det c (G i) w)ᵀ.det)
  ((isBigO_fintype_sum fun i => (o i).mul (continuousAt_chart_jet (b i) p.succ)).congr' ((c.op.1.eventually_mem h).mono
    fun w q => (Finset.sum_congr rfl fun i _ => congrArg (map_log_jacobian_det c (G i) w p.succ * ·) (wronskian_update_eq_cramer q i)).trans
      (congrFun (mulVec_cramer (of fun i => map_log_jacobian_det c (G i) w)ᵀ (map_log_jacobian_det c f w)) p.succ)) .rfl)
  ((continuous_id.matrix_det).continuousAt.comp (continuousAt_pi.2 fun j => continuousAt_pi.2 fun i => continuousAt_chart_jet (b i) j))
  (((det_transpose _).trans (wronskian_eq_det_chart_jet h).symm).trans_ne n)⟩

omit h a b in
theorem hSmul3 (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (wz : LinearGroup.WronskianNonvanishing)
    (disjoint_center : LinearGroup.WronskianGaloisEquivariance) : AdaptedPointTransferByGaloisCompatibility := by
  intro D C σ y y' u N m w ι F F' p d hDegree mk
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨-, -, -, -, holomorphic⟩ := hFinMod D c
  have B := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨k, wt⟩ := B.full
  have hThetaHomog : ∀ i, D.IsAutomorphicForm N k fun x => C.θ 3 x i := fun i => ⟨B.holomorphic i, fun γ g => (automorphic_of_tuple_coord wt i).2 γ (LinearGroup.roundedWeight_le_scaled d g)⟩
  obtain ⟨hy, hy', -⟩ := C.wf _ _ _ _ mk
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  obtain ⟨v', h', rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y' := ⟨_, (c.bij.2 y' hy').1, (c.bij.2 y' hy').2.1⟩
  induction m generalizing w ι with
  | zero => exact fun coordForm _ _ i _ => (vanishingOrder_chart_iff c hc ce h').2 ((((holomorphic _).1 (coordForm i).2.1.1 _ h').continuousAt.tendsto.isBigO_one
      ℝ).congr_right fun _ => (pow_zero _).symm)
  | succ m ih =>
    intro coordForm ne par i o
    let G : (ι → Vec2 D.n ℝ → ℂ) → ι × Fin (C.r 3) → Vec2 D.n ℝ → ℂ := fun F q x => F q.1 x * C.θ 3 x q.2
    have hGHomog : ∀ q, D.IsAutomorphicForm N (w + k) (G F q) ∧ D.IsAutomorphicForm N (w + k) (G F' q) := fun q =>
      ⟨Z.logT.homogeneous_mul (coordForm _).1 (hThetaHomog _), Z.logT.homogeneous_mul (coordForm _).2 (hThetaHomog _)⟩
    have nz : ∀ F : ι → Vec2 D.n ℝ → ℂ, (∀ i, D.IsAutomorphicForm N w (F i)) → ∀ x ∈ D.X, ∀ j, F j x ≠ 0 → ∃ J, chartJetDet c (G F ∘ J) x ≠ 0 :=
      fun F a x hx j n => let ⟨I, e⟩ := (wz D 3 _ _ _ three_pos dvd_rfl B c x hx).2
        ⟨fun l => (j, I l), (wronskian_mul c hc ce cn hx (a j).1.1 fun l => (B.holomorphic (I l)).1).trans_ne
          (mul_ne_zero (pow_ne_zero _ n) e)⟩
    have gp : ∀ x x', C.IsConjugateAtLevel σ u N x x' → NonzeroScalarProportional (fun J => σ (chartJetDet c (G F ∘ J) x)) fun J => chartJetDet c (G F' ∘ J) x' := by
      rintro x x' ⟨u', q, g⟩
      obtain ⟨hx, hx', -⟩ := C.wf _ _ _ _ q
      obtain ⟨j, n⟩ := ne x hx
      obtain ⟨s, s0, e⟩ := par x x' ⟨u', q, g⟩
      obtain ⟨I, hI⟩ := nz F (fun i => (coordForm i).1) x hx j n
      obtain ⟨I', hI'⟩ := nz F' (fun i => (coordForm i).2) x' hx' j ((congrFun e j).trans_ne
        (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
      have := eq_mul_conj_of_cross_ratio (disjoint_center D C c σ x x' u' N _ _ _ _ p d q hGHomog fun z z' ⟨t, a, b⟩ => by
        obtain ⟨s, s0, e⟩ := par z z' ⟨t, a, sameValueAt_trans b g⟩
        obtain ⟨-, -, s', s1, e'⟩ := (C.ex 3 σ three_pos dvd_rfl hDegree).2 z z' t a (C.wf _ _ _ _ a).2.2.1
        exact ⟨s * s', mul_ne_zero s0 s1, funext fun l => (congrArg₂ (· * ·) (congrFun e l.1) (congrFun e' l.2)).trans
          ((mul_mul_mul_comm _ _ _ _).trans (congrArg _ (map_mul σ _ _).symm))⟩) hI
        (div_mul_cancel₀ _ ((map_ne_zero σ).2 hI)).symm
      exact ⟨_, left_ne_zero_of_mul ((this I').symm.trans_ne hI'), funext this⟩
    obtain ⟨s, s0, e⟩ := par _ _ ⟨u, mk, congr_refl2⟩
    obtain ⟨j, n⟩ := ne _ hy
    obtain ⟨J, hJSpec⟩ := nz F' (fun i => (coordForm i).2) _ hy' j ((congrFun e j).trans_ne (mul_ne_zero s0 ((map_ne_zero σ).2 n)))
    obtain ⟨l, hModelNe⟩ := Function.ne_iff.1 (B.model.ne _ hy')
    have t := fun l => (holomorphic _).1 (B.holomorphic l).1
    rw [vanishingOrder_chart_iff c hc ce h] at o
    refine (vanishingOrder_chart_iff c hc ce h').2 (VanishesToOrder2.isBetweenAt_of_affine (((vanishes_succ_of_wronskian_updates (f := G F' (i, l)) (G := G F' ∘ J) h' ((holomorphic _).1 (hGHomog _).2.1.1 _ h')
      (fun _ => (holomorphic _).1 (hGHomog _).2.1.1 _ h') (mul_eq_zero_of_left ((congrFun e i).trans (mul_eq_zero_of_right s
        ((map_eq_zero σ).2 (o.eq_zero_imp.self_of_nhds (by simp))))) _) hJSpec fun a => ?_).congr_left
          fun _ => mul_comm _ _)) (t l _ h').continuousAt hModelNe)
    rw [← Function.comp_update, ← vanishingOrder_chart_iff c hc ce h']
    refine ih _ _ (fun J => chartJetDet c (G F ∘ J)) (fun J => chartJetDet c (G F' ∘ J)) (fun J => ⟨automorphic_wronskian c wo fun _ => (hGHomog _).1,
      automorphic_wronskian c wo fun _ => (hGHomog _).2⟩) (fun x hx => (ne x hx).elim (nz F (fun i => (coordForm i).1) x hx)) gp _ ?_
    beta_reduce
    rw [vanishingOrder_chart_iff c hc ce h, Function.comp_update]
    exact wronskian_update_vanishes_of_succ (G := G F ∘ J) h ((holomorphic _).1 (hGHomog _).1.1.1 _ h) (fun _ => (holomorphic _).1 (hGHomog _).1.1.1 _ h)
      ((o.mul (t l _ h).continuousAt).congr_left fun _ => mul_comm _ _) a

end PureShimura2.AlgebraicIdempotentExists.Q
