/- Reading edition
Defines chart Jacobian matrices of rational domain morphisms, proving identity, constancy,
composition cocycle rules, membership of entries and determinants in the growth ring, and
inversion against the automorphy factor.
-/

import P.PureShimura.A.AutomorphicFunctionFrameworkInterfaces
import P.PureShimura.W.WronskianSlashAndTwistedAutomorphy

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura2.FrobeniusNorm.G
open Matrix Complex Filter Topology PureShimura2.EntrywiseAnalyticAt PureShimura2.EntrywiseAnalyticAt.P PureShimura2.LinearGroup.Ab
open PureShimura2.FunctionalTranscendence (ThetaCoordinateChange)
open PureShimura2.FunctionalTranscendence.WronskianJacobian (matrixBlock det_matrixBlock)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex)

def squareDet {a b : ℕ} {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin b) R) : R := if h : b = a then (M.submatrix (Fin.cast h) id).det else 0
theorem squareDet_eq_det {a : ℕ} (M : SquareMatrix a ℂ) : squareDet M = M.det := dif_pos rfl
theorem squareDet_mul {a b c : ℕ} (h : a = b) (h' : b = c) (M : Matrix (Fin a) (Fin b) ℂ) (N : Matrix (Fin b) (Fin c) ℂ) :
    squareDet (M * N) = squareDet M * squareDet N := by subst h h'; simp only [squareDet_eq_det, det_mul]
theorem det_cons_mul_eq {a b : ℕ} (e : b + 1 = a + 1) (x : Fin (a + 1) → ℂ) (P : Fin (a + 1) → Fin b → ℂ) (M : Matrix (Fin b) (Fin a) ℂ) :
    (of fun i => Fin.cons (x i) (P i ᵥ* M) : SquareMatrix (a + 1) ℂ).det =
      (of fun i => Fin.cons (x (Fin.cast e i)) (P (Fin.cast e i)) : SquareMatrix (b + 1) ℂ).det * squareDet M := by
  obtain rfl := Nat.succ.inj e
  rw [squareDet_eq_det, ← one_mul M.det, ← det_matrixBlock 1 0, ← det_mul]
  exact congrArg det (Matrix.ext fun i => Fin.cases (by simp [matrixBlock, Matrix.mul_apply, Fin.sum_univ_succ]) fun p => by
    simp [matrixBlock, Matrix.mul_apply, Fin.sum_univ_succ, vecMul, dotProduct])
theorem budget {a b : ℕ} {M : Matrix (Fin a) (Fin b) ℂ} {N : Matrix (Fin b) (Fin a) ℂ} (h : M * N = 1) : a ≤ b := by
  simpa [h] using (rank_mul_le_left M N).trans M.rank_le_width
variable {D D' E : Datum2} (c : ThetaCoordinateChange D) (c' : ThetaCoordinateChange D') (hc : Lie.Comparison2) (ce : Lie.PeriodDomainCompatibility) {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {y : Vec2 D.n ℝ}
theorem translateWitt_mul (β : Matrix (Fin E.n) (Fin D'.n) ℚ) : translateWitt (β * α) y = translateWitt β (translateWitt α y) :=
  (congrArg (· *ᵥ y) (L.ratMatrixToReal_mul β α)).trans (mulVec_mulVec _ _ _).symm
theorem rational_action_one : translateWitt (D' := D) 1 y = y := (congrArg (· *ᵥ y) L.realMatrix_one).trans (one_mulVec y)
theorem hom_one : D.Hom D 1 := ⟨by simp, fun _ h => (rational_action_one (D := D)).symm.subst (motive := (· ∈ D.X)) h⟩
def evalSup (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (y : Vec2 D.n ℝ) : Matrix (Fin c'.N) (Fin c.N) ℂ :=
  LinearMap.toMatrix' (fderiv ℂ (fun v => c'.cd (translateWitt α (c.pt v))) (c.cd y)).toLinearMap
theorem chartJacobian_eq_of_linear (c₁ : ThetaCoordinateChange D) {F : (Fin c.N → ℂ) →ₗ[ℂ] Fin c₁.N → ℂ} (e : ∀ v ∈ c.Ω, c₁.cd (c.pt v) = F v) (h : y ∈ D.X) :
    evalSup c c₁ 1 y = LinearMap.toMatrix' F := congrArg (fun A => LinearMap.toMatrix' A.toLinearMap) (F.toContinuousLinearMap.hasFDerivAt.congr_of_eventuallyEq
      ((c.op.1.eventually_mem (c.bij.2 y h).1).mono fun v m => (congrArg _ rational_action_one).trans (e v m))).fderiv
theorem chartJacobian_self_eq_one (h : y ∈ D.X) : evalSup c c 1 y = 1 := (chartJacobian_eq_of_linear c c (F := .id) (fun v m => (c.bij.1 v m).2) h).trans LinearMap.toMatrix'_id
theorem chartJacobian_const (c₁ : ThetaCoordinateChange D) (h : y ∈ D.X) : evalSup c c₁ 1 y = evalSup c c₁ 1 D.y₀ := by
  obtain ⟨⟨F, -, f⟩, G, g, -⟩ := And.intro (FunctionalTranscendence.BoundedDomainChart.left c₁) (FunctionalTranscendence.BoundedDomainChart.left c)
  obtain ⟨T, e⟩ : ∃ T : (Fin c.N → ℂ) →ₗ[ℂ] _, ∀ v ∈ c.Ω, c₁.cd (c.pt v) = T v := ⟨F ∘ₗ c.B.mulVecLin, fun v m =>
    (f _ (c.bij.1 v m).1).symm.trans (congrArg F (FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c m))⟩
  rw [chartJacobian_eq_of_linear c c₁ e h, chartJacobian_eq_of_linear c c₁ e base_point_mem_domain]
include hc ce
theorem hasFDerivAt_chart_transfer (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) {G : Matrix (Fin c'.N) (Fin D'.n) ℂ}
    (e : G * (D'.pm (realMatrix α *ᵥ c.pt v) * c'.B) = 1) : HasFDerivAt (fun v => c'.cd (realMatrix α *ᵥ c.pt v))
      (LinearMap.toContinuousLinearMap (G * ((realMatrix α).map ofReal * (D.pm (c.pt v) * c.B))).mulVecLin) v := by
  have a1 : (realMatrix α).map ofReal * D.complexAdjoint (c.pt v) = D'.complexAdjoint (realMatrix α *ᵥ c.pt v) * (realMatrix α).map ofReal := by
    rw [Datum2.complexAdjoint, Datum2.complexAdjoint, L.ad_complexify, L.ad_complexify]
    exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (L.realMatrix_mul_ad_eq_ad_mul a _)).trans (Matrix.map_mul (f := ofRealHom)))
  have a2 : (realMatrix α).map ofReal * D.pm (c.pt v) = D'.pm (realMatrix α *ᵥ c.pt v) * (realMatrix α).map ofReal := by
    simp only [Datum2.pm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, sq, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, a1, Matrix.mul_assoc, a1]
  have m : ∀ x ∈ c.Ω, realMatrix α *ᵥ c.pt x ∈ D'.X := fun x hx => a.2 _ (c.bij.1 x hx).1
  generalize realMatrix α = g at *
  obtain ⟨F, -, hF⟩ := FunctionalTranscendence.BoundedDomainChart.left c'
  have o := c.op.1.eventually_mem h
  have d1 := (LinearMap.toContinuousLinearMap g.mulVecLin).hasFDerivAt.comp v (c.hAnalytic2.1 v h).differentiableAt.hasFDerivAt
  have d2 : DifferentiableAt ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v :=
    (DifferentiableAt.comp (f := fun v => g *ᵥ c.pt v) v ((FunctionalTranscendence.MatrixAnalyticity.ratio_scalar_descends (F.restrictScalars ℝ) _).comp
      (FunctionalTranscendence.MatrixAnalyticity.analyticAt_coord hc ce base_point_mem_domain (m v h))).differentiableAt d1.differentiableAt).congr_of_eventuallyEq
        (o.mono fun x hx => (hF _ (m x hx)).symm)
  obtain ⟨m1, hm1Eq, -⟩ := c'.bij.2 _ (m v h)
  have e1 := (HasFDerivAt.comp (g := c'.pt) (f := fun v => c'.cd (g *ᵥ c.pt v)) v
    (c'.hAnalytic2.1 _ m1).differentiableAt.hasFDerivAt d2.hasFDerivAt).unique
      (d1.congr_of_eventuallyEq (o.mono fun x hx => (c'.bij.2 _ (m x hx)).2.1))
  refine hasFDerivAt_of_restrictScalars ℝ d2.hasFDerivAt (ContinuousLinearMap.ext fun w => ?_)
  have e2 : fderiv ℝ c'.pt (c'.cd (g *ᵥ c.pt v)) (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w) = g *ᵥ fderiv ℝ c.pt v w :=
    congrArg (· w) e1
  have l := lam c' hc ce m1 (fderiv ℝ (fun v => c'.cd (g *ᵥ c.pt v)) v w)
  rw [e2, hm1Eq, L.complexify_mulVec2, mulVec_mulVec, ← a2, ← mulVec_mulVec, lam c hc ce h, mulVec_smul] at l
  change (G * _) *ᵥ w = _
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, smul_right_injective _ I_ne_zero l, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc, e, one_mulVec]
theorem differentiableAt_chart_translate (a : D.Hom D' α) {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : DifferentiableAt ℂ (fun v => c'.cd (translateWitt α (c.pt v))) v :=
  let ⟨_, e, _⟩ := survives c' hc ce (a.2 _ (c.bij.1 v h).1)
  (hasFDerivAt_chart_transfer c c' hc ce a h e).differentiableAt
theorem chain_of_normal (a : D.Hom D' α) (h : y ∈ D.X) {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : Vec2 D'.n ℝ → F}
    (d : DifferentiableAt ℂ (fun v => f (c'.pt v)) (c'.cd (translateWitt α y))) : fderiv ℂ (fun v => f (translateWitt α (c.pt v))) (c.cd y) =
      (fderiv ℂ (fun v => f (c'.pt v)) (c'.cd (translateWitt α y))).comp (fderiv ℂ (fun v => c'.cd (translateWitt α (c.pt v))) (c.cd y)) := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  generalize c.cd y = v at m e
  subst e
  exact ((HasFDerivAt.comp v (f := fun v => c'.cd (translateWitt α (c.pt v))) d.hasFDerivAt (differentiableAt_chart_translate c c' hc ce a m).hasFDerivAt).congr_of_eventuallyEq
    ((c.op.1.eventually_mem m).mono fun u k => congrArg f (c'.bij.2 _ (a.2 _ (c.bij.1 u k).1)).2.1.symm)).fderiv
theorem chartJacobian_comp (c'' : ThetaCoordinateChange E) {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (a : D.Hom D' α) (b : D'.Hom E β) (h : y ∈ D.X) :
    evalSup c c'' (β * α) y = evalSup c' c'' β (translateWitt α y) * evalSup c c' α y := by
  simp only [evalSup, translateWitt_mul]
  rw [chain_of_normal c c' hc ce a h (f := fun x => c''.cd (translateWitt β x)) (differentiableAt_chart_translate c' c'' hc ce b (c'.bij.2 _ (a.2 y h)).1)]
  exact LinearMap.toMatrix'_comp _ _
include c c' in
theorem growth_comp_hom (a : D.Hom D' α) {f : Vec2 D'.n ℝ → ℂ} (m : f ∈ D'.polynomialGrowthFunctions) : (fun y => f (translateWitt α y)) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨o, C, k, b⟩ := m
  have mm := fun v (hWitness : v ∈ c.Ω) => c'.bij.2 _ (a.2 _ (c.bij.1 v hWitness).1)
  obtain ⟨A, p, e⟩ := (realMatrix α).mulVecLin.toContinuousLinearMap.bound
  refine ⟨(holomorphic_iff_chart c).2 ((((holomorphic_iff_chart c').1 o).comp (fun v m => (differentiableAt_chart_translate c c' hc ce a m).differentiableWithinAt) fun v hWitness => (mm v hWitness).1).congr
    fun v hWitness => congrArg f (mm v hWitness).2.1.symm), |C| * (1 + A) ^ k, k, fun y hy => (b (translateWitt α y) (a.2 y hy)).trans ?_⟩
  have : ‖translateWitt α y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity) (abs_nonneg C)
theorem chartJacobian_entry_mem (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (a : D.Hom D' α) (q p) : (fun y => evalSup c c' α y q p) ∈ relMatrix D := by
  obtain ⟨⟨H, h1, h2, -⟩, H', hH2First, -, h3, -⟩ := And.intro (hFinMod D c) (hFinMod D' c')
  exact mem_polynomialGrowth_of_eqOn ((h1 _).1 (h2 (fun v => c'.cd (translateWitt α (c.pt v)) q) ((h1 _).2
    (mem_polynomialGrowth_of_eqOn (growth_comp_hom c c' hc ce a ((hH2First _).1 (h3 q))) fun y h => by rw [(c.bij.2 y h).2.1])) (Pi.single p 1))) fun y h =>
      (DFunLike.congr_fun (fderiv_apply (differentiableAt_chart_translate c c' hc ce a (c.bij.2 y h).1) q) _).symm
theorem chartJacobian_det_mem (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (a : D.Hom D' α) : (fun y => squareDet (evalSup c c' α y)) ∈ relMatrix D := by
  simp only [squareDet]
  split_ifs with e
  · simp only [det_apply']
    exact adjustedPlaceLogSum _ fun σ => (relMatrix D).smul_mem (x := fun y => ∏ i, evalSup c c' α y (Fin.cast e (σ i)) i)
      (Finset.prod_fn Finset.univ (fun i y => evalSup c c' α y (Fin.cast e (σ i)) i) ▸ prod_mem fun i _ => chartJacobian_entry_mem c c' hc ce hFinMod a _ i) _
  exact zero_mem _
theorem factor_mul_jacobianDet_eq_one {g : SquareMatrix D.n ℚ} (a : D.EquivariantBasisChanges D g) (h : y ∈ D.X) : D.idx5 (ratMatrixToComplex g) y * squareDet (evalSup c c g y) = 1 := by
  obtain ⟨m, e, -⟩ := c.bij.2 y h
  obtain ⟨G, g1, g2⟩ := survives c hc ce (a.2.2.2 y h)
  rw [squareDet_eq_det, show evalSup c c g y = G * ((realMatrix g).map ofReal * (D.pm (c.pt (c.cd y)) * c.B)) from (congrArg (fun A => LinearMap.toMatrix'
    A.toLinearMap) (hasFDerivAt_chart_transfer c c hc ce a.2.2 m (e.symm ▸ g1)).fderiv).trans (LinearMap.toMatrix'_toLin' _), e,
    show ratMatrixToComplex g = (realMatrix g).map ofReal from Matrix.ext fun _ _ => (ofReal_ratCast _).symm]
  refine heightSubmodule.P.base_scale_input c hc ce (heightSubmodule.P.hZero5 a) h ((Matrix.mul_assoc _ _ _).symm.trans ((congrArg (· * _) g2).trans ?_))
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact congrArg (· * _) ((congrArg (· * _) (automorphism_comm_projection (heightSubmodule.P.hZero5 a).1 y).symm).trans ((Matrix.mul_assoc _ _ _).trans (congrArg _
    (Matrix.mulVec_injective (funext fun x => (mulVec_mulVec _ _ _).symm.trans (projection_idempotent2 h x))))))

theorem component_bounds_assembly (height_bound_of_offdiag : FunctionalTranscendence.PeriodCoordinateTopology) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) : ComponentBoundsAssembly := fun D D' d α ⟨_, a, β, b, e1, e2, _⟩ => by
  classical
  choose ch _ using height_bound_of_offdiag
  have i : ∀ {D D' : Datum2} {α β}, D.Hom D' α → D'.Hom D β → β * α = 1 → ∀ (c : ThetaCoordinateChange D) (c' : ThetaCoordinateChange D'), ∀ y ∈ D.X,
      evalSup c' c β (translateWitt α y) * evalSup c c' α y = 1 := fun a b e c c' y h => by rw [← chartJacobian_comp c c' hc ce c a b h, e, chartJacobian_self_eq_one c h]
  have n : ∀ (c : ThetaCoordinateChange D) (c' : ThetaCoordinateChange D'), c.N = c'.N := fun c c' => (budget (i a b e1 c c' _ base_point_mem_domain)).antisymm (budget (i b a e2 c' c _ base_point_mem_domain))
  have u : ∀ (c : ThetaCoordinateChange D) (c' : ThetaCoordinateChange D'), ∀ y ∈ D.X, squareDet (evalSup c' c β (translateWitt α y)) * squareDet (evalSup c c' α y) = 1 := fun c c' y h => by
    rw [← squareDet_mul (n c c') (n c c').symm, i a b e1 c c' y h, squareDet_eq_det, det_one]
  have z := fun y h => right_ne_zero_of_mul_eq_one (u (ch D) (ch D') y h)
  refine ⟨fun y => if y ∈ D.X then (squareDet (evalSup (ch D) (ch D') α y))⁻¹ else 1, mem_polynomialGrowth_of_eqOn (growth_comp_hom (ch D) (ch D') hc ce a
    (chartJacobian_det_mem _ _ hc ce hFinMod b)) fun y h => (if_pos h).trans (eq_inv_of_mul_eq_one_left (u _ _ y h)).symm, mem_polynomialGrowth_of_eqOn
      (chartJacobian_det_mem _ _ hc ce hFinMod a) fun y h => (congrArg _ (if_pos h)).trans (inv_inv _), fun y h => (if_pos h).trans_ne
        (inv_ne_zero (z y h)), ?_, fun f => growth_comp_hom (ch D) (ch D') hc ce a, fun g g' p p' e y h => ?_, fun c c' => ?_⟩
  · rintro rfl rfl
    exact funext fun y => ite_eq_right_iff.2 fun h => by rw [chartJacobian_self_eq_one _ h, squareDet_eq_det, det_one, inv_one]
  · have := (chartJacobian_comp _ (ch D) hc ce (ch D') p.2.2 a h).symm.trans (e ▸ chartJacobian_comp (ch D) (ch D') hc ce (ch D') a p'.2.2 h)
    replace this := (squareDet_mul (n _ _).symm rfl _ _).symm.trans ((congrArg squareDet this).trans (squareDet_mul rfl (n _ _).symm _ _))
    beta_reduce
    rw [if_pos h, if_pos (show translateWitt g y ∈ D.X from p.2.2.2 y h), eq_inv_of_mul_eq_one_left (factor_mul_jacobianDet_eq_one (ch D) hc ce p h),
      eq_inv_of_mul_eq_one_left (factor_mul_jacobianDet_eq_one (y := translateWitt α y) (ch D') hc ce p' (a.2 y h)), ← mul_inv, ← mul_inv, this]
  have k : ∀ y ∈ D.X, squareDet (evalSup c c' α y) = squareDet (evalSup (ch D') c' 1 D'.y₀) * squareDet (evalSup c (ch D) 1 D.y₀) * squareDet (evalSup (ch D) (ch D') α y) := fun y h => by
    have := chartJacobian_comp c (ch D) hc ce (ch D') hom_one a h
    rw [Matrix.mul_one, rational_action_one, chartJacobian_const c _ h] at this
    rw [mul_right_comm, mul_assoc, ← squareDet_mul (n _ _).symm ((n _ c').trans (n c c').symm), ← this, ← chartJacobian_const _ c' (a.2 y h),
      ← squareDet_mul ((n c c').symm.trans (n c _)) (n c _).symm]
    exact congrArg squareDet ((congrArg (evalSup c c' · y) α.one_mul.symm).trans (chartJacobian_comp c _ hc ce c' a hom_one h))
  refine ⟨congrArg (· + 1) (n c c').symm, _, left_ne_zero_of_mul ((k _ base_point_mem_domain).symm.trans_ne (right_ne_zero_of_mul_eq_one
    (u c c' _ base_point_mem_domain))), fun f m y h => ?_⟩
  beta_reduce
  rw [if_pos h, mul_inv_eq_iff_eq_mul₀ (z y h), mul_right_comm, ← k y h, mul_comm]
  refine .trans (congrArg det (congrArg of (funext fun i => congrArg _ (funext fun p => ?_)))) (det_cons_mul_eq _ (fun i => f i (translateWitt α y))
    (fun i p => fderiv ℂ (fun v => f i (c'.pt v)) (c'.cd (translateWitt α y)) (Pi.single p 1)) _)
  rw [chain_of_normal c c' hc ce a h (((holomorphic_iff_chart c').1 (m i).1).differentiableAt (c'.op.1.mem_nhds (c'.bij.2 _ (a.2 y h)).1)),
    ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
  exact Finset.sum_congr rfl fun q _ => (map_smul _ _ _).trans (mul_comm _ _)

end PureShimura2.FrobeniusNorm.G
