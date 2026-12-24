/- Reading edition
Establishes homogeneous polynomial scaling, bounds powers of scaled affine expressions,
and derives differentiability of local chart coordinates along analytic curves.
-/

import P.SpecialPoints.T.ThetaCoordinateBoundedStructure
import P.SpecialPoints.I.IteratedGrowthBoundInstances

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
open PureShimura2 PureShimura2.L Matrix Complex Filter Topology Metric MvPolynomial
open PureShimura2.FunctionalTranscendence (base_scale_input fderiv_eq_jacobian_mulVec)
open PureShimura2.FunctionalTranscendence.WronskianJacobian (mem_polynomialGrowth_of_eqOn)

theorem hom {r d : ℕ} {P : MvPolynomial (Fin r) ℂ} (h : P.IsHomogeneous d) (c : ℂ) (x : V r) :
    eval (fun i => c * x i) P = c ^ d * eval x P := by
  simp only [eval_eq', mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : ∑ i, m i = d := by rw [← h (mem_support_iff.1 hm)]; simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  rw [this]; ring
theorem two_pow_mul_le_A_one {b : ℕ} (h : ScaleAtLeast65536 b) : 2 ^ (400 * b) ≤ A 1 b := by
  have := Nat.two_mul_sq_add_one_le_two_pow_two_mul (b / 2 + 1)
  have l : 2 ^ (2 * (b / 2 + 1)) ≤ 2 ^ (b + 5) := Nat.pow_le_pow_right two_pos (by omega)
  have : 400 * b ≤ 2 * (b / 2 + 1) ^ 2 := by
    have a : b ≤ 2 * (b / 2 + 1) := by omega
    have c : 400 ≤ b / 2 + 1 := by unfold ScaleAtLeast65536 at h; omega
    nlinarith [Nat.mul_le_mul c a]
  exact (Nat.pow_le_pow_right two_pos (by omega)).trans (N.hundred_le_lam b)
theorem scaled_affine_pow_le_tensor_pow {b c j : ℕ} {x : ℝ} (h : 1 ≤ b) (l : b ≤ c) (l' : j ≤ c) (x0 : 0 ≤ x) : (b * (1 + x)) ^ j ≤ scale2 c x := by
  have : (1 : ℝ) ≤ b := by exact_mod_cast h
  have : (b : ℝ) ≤ c := by exact_mod_cast l
  exact (pow_le_pow_right₀ (by nlinarith) l').trans (pow_le_pow_left₀ (by positivity) (by gcongr) _)
variable {D : Datum2}
theorem exists_tangent_curve (K : scaleFactor5.LocalAlgebraicChart D) {β : ℂ → Vec2 D.n ℝ} (m : ∀ᶠ u in 𝓝 0, β u ∈ D.X) (a : AnalyticAt ℂ (fun u => D.co D.y₀ (β u)) 0) :
    DifferentiableAt ℂ (fun u => K.cd (β u)) 0 :=
  ((scaleFactor5.ChartVectorFieldCalculus.mulVecCLM K).differentiableAt.comp 0 a.differentiableAt).congr_of_eventuallyEq (m.mono fun u hu => by
    show K.cd (β u) = scaleFactor5.ChartVectorFieldCalculus.mulVecCLM K (D.co D.y₀ (β u)); rw [← (K.bij.2 _ hu).2.2, scaleFactor5.ChartVectorFieldCalculus.unitA_B_mulVec])

theorem left_supplement_of_base (ch : N.BoundedFrobeniusPrime) (idealUnit : N.domainAutomorphismProperties) (hFinMod : FunctionalTranscendence.DefiningMatrixHeightBound) (wo : FunctionalTranscendence.BoundedWronskianPowerExpansion) (hcLe2 : scaleFactor5.torsionLevelFromThreeBounds) : AnalyticFrameCoordinates := by
  intro D K M b k r θ J hb scaleChain hGrowth hTraceLifting hBoundedField hChannelSide hCoordForm full nu W
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have wf : D.IsAutomorphicForm M ((k + 1) * (K.N + 1) + 1) (LocalCompatibility2 K θ J) := by rw [mul_comm]; exact wo D K.toThetaCoordinateChange M _ _ fun i => hCoordForm (J i)
  refine ⟨wf, ?_⟩
  have hBLarge : 65536 ≤ b := hb
  have N := (hNLe7 K).trans scaleChain.1
  have n := scaleChain.1
  obtain ⟨s, hScaleBEq, h1, sU, sZ, sh, co, ht, nz, hd⟩ := isDedekindDomain_integralClosure K J hFinMod (by omega) scaleChain.1 hGrowth hBoundedField (fun i => (hCoordForm i).1) wf.1 nu
  obtain ⟨e, Ψ, m1, hMidCondition, hMidBound, hMidMul, hMidAux⟩ := hGrowth.mid
  have m : CentralProjectionAndInverse e Ψ := ⟨m1, hMidCondition, hMidBound, hMidMul⟩
  have hBLeScaleB : (b : ℝ) ≤ s.b := by rw [hScaleBEq]; exact_mod_cast b.le_succ
  obtain ⟨auxMap, cG, hMapCondition, hMapBound, hMapRelation⟩ := chart_matrices_bounded K (ε := e) (Ψ := Ψ) (by omega) (by omega) (by omega) (fun i j l => by
    rw [norm_intCast]; exact le_trans (by exact_mod_cast scaleChain.2 i j l) hBLeScaleB) (fun i p => ⟨(hGrowth.sz.2 i p).1.trans hBLeScaleB,
      (hGrowth.sz.2 i p).2.trans hBLeScaleB⟩) (fun i j => ⟨(hMidAux i j).1.trans hBLeScaleB, (hMidAux i j).2.trans hBLeScaleB⟩) co ht hd
  have U : ∀ v, v ∈ s.U ↔ v ∈ K.Ω ∧ basisThreePointLimit K (k + 1) θ J (K.pt v) ≠ 0 := fun v => by rw [sU]; rfl
  have hLimitNeZeroMemU : ∀ y ∈ D.X, basisThreePointLimit K (k + 1) θ J y ≠ 0 → K.cd y ∈ s.U := fun y hy h =>
    (U _).2 ⟨(K.bij.2 y hy).1, by rwa [(K.bij.2 y hy).2.1]⟩
  have hThetaWNeZeroMemU : ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, K.cd y ∈ s.U := fun y h =>
    hLimitNeZeroMemU y h.1 (mul_ne_zero h.2.1 (pow_ne_zero _ h.2.2))
  have P := fun v hWitness => point2 K idealUnit m (nz v hWitness)
  have hLimitTransform : ∀ γ ∈ D.level2 M, ∀ y ∈ D.X, act2 γ y ∈ D.X ∧ D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ≠ 0 ∧ basisThreePointLimit K (k + 1) θ J (act2 γ y) =
      D.idx5 (EntrywiseAnalyticAt.domainActionMatrix D γ) y ^ ((k + 1) * ((k + 1) * (K.N + 1) + 1 + 1)) * basisThreePointLimit K (k + 1) θ J y := fun γ g y hy => by
    obtain ⟨hOneLeZ2, -, hActionCondition⟩ := EntrywiseAnalyticAt.P.integral_automorph_props (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence g)
    refine ⟨(hActionCondition y hy).1, scaleFactor5.ChartVectorFieldCalculus.automorphyFactor_ne_zero2 ch idealUnit hy hOneLeZ2 (hActionCondition y hy), ?_⟩
    rw [basisThreePointLimit, basisThreePointLimit, wf.2 γ g y hy, show θ (act2 γ y) (J 0) = _ from (hCoordForm (J 0)).2 γ g y hy, EntrywiseAnalyticAt.domainActionMatrix]; ring
  have mv : ∀ γ ∈ D.level2 M, ∃ z, (∀ v ∈ s.U, K.cd (act2 γ (K.pt v)) ∈ s.U ∧ ((EntrywiseAnalyticAt.domainActionMatrix D γ - 1) ^ 3 = 0 → z = EntrywiseAnalyticAt.domainActionMatrix D γ) ∧
      zetaD K (chartComponentQuotient K θ J) e (K.cd (act2 γ (K.pt v))) = z * zetaD K (chartComponentQuotient K θ J) e v ∧
      secondDerivData K (chartComponentQuotient K θ J) e Ψ (K.cd (act2 γ (K.pt v))) * z = secondDerivData K (chartComponentQuotient K θ J) e Ψ v ∧ zᵀ * killingMatrix2 D.L ℂ * z = killingMatrix2 D.L ℂ) ∧
      ∀ v ∈ s.U, ∀ q, SampleDomain K (chartComponentQuotient K θ J) e Ψ (K.cd (act2 γ (K.pt v))) q = SampleDomain K (chartComponentQuotient K θ J) e Ψ v q := fun γ g => by
    have a := FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.isAut_of_mem_congruence g
    have hOneLeZ2 := (EntrywiseAnalyticAt.P.integral_automorph_props a).1
    have u := mul_nonsing_inv _ hOneLeZ2.1
    have hActionMemU : ∀ v ∈ s.U, K.cd (act2 γ (K.pt v)) ∈ s.U := fun v hWitness => by
      obtain ⟨hFirstCond, hSum8, hStep53⟩ := hLimitTransform γ g _ (K.bij.1 v ((U v).1 hWitness).1).1
      exact hLimitNeZeroMemU _ hFirstCond (hStep53 ▸ mul_ne_zero (pow_ne_zero _ hSum8) ((U v).1 hWitness).2)
    have hThetaRatioInvariant : ∀ q : Fin K.N, ∀ x ∈ D.X, θ (act2 γ x) (J q.succ) / θ (act2 γ x) (J 0) = θ x (J q.succ) / θ x (J 0) := fun q x hx => by
      rw [show θ (act2 γ x) (J 0) = _ from (hCoordForm _).2 γ g x hx, show θ (act2 γ x) (J q.succ) = _ from (hCoordForm _).2 γ g x hx]
      exact mul_div_mul_left _ _ (pow_ne_zero _ (hLimitTransform γ g x hx).2.1)
    have δ := fun v (hWitness : v ∈ s.U) => @normalized_derivative_equivariant D K (chartComponentQuotient K θ J) v _ (K.holomorphic γ a v ((U v).1 hWitness).1).differentiableAt
      (fun q => ((ht q).hAnalytic2 _ (hActionMemU v hWitness)).differentiableAt) (by
        filter_upwards [K.op.1.mem_nhds ((U v).1 hWitness).1] with w hw q
        have hx := (K.bij.1 w hw).1
        rw [chartComponentQuotient, (K.bij.2 _ (hLimitTransform γ g _ hx).1).2.1, hThetaRatioInvariant q _ hx, chartComponentQuotient]) (nz v hWitness) (nz _ (hActionMemU v hWitness))
    have hMatrixEquivariant : ∀ v ∈ s.U, transformedJacobianFrame K (chartComponentQuotient K θ J) (K.cd (act2 γ (K.pt v))) = EntrywiseAnalyticAt.domainActionMatrix D γ * transformedJacobianFrame K (chartComponentQuotient K θ J) v := fun v hWitness =>
      frame_equivariant_under_gamma K idealUnit hcLe2 (τ := fun q y => θ y (J q.succ) / θ y (J 0)) a hThetaRatioInvariant ((U v).1 hWitness).1 (fun q => (ht q).hAnalytic2 v hWitness) fun q => (ht q).hAnalytic2 _ (hActionMemU v hWitness)
    have hActionRelation := fun v (hWitness : v ∈ s.U) => rel K m (P v hWitness) (P _ (hActionMemU v hWitness)) hOneLeZ2.2 u (by
      rw [mul_mul_of_mul_eq (transport_mul_proj_eq K).1, mul_mul_of_mul_eq (transport_mul_proj_eq K).1, Matrix.mul_assoc, Matrix.mul_assoc]; exact hMatrixEquivariant v hWitness) (by
      rw [corrected_action_basepoint_eq_sum K idealUnit (auxMap.complexDimension2 (hActionMemU v hWitness)) (nz _ (hActionMemU v hWitness)), corrected_action_basepoint_eq_sum K idealUnit (auxMap.complexDimension2 hWitness) (nz v hWitness), mulVec_smul, mulVec_sum]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [δ v hWitness (frame_matrix_derivative K idealUnit (d := 0) (auxMap.complexDimension2 hWitness)).1 (frame_matrix_derivative K idealUnit (d := 0) (auxMap.complexDimension2 (hActionMemU v hWitness))).1
        (mem_of_superset (s.op.mem_nhds hWitness) hMatrixEquivariant) i, transpose_mul_apply_eq_mul_vec])
    refine ⟨_, fun v hWitness => ⟨hActionMemU v hWitness, fun h => ?_, (hActionRelation v hWitness).2⟩, fun v hWitness q => ?_⟩
    · rw [mul_sub, unipotent_isometry_fixes_projector m.c m.hyPos (r := γ.1.map Int.cast) (by ext i j; simp [EntrywiseAnalyticAt.domainActionMatrix]) (harm.killingMatrix2 hOneLeZ2.2 u) (hActionRelation v hWitness).1 h, mul_one,
        sub_add_cancel]
    · rw [SampleDomain, δ v hWitness (cG.complexDimension2 hWitness) (cG.complexDimension2 (hActionMemU v hWitness)) (mem_of_superset (s.op.mem_nhds hWitness) fun w hw => (hActionRelation w hw).2.1) q]
      exact mul_mul_of_mul_eq (hActionRelation v hWitness).2.2.1 _
  have Y : b + 1 ≤ 2 ^ b := Nat.lt_two_pow_self
  have nm := two_pow_mul_le_A_one hb
  have poly : ∀ F, approxClosure s 0 (300 * s.b) F → (∀ γ ∈ D.level2 M, ∀ v ∈ s.U, F (K.cd (act2 γ (K.pt v))) = F v) →
      ∃ Q : MvPolynomial (Fin (r + 1)) ℂ, Q.totalDegree ≤ A 1 b ∧
        ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, F (K.cd y) = eval (hOrderAux K (k + 1) θ J y) Q := fun F c i => by
    obtain ⟨H, hH, q⟩ := c.2.1
    have q' : ∀ y ∈ D.X, basisThreePointLimit K (k + 1) θ J y ≠ 0 → H (K.cd y) = F (K.cd y) * basisThreePointLimit K (k + 1) θ J y ^ 2 ^ (300 * s.b) := fun y hy h => by
      rw [← q _ (hLimitNeZeroMemU y hy h), (sh _).1, (K.bij.2 y hy).2.1]
    generalize hc : 2 ^ (300 * s.b) = c at q'
    obtain ⟨Q, hQBound, hQRepresentation⟩ := full (((k + 1) * (K.N + 1) + 1 + 1) * (c + 1)) (fun y => H (K.cd y) * basisThreePointLimit K (k + 1) θ J y)
      ⟨mem_polynomialGrowth_of_eqOn ((h1 _).1 (mul_mem hH s.hh.1)) fun y hy => by rw [Pi.mul_apply, (sh _).1, (K.bij.2 y hy).2.1], fun γ g y hy => by
        obtain ⟨hFirstCond, hSum8, hStep53⟩ := hLimitTransform γ g y hy
        by_cases h : basisThreePointLimit K (k + 1) θ J y = 0
        · simp only [hStep53, h, mul_zero]
        · have := i γ g _ (hLimitNeZeroMemU y hy h)
          rw [(K.bij.2 y hy).2.1] at this
          show H _ * _ = _ * (H _ * _)
          rw [q' y hy h, q' _ hFirstCond (hStep53 ▸ mul_ne_zero (pow_ne_zero _ hSum8) h), this, hStep53, ← mul_assoc (k + 1), pow_mul, EntrywiseAnalyticAt.domainActionMatrix]; ring⟩
    refine ⟨rename Fin.succ Q * X 0 ^ (c + 1), (totalDegree_mul _ _).trans ((add_le_add ((totalDegree_rename_le _ _).trans
      hQBound.totalDegree_le) (totalDegree_X_pow _ _).le).trans (le_trans ?_ nm)), fun y h => ?_⟩
    · have c1 : c + 1 ≤ 2 ^ (390 * b) := hc ▸ Nat.pow_lt_pow_right one_lt_two (by omega)
      have c2 : (k + 1) * (K.N + 1) + 1 + 1 + 1 ≤ 2 ^ (10 * b) := (quadratic_bounds_le_two_pow_triple (by omega) hBoundedField N).1.trans (Nat.pow_le_pow_right two_pos (by omega))
      rw [← Nat.succ_mul, show 400 * b = 10 * b + 390 * b by omega, pow_add]
      exact Nat.mul_le_mul c2 c1
    · obtain ⟨hy, n0, n1 : LocalCompatibility2 K θ J y ≠ 0⟩ := h
      have a := hQRepresentation y hy
      have a' := hom hQBound (θ y (J 0)) fun i => θ y i / θ y (J 0)
      simp only [mul_div_cancel₀ _ n0] at a'
      rw [q' y hy (mul_ne_zero n0 (pow_ne_zero _ n1)), a', basisThreePointLimit, mul_assoc, ← pow_succ, pow_mul, pow_succ' (θ y (J 0)), mul_pow,
        mul_pow, mul_left_comm, mul_assoc, mul_right_inj' (pow_ne_zero _ n0)] at a
      rw [map_mul, eval_rename, map_pow, eval_X, hOrderAux, Fin.cons_zero, div_pow, ← mul_div_assoc,
        eq_div_iff (pow_ne_zero _ (pow_ne_zero _ n1)), a, mul_comm]
      rfl
  have hCoordPullback : ∀ F, approxClosure s 0 (300 * s.b) F → ∀ y ∈ {y ∈ D.X | θ y (J 0) ≠ 0 ∧ W y ≠ 0}, scaleFactor5.isChartAnalyticAt D (fun x => F (K.cd x)) y ∧
      ‖F (K.cd y)‖ ≤ scale2 (A 1 b) (‖y‖ + ‖hOrderAux K (k + 1) θ J y‖) := fun F c y h => by
    refine ⟨(scaleFactor5.ChartVectorFieldCalculus.chartAnalytic_iff_analyticAt K h.1).2 ((c.hAnalytic2 _ (hThetaWNeZeroMemU y h)).congr ?_), (c.2.2 _ (sZ ▸ hThetaWNeZeroMemU y h) _ (mem_closedBall_self (by simp))).trans ?_⟩
    · filter_upwards [K.op.1.mem_nhds (K.bij.2 y h.1).1] with w hw
      rw [(K.bij.1 w hw).2]
    · rw [(sh _).2, (K.bij.2 y h.1).2.1, ← pow_mul, ← pow_mul, ← pow_add]
      refine scaled_affine_pow_le_tensor_pow (by omega) (le_trans (by omega) ((Nat.lt_two_pow_self (n := 400 * b)).le.trans nm)) (le_trans ?_ nm) (by positivity)
      exact (Nat.mul_le_mul_right _ Y).trans (by rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega))
  choose! z hChartProps hRightStable using mv
  choose Ω hOmegaTerm hOmegaEq4 using fun q i j => poly _ (hMapBound q i j) fun γ g v hWitness => congrFun (congrFun (hRightStable γ g v hWitness q) i) j
  choose Γ hEntryNe hGammaEntry2 using fun i j => poly _ (hMapRelation i j) fun γ g v hWitness => congrFun (congrFun (by
    obtain ⟨-, -, a, -, c⟩ := hChartProps γ g v hWitness
    rw [mul_assoc] at c
    simp only [a, transpose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (killingMatrix2 D.L ℂ), mul_mul_of_mul_eq c] :
      (zetaD K (chartComponentQuotient K θ J) e (K.cd (act2 γ (K.pt v))))ᵀ * killingMatrix2 D.L ℂ * zetaD K (chartComponentQuotient K θ J) e (K.cd (act2 γ (K.pt v))) =
        (zetaD K (chartComponentQuotient K θ J) e v)ᵀ * killingMatrix2 D.L ℂ * zetaD K (chartComponentQuotient K θ J) e v) i) j
  let σ := (Fintype.equivFin (smallCols K.N ⊕ Fin D.n)).symm
  refine ⟨_, fun y => (zetaD K (chartComponentQuotient K θ J) e (K.cd y)).submatrix id σ, fun y => (secondDerivData K (chartComponentQuotient K θ J) e Ψ (K.cd y)).submatrix σ id,
    (LogarithmicSupports K).submatrix σ σ, (WeightedSlTwoNormEstimate K).submatrix σ id, ⟨?_, fun y h i j => ⟨(hCoordPullback _ (cG i (σ j)) y h).1, (hCoordPullback _ (hMapCondition (σ j) i) y h).1⟩⟩,
    fun γ g u y h => ?_, fun y h => ⟨?_, congrArg (·.submatrix σ id) (weighted_rows_mul_conj_proj K), fun v => ?_, fun v => ?_⟩,
    ⟨fun l => of fun i j => ∑ q with (J q.succ).succ = l, Ω q (σ i) (σ j), fun l i j => totalDegree_finsetSum_le
      (s := Finset.univ.filter fun q : Fin K.N => (J q.succ).succ = l) (f := fun q => Ω q (σ i) (σ j)) fun q _ => hOmegaTerm _ _ _,
      fun β e1 e2 i j => ?_⟩, ⟨of fun i j => Γ (σ i) (σ j), fun i j => hEntryNe (σ i) (σ j), fun y h => Matrix.ext fun i j => hGammaEntry2 (σ i) (σ j) y h⟩,
    fun y h i j => ⟨(hCoordPullback _ (cG i (σ j)) y h).2, (hCoordPullback _ (hMapCondition (σ j) i) y h).2⟩⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (Nat.add_le_add_left n _).trans ((quadratic_bounds_le_two_pow_triple (by omega) hBoundedField N).2.1.trans ((Nat.pow_le_pow_right two_pos (by omega)).trans nm))
  · obtain ⟨-, a1, a2, a3, -⟩ := hChartProps γ g _ (hThetaWNeZeroMemU y h)
    rw [(K.bij.2 y h.1).2.1, a1 u] at a2 a3
    exact ⟨congrArg (·.submatrix id σ) a2, congrArg (·.submatrix σ id) a3⟩
  · exact (submatrix_mul_equiv _ _ _ σ _).trans (one2 K m (P _ (hThetaWNeZeroMemU y h)))
  · beta_reduce
    rw [submatrix_mul_equiv]
    exact (projection_relation K idealUnit ch h.1 v).1.trans (expAdFlow K m (P _ (hThetaWNeZeroMemU y h)) v).1
  · beta_reduce
    rw [submatrix_mul_equiv]
    refine ((projection_relation K idealUnit ch h.1 v).2.trans (expAdFlow K m (P _ (hThetaWNeZeroMemU y h)) v).2).trans ⟨fun ⟨u, a⟩ => ⟨u ∘ σ, ?_⟩, fun ⟨u, a⟩ => ⟨u ∘ σ.symm, ?_⟩⟩
    · rw [submatrix_mulVec_equiv, Function.comp_assoc u, σ.self_comp_symm]; exact a
    · rw [submatrix_mulVec_equiv] at a; exact a
  · have h := e1.self_of_nhds
    have hWitness := hThetaWNeZeroMemU _ h
    have hHasDerivAt := (exists_tangent_curve K (e1.mono fun _ => And.left) e2).hasDerivAt
    generalize deriv (fun u => K.cd (β u)) 0 = d at hHasDerivAt
    have dt : ∀ q : Fin K.N, deriv (fun u => hOrderAux K (k + 1) θ J (β u) (J q.succ).succ) 0 = (base_scale_input (chartComponentQuotient K θ J) (K.cd (β 0)) *ᵥ d) q :=
      fun q => by
        rw [← fderiv_eq_jacobian_mulVec, ← (((ht q).hAnalytic2 _ hWitness).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hHasDerivAt).deriv]
        refine EventuallyEq.deriv_eq (e1.mono fun u hu => ?_)
        show _ = chartComponentQuotient K θ J q (K.cd (β u))
        rw [chartComponentQuotient, (K.bij.2 _ hu.1).2.1]; rfl
    have scaleChain : (∑ l, deriv (fun u => hOrderAux K (k + 1) θ J (β u) l) 0 • (of fun i j => ∑ q with (J q.succ).succ = l,
        Ω q (σ i) (σ j)).map (eval (hOrderAux K (k + 1) θ J (β 0)))) =
        (secondDerivData K (chartComponentQuotient K θ J) e Ψ (K.cd (β 0)) * hNoPrimeFactor (zetaD K (chartComponentQuotient K θ J) e) (K.cd (β 0)) d).submatrix σ σ := by
      have hDerivativeSum : hNoPrimeFactor (zetaD K (chartComponentQuotient K θ J) e) (K.cd (β 0)) d = ∑ q, (base_scale_input (chartComponentQuotient K θ J) (K.cd (β 0)) *ᵥ d) q •
          hNoPrimeFactor (zetaD K (chartComponentQuotient K θ J) e) (K.cd (β 0)) ((base_scale_input (chartComponentQuotient K θ J) (K.cd (β 0)))⁻¹ᵀ q) := by
        ext i j
        conv_lhs => rw [← one_mulVec d, ← nonsing_inv_mul _ (nz _ hWitness).isUnit, ← mulVec_mulVec, mulVec_eq_sum]
        simp only [hNoPrimeFactor, of_apply, map_sum, Matrix.sum_apply, op_smul_eq_smul, map_smul, Matrix.smul_apply]
      ext i j
      rw [hDerivativeSum, Matrix.mul_sum, submatrix_apply, Matrix.sum_apply, Matrix.sum_apply,
        ← Finset.sum_fiberwise Finset.univ fun q : Fin K.N => (J q.succ).succ]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.smul_apply, map_apply, of_apply, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [← (Finset.mem_filter.1 hq).2, dt, ← hOmegaEq4 q _ _ _ h, Matrix.mul_smul]; rfl
    refine ((cG.complexDimension2 hWitness i (σ j)).hasFDerivAt.comp_hasDerivAt 0 hHasDerivAt).deriv.trans (Eq.symm ?_)
    refine (congrArg (fun X : weights5 _ => ((zetaD K (chartComponentQuotient K θ J) e (K.cd (β 0))).submatrix id σ * X : scaleFactor7 _ _) i j) scaleChain).trans ?_
    beta_reduce
    rw [submatrix_mul_equiv, mul_mul_of_mul_eq (show zetaD K _ e _ * secondDerivData K _ e Ψ _ = 1 from one2 K m (P _ hWitness)), Matrix.one_mul]; rfl

end PureShimuraBounds2.HeightSizeComparisons.AnalyticChartBounds
