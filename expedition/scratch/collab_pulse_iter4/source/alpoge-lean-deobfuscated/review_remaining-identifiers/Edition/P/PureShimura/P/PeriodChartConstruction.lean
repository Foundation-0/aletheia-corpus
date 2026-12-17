/- Reading edition
Builds linear chart identifications for period coordinates, expresses derivations as
Fréchet derivatives in charts, controls Jacobians of group translates, and derives
existence of chart data from period coordinate models.
-/

import P.PureShimura.A.AutomorphicFormsAndChartDerivations
import P.PureShimura.M.ModelChartBridgeFromLie
import P.PureShimura.H.HolomorphyPullbackAndModelFormula
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.PeriodChart
open Matrix Complex Filter Topology PureShimura2.L W SubdataAndModularForms.A
open FunctionalTranscendence (ThetaCoordinateChange PeriodCoordinateTopology)
open EntrywiseAnalyticAt (hasFamilySizeWithAdvice blockMinGram tensor2 ProjectiveThetaImageInvariance)
open EntrywiseAnalyticAt.P (base_point_mem_domain holomorphic_iff_chart relMatrix mem_polynomialGrowth_of_eqOn)
open SubdataAndModularForms (realScaledPeriod)
open Z.Lattice5 (realAut_of_intAut)

section
variable {D : Datum2} (c : ThetaCoordinateChange D) {e : ℕ}
theorem survives (h : e = domainComplexDimension D) {b : Fin e → Vec2 D.n ℂ} (i : LinearIndependent ℂ b) (p : ∀ k, D.pm D.y₀ *ᵥ b k = b k) :
    ∃ T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ, ∀ v, c.B *ᵥ T v = ∑ k, v k • b k := by
  choose w hw using fun k => FunctionalTranscendence.WronskianJacobian.span_bounded_elements_eq_top c cayley_param_bijection lie_domain_chart_structure (b k)
  have hMulVecComb : ∀ v, c.B *ᵥ Fintype.linearCombination ℂ w v = ∑ k, v k • b k := fun v => by
    simp only [Fintype.linearCombination_apply, mulVec_sum, mulVec_smul, hw, p]
  exact ⟨(LinearMap.linearEquivOfInjective (Fintype.linearCombination ℂ w) (fun v v' q =>
    i.fintypeLinearCombination_injective (((hMulVecComb v).symm.trans (congrArg _ q)).trans (hMulVecComb v'))) (by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun, h, ModelChartBridge.chart_dim_eq_coordinate_count cayley_param_bijection lie_domain_chart_structure c])).toContinuousLinearEquiv, hMulVecComb⟩
theorem derivation_eq_fderiv_chart {f : Vec2 D.n ℝ → ℂ} {y : Vec2 D.n ℝ} (m : y ∈ D.X) {F : (Fin c.N → ℂ) →L[ℂ] ℂ}
    (d : HasFDerivAt (fun v => f (c.pt v)) F (c.cd y)) (w : Fin c.N → ℂ) : directionalDeriv D (c.B *ᵥ w) f y = F w := by
  have inj : Set.InjOn (D.co D.y₀) D.X := fun x hx y hy e => by
    rw [← (c.bij.2 x hx).2.1, ← (c.bij.2 y hy).2.1,
      c.op.2.2.2.1 ((c.bij.2 x hx).2.2.trans (e.trans (c.bij.2 y hy).2.2.symm))]
  have l : HasDerivAt (fun s : ℂ => c.cd y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (c.cd y)
  refine ((d.comp_hasDerivAt_of_eq 0 l (by simp)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [l.continuousAt.eventually (c.op.1.eventually_mem (by simpa using (c.bij.2 y m).1))] with s hs
  refine congrArg f ?_
  rw [← (c.bij.2 y m).2.2, ← mulVec_smul, ← mulVec_add, ← FunctionalTranscendence.BoundedDomainChart.coord_pt_eq_mulVec c hs]
  exact inj.leftInvOn_invFunOn (c.bij.1 _ hs).1
theorem change_support_weight_bound {O : Set (Fin e → ℂ)} (o : IsOpen O) (S T : (Fin e → ℂ) ≃L[ℂ] Fin c.N → ℂ) {p : (Fin e → ℂ) → Vec2 D.n ℝ}
    (h : ∀ v ∈ O, p v ∈ D.X ∧ c.cd (p v) = T v) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ t, hasFamilySizeWithAdvice D t → ∀ v ∈ O, ∃ A : (Fin e → ℂ) →L[ℂ] Fin e → ℂ,
      HasFDerivAt (fun v => S.symm (c.cd (t *ᵥ p v))) A v ∧ realScaledPeriod D t (p v) * A.det = κ := by
  have q : ∀ v ∈ O, T v ∈ c.Ω ∧ c.pt (T v) = p v := fun v m =>
    (h v m).2 ▸ ⟨(c.bij.2 _ (h v m).1).1, (c.bij.2 _ (h v m).1).2.1⟩
  refine ⟨_, (T.trans S.symm).toLinearEquiv.isUnit_det'.ne_zero, fun t g v m => ?_⟩
  have j := Z.Lattice5.matrixPoint_mul_jacobian_det_eq_one c g (q v m).1
  have d := (Z.Lattice5.analyticAt_chart_translate c g (q v m).1).differentiableAt.hasFDerivAt
  generalize fderiv ℂ (fun v => c.cd (t *ᵥ c.pt v)) (T v) = F at j d
  refine ⟨_, (S.symm.hasFDerivAt.comp v (d.comp v T.hasFDerivAt)).congr_of_eventuallyEq
    ((o.eventually_mem m).mono fun x hx => by simp only [Function.comp, (q x hx).2]), ?_⟩
  rw [LinearMap.det_toMatrix', (q v m).2, ← LinearMap.det_conj _ T.symm.toLinearEquiv] at j
  rw [← mul_one (LinearMap.det _), ← j, mul_left_comm, ← LinearMap.det_comp]
  exact congrArg (_ * LinearMap.det ·) (LinearMap.ext fun x => by simp)
theorem isAut_of_mem_and_inv {γ : IntGL D.n} (r : hasFamilySizeWithAdvice D (hgZero2 ℝ γ)) (r' : hasFamilySizeWithAdvice D (hgZero2 ℝ γ⁻¹)) : IsAut2 D.L D.y₀ γ := by
  have mp : ∀ y : Vec2 D.n ℤ, (Int.castRingHom ℝ).mapMatrix (ad D.L ℤ y) = ad D.L ℝ fun i => y i := fun y => by
    ext p q
    simp only [RingHom.mapMatrix_apply, eq_intCast, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
      Int.cast_mul, Int.cast_id]
  refine ⟨fun x => Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_,
    Set.Subset.antisymm (Set.image_subset_iff.2 r.2) fun y m => ⟨_, r'.2 y m, ?_⟩⟩
  · change (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _
    rw [map_mul, map_mul, mp, mp]
    exact (r.1.2 _).trans (congrArg (ad D.L ℝ · * _) (funext fun i => ((Int.castRingHom ℝ).map_mulVec γ.1 x i).symm))
  · rw [act2, mulVec_mulVec, (cast_integral_matrix_inv_products γ).1, one_mulVec]
end

theorem period_chart_data_exists (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : PeriodCoordinateTopology) : ChartBallJacobianDetBound := fun D β hβ => by
  obtain ⟨cd, k⟩ := K.ex (ModelChartBridge.model_chart_reduction_bridge_holds cayley_param_bijection lie_domain_chart_structure height_bound_of_offdiag) hβ
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  obtain ⟨T, hT⟩ := survives c rfl hβ.1 hβ.2
  obtain ⟨κ, hKappaBound18, hk⟩ := change_support_weight_bound c k.op T T (p := point2 D β) fun v m => ⟨(k.mem v m).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (k.mem v m).1).2.2, ← k.co _ (k.mem v m).1, (k.mem v m).2])⟩
  obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 (T.symm.toContinuousLinearMap.lipschitz.isBounded_image c.op.2.2.1)
  have := FiniteDimensional.proper ℂ ((Fin (domainComplexDimension D) → ℂ) →L[ℂ] Fin (domainComplexDimension D) → ℂ)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : (Fin (domainComplexDimension D) → ℂ) →L[ℂ] Fin (domainComplexDimension D) → ℂ) (R / 1)).exists_bound_of_continuousOn
    ContinuousLinearMap.continuous_det.continuousOn
  refine ⟨(C / ‖κ‖) ^ 2, fun φ d m => ?_⟩
  have z : (0 : Fin (domainComplexDimension D) → ℂ) ∈ Metric.ball 0 1 := Metric.mem_ball_self one_pos
  obtain ⟨g, g', -, r, e, y⟩ := Z.Lattice5.exists_inverse_pair_moving_base (k.mem _ (m z)).1
  have w := fun u hu => Set.mem_image_of_mem T.symm (c.bij.2 _ (r.2 _ (k.mem _ (@m u hu)).1)).1
  have s := Complex.norm_fderiv_le_div_of_mapsTo_ball (f := (fun v => T.symm (c.cd (g' *ᵥ point2 D β v))) ∘ φ) (R₂ := R)
    (fun u hu => let ⟨_, a, _⟩ := hk g' r _ (m hu); a.differentiableAt.comp_differentiableWithinAt u (d u hu))
    (fun u hu => hR (w u hu) (w 0 z)) one_pos
  obtain ⟨A, a, j⟩ := hk g' r _ (m z)
  rw [(a.comp 0 (d.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).hasFDerivAt).fderiv] at s
  have q := norm_sq_scaledPeriod_mul_gram r (k.mem _ (m z)).1
  rw [show g' *ᵥ point2 D β (φ 0) = D.y₀ by rw [← y, mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec], EntrywiseAnalyticAt.blockMinGram, point_map_basepoint_one cn base_point_mem_domain, norm_one,
    mul_one] at q
  rw [← q, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (norm_pos_iff.2 hKappaBound18), ← j, norm_mul, mul_left_comm, mul_comm, ← norm_mul, mul_comm _ A.det]
  exact mul_le_mul_of_nonneg_right ((congrArg norm (LinearMap.det_comp _ _).symm).trans_le (hC _ (mem_closedBall_zero_iff.2 s)))
    (norm_nonneg _)

theorem powAct {n N M : ℕ} {L L' : LieLattice2 n} {g g' : SquareMatrix n ℝ} (i : Is L' L g g') {A γ : SquareMatrix n ℤ} (a : A.map (↑) = (N : ℤ) • g)
    (h : sameValueAt (M * N ^ 2 * (killingMatrix2 L' ℤ).det.natAbs) γ 1) : ∃ Z : SquareMatrix n ℤ, sameValueAt M Z 1 ∧ Z.map (↑) * g = g * γ.map (↑) := by
  choose E hE using fun p q => show (M * N ^ 2 * (killingMatrix2 L' ℤ).det : ℤ) ∣ (γ - 1) p q from
    Dvd.dvd.trans (by push_cast; exact mul_dvd_mul_left _ (self_dvd_abs _)) (h p q)
  let φ : SquareMatrix n ℤ →+* SquareMatrix n ℝ := (Int.castRingHom ℝ).mapMatrix
  have k : ∀ L : LieLattice2 n, φ (killingMatrix2 L ℤ) = killingMatrix2 L ℝ := fun _ => rfl
  have a1 : φ A = (N : ℤ) • g := a
  have a2 : φ Aᵀ = (N : ℤ) • gᵀ := congrArg transpose a
  have t : φ (adjugate (killingMatrix2 L' ℤ) * (Aᵀ * killingMatrix2 L ℤ)) * g = ((N : ℤ) * (killingMatrix2 L' ℤ).det) • 1 := by
    rw [map_mul, map_mul, a2, k, mul_assoc, smul_mul_assoc, smul_mul_assoc, i.killingMatrix2, ← k, mul_smul_comm, ← map_mul, adjugate_mul,
      map_zsmul, map_one, smul_smul]
  refine ⟨1 + (M : ℤ) • (A * of E * (adjugate (killingMatrix2 L' ℤ) * (Aᵀ * killingMatrix2 L ℤ))), fun p q => ⟨_, by rw [add_sub_cancel_left]; rfl⟩, ?_⟩
  change φ _ * g = g * φ γ
  rw [eq_add_of_sub_eq' (Matrix.ext hE : γ - 1 = (_ : ℤ) • of E), map_add, map_add, map_zsmul, map_zsmul, map_mul, map_mul, map_one, add_mul,
    mul_add, smul_mul_assoc, mul_assoc, t, a1]
  simp only [smul_mul_assoc, mul_smul_comm, mul_one, one_mul, smul_smul]
  congr 2
  ring

theorem curve_valuation_ratio_cases {u j s j' s' d κ : ℂ} (a : u * j * s = 1) (b : u * j' * s' = 1) (c : j' * d = κ) : d * j * s = κ * s' := by
  linear_combination d * j' * s' * a - d * j * s * b + s' * c

theorem base_scale_input (cn : ProjectiveThetaImageInvariance) (height_bound_of_offdiag : PeriodCoordinateTopology) : existsUnitJacobianMinor := by
  intro D D' α N β β' hα den _ hβ hβ'
  have h2 := realMatrix_mul_ad_eq_ad_mul hα.2.2
  have u := (basis_change_bijective_surjective hα).1.2
  have b : ∀ y ∈ D'.X, realMatrix α *ᵥ y ∈ D.X := hα.2.2.2
  obtain ⟨A₀, a0⟩ : ∃ A : Matrix _ _ ℤ, A.map Int.cast = (N : ℤ) • realMatrix α := by
    choose q hq using den
    refine ⟨of fun i k => q i k * (α i k).num, Matrix.ext fun i k => ?_⟩
    change (((q i k : ℤ) * (α i k).num : ℤ) : ℝ) = (N : ℤ) • (α i k : ℝ)
    rw [hq i k, zsmul_eq_mul]
    exact_mod_cast (by rw [← Rat.mul_den_eq_num]; ring : (q i k * (α i k).num : ℚ) = (α i k).den * q i k * α i k)
  rw [show reindexRat α = fun x => realMatrix α *ᵥ x from rfl]
  generalize realMatrix α = g at h2 u b a0
  obtain ⟨cd, k⟩ := K.ex (ModelChartBridge.model_chart_reduction_bridge_holds cayley_param_bijection lie_domain_chart_structure height_bound_of_offdiag) hβ'
  obtain ⟨c, -⟩ := height_bound_of_offdiag D
  have T := translateWitt cn height_bound_of_offdiag D' D g
  have m0 : D'.y₀ ∈ D'.X := base_point_mem_domain
  obtain ⟨⟨n, L, a, m⟩, n', L', a', m'⟩ := D, D'
  obtain ⟨-, rfl : n' = n, -⟩ := hα
  replace u := mulVec_surjective_iff_isUnit.1 u
  have i : Is L' L g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 u), h2⟩
  obtain ⟨hBij, -, -, hl, j, -, cVar, hBlockEnd, hLogJacDet⟩ := T ⟨(rank_of_isUnit g u).trans (Fintype.card_fin _), rfl, h2, b _ m0⟩
  obtain ⟨h₀, G, G', r, s, e, eg⟩ := i.exists_iterated_contraction (m' := m) (b _ m0)
  have h : domainComplexDimension ⟨n', L', a', m'⟩ = domainComplexDimension ⟨n', L, a, m⟩ := show (ad L' ℝ a').rank / 2 = (ad L ℝ a).rank / 2 by
    rw [e, s.ad, rank_mul_eq_left_of_isUnit_det _ _ (isUnit_det_of_left_inverse s.e),
      rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse s.e)]
  have mG : ∀ x ∈ hermitianDomain2 L' a', G *ᵥ x ∈ hermitianDomain2 L a := fun x => s.hermitianDomain2 (by rw [← e]; exact mem_connectedComponentIn m) m'
  have hMulVecEq : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  obtain ⟨S, hS⟩ := survives c h (hβ.1.comp _ (Fin.cast_injective h)) fun _ => hβ.2 _
  obtain ⟨T, hT⟩ := survives c h (b := fun k => G.map ofReal *ᵥ β' k) (hβ'.1.map' (G.map ofReal).mulVecLin (LinearMap.ker_eq_bot.2
    (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse s.map_ofReal_mul_inv_eq_one))))) fun k =>
      (congrArg (Datum2.pm ⟨n', L, a, m⟩ · *ᵥ _) e).trans (by rw [s.pm (m := m'), s.conj_mulVec_map, hβ'.2])
  obtain ⟨κ, hKappaBound18, hk⟩ := change_support_weight_bound c k.op S T (p := fun v => G *ᵥ point2 _ β' v) fun v o => ⟨mG _ (k.mem v o).1, c.op.2.2.2.1 (by
    rw [hT, (c.bij.2 _ (mG _ (k.mem v o).1)).2.2]
    have := s.co (m := m') (m' := m) a' (point2 _ β' v)
    rw [← e] at this
    refine this.trans ?_
    rw [← k.co _ (k.mem v o).1, (k.mem v o).2, mulVec_sum]
    simp only [mulVec_smul])⟩
  choose! A hA hMemB8 using hk h₀ r
  obtain ⟨κ', hKappaNeZero, hDetMulEq⟩ : ∃ κ' : ℂ, κ' ≠ 0 ∧ ∀ y ∈ hermitianDomain2 L' a', (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ.det * j y = κ' := by
    have p1 := fun y hy => ((hBlockEnd y hy).2 _ m0).trans (point_map_basepoint_one cn hy)
    have p2 := fun y hy => (point_map_tensor_equivariant r (mG y hy) base_point_mem_domain).trans (point_map_basepoint_one cn (mG y hy))
    have s1 := right_ne_zero_of_mul_eq_one (p1 _ m0)
    refine ⟨_, div_ne_zero (mul_ne_zero hKappaBound18 (right_ne_zero_of_mul_eq_one (p2 _ m0))) s1, fun y hy => eq_div_of_mul_eq s1 ?_⟩
    have hP1y := p1 y hy
    have hP2y := p2 y hy
    have hInvAux := hMemB8 _ (k.inv y hy).1
    rw [hMulVecEq, hMulVecEq y, ← e] at hP1y
    rw [(k.inv y hy).2, ContinuousLinearMap.det] at hInvAux
    rw [det_transpose, LinearMap.det_toMatrix']
    exact curve_valuation_ratio_cases hP1y hP2y hInvAux
  have hJNeZero := fun y hy => right_ne_zero_of_mul (hDetMulEq y hy ▸ hKappaNeZero :)
  have hMem := mem_polynomialGrowth_of_eqOn ((relMatrix _).smul_mem cVar κ') fun y hy => (eq_mul_inv_iff_mul_eq₀ (hJNeZero y hy)).2 (hDetMulEq y hy)
  refine ⟨hBij.surjOn, h, fun y => (LinearMap.toMatrix' (A (cd y)).toLinearMap)ᵀ, fun y hy => left_ne_zero_of_mul (hDetMulEq y hy ▸ hKappaNeZero :),
    hMem.1, fun f hf => ⟨(hl f).1 hf, fun y hy p => ?_⟩, fun M w f hf => ⟨(relMatrix _).mul_mem ((relMatrix _).pow_mem hMem w) ?_, fun γ hγ y hy => ?_⟩⟩
  · have d := (((holomorphic_iff_chart c).1 hf).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ (b y hy)).1)).hasFDerivAt
    generalize fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y)) = F at d
    have q := (HasFDerivAt.comp (cd y) (g := fun v => f (c.pt v)) (by
      rw [Function.comp, S.apply_symm_apply, (k.inv y hy).2, ← hMulVecEq]; exact d)
        (S.hasFDerivAt.comp _ (hA _ (k.inv y hy).1))).congr_of_eventuallyEq (f₁ := fun v => f (g *ᵥ point2 _ β' v))
          ((k.op.eventually_mem (k.inv y hy).1).mono fun v o => by
            simp only [Function.comp, S.apply_symm_apply, ← hMulVecEq, (c.bij.2 _ (b _ (k.mem v o).1)).2.1])
    rw [k.coordinateTransformDerivatives ((hl f).1 hf) hy, q.fderiv]
    change F (S (A (cd y) (Pi.single p 1))) = _
    rw [pi_eq_sum_univ' (A (cd y) _), map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, map_smul, ← derivation_eq_fderiv_chart c (b y hy) d, hS]
    simp [Pi.single_apply, ite_smul]
  · obtain ⟨o, C, l, t⟩ := hf.1
    obtain ⟨B, p, v⟩ := g.mulVecLin.toContinuousLinearMap.bound
    refine ⟨(hl f).1 o, |C| * (1 + B) ^ l, l, fun y hy => (t _ (b y hy)).trans ?_⟩
    have : ‖g *ᵥ y‖ ≤ B * ‖y‖ := v y
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) l) (by positivity) (abs_nonneg C)
  obtain ⟨a1, c1⟩ := ((canonical_heights_holds3 _ _).1 γ).1 hγ
  obtain ⟨a2, c2⟩ := ((canonical_heights_holds3 _ _).1 _).1 (inv_mem hγ)
  obtain ⟨Z, z0, hZSpec⟩ := powAct i a0 c1
  obtain ⟨Z', -, hZInvSpec⟩ := powAct i a0 c2
  have hZMulInv : Z * Z' = 1 := Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective (u.mul_right_cancel (by
    change (Int.castRingHom ℝ).mapMatrix _ * g = (Int.castRingHom ℝ).mapMatrix _ * g
    rw [map_mul, map_one, mul_assoc]
    exact (congrArg _ hZInvSpec).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) hZSpec).trans (by
      rw [mul_assoc, (cast_integral_matrix_inv_products γ).1, mul_one, one_mul])))))
  have r1 := (hLogJacDet _ _ hZSpec).1.2 (realAut_of_intAut a1)
  have t := hf.2 ⟨Z, Z', hZMulInv, mul_eq_one_comm.1 hZMulInv⟩ (((canonical_heights_holds3 _ _).1 _).2 ⟨isAut_of_mem_and_inv r1 ((hLogJacDet _ _ hZInvSpec).1.2 (realAut_of_intAut a2)), z0⟩) _ (b y hy)
  have v := (hLogJacDet _ _ hZSpec).2.2 r1 y hy
  have o : ∀ Y : SquareMatrix n' ℤ, (Y.map ((↑) : ℤ → ℝ)).map ofReal = Y.map (↑) := fun Y => Matrix.ext fun _ _ => ofReal_intCast _
  rw [realScaledPeriod, realScaledPeriod, o, o] at v
  rw [act2, mulVec_mulVec, hZSpec, ← mulVec_mulVec] at t
  have d1 := hDetMulEq _ (EntrywiseAnalyticAt.P.arithmeticAction_mem_of_terms a1 hy)
  refine (congrArg _ t).trans ?_
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
  refine congrArg (· ^ w * _) (mul_right_cancel₀ (hJNeZero y hy) ?_)
  rw [mul_assoc, v, mul_assoc, hDetMulEq y hy, ← mul_assoc, mul_comm]
  exact congrArg _ d1

end PureShimura2.ModelValuationsAndHeights.PeriodChart
