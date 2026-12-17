/- Reading edition
Combines analytic frame pullbacks and chart coverings to obtain bounded representatives
under the principal congruence subgroup with explicit counting bounds.
-/

import P.SpecialPoints.E.ExponentialCoordinatesAndCountingEstimates

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.HeightSizeComparisons.FrameCountingBounds
open PureShimura2 PureShimura2.Datum2 Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : Datum2} {a b r q m M R R' : ℕ} {y : V a → Vec2 D.n ℝ} {T : Fin a → IntGL D.n} {O : Set (Vec2 D.n ℝ)} {ψ : Vec2 D.n ℝ → V r}
  {G : Vec2 D.n ℝ → scaleFactor7 D.n q} {G' : Vec2 D.n ℝ → scaleFactor7 q D.n} {S₀ : weights5 q} {S₁ : scaleFactor7 q D.n} {φ : V a → V r} {f : V a → V m} {ι : Fin r → Fin m}

theorem analytic_comp_of_period_map (c : FunctionalTranscendence.ThetaCoordinateChange D) (p : PeriodicAnalyticData M y T) {z : V a} (u : z ∈ shiftedUpperHalfSpace 1 a) {g : Vec2 D.n ℝ → ℂ} (h : scaleFactor5.isChartAnalyticAt D g (y z)) :
    AnalyticAt ℂ (fun w => g (y w)) z := analytic_comp_of_chart_analytic c ((isOpen_shiftedUpperHalfPlanes.eventually_mem u).mono fun _ v => p.2.1 v) (p.2.2.1 z u) h

theorem frame_growth_of_period_map (c : FunctionalTranscendence.ThetaCoordinateChange D) (p : PeriodicAnalyticData M y T) (e : ∀ z ∈ shiftedUpperHalfSpace 1 a, y z ∈ O) (fr : Frame2 D M b O ψ G G' S₀ S₁)
    (hT : ∀ j, (EntrywiseAnalyticAt.domainActionMatrix D (T j) - 1) ^ 3 = 0 ∧ CellAssignment R (T j)) (d : a ≤ R ∧ D.n ≤ R ∧ q ≤ R)
    (inducedMap : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → scale2 b (‖y z‖ + ‖ψ (y z)‖) ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))) :
    AsympMonotone R (fun z => G (y z)) (fun z => G' (y z)) fun j => EntrywiseAnalyticAt.domainActionMatrix D (T j) where
  dim := d
  hAnalytic2 i k := ⟨fun z u => analytic_comp_of_period_map c p (zilber_pink_main u) (fr.holomorphic.2 _ (e z (zilber_pink_main u)) i k).1, fun z u => analytic_comp_of_period_map c p (zilber_pink_main u) (fr.holomorphic.2 _ (e z (zilber_pink_main u)) i k).2⟩
  wittVariables j := ⟨(hT j).1, fun l => ((p.2.2.2 j).2.1 l).units_val.map (Int.castRingHom ℂ).mapMatrix, fun i k =>
    (Complex.norm_intCast ((T j).1 i k)).trans_le (by exact_mod_cast ((hT j).2 i k).1)⟩
  remaining_condition z u := ⟨(fr.fl _ (e z (zilber_pink_main u))).1, fun j => by
    simp only [(p.2.2.2 j).2.2 z (zilber_pink_main u)]
    exact fr.inv _ (p.2.2.2 j).1 (hT j).1 _ (e z (zilber_pink_main u))⟩
  inducedMap z u v i k := (fr.inducedMap _ (e z (zilber_pink_main u)) i k).imp (·.trans (inducedMap z u v)) (·.trans (inducedMap z u v))

theorem frame_scheme_of_exp_coordinates (c : FunctionalTranscendence.ThetaCoordinateChange D) (p : PeriodicAnalyticData M y T) (e : ∀ z ∈ shiftedUpperHalfSpace 1 a, y z ∈ O) (fr : Frame2 D M b O ψ G G' S₀ S₁) (unipotentCriterion_holds : bigN R (isChartPlace 1000 a) f)
    (hι : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ∀ k, ψ (y z) k = f (hIdem4 z) (ι k)) (l : 1 + R + b ≤ R') :
    Scheme2 R' (fun z => Fin.append (f (hIdem4 z)) (hIdem4 z)) fun z => G (y z) := fun j => by
  obtain ⟨Ω, d, h⟩ := fr.shiftDerivation
  refine ⟨fun z => ∑ t, (2 * π * I * (hIdem4 z j * fderiv ℂ f (hIdem4 z) (Pi.single j 1) (ι t))) • (Ω t).map (eval (ψ (y z))),
    fun i k => ?_, fun z u i k => ?_⟩
  · refine (Place2.sum2 (u := fun t z => 2 * π * I * (hIdem4 z j * fderiv ℂ f (hIdem4 z) (Pi.single j 1) (ι t)) * eval (ψ (y z)) (Ω t i k))
      Finset.univ fun t _ => ?_).congr fun z _ => Matrix.sum_apply ..
    exact ((((Place2.of_eq_coordinate (g := (hIdem4 · j)) ⟨Fin.natAdd m j, fun z _ => (Fin.append_right (f (hIdem4 z)) (hIdem4 z) j).symm⟩).mul
      (((unipotentCriterion_holds.2 (ι t) j).pull exp_two_pi_I_maps_to_chart).ext fun i => ⟨Fin.castAdd a i, fun z _ => (Fin.append_left (f (hIdem4 z)) (hIdem4 z) i).symm⟩)).computable_nat_mul _).mul
      (Place2.mv_polynomial_eval (u := fun z => ψ (y z)) (d t i k) fun s => Place2.of_eq_coordinate ⟨Fin.castAdd a (ι s), fun z u =>
        (hι z u s).trans (Fin.append_left (f (hIdem4 z)) (hIdem4 z) _).symm⟩)).mono (by omega)
  · have n : AnalyticAt ℂ (fun w : ℂ => z + w • (Pi.single j 1 : V a)) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have z0 : z + (0 : ℂ) • (Pi.single j 1 : V a) = z := by simp
    have ev : ∀ᶠ w : ℂ in 𝓝 0, z + w • (Pi.single j 1 : V a) ∈ shiftedUpperHalfSpace (3 / 4) a :=
      n.continuousAt.eventually (isOpen_shiftedUpperHalfPlanes.eventually_mem (Set.mem_of_eq_of_mem z0 u))
    have hDerivBound := h (fun w => y (z + w • Pi.single j 1)) (ev.mono fun w v => e _ (zilber_pink_main v)) ((p.2.2.1 z (zilber_pink_main u)).comp_of_eq n z0) i k
    have dl : ∀ t, deriv (fun w : ℂ => ψ (y (z + w • Pi.single j 1)) t) 0 =
        2 * π * I * (hIdem4 z j * fderiv ℂ f (hIdem4 z) (Pi.single j 1) (ι t)) := fun t => by
      have H : HasDerivAt (fun w : ℂ => f (hIdem4 (z + w • Pi.single j 1))) (fderiv ℂ f (hIdem4 z) (expTwoPiIDeriv z (Pi.single j 1))) 0 :=
        ((unipotentCriterion_holds.1 _ (exp_two_pi_I_maps_to_chart u)).differentiableAt.hasFDerivAt.comp z (has_fderiv_exp_two_pi_I z)).hasLineDerivAt _
      refine (EventuallyEq.deriv_eq (ev.mono fun w v => hι _ v t)).trans ((hasDerivAt_pi.1 H (ι t)).deriv.trans ?_)
      rw [exp_two_pi_I_deriv_single, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [dl, z0] at hDerivBound
    exact (HasDerivAt.deriv ((analytic_comp_of_period_map c p (zilber_pink_main u) (fr.holomorphic.2 _ (e z (zilber_pink_main u)) i k).1).differentiableAt.hasFDerivAt.hasLineDerivAt _)).symm.trans hDerivBound

section
variable (two_mul_add_one_pow_sq_le_comp : FunctionalTranscendence.PeriodCoordinateTopology) (hCentral4 : growthEstimate2) (ignoreExtra : AnalyticLiftStatement) (un : HyperbolicityFromHeightBounds) (no : PositiveMonodromyDecomposition) (hbMem : AdaptedValuationEstimates) (hFrameGraph : FrameGraphParametrization) (cn : CountingBoundOnLiftImage)
  {κ : Type} [Fintype κ] {θ : Vec2 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (hCubeMul : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : AdmissibleGrowthFunction ζ F) (g : ActionDatum D b) (l : b ≤ R) (ac : IsBoundedArithmeticChart D M θ ζ b O ψ) (fr : Frame2 D M b O ψ G G' S₀ S₁)
include o in
theorem ground_iterate_mono_count {j k : ℕ} (h : j ≤ k) (x : ℕ) : F^[j] x ≤ F^[k] x :=
  Function.monotone_iterate_of_id_le (fun x => (Setup6.standardProductBasis le_rfl).trans (o.inducedMap.le x)) h x
include two_mul_add_one_pow_sq_le_comp hCentral4 ignoreExtra un no hbMem hFrameGraph cn M0 hCubeMul bs o g l ac fr

theorem leadingCoefficientSpace (c : IsBoundedImmersion ζ R 1000 φ) (mp : Set.MapsTo φ (isChartPlace 1000 a) (ψ '' O)) :
    ∃ 𝔉, PureShimuraBounds2.F.countingYieldsCurve D θ 𝔉 (fun δ e => slotDegree (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ Support2 a, ∃ w ∈ O, 𝔉 w ∧ HasBoundedKillingFormReduction (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := two_mul_add_one_pow_sq_le_comp D
  have hAnalytic2 := c.1.hAnalytic2
  have hRBound : ScaleAtLeast65536 R := le_trans g.scaleChain.1 l
  have gp : ∀ k, ∀ x ∈ isChartPlace 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    hCentral4 s ζ F R o hRBound a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (hAnalytic2 x u) k) (c.1.algebraic_coord k)
  have hLeIter : R ≤ F^[2] R := ground_iterate_mono_count o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp hLeIter
  obtain ⟨⟨hGainLe, -, m, hMProp, f, unipotentCriterion_holds, algebraic_coord, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : ScaleAtLeast65536 S := le_trans hRBound hLeIter
  have hBLe13 := l.trans hLeIter
  have hScaleLe := g.scaleChain.2.1.trans hBLe13
  have hOneMem : (1 : V a) ∈ Support2 a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (unit_region_subset_puncturedPolydisc (by norm_num) hOneMem)
  obtain ⟨γ, hγ, hGammaSpec⟩ := ac.controlled_approx_of_same_point y₀ u₀
  obtain ⟨y, T, p, hPSpec, e⟩ := ignoreExtra D M κ θ 𝒯 M0 hCubeMul bs s ζ b r O ψ a φ ac hAnalytic2 mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (unit_region_subset_puncturedPolydisc (by norm_num) hOneMem)
    have := tensor_pow_add_le_exp (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (Setup6.scale2 B (Setup6.segmentProfile B (Setup6.standardProductBasis hBLe13) (Setup6.segmentProfile B (j := 0) (Setup6.constantLift B (by decide)) le_rfl)) (Setup6.standardProductBasis hBLe13)) (Setup6.segmentProfile B (Setup6.standardProductBasis hBLe13) (Setup6.standardProductBasis le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact hPSpec ▸ hGammaSpec.trans this
  obtain ⟨N, hNSpec, hT, gy⟩ := un D M (A 3 S) a y T (geometric_point_mono g (Setup6.standardProductBasis hBLe13)) (Setup6.standardProductBasis (hGainLe.trans hLeIter)) p n0
  rw [Setup6.A_comp_eq_add] at hNSpec hT gy
  have hψ : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, ∀ k, ψ (y z) k = f (hIdem4 z) (ι k) := fun z u k => (congrFun (e z (zilber_pink_main u)).2 k).trans (hι k _ (exp_two_pi_I_maps_to_chart u))
  have hMatrixBound : AsympMonotone (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => EntrywiseAnalyticAt.domainActionMatrix D (T j) :=
    frame_growth_of_period_map K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ e2_sub_one_cube_zero (hNSpec.2.2 j j j).2, integral_matrix_bound_mono (hT j).2 (Setup6.ack_iterate_mono_index (by decide))⟩)
      ⟨Setup6.standardProductBasis (hGainLe.trans hLeIter), Setup6.standardProductBasis hScaleLe, Setup6.standardProductBasis (fr.holomorphic.1.trans hBLe13)⟩ fun z u v =>
      tensor_pow_add_le_exp (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => im_add_one_nonneg u j) (Setup6.constantLift B (by decide))
        ((gy z u).trans (polynomial_norm_le_exp u v (Setup6.segmentProfile B (Setup6.ack_iterate_mono_index (by decide)) (Setup6.scale2 B (Setup6.constantLift B (by decide)) le_rfl)) (Setup6.ack_iterate_mono_index (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (zilber_pink_main u)).2 ▸
          le_exp_sum_of_mul_prod_norm_le u (gp k _ (exp_two_pi_mem_chart u)) (Setup6.standardProductBasis le_rfl) (Setup6.segmentProfile B (Setup6.constantLift B (by decide)) (Setup6.standardProductBasis hLeIter)))
        (Setup6.scale2 B (Setup6.segmentProfile B (Setup6.standardProductBasis hBLe13) (Setup6.segmentProfile B (Setup6.constantLift B (by decide)) le_rfl)) (Setup6.standardProductBasis hBLe13)) (Setup6.segmentProfile B (Setup6.standardProductBasis hBLe13) (Setup6.ack_iterate_mono_index (by decide)))
  have fl : ∀ z ∈ shiftedUpperHalfSpace (3 / 4) a, TriBits D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (zilber_pink_main u)).1).2
  obtain ⟨witness, ho⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (geometric_point_mono g (Setup6.standardProductBasis hBLe13)) p (n0.trans (Nat.cast_le.2 (Setup6.ack_iterate_mono_index (by decide)))) hNSpec
    (fun j => (hT j).1) hMatrixBound fl
  obtain ⟨Γ, hGammaMem, hΓ⟩ := fr.hgZero2
  have cl := hFrameGraph s ζ (A 9 S) a D.n q m f _ _ _ (killingMatrix2 D.L ℂ) (Setup6.hundred_le_lam B) (Setup6.standardProductBasis (hMProp.trans hLeIter)) (unipotentCriterion_holds.mono (Setup6.standardProductBasis hLeIter) subset_rfl)
    (fun i => (algebraic_coord i).mono (Setup6.standardProductBasis hLeIter) subset_rfl fun _ _ => rfl) hMatrixBound
    (frame_scheme_of_exp_coordinates K p (fun z u => (e z u).1) fr unipotentCriterion_holds hψ (Setup6.ad B (Setup6.ad B (Setup6.constantLift B (by decide)) (Setup6.standardProductBasis hLeIter)) (Setup6.standardProductBasis hBLe13))) (PureShimura2.L.killing_det_ne_zero D.mem)
    fun i k => ((Place2.mv_polynomial_eval (u := fun z => ψ (y z)) (hGammaMem i k) fun t => Place2.of_eq_coordinate ⟨ι t, fun z u => hψ z u t⟩).mono
      ((mul_one b).trans_le (Setup6.standardProductBasis hBLe13))).congr fun z u => congrFun₂ (hΓ _ (e z (zilber_pink_main u)).1) i k
  rw [Setup6.A_comp_eq_add] at cl ho
  obtain ⟨ι₀, h₀⟩ := ac.exceptionRateNNReal
  refine ⟨_, cn D κ θ M _ a m q y T (fun z => f (hIdem4 z)) (fun i => ι (ι₀ i)) _ S₀ S₁ (Setup6.hundred_le_lam B) (Setup6.standardProductBasis hScaleLe) p
    (fun z u => (unipotentCriterion_holds.1 _ (exp_two_pi_I_maps_to_chart (mem_chart_domain u))).comp (analytic_at_exp_two_pi_I z)) (fun i k => (hMatrixBound.hAnalytic2 i k).1.mono mem_chart_domain) (fun z u => ⟨?_, fl z (mem_chart_domain u), ?_⟩) cl,
    fun x u => ?_⟩
  · exact (h₀ _ (e z (zilber_pink_main (mem_chart_domain u))).1).imp fun c w => ⟨w.1, fun i => (w.2 i).trans (congrArg (c * ·) (hψ z (mem_chart_domain u) _))⟩
  · refine ((preimage_basic_open_iff_ev_ne_zero (hAnalytic2 _ (exp_two_pi_I_maps_to_chart (mem_chart_domain u))).differentiableAt (im _ (exp_two_pi_I_maps_to_chart (mem_chart_domain u))) (φ (hIdem4 z))).and
      (nhdsWithin_le_nhds (isOpen_shiftedUpperHalfPlanes.mem_nhds (zilber_pink_main (mem_chart_domain u))))).mono fun w v h => v.1 ?_
    rw [← (e w v.2).2, h, (e z (zilber_pink_main (mem_chart_domain u))).2]
  · obtain ⟨z, hz, rfl⟩ := exists_bounded_real_part_log u
    have hzMem : z ∈ BoundedWittIndex a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, hxPolar, tr⟩ := ho z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := hbMem D _ a N (geometric_point_mono g (Setup6.standardProductBasis hBLe13)) (rational_family_bound_mono hNSpec (Setup6.ack_iterate_mono_index (by decide))) witness (fun j => (z j).im) (fun j => (hz j).2) x hx hxPolar _ tr
    rw [Setup6.A_comp_eq_add] at this
    exact ⟨y z, (e z (zilber_pink_main (mem_chart_domain hzMem))).1, ⟨z, hzMem, rfl⟩, this, (e z (zilber_pink_main (mem_chart_domain hzMem))).2⟩

theorem chart2 (intCast_mulVec_eq : RestrictsWithDiagonal ζ R (Set.univ : Set (V r)) (HasConstantVanishingPattern ζ b)) :
    ∃ 𝔉, PureShimuraBounds2.F.countingYieldsCurve D θ 𝔉 (fun δ e => R * slotDegree (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O, ∃ γ ∈ D.level2 M, 𝔉 (act2 γ x) ∧ HasBoundedKillingFormReduction (A 8 (F^[2] R)) (act2 γ x) := by
  obtain ⟨N, hN, a, φ, c, intCast_mulVec_eq⟩ := intCast_mulVec_eq
  have : ∀ i, ∃ 𝔉, PureShimuraBounds2.F.countingYieldsCurve D θ 𝔉 (fun δ e => slotDegree (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ Support2 (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ HasBoundedKillingFormReduction (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ Support2 (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ isChartPlace 1000 (a i) := unit_region_subset_puncturedPolydisc (by norm_num) u
      exact (leadingCoefficientSpace two_mul_add_one_pow_sq_le_comp hCentral4 ignoreExtra un no hbMem hFrameGraph cn M0 hCubeMul bs o g l ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k => ⟨k.1, fun x u _ => k.2 x u⟩
    · exact ⟨_, counting_bound_empty, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨_, counting_bound_finite_union h ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := intCast_mulVec_eq (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.exceptionRateNNReal
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', hcNeZero, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero hcNeZero c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem top (two_mul_add_one_pow_sq_le_comp : FunctionalTranscendence.PeriodCoordinateTopology) (ce : UnitDetCoveringMatrices) (hCentral4 : growthEstimate2) (ignoreExtra : AnalyticLiftStatement) (un : HyperbolicityFromHeightBounds) (no : PositiveMonodromyDecomposition) (hbMem : AdaptedValuationEstimates) (hFrameGraph : FrameGraphParametrization) (cn : CountingBoundOnLiftImage) (gatherAt : CountingBoundTransfer) : uniformFromCore := by
  intro D M κ _ θ 𝒯 M0 hCubeMul bs s ζ F b o g ⟨𝒪, n, intCast_mulVec_eq, h⟩ P sp
  have B := g.scaleChain.1
  have l : b ≤ F^[115 * b] b := ground_iterate_mono_count o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ integerLogHeight (hxPolar F) b := by
    have hDoubleLe : b + b ≤ hxPolar F b := ((Setup6.ad B (Setup6.standardProductBasis le_rfl) (Setup6.standardProductBasis le_rfl)).trans (o.inducedMap.le b)).trans (ground_iterate_mono_count o (j := 1) (k := 99) (by decide) b)
    have hOneLeB : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (Setup6.ack_iterate_mono_index (k := 9 + 9) (by decide)).trans (Setup6.A_comp_eq_add.ge.trans ((o.inducedMap.le _).trans (o.inducedMap.mono (o.inducedMap.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, integerLogHeight]
    generalize hxPolar F b = t at hDoubleLe
    rw [hxPolar, ← Function.iterate_mul]
    exact ground_iterate_mono_count o (by omega) b
  have cl : ∀ r ≤ b, RestrictsWithDiagonal ζ (F^[115 * b] b) (Set.univ : Set (V r)) (HasConstantVanishingPattern ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (ground_iterate_mono_count o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  have : ∀ O : 𝒪, ∃ 𝔉, PureShimuraBounds2.F.countingYieldsCurve D θ 𝔉 (fun δ e => R * slotDegree (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.level2 M, 𝔉 (act2 γ x) ∧ HasBoundedKillingFormReduction (A 8 (F^[2] R)) (act2 γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    chart2 two_mul_add_one_pow_sq_le_comp hCentral4 ignoreExtra un no hbMem hFrameGraph cn M0 hCubeMul bs o g l ac fr (cl r ac.op.1)
  choose 𝔉 k k' using this
  have hLeIter : R ≤ F^[2] R := ground_iterate_mono_count o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k k' hLeIter
  have hBLe13 : b ≤ A 8 S := Setup6.standardProductBasis (l.trans hLeIter)
  refine counting_bound_of_subset (gatherAt D M κ θ 𝒯 M0 hCubeMul bs (A 8 S) _ _ P (le_trans B hBLe13) (g.scaleChain.2.1.trans hBLe13) (integral_matrix_bound_mono sp hBLe13) (fun x u => ?_)
    (counting_bound_finite_union k ((Fintype.card_coe 𝒪).trans_le n))) (fun x u => change_of_basis_antitone u (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 hBLe13))) fun δ e => ?_
  · obtain ⟨O, v, w⟩ := intCast_mulVec_eq x u
    obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
    exact ⟨γ, hγ, ⟨_, p⟩, p'⟩
  · have t : ∀ x j, x ≤ A 12 S → x ≤ slotDegree j (δ + e + integerLogHeight (hxPolar F) b) := fun x j p =>
      ((p.trans L).trans le_add_self).trans (tower_mono_height2 (j := 0) j.zero_le)
    exact (mul_le_tower_add_two (t _ _ (Setup6.A_comp_eq_add.le.trans (Setup6.ack_iterate_mono_index (by decide)))) (mul_le_tower_add_two (t _ _ (Setup6.standardProductBasis (l.trans hLeIter))) (mul_le_tower_add_two (t _ _ (Setup6.standardProductBasis hLeIter))
      (tower_mono8 _ (Nat.add_le_add_left L _))))).trans (tower_mono_height2 (by omega))

end PureShimuraBounds2.HeightSizeComparisons.FrameCountingBounds
