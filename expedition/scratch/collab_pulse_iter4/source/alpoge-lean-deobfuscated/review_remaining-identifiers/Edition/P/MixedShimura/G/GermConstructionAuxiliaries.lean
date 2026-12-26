/- Reading edition
Collects linear expansions of frame products, block identities for period matrices, an
analytic family extension with prescribed tangents, a frame dimension bound and polynomial
representations used to assemble germ existence.
-/

import P.MixedShimura.A.AnalyticGermCoordinates

set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial Sum

def mulStackedMatrices {G : ℕ} (F : MatrixFamily G ℂ) (A B : CoordinateFamily G) : Matrix (SymplecticIndex G) (Fin G) ℂ := F * (fromRows A B : Matrix (SymplecticIndex G) (Fin G) ℂ)
theorem frame_mul_sum_smul_expand {G n : ℕ} (F : MatrixFamily G ℂ) (t : Fin n → ℂ) (Ξ : Fin n → CoordinateFamily G) (a : SymplecticIndex G) (j : Fin G) :
    mulStackedMatrices F 1 (∑ s, t s • Ξ s) a j = mulStackedMatrices F 1 0 a j + ∑ s, t s * mulStackedMatrices F 0 (Ξ s) a j := by
  have : fromRows (1 : CoordinateFamily G) (∑ s, t s • Ξ s) = fromRows 1 0 + ∑ s, t s • fromRows 0 (Ξ s) := by
    ext (a | a) a' <;> simp [Matrix.sum_apply]
  rw [mulStackedMatrices, this, Matrix.mul_add, Matrix.mul_sum, Matrix.add_apply, Matrix.sum_apply]
  simp only [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, mulStackedMatrices]
theorem period_mul_block_rows {G : ℕ} (T k : CoordinateFamily G) (i j : Fin G) :
    (periodGraphInclusion T * k) (inl i) j = (T * k) i j ∧ (periodGraphInclusion T * k) (inr i) j = k i j := by simp [periodGraphInclusion, fromRows_mul]
theorem linear_map_matrix_eq_sum_single {G n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] (f : (Fin n → ℂ) →L[ℂ] EntryFunction G) (Λ : CoordinateFamily G →ₗ[ℂ] V)
    (a : Fin n → ℂ) : Λ (Matrix.of (f a)) = ∑ j, a j • Λ (Matrix.of (f (Pi.single j 1))) := by
  have : Matrix.of (f a) = ∑ j, a j • Matrix.of (f (Pi.single j 1)) := by
    conv_lhs => rw [pi_eq_sum_univ' a, map_sum]
    ext i j
    simp only [map_smul, of_apply, Finset.sum_apply, Pi.smul_apply, Matrix.sum_apply, Matrix.smul_apply]
  simp only [this, map_sum, map_smul]
theorem optimal_subvariety_chart (l : auxiliaryForms) {M : ℕ} {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {𝔮 : Lie (g + r)} (hu : modular_uniform_below_budget g 𝔲 ≤ 𝔮) {u z : ℕ}
    {S : Fin u → ReducedFourVertexData r ℚ} (S1 : ∀ i, S i ∈ 𝔲) (WeightedMaximum : ∀ a : Fin u → ℂ, ∑ i, a i • local_rules (realMatrix (S i)) = 0 → ∀ i, a i = 0)
    {p : CoordinateFamily (g + r)} {β : (Fin z → ℂ) → CoordinateFamily (g + r)} {ρ : ℝ} (hρ : 0 < ρ)
    (b1 : ∀ i j, AnalyticOnNhd ℂ (fun w => β w i j) (Metric.ball 0 ρ))
    (b2 : ∀ w ∈ Metric.ball (0 : Fin z → ℂ) ρ, IsAdmissibleExtension 𝔮 (β w) ∧ β w ∈ D.pointClosureOver F.AlgNumbers p ∧
      ∀ y, Matrix.of (fderiv ℂ (fun w i j => β w i j) w y) ∈ lieTangentSubspace (modular_uniform_below_budget g 𝔲) (β w) → y = 0) :
    ∃ B : (Fin (z + u) → ℂ) → EntryFunction (g + r), ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w ∧
      (IsAdmissibleExtension 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.pointClosureOver F.AlgNumbers p) ∧ (∀ a, fderiv ℂ B w a = 0 → ∀ i, a i = 0) ∧
      ∀ i, Matrix.of (fderiv ℂ B w (Pi.single (Fin.natAdd z i) 1)) = idempotent_combination_mul g ((Real.pi * I : ℂ)⁻¹ • local_rules (realMatrix (S i))) := by
  let S' : Fin u → CoordinateFamily r := fun i => (Real.pi * I : ℂ)⁻¹ • local_rules (realMatrix (S i))
  let R : (Fin (z + u) → ℂ) →L[ℂ] Fin z → ℂ := ContinuousLinearMap.pi fun i => .proj (Fin.castAdd u i)
  let L : (Fin (z + u) → ℂ) →L[ℂ] EntryFunction (g + r) :=
    ∑ i, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.natAdd z i)).smulRight (fun a a' => idempotent_combination_mul g (S' i) a a')
  have eL : ∀ w, Matrix.of (L w) = idempotent_combination_mul g (∑ i, w (Fin.natAdd z i) • S' i) := fun w => by
    refine Eq.trans ?_ (map_sum (lowerBlockLinear g r) _ _).symm
    simp only [map_smul, L, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  let B : (Fin (z + u) → ℂ) → EntryFunction (g + r) := fun w => (fun a a' => β (R w) a a') + L w
  have hR : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, R w ∈ Metric.ball (0 : Fin z → ℂ) ρ := fun w hw => by
    rw [mem_ball_zero_iff, pi_norm_lt_iff hρ] at hw ⊢
    exact fun i => hw _
  have hBetaAnalytic : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ (fun s a a' => β s a a') (R w) := fun w hw =>
    analytic_at_matrix_of_entries fun i j => b1 i j _ (hR w hw)
  have hAnalytic33 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, AnalyticAt ℂ B w := fun w hw =>
    ((hBetaAnalytic w hw).comp (R.analyticAt w)).add (L.analyticAt w)
  have hBallCondition : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, ∀ y,
      fderiv ℂ B w y = fderiv ℂ (fun s a a' => β s a a') (R w) (R y) + L y := fun w hw y => by
    have : HasFDerivAt B _ w := ((hBetaAnalytic w hw).differentiableAt.hasFDerivAt.comp w R.hasFDerivAt).add L.hasFDerivAt
    rw [this.fderiv]; rfl
  have hMemSpec4 : ∀ w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ, IsAdmissibleExtension 𝔮 (Matrix.of (B w)) ∧ Matrix.of (B w) ∈ D.pointClosureOver F.AlgNumbers p :=
    fun w hw => by
      obtain ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux, -⟩ := b2 _ (hR w hw)
      have y : Matrix.of (B w) ∈ lieLocus (modular_uniform_below_budget g 𝔲) (β (R w)) := by
        rw [(((l.hMatrixInput g r).2.2 _ x1.1).2.2.2.2.2 𝔲 D.symm).2.2.2]
        refine ⟨∑ i, w (Fin.natAdd z i) • S' i, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨S i, S1 i, by ext; simp [local_rules, realMatrix]⟩)), ?_⟩
        rw [← eL w]; rfl
      exact ⟨x1.mem_lie_domain_iff_admissible.1 (locus_mono hu _ y), y.1, fun f hf h0 =>
        (eq_zero_iff_of_proportional hf ((D.sep _ x1.1 _ y.1).2 (mem_orbit_hull _ y))).2 (scaled_C_zero_add_beta_le_C_zero_aux.2 f hf h0)⟩
  refine ⟨B, fun w hw => ⟨hAnalytic33 w hw, hMemSpec4 w hw, fun a e => ?_, fun i => ?_⟩⟩
  · have e2 : fderiv ℂ (fun s a a' => β s a a') (R w) (R a) + L a = 0 := (hBallCondition w hw a).symm.trans e
    have hRaZero : R a = 0 := (b2 _ (hR w hw)).2.2 _ (by
      rw [eq_neg_of_add_eq_zero_left e2]
      refine neg_mem (?_ : Matrix.of (L a) ∈ _)
      rw [eL]
      change lowerBlockLinear g r _ ∈ _
      rw [map_sum]
      refine sum_mem fun i _ => ?_
      simp only [S', map_smul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (corner_mem_tangentImage (S1 i) _)))
    rw [hRaZero, map_zero, zero_add] at e2
    have hMatrixAux := eq_zero_of_grid_corner_eq_zero ((eL a).symm.trans (congrArg Matrix.of e2))
    have hp : (Real.pi * I : ℂ)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) I_ne_zero)
    have hScaledCoeffAux := WeightedMaximum (fun i => a (Fin.natAdd z i) * (Real.pi * I : ℂ)⁻¹) (by simpa only [mul_smul] using hMatrixAux)
    exact Fin.addCases (fun i => congrFun hRaZero i) fun i => (mul_eq_zero.1 (hScaledCoeffAux i)).resolve_right hp
  · change _ = idempotent_combination_mul g (S' i)
    have hRSingleZero : R (Pi.single (Fin.natAdd z i) 1) = 0 := funext fun a => Pi.single_eq_of_ne (castAdd_ne_natAdd2 a i) _
    rw [hBallCondition w hw, hRSingleZero, map_zero, zero_add, eL, Finset.sum_eq_single i (fun a _ h => by simp [h]) (by simp)]
    simp

theorem exists_period_frame_dim_bound (l : auxiliaryForms) {ι : Type} {B : ι → CoordinateFamily (g + r)} {O : Set ι} {o : ι} (ho : o ∈ O) {𝔮 : Lie (g + r)}
    (h : ∀ w ∈ O, IsAdmissibleExtension 𝔮 (B w)) : ∃ (ω : ℕ) (Frame2 : MatrixFamily (g + r) ℂ) (Ξ : Fin ω → CoordinateFamily (g + r)),
    (∀ w ∈ O, ∃ (t : Fin ω → ℂ) (baseMatrix3 : CoordinateFamily (g + r)), baseMatrix3.det ≠ 0 ∧ periodGraphInclusion (B w) * baseMatrix3 = mulStackedMatrices Frame2 1 (∑ s, t s • Ξ s)) ∧
    ∀ liePrime T, TorsionMatrixCompatibility liePrime T → (∀ w ∈ O, B w ∈ lieLocus liePrime T) → ω ≤ hFinMod liePrime T := by
  classical
  have ex : ∃ n, ∃ 𝔩, TorsionMatrixCompatibility 𝔩 (B o) ∧ (∀ w ∈ O, B w ∈ lieLocus 𝔩 (B o)) ∧ hFinMod 𝔩 (B o) = n :=
    ⟨_, 𝔮, (h o ho).left_combined_of_linear_input l, fun w hw => (h o ho).mem_lie_domain_iff_admissible.2 (h w hw), rfl⟩
  obtain ⟨𝔩, n1, hIndexCondition, hIndexSpec⟩ := Nat.find_spec ex
  obtain ⟨Dc, Φ, Ξ, ch⟩ := l.dataExists g r 𝔩 _ n1
  refine ⟨_, periodBasisMatrix (B o), Ξ, fun w hw => ?_, fun liePrime T x y => ?_⟩
  · have := hIndexCondition w hw
    rw [← ch.op.2.2.2.2] at this
    obtain ⟨t, ht, htSpec⟩ := this
    obtain ⟨baseMatrix3, hRatSpec2, hRatEq⟩ := ch.rat t ht
    rw [htSpec] at hRatEq
    exact ⟨t, baseMatrix3, hRatSpec2, hRatEq⟩
  · obtain ⟨x1, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩ := (l.hPartitionInput g r liePrime T x).2.1 _ (y o ho)
    rw [hIndexSpec]; exact Nat.find_min' ex ⟨liePrime, x1, by rw [scaled_C_zero_add_beta_le_C_zero_aux]; exact y, cubic_constant_bound_le_n⟩

theorem weightTarget_theta_coordinate {M : ℕ} (𝒥 : AnalyticCoordinateData g r M) (T Δ : CoordinateFamily (g + r)) (k : PreservesUpper g r M) :
    exists_periodic_growth_bound 𝒥.η T Δ (inr (inl k)) = exists_periodic_growth_bound (F.embed2 (co M) 𝒥.c₀) T Δ k := rfl
theorem eta_theta_coordinate {M : ℕ} (𝒥 : AnalyticCoordinateData g r M) (T : CoordinateFamily (g + r)) (k : PreservesUpper g r M) : 𝒥.η T (inr (inl k)) = F.embed2 (co M) 𝒥.c₀ T k := rfl
theorem exists_constant_frame_coordinates {G ω : ℕ} (Frame2 : MatrixFamily G ℂ) (Ξ : Fin ω → CoordinateFamily G) : ∃ thetaValues : TaggedCoordinateIndex G ω → ℂ, ∀ ε i j,
    thetaValues (ε, none, (i, j)) = mulStackedMatrices Frame2 1 0 (cond ε (inr i) (inl i)) j ∧
      ∀ s, thetaValues (ε, some s, (i, j)) = mulStackedMatrices Frame2 0 (Ξ s) (cond ε (inr i) (inl i)) j :=
  ⟨fun e => e.2.1.elim (mulStackedMatrices Frame2 1 0) (fun s => mulStackedMatrices Frame2 0 (Ξ s)) (cond e.1 (inr e.2.2.1) (inl e.2.2.1)) e.2.2.2,
    fun _ _ _ => ⟨by simp only [Option.elim_none], fun _ => by simp only [Option.elim_some]⟩⟩
theorem exists_polynomial_of_algebraic_over {M ω : ℕ} (𝒥 : AnalyticCoordinateData g r M) (thetaValues : TaggedCoordinateIndex (g + r) ω → ℂ) {f : (PreservesUpper g r M → ℂ) → ℂ} (h : IsPolynomialOver 𝒥.k₀ f) :
    ∃ Q, Over 𝒥.k₀ Q ∧ ∀ T, f (F.embed2 (co M) 𝒥.c₀ T) = eval (Sum.elim (𝒥.η T) thetaValues) Q := by
  obtain ⟨P, o, e⟩ := h
  obtain ⟨Q, hOverQ2, hEval27⟩ := IsPolynomialOver.ev o (e := fun (x : GermCoordIndex 𝒥 ⊕ TaggedCoordinateIndex (g + r) ω → ℂ) k => x (inl (inr (inl k)))) fun k => IsPolynomialOver.coord3 _
  refine ⟨Q, hOverQ2, fun T => ?_⟩
  rw [e, ← hEval27]
  simp only [Sum.elim_inl, eta_theta_coordinate]
theorem optimal_subvariety_auxiliary_result (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) (k : Inputs2) (b : factorization3) (hPeriodInput5 : AnalyticFamilyThroughPointsStatement) : GermExistenceStatement := by
  intro g r M c 𝒯 hg 𝔲 D hs 𝔮 hu 𝒮 hFamily u S S1 WeightedMaximum p hp
  obtain ⟨β, ρ, hρ, b1, b2⟩ := hPeriodInput5 g r M c 𝒯 hg 𝔲 D 𝔮 hu p hp
  generalize D.algebraicCoordinateDimension p = z at β b1 b2 ⊢
  obtain ⟨B, hB⟩ := optimal_subvariety_chart l D hu S1 WeightedMaximum hρ b1 b2
  have hAnalytic33 := fun w hw => (hB w hw).1
  have hMemSpec4 := fun w hw => (hB w hw).2.1
  clear b1 b2 β
  have z0 := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) hρ
  obtain ⟨𝒥, hChart, m0⟩ := hFamily _ (hMemSpec4 0 z0).1.1
  have t0 : Tendsto (fun s => Matrix.of (B s)) (𝓝 0) (𝓝[siegelBlockMatrices g r] (Matrix.of (B 0))) :=
    tendsto_nhdsWithin_iff.2 ⟨(hAnalytic33 0 z0).continuousAt,
      Filter.mem_of_superset (Metric.ball_mem_nhds 0 hρ) fun s hs => (hMemSpec4 s hs).1.1⟩
  obtain ⟨ρ', hRadiusPos, hb⟩ := Metric.mem_nhds_iff.1 ((t0.eventually (𝒥.op _ m0).2.2.1).and (Metric.ball_mem_nhds 0 hρ))
  have hZeroMemBall := Metric.mem_ball_self (x := (0 : Fin (z + u) → ℂ)) hRadiusPos
  have con : IsConnected (Metric.ball (0 : Fin (z + u) → ℂ) ρ') := (convex_ball _ _).isConnected ⟨0, hZeroMemBall⟩
  have hChartOnBall := fun w (hw : w ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ') => analytic_and_hasDerivAt_eta b.hB1 𝒥 (hAnalytic33 w (hb hw).2)
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (hb hs).1)
  obtain ⟨ω, Frame2, Ξ, ch, hChartSpec⟩ := exists_period_frame_dim_bound l (B := fun s => Matrix.of (B s)) hZeroMemBall fun w hw => (hMemSpec4 w (hb hw).2).1
  obtain ⟨thetaValues, hc⟩ := exists_constant_frame_coordinates Frame2 Ξ
  have := 𝒥.left_independent_input_proof.1
  obtain ⟨w, hw, gen⟩ := k.genericPoint3 _ _ ((fun P s => eval (Sum.elim (𝒥.η (Matrix.of (B s))) thetaValues) P) '' {P | Over 𝒥.k₀ P})
    Metric.isOpen_ball con ((countable_polynomials_over _ _).image _) (by
      rintro _ ⟨P, -, rfl⟩ s hs
      exact analytic_at_mv_polynomial_eval (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl]; exact (hChartOnBall s hs i).1
        | inr i => simp only [Sum.elim_inr]; exact analyticAt_const) P)
  obtain ⟨t, baseMatrix3, hRatSpec2, htAux⟩ := ch w hw
  obtain ⟨hOpenCondition, hOpenAux, -⟩ := 𝒥.op _ (hb hw).1
  obtain ⟨Λ, l1, hLambdaSpec⟩ := exists_injective_derivative b.hB1 (b.hMLeB2 g r M c 𝒯 hg) hOpenCondition hOpenAux
  have hDiffAux := fderiv_symm_of_eventually_symm (hAnalytic33 w (hb hw).2).differentiableAt
    (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) fun s hs => (𝒥.op _ (hb hs).1).1.1)
  obtain ⟨lam, hl⟩ := linearIndependent_iff_exists_dual.1 (Fintype.linearIndependent_iff.2 fun a e =>
    (hB w (hb hw).2).2.2.1 a (hLambdaSpec _ (hDiffAux a) ((linear_map_matrix_eq_sum_single _ Λ a).trans e)) :
      LinearIndependent ℂ fun j => Λ (Matrix.of (fderiv ℂ B w (Pi.single j 1))))
  have hLocalConstruction := fun 𝒳 x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n => l.algebraic g r _ _ (fun s => Matrix.of (B s)) 𝒳 Metric.isOpen_ball con
    (fun i j s hs => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hAnalytic33 s (hb hs).2 : AnalyticAt ℂ (fun s i j => B s i j) s) i) j) x1 scaled_C_zero_add_beta_le_C_zero_aux (by rintro _ ⟨s, hs, rfl⟩; exact (𝒥.op _ (hb hs).1).1)
    ⟨w, hw, Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw) cubic_constant_bound_le_n⟩
  have pf : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', ∀ f, IsPolynomialOver 𝒥.k₀ f → f (F.embed2 (co M) 𝒥.c₀ (Matrix.of (B w))) = 0 →
      f (F.embed2 (co M) 𝒥.c₀ (Matrix.of (B s))) = 0 := fun s hs f hf h0 => by
    obtain ⟨Q, hOverQ2, hEval27⟩ := exists_polynomial_of_algebraic_over 𝒥 thetaValues hf
    rw [hEval27] at h0 ⊢
    exact gen _ ⟨Q, hOverQ2, rfl⟩ h0 s hs
  have mu : ∀ s ∈ Metric.ball (0 : Fin (z + u) → ℂ) ρ', Matrix.of (B s) ∈ lieLocus (specialHull 𝔲 (Matrix.of (B w))) (Matrix.of (B w)) := by
    obtain ⟨_, ⟨γ, hγ, rfl⟩, y⟩ := hLocalConstruction ((fun γ : SubFamily (g + r) => act2 γ.1 '' lieLocus (specialHull 𝔲 (Matrix.of (B w))) (Matrix.of (B w))) ''
      (degree_closure_realization g r M : Set _)) ((Set.to_countable _).image _)
      (by rintro _ ⟨γ, hγ, rfl⟩; exact (image_weakly_special_translate G l D.symm (fixes_low_of_mem_level_group l hγ) hOpenCondition).1) fun s hs => by
        obtain ⟨γ, hγ, T', x1, scaled_C_zero_add_beta_le_C_zero_aux⟩ := ((G.f.hDyadicTheta _ _ _ D.θ D.𝒯 _ _ _ _ D.model ‹D.Spec›).2.1 F.AlgNumbers inferInstance _ hOpenCondition).1
          (⟨(𝒥.op _ (hb hs).1).1, fun f hf h0 => by
            obtain ⟨e, P, h1, h2, rfl⟩ := ((b.hBoundInput3 g r M c 𝒯 hg 𝔲 D).2.1 F.AlgNumbers).1 hf
            have := pf s hs _ ⟨P, fun m => 𝒥.left_independent_input_proof.2 (h2 m), fun _ => rfl⟩ (by
              rw [normalized_coords_eq_inv_smul, toFiltration_smul2 h1]; exact mul_eq_zero_of_right _ h0)
            rw [normalized_coords_eq_inv_smul, toFiltration_smul2 h1] at this
            exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (inv_ne_zero (𝒥.op _ (hb hs).1).2.1))⟩ :
              Matrix.of (B s) ∈ D.pointClosureOver F.AlgNumbers _)
        exact ⟨_, ⟨γ, hγ, rfl⟩, T', x1, scaled_C_zero_add_beta_le_C_zero_aux.symm⟩
    exact fun s hs => (image_weakly_special_translate G l D.symm (fixes_low_of_mem_level_group l hγ) hOpenCondition).2 (y ⟨w, hw, rfl⟩) (y ⟨s, hs, rfl⟩)
  obtain ⟨x, v1, v2, v3, hxSpec⟩ : ∃ x : ExtendedGermCoordIndex 𝒥 (z + u) ω → ℂ, (∀ k, x (inl k) = Sum.elim (𝒥.η (Matrix.of (B w))) thetaValues k) ∧
      (∀ j k, x (inr (inl (j, k))) = exists_periodic_growth_bound 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single j 1))) k) ∧
      (∀ s, x (inr (inr (inl s))) = t s) ∧ ∀ j k, x (inr (inr (inr (j, k)))) = lam j k :=
    ⟨Sum.elim (Sum.elim (𝒥.η (Matrix.of (B w))) thetaValues)
      (Sum.elim (fun e => exists_periodic_growth_bound 𝒥.η (Matrix.of (B w)) (Matrix.of (fderiv ℂ B w (Pi.single e.1 1))) e.2)
        (Sum.elim t fun e => lam e.1 e.2)), by simp only [Sum.elim_inl, Sum.elim_inr, implies_true, and_self]⟩
  have el : ∀ ε i j, ratio_scalar_descends x ε i j = (periodGraphInclusion (Matrix.of (B w)) * baseMatrix3) (cond ε (inr i) (inl i)) j := fun ε i j => by
    rw [htAux, frame_mul_sum_smul_expand]
    simp only [ratio_scalar_descends, of_apply, v1, v3, Sum.elim_inr, (hc _ _ _).1, (hc _ _ _).2]
  have e1 : ratio_scalar_descends x true = baseMatrix3 := by ext i j; exact (el _ i j).trans (period_mul_block_rows _ _ i j).2
  have e2 : ratio_scalar_descends x false = Matrix.of (B w) * baseMatrix3 := by ext i j; exact (el _ i j).trans (period_mul_block_rows _ _ i j).1
  refine ⟨𝒥, hChart, ω, hChartSpec 𝔮 p (hp.left_combined_of_linear_input l) fun s hs => hp.mem_lie_domain_iff_admissible.2 (hMemSpec4 s (hb hs).2).1, Matrix.of (B w), x,
    (hMemSpec4 w (hb hw).2).1, (hb hw).1, (hMemSpec4 w (hb hw).2).2, fun k => by rw [v1, Sum.elim_inl], by rw [e1, e2], by rwa [e1],
    fun P o h0 j => ?_, fun j => ⟨_, hDiffAux _, v2 j⟩, fun i k => ?_, fun j j' => ?_, fun 𝒳 x1 scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n => ?_⟩
  · rw [funext v1] at h0 ⊢
    have d1 := has_deriv_at_mv_polynomial_eval2 (x := fun t : ℂ => Sum.elim (𝒥.η (Matrix.of (B (w + t • Pi.single j 1)))) thetaValues)
      (x' := Sum.elim (fun k => x (inr (inl (j, k)))) fun _ => 0) (t := 0) (fun i => by
        cases i with
        | inl i => simp only [Sum.elim_inl, v2]; exact (hChartOnBall w hw i).2 _
        | inr i => simp only [Sum.elim_inr]; exact hasDerivAt_const _ _) P
    have c : Tendsto (fun t : ℂ => w + t • (Pi.single j 1 : Fin (z + u) → ℂ)) (𝓝 0) (𝓝 w) :=
      (continuous_const.add (continuous_id.smul continuous_const)).tendsto' 0 w (by simp)
    have d2 := d1.unique ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq
      ((c.eventually (Metric.isOpen_ball.mem_nhds hw)).mono fun s hs => gen _ ⟨P, o, rfl⟩ h0 _ hs))
    simp only [zero_smul, add_zero] at d2
    exact d2
  · rw [v2, v1, weightTarget_theta_coordinate, (hB w (hb hw).2).2.2.2 i, deriv_theta_lower_shift l b.hB1 hOpenCondition _ (D.symm _ (S1 i)), Sum.elim_inl, eta_theta_coordinate]
  · simp only [hxSpec, v2, weightTarget_theta_coordinate, l1]; exact hl j j'
  · obtain ⟨X, hX, y2⟩ := hLocalConstruction 𝒳 x1 scaled_C_zero_add_beta_le_C_zero_aux fun s hs => cubic_constant_bound_le_n _ (𝒥.op _ (hb hs).1).1 (𝒥.op _ (hb hs).1).2.1 (pf s hs)
    refine ⟨X, hX, y2 ⟨w, hw, rfl⟩, fun liePrime hParameter hParameterAux => ?_⟩
    obtain ⟨hLocalCondition, hLocalAux, -⟩ := (l.hPartitionInput g r liePrime _ hParameter).2.2.2.1 _ ((((l.hMatrixInput g r).2.2 _ hOpenCondition).2.2.2.2.2 𝔲 D.symm).1.left_combined_of_linear_input l)
    exact hChartSpec _ _ hLocalCondition fun s hs => by rw [hLocalAux]; exact ⟨hParameterAux (y2 ⟨s, hs, rfl⟩), mu s hs⟩
end MixedShimura2
