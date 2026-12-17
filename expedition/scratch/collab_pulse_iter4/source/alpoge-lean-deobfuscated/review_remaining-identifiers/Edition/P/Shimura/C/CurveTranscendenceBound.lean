/- Reading edition
Builds the block diagonal linear map, evaluates block matrices in mixed coordinates, finds
slices containing analytic curves, and proves the curve transcendence bound relating slice
dimension to transcendence degrees.
-/

import P.Shimura.W.WeightGradedBlockMatrices
import P.Siegel.F.FrameChartAndUniformizationAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.A
open Matrix Complex PureShimura2 PureShimura2.L Filter Topology Metric MixedDatum Module
open Siegel2 (SymplecticIndex CoordinateFamily)
open Siegel2.AnalyticUniformization (archimedeanSum sym upperTriangularCoords matrixAnalyticOn hNoPrimeFactor logDeriv2 GenericArcInDomain polyEvalAt isAlgIndependentGerm isLieSubalgebra matrixFderiv_comp matrixDeriv_congr_eventually matrixDeriv_const card_le_of_transcendence_bound)
open MixedShimura2.AnalyticUniformization (IsLocallyConstantAlongKernel)

theorem holds_at_basepoint {d n : Type} [Fintype d] [DecidableEq n] {c : (d → ℂ) → Matrix n n ℂ} {a Δ D} (arithmetic_action_preserves_curve : GenericArcInDomain a Δ D) (hAnalytic2 : matrixAnalyticOn ℂ c D)
    (one : ∀ u ∈ Δ, c (a u) = 1) {secondSeq} (hu₂ : secondSeq ∈ Δ) : IsLocallyConstantAlongKernel c (a secondSeq) := by
  rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ hSpec
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
  have hTendsto := (arithmetic_action_preserves_curve.hAnalytic2 secondSeq hu₂).continuousAt.tendsto
  have h1 : ∀ᶠ u in 𝓝 secondSeq, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
    filter_upwards [arithmetic_action_preserves_curve.isOpen.mem_nhds hu₂, hTendsto.eventually hSpec, hTendsto.eventually hψ.eventually_analyticAt] with u hu hk hImageUnit
    have hau := (arithmetic_action_preserves_curve.hAnalytic2 u hu).differentiableAt
    refine ⟨hImageUnit.differentiableAt.comp u hau, ?_⟩
    rw [fderiv_fun_comp u hImageUnit.differentiableAt hau]
    ext1
    refine hk (fderiv ℂ a u 1) ?_
    rw [← matrixFderiv_comp (fun i j => (hAnalytic2 i j _ (arithmetic_action_preserves_curve.maps hu)).differentiableAt) hau,
      matrixDeriv_congr_eventually (Filter.mem_of_superset (arithmetic_action_preserves_curve.isOpen.mem_nhds hu) one), matrixDeriv_const]
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 : ∀ᶠ u in 𝓝 secondSeq, ψ (a u) - ψ (a secondSeq) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
    sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
      (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
  have h4 := (FunctionalTranscendence.theta_height_parallelogram _).1 (ball (a secondSeq) ε) (fun w => ψ w - ψ (a secondSeq)) a secondSeq isOpen_ball (convex_ball _ _).isPreconnected
    (fun w hw => (hb w hw).1.sub analyticAt_const)
    ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a secondSeq)))), Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
      simpa [polyEvalAt, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
    (arithmetic_action_preserves_curve.ind secondSeq hu₂) ((hTendsto.eventually (ball_mem_nhds _ hε)).and h3)
  exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)

theorem survives {V V₁ V₂ : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
    [Module ℂ V₂] (p : V →ₗ[ℂ] V₁) (i : V₂ →ₗ[ℂ] V) (h : Function.Injective i) (z : ∀ x, p (i x) = 0) (E : Submodule ℂ V) :
    finrank ℂ (E.map p) + finrank ℂ (E.comap i) ≤ finrank ℂ E := by
  rw [← (p.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict]
  exact Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective (f := (i.submoduleComap E).codRestrict _ fun x => z x)
    fun x y e => Subtype.ext (h (congrArg (·.1.1) e))) _
section
variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
def blockDiagonalMap2 : (Matrix p p ℂ × Matrix q q ℂ) →ₗ[ℂ] Matrix (p ⊕ q) (p ⊕ q) ℂ := ⟨⟨fun b => fromBlocks b.1 0 0 b.2,
  fun _ _ => by simp [fromBlocks_add]⟩, fun _ _ => by simp [fromBlocks_smul]⟩
end

variable {g r L M : ℕ} {B : MixedDatum g} {G : UniformizingFamily B r L M}
theorem ev_fromBlocks (v : FunctionalTranscendence.Point3 G.interp) (b₁ b₂) : FunctionalTranscendence.ev v (fromBlocks b₁ 0 0 b₂) = fromBlocks (fromBlocks 0 (Siegel2.AnalyticUniformization.ev (sym (v ∘ .inl)) b₁) 0 0) 0 0
    ((1 - B.D.bracket2 B.D.y₀) * B.D.e2 (-(G.c.B *ᵥ v ∘ .inr)) * b₂ * (B.D.e2 (G.c.B *ᵥ v ∘ .inr) * B.D.bracket2 B.D.y₀)) := by
  change (1 - fromBlocks _ 0 0 _) * G.AdmissibleSubspaceSequence.map _ * _ * G.WeightControlled.map _ * fromBlocks _ 0 0 _ = _
  rw [(G.hT v).1, (G.hT v).2, one_sub_fromBlocks, one_sub_fromBlocks, fromBlocks_diag_mul, fromBlocks_diag_mul, fromBlocks_diag_mul, fromBlocks_diag_mul, mul_assoc _ (B.D.e2 _) (B.D.bracket2 _), Siegel2.AnalyticUniformization.ev,
    ← fromBlocks_toBlocks b₁]
  simp [fromBlocks_multiply, fromCols_mul_fromBlocks, fromCols_mul_fromRows]

theorem top (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (j : Gate) (en : MixedShimura2.AnalyticUniformization.LieEnvelopeDimensionCondition) (locUnif : ProjectionDimensionBound) {M' c₀} (Y : MixedShimura2.AnalyticUniformization.ThetaCoordinateChange g r M' L c₀) {m d1 d2 : Type} [Fintype m]
    [Fintype d1] [Fintype d2] {U : FunctionalTranscendence.Uniform2 G.interp (Fin Y.n ⊕ m)} {v₁} {C : FunctionalTranscendence.LocalChartModel U v₁} {α ρ} {β : ℂ → d1 ⊕ d2 → ℂ} (hP : FunctionalTranscendence.FrameReduction C α ρ β)
    (hU : ∀ v ∈ U.Ω, v ∘ .inl ∈ Y.U.Ω ∧ U.x v ∘ .inl = Y.U.x (v ∘ .inl))
    (hG : ∀ v ∈ C.W, ∃ Z, C.G v = fromBlocks (Y.C.baseForm (v ∘ .inl)) 0 0 Z) : ∃ u ∈ ball 0 ρ, ∃ l, TorsionMatrixCompatibility l (G.point2 (α u)) ∧
      (∀ᶠ t in 𝓝 u, G.point2 (α t) ∈ pairedLocus l (G.point2 (α u))) ∧ hFinMod l (G.point2 (α u)) + 1 ≤ Fintype.card d1 := by
  classical
  obtain ⟨R⟩ := FunctionalTranscendence.implicit_derivative_data_exists _ _ _ _ U _ C _ _ β hP
  obtain ⟨X⟩ := FunctionalTranscendence.ray_agreement_data_exists _ _ _ _ U _ C _ _ β hP R
  obtain ⟨u, hu, S, Γ, 𝔥, E, -, cast_val_of_dvd, cn, -, sec, hSection, lie, hLieAux, hE, hEval⟩ := FunctionalTranscendence.uniform_level_bound_holds _ _ _ _ U _ C _ _ β hP X
  obtain ⟨can, det, one, -⟩ := FunctionalTranscendence.connection_formula_statement _ _ _ _ U _ C _ _ β X
  have hMaps := X.arithmetic_action_preserves_curve.maps hu
  choose! Z hDataZ using hG
  have off : ∀ i k, (∀ A A', fromBlocks A 0 0 A' i k = (0 : ℂ)) → ∀ w ∈ X.D, X.hgZero2 w i k = 0 := fun i k e =>
    (FunctionalTranscendence.theta_height_parallelogram _).1 _ _ β u X.arithmetic_action_preserves_curve.isOpenDomain X.arithmetic_action_preserves_curve.conv.isPreconnected (X.coeff_mem6 i k) ⟨X.Q.P (.inr (i, k)), fun z => X.Q.ne
      (zero_dvd_iff.1 (by simpa [z] using X.Q.lc (.inr (i, k)))), fun w hw => (X.frameEquations w hw).2 (.inr (i, k))⟩ (X.arithmetic_action_preserves_curve.ind u hu)
      (mem_of_superset (X.arithmetic_action_preserves_curve.isOpen.mem_nhds hu) fun t ht => ⟨X.arithmetic_action_preserves_curve.maps ht, by
        rw [(X.val t ht).2.2, hDataZ _ (hP.mem (X.sub ht)), e]⟩)
  have gb : ∀ w ∈ X.D, X.hgZero2 w = fromBlocks (X.hgZero2 w).toBlocks₁₁ 0 0 (X.hgZero2 w).toBlocks₂₂ := fun w hw => by
    ext (i | i) (k | k)
    exacts [rfl, off _ _ (fun _ _ => rfl) w hw, off _ _ (fun _ _ => rfl) w hw, rfl]
  set c₁ := fun w => 1 * (X.hgZero2 w).toBlocks₁₁ * (Y.C.baseForm (X.s w ∘ .inl))⁻¹
  set c₂ := fun w => (X.hgZero2 w).toBlocks₂₂ * (Z (X.s w))⁻¹
  have hBlockDiag : ∀ w ∈ X.D, X.c w = fromBlocks (c₁ w) 0 0 (c₂ w) := fun w hw => by
    have m := (X.mem_props w hw).1
    rw [FunctionalTranscendence.GaussianRayAgreement.c, hDataZ _ m, inv_fromBlocks_diag (hDataZ _ m ▸ (det_smul _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (inv_ne_zero (C.ne _ m).1))
      (C.ne _ m).2)), gb w hw, fromBlocks_diag_mul, ← one_mul (toBlocks₁₁ _)]
  have hBlockVec : ∀ w ∈ X.D, ∀ i, logDeriv2 X.c i w = blockDiagonalMap2 (logDeriv2 c₁ i w, logDeriv2 c₂ i w) := fun w hw i => by
    rw [logDeriv2, matrixDeriv_congr_eventually (mem_of_superset (X.arithmetic_action_preserves_curve.isOpenDomain.mem_nhds hw) hBlockDiag), deriv_fromBlocks, hBlockDiag w hw, inv_fromBlocks_diag (hBlockDiag w hw ▸ det w hw), fromBlocks_diag_mul]
    rfl
  obtain ⟨𝔨, rfl, k2⟩ : ∃ 𝔨, 𝔥 = Submodule.map blockDiagonalMap2 𝔨 ∧ Submodule.span ℂ (Set.range fun i => logDeriv2 c₁ i (β u)) = 𝔨.map (.fst ℂ _ _) :=
    ⟨Submodule.span ℂ (Set.range fun i => (logDeriv2 c₁ i (β u), logDeriv2 c₂ i (β u))), by
      simp only [hSection, hBlockVec _ hMaps, Submodule.map_span, ← Set.range_comp]; exact ⟨rfl, rfl⟩⟩
  have hLower8 : ∀ b, blockDiagonalMap2 b ∈ 𝔨.map blockDiagonalMap2 → b.1 ∈ 𝔨.map (.fst ℂ _ _) := fun b ⟨b', h1, h2⟩ => ⟨b', h1, (fromBlocks_inj.1 h2).1⟩
  obtain ⟨S₁, Γ₁, 𝔩, 𝔫, -, mon, hMonAux, md₁⟩ := en g r _ _ Y.U _ Y.C ⟨fun i => X.Q.P (Sum.map .inl (Prod.map .inl .inl) i), X.Q.h, X.Q.ne,
    fun _ => X.Q.lc _, fun _ => X.Q.sep _⟩ X.D (β u) (fun w => X.s w ∘ .inl) (fun w => (X.hgZero2 w).toBlocks₁₁) 1 Y.mu Y.full
    ⟨⟨X.arithmetic_action_preserves_curve.isOpenDomain, X.arithmetic_action_preserves_curve.conv, hMaps⟩, ⟨fun w hw => (analyticAt_comp_right _ _).comp (X.analytic3 w hw), fun i k => X.coeff_mem6 _ _⟩, fun w hw =>
      ⟨⟨(X.frameEquations w hw).1, (hU _ (C.sub (X.mem_props w hw).1)).1, fun i => by
        have := (X.frameEquations w hw).2 (Sum.map .inl (Prod.map .inl .inl) i)
        rw [← (FunctionalTranscendence.transverse_derivatives _ _ _ _ U _ C _ _ β hP X w hw).1] at this
        rw [← (hU _ (C.sub (X.mem_props w hw).1)).2]
        cases i <;> exact this⟩, left_ne_zero_of_mul ((det_fromBlocks_zero₂₁ _ _ _).symm.trans_ne (gb w hw ▸ (X.mem_props w hw).2.1))⟩, by
      rw [one_mul, (X.val u hu).2.2, hDataZ _ (hP.mem (X.sub hu)), X.extensionCandidates u hu]; rfl⟩
    (holds_at_basepoint X.arithmetic_action_preserves_curve (fun i k => (can (.inl i) (.inl k)).congr X.arithmetic_action_preserves_curve.isOpenDomain fun w hw => congrFun (congrFun (hBlockDiag w hw) (.inl i)) (.inl k))
      (fun t ht => (fromBlocks_inj.1 ((hBlockDiag _ (X.arithmetic_action_preserves_curve.maps ht)).symm.trans ((one t ht).trans fromBlocks_one.symm))).1) hu)
    (k2 ▸ by
      rintro _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩
      refine hLower8 (b * b' - b' * b) ?_
      rw [map_sub, show blockDiagonalMap2 (b * b') = blockDiagonalMap2 b * blockDiagonalMap2 b' from (fromBlocks_diag_mul _ _ _ _).symm,
        show blockDiagonalMap2 (b' * b) = blockDiagonalMap2 b' * blockDiagonalMap2 b from (fromBlocks_diag_mul _ _ _ _).symm]
      exact lie _ ⟨b, hb, rfl⟩ _ ⟨b', hb', rfl⟩) fun w hw i => k2.ge (hLower8 _ (hBlockVec w hw i ▸ (sec w hw).2 i))
  obtain ⟨V, v1, v2⟩ := exists_lie_subspace_of_family a x j G cast_val_of_dvd cn lie hLieAux fun _ ⟨b, _, e⟩ => ⟨_, _, e.symm⟩
  have s1 : ∀ t ∈ X.Δ, (G.point2 (α t)).1 ∈ (fun p => sym p.2.1) '' S₁ := fun t ht =>
    ⟨_, hMonAux _ (X.arithmetic_action_preserves_curve.maps ht), congrArg (fun v => sym (v ∘ Sum.inl)) (X.extensionCandidates t ht)⟩
  obtain ⟨n1, hNormOne9, -⟩ := mon.left_combined_of_linear_input _ (s1 u hu)
  obtain ⟨hBoundU, hPeriod2⟩ := v1 _ (sec _ hMaps).1
  simp only [X.extensionCandidates u hu] at hBoundU hPeriod2 md₁
  let ι : Vec2 B.D.n ℚ →ₗ[ℚ] Vec2 B.E.n ℚ := LinearMap.funLeft ℚ ℚ B.e.symm ∘ₗ (LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ).symm.toLinearMap ∘ₗ .inr _ _ _
  obtain ⟨p1, p2⟩ := locUnif g r B (𝔩, V) _ (V.comap ι) ⟨n1, hBoundU⟩ fun _ => Iff.rfl
  obtain ⟨k, hTwoPowLe, hResidueMem, hQuinticRel⟩ := (x.minLie _ _ _).1 p1
  have hPart := ((x.energyBounds _ _ _ p1).2.1 k hResidueMem.1 hQuinticRel.ge).1
  refine ⟨u, X.sub hu, (𝔩, V), ⟨n1, hBoundU⟩, mem_of_superset (X.arithmetic_action_preserves_curve.isOpen.mem_nhds hu) fun t ht =>
    ⟨hNormOne9 (s1 t ht), X.extensionCandidates t ht ▸ hPeriod2 _ (sec _ (X.arithmetic_action_preserves_curve.maps ht)).1⟩, ?_⟩
  let π : FunctionalTranscendence.MatrixFamily G.interp ℂ →ₗ[ℂ] CoordinateFamily (g + r) := ⟨⟨fun b => b.toBlocks₁₁.toBlocks₁₂, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have q0 := survives π (blockDiagonalMap2 ∘ₗ .inr ℂ _ _) (fun _ _ e => (fromBlocks_inj.1 e).2.2.2) (fun _ => rfl) E
  have hMapProp := md₁ (E.map π) fun _ h => (k2.le h).elim fun b hb => ⟨_, hEval _ ⟨b, hb.1, rfl⟩, hb.2 ▸ congrArg π (ev_fromBlocks _ b.1 b.2)⟩
  obtain ⟨preimage2, y2⟩ := G.c.bij.1 _ (U.boundary_condition_of_approx 1 (one_mem _) _ (C.sub (hP.mem (X.sub hu)))).2
  obtain ⟨a1, -, -, -, -, -, a2⟩ := x.hc _ B.D.L _ B.D.mem
  obtain ⟨b, hScaledLe, hTagCapacity⟩ := a1.surjOn preimage2
  obtain ⟨hCardLe, hCostLe⟩ := (x.coe B.D _ (mem_connectedComponentIn B.D.mem)).2.2 b hScaledLe
  have hBijProp := (G.c.bij.2 _ preimage2).2.2
  rw [hTagCapacity] at hCardLe hCostLe
  rw [y2, hCardLe] at hBijProp
  have hComapProp := FunctionalTranscendence.RationalSubspaceAndMatrixCast.le_finrank_of_ad_injective B.D k (G.point2 (α u)).2 _ _ (E.comap (blockDiagonalMap2 ∘ₗ .inr ℂ _ _)) (fun z hz => by
    have := hEval _ (v2 k ((x.minLie _ _ _).2 hResidueMem).2.1 hTwoPowLe z hz)
    rwa [ev_fromBlocks, Siegel2.AnalyticUniformization.ev, Matrix.mul_zero, Matrix.zero_mul, fromBlocks_zero] at this) fun z hz h0 =>
      FunctionalTranscendence.RationalSubspaceAndMatrixCast.eq_zero_of_ad_compression_eq_zero B.D (hBijProp ▸ (a2 b hScaledLe).1.2) (hBijProp ▸ hCostLe) (FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.e2_neg_mul_self B.D.mem (by
        rw [← G.c.op.2.2.2.2, ← mulVec_mulVec]; exact FunctionalTranscendence.HasBoundedAnnihilatingPolynomial.adjoint_holoProj_eigen B.D.mem _)) hz ((mul_assoc _ _ _).trans h0)
  exact (Nat.succ_le_succ (p2.trans ((add_le_add hMapProp (hPart.trans hComapProp)).trans q0))).trans hE

theorem curve_transcendence_bound (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (j : Gate) (atlas : MixedShimura2.AnalyticUniformization.FiniteChartCover2) (en : MixedShimura2.AnalyticUniformization.LieEnvelopeDimensionCondition) (l1 : SpecialSubvarietyAxioms) (exists_singleton_norm_lower_bound : AnalyticCountableUnionCriterion) (locUnif : ProjectionDimensionBound) (product_chart_input : LocalChartFamilyExists) : CurveTranscendenceBound := by
  classical
  intro g
  obtain ⟨M₀, hMBound, hSubgroup⟩ := atlas g
  refine ⟨M₀, hMBound, fun M hM hd h3 r B κ _ θ 𝒯 hB z c₀ ⟨⟨hLeft, m₁⟩, hRight, m₂, t₁, ht₁, ne⟩ h0 => ?_⟩
  obtain ⟨L, -, -, 𝒞, -, cast_val_of_dvd⟩ := hSubgroup M hM hd r c₀.1
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hSymLeftInv : ∀ t ∈ ball (0 : ℂ) 1, sym (upperTriangularCoords (z t).1) = (z t).1 := fun t ht => Siegel2.AnalyticUniformization.sym_unsym_of_transpose_eq (m₁ t ht).1
  obtain ⟨Y, -, hY⟩ := cast_val_of_dvd (upperTriangularCoords (z 0).1) ((congrArg (· ∈ MixedShimura2.siegelBlockMatrices g r) (hSymLeftInv 0 hz)).mpr (m₁ 0 hz))
    ((hSymLeftInv 0 hz).symm ▸ left_ne_zero_of_mul (h0 0 hz))
  obtain ⟨G, U, v₁, C, e₁, -, -, -, hU, f₂, f₁, hG⟩ := product_chart_input g r L M M B _ Y κ θ 𝒯 c₀.2 hM h3 hB _ ⟨m₁ 0 hz, m₂ 0 hz⟩ hY
    (right_ne_zero_of_mul (h0 0 hz))
  have hChartInv := fun t ht => G.c.bij.2 _ (m₂ t ht)
  let α : ℂ → FunctionalTranscendence.Point3 G.interp := fun t => Sum.elim (upperTriangularCoords (z t).1) (G.c.cd (z t).2)
  have pa : ∀ t ∈ ball (0 : ℂ) 1, G.point2 (α t) = z t := fun t ht => Prod.ext (hSymLeftInv t ht) (hChartInv t ht).2.1
  obtain rfl : v₁ = α 0 := (Sum.elim_comp_inl_inr v₁).symm.trans (congrArg₂ Sum.elim
    ((Siegel2.AnalyticUniformization.unsym_sym _).symm.trans (congrArg (upperTriangularCoords ·.1) e₁))
    ((G.c.bij.1 _ (U.boundary_condition_of_approx 1 (one_mem _) _ (C.sub C.mem)).2).2.symm.trans (congrArg (G.c.cd ·.2) e₁)))
  obtain ⟨A, hA⟩ := G.c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 G.c.op.2.2.2.1)
  have lin : ∀ p, ∃ P : MvPolynomial _ ℂ, ∀ t ∈ ball (0 : ℂ) 1, α t p = MvPolynomial.eval (lexKey (z t)) P := by
    rintro (p | p)
    · exact ⟨.X (.inl p.1), fun t _ => (MvPolynomial.eval_X (f := lexKey (z t)) (Sum.inl p.1)).symm⟩
    · refine ⟨∑ i, .C (LinearMap.toMatrix' A p i) * .X (.inr i), fun t ht => (congrFun (LinearMap.congr_fun hA _) p).symm.trans ?_⟩
      simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, lexKey, Sum.elim_inr, ← (hChartInv t ht).2.2]
      exact congrFun (LinearMap.toMatrix'_mulVec A _).symm p
  have hHolZ : Siegel2.IsHolomorphicAtIdentity fun t => lexKey (z t) := fun p => p.rec hLeft hRight
  have hAnalytic2 := fun p => (hHolZ p).analyticOnNhd isOpen_ball
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht => analyticAt_pi_iff.2 fun p => (lin p).elim fun P e =>
    AnalyticOnNhd.congr isOpen_ball (fun t ht => AnalyticAt.aeval_mvPolynomial (hAnalytic2 · t ht) P) (fun t ht => (e t ht).symm) t ht
  obtain ⟨s, t, ρ, β, hP, ind⟩ := FunctionalTranscendence.normalized_evaluation_bound _ _ U α C (han 0 hz) fun h => ne ((pa _ ht₁).symm.trans ((congrArg G.point2
    (han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h ht₁)).trans e₁))
  have hBallSubRho : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 ρ := ball_subset_ball (min_le_left _ _)
  have p0 := lt_min hP.pos one_pos
  obtain ⟨u, hu, l, n1, hNormOne9, hBoundU⟩ := top a x j en locUnif Y (ρ := min ρ 1) ⟨p0, hP.analytic.mono hBallSubRho, hP.mem.mono_left hBallSubRho, hP.analyticOnNhd_of_differentiableOn.mono hBallSubRho, fun Q h =>
    (FunctionalTranscendence.theta_height_parallelogram _).2 _ β (convex_ball _ _).isPreconnected hP.analyticOnNhd_of_differentiableOn hP.ind 0 (mem_ball_self hP.pos) Q
      (mem_of_superset (ball_mem_nhds 0 p0) h), hP.ne, fun p => (hP.coordAnalytic p).imp fun _ x => ⟨x.1, fun w h => x.2 w (hBallSubRho h)⟩,
    fun p => (hP.exists_poly_eval_ne_zero p).imp fun _ x => ⟨x.1, fun w h => x.2 w (hBallSubRho h)⟩,
    fun i j => (hP.analytic_entries i j).imp fun _ x => ⟨x.1, fun w h => x.2 w (hBallSubRho h)⟩⟩ (fun v h => ⟨(hU v h).1, (hU v h).2.1⟩) hG
  replace hu := ball_subset_ball (min_le_right _ _) hu
  let ev : (Unit → ℂ) →L[ℂ] ℂ := .proj ()
  obtain ⟨_, rfl, hPeriod2⟩ := exists_singleton_norm_lower_bound g r B Unit (ev ⁻¹' ball 0 1) (fun w => z (ev w)) {pairedLocus l (G.point2 (α u))} (isOpen_ball.preimage ev.continuous)
    (((convex_ball _ _).linear_preimage (ev.restrictScalars ℝ).toLinearMap).isConnected ⟨0, hz⟩)
    (fun w hw => (AnalyticAt.pi (hAnalytic2 · _ hw)).comp (ev.analyticAt w)) (Set.image_subset_iff.2 fun w hw => ⟨m₁ _ hw, m₂ _ hw⟩)
    (Set.countable_singleton _) (fun _ e => ⟨l, _, n1, e⟩) ⟨fun _ => u, hu, ((ev.continuous.tendsto fun _ => u).eventually
      (hNormOne9.and (isOpen_ball.mem_nhds hu))).mono fun t ht => ⟨_, rfl, pa _ ht.2 ▸ ht.1⟩⟩
  obtain ⟨hAtZeroFst, k2, hLower8, -⟩ := (((l1 g r B).2 l _).2 n1).2.2.1 (z 0) (hPeriod2 ⟨0, hz, rfl⟩)
  refine ⟨l, hAtZeroFst, fun t ht => k2.ge (hPeriod2 ⟨fun _ => t, ht, rfl⟩), fun a' b ha hb => ?_⟩
  have : ∀ p, ∃ k, ∀ v ∈ U.Ω, U.x v (C.f p) = Siegel2.F.embed2 (stateAt (MixedShimura2.co M) θ) c₀ (G.point2 v) k := by
    rintro (p | p)
    · obtain ⟨k, e⟩ := Y.cf p
      refine ⟨(k, c₀.2), fun v h => ?_⟩
      rw [f₁, e]
      exact (congrFun (hU v h).2.1 _).trans (((Y.rat _ (hU v h).1).2 k).trans (mul_div_mul_right _ _ (hU v h).2.2.1).symm)
    · obtain ⟨k, e⟩ := f₂ p
      refine ⟨(c₀.1, k), fun v h => ?_⟩
      rw [e]
      exact ((hU v h).2.2.2 k).trans (mul_div_mul_left _ _ (Y.rat _ (hU v h).1).1).symm
  choose f hf using this
  have hSumElimProp : isAlgIndependentGerm 0 fun u (i : s) => Sum.elim (α u) (fun p => Siegel2.F.embed2 (stateAt (MixedShimura2.co M) θ) c₀ (z u) (f p)) i.1 := fun P hP' => by
    refine ind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    simpa only [hf _ _ (C.sub (hP.mem h2)), pa u h3] using h1
  have h1 := card_le_of_transcendence_bound s _ hSumElimProp (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _
    ((a.G.f.hScaleSum _ _ a' _ α hHolZ (fun p t ht => (analyticAt_pi_iff.1 (han t ht) p).differentiableAt.differentiableWithinAt) ha).2
      fun p => (lin p).elim fun P e => ⟨Polynomial.X - Polynomial.C P, ⟨0, hz, ((Polynomial.monic_X_sub_C _).map _).ne_zero⟩,
        fun t ht => by simp [e t ht]⟩) (by
    rintro (p | p) hp
    · exact ⟨p, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_transcendence_bound s _ hSumElimProp (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  rw [Fintype.card_coe] at hBoundU
  omega

theorem main_proof (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (j : Gate) : UniformizationFromInputs := fun atlas en _ _ _ _ l1 exists_singleton_norm_lower_bound locUnif product_chart_input _ => curve_transcendence_bound a x j atlas en l1 exists_singleton_norm_lower_bound locUnif product_chart_input
end MixedShimura3.A
