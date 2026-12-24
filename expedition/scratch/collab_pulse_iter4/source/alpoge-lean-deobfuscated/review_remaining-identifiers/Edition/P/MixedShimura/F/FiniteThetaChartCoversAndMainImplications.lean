/- Reading edition
Defines the property that nonvanishing theta coordinates are covered by finitely many
charts at some level, and records implications yielding this cover, a transcendence lower
bound and subvariety monodromy.
-/

import P.SpecialSubvarieties.L.LevelIndexedStatementFramework
import P.MixedShimura.I.InputBundlesAndMainTheorem

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ZilberPink3 (holdsAtLevel holdsForAllData)

def finiteThetaChartCover (level8 : ℕ) : Prop := ∀ g, holdsAtLevel level8 g fun M => ∀ r (c₀ : PreservesUpper g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (ThetaCoordinateChange g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ HasEqualityFactorization g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω

end MixedShimura2.AnalyticUniformization
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ZilberPink3 (holdsAtLevel holdsForAllData)

theorem finite_chart_cover_of_inputs {level8 : ℕ} :
    growthFunctionExists level8 → MixedShimura2.hBOne → isBoundedMeasurable2 → ThetaModerateGrowth → CompatibilityData → ThetaChartExistence → AdmissibleAlgebraExistence → ThetaTransformation → DetNonvanishing → InvariantDiscriminantExistence → ChartReindexing → DefiningPrimeExistence → finiteThetaChartCover level8 := by
  intro good _ blockSumEmbedding hCommonInput hExistsHodge hom_isSaturated_mono hExistsModel hLevelProps hExistsWeight hExistsDelta hExistsChart hExistsP g
  classical
  have hGood15 := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := hGood15 M hM hd
  obtain ⟨c', hcSpec, hG'⟩ := hGood15 (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have hTwoDvdM : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.grading_rep.2.1
  let up : PreservesUpper g r M → PreservesUpper g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have hCoUp : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, hHSpec, hpure⟩ := hExistsHodge g r
  let Ok : Finset (PreservesUpper g r (M * M)) × (archimedeanSum (g + r) → PreservesUpper g r M) × LayeredIndex g M × (Fin g → LayeredIndex g M) × (Fin r → LayeredIndex g M) →
      Point3 (g + r) → Prop := fun i v => (CoversThetaIndices hcSpec i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ nonvanishingLocus (siegelBlockMatrices g r) (co (M * M)) i.1 ∧ (mappedPoly M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.embed2 (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : ThetaCoordinateChange g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨hCover32, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, hUProp, hU, hDataZ⟩ := (hom_isSaturated_mono g r _ c' hcSpec hG').2 𝒰 hCover32 _ hc₀
    obtain ⟨𝓜, hMSpec, hinv, hMCond, hM'⟩ := hExistsModel g r _ c' hcSpec hG' 𝒰 hCover32 _ hc₀ U hUProp hU
    obtain ⟨hΓ, hPos22, hx⟩ := hUProp
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ nonvanishingLocus (siegelBlockMatrices g r) (co (M * M)) 𝒰 := fun v => by rw [hPos22]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.embed2 (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [ratioCoords2, Option.elim, F.embed2, hCoUp]
    have hNonzero : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v hWitness j hj =>
      hCoUp _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 hWitness).2 _ hj
    have hNeZero : ∀ v ∈ U.Ω, thetaConstantAtLevel M (tau2 (sym v)) θ ≠ 0 := fun v hWitness => co_none M _ θ ▸ hNonzero v hWitness _ hθ
    obtain ⟨P, hP⟩ := hDataZ ⟨v1, (hO _).2 hv1.1⟩
    have hMP := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have hInvTheta := hinv _ hθ
    simp only [hCoUp] at hInvTheta
    obtain ⟨wt, -, n, hn, hw⟩ := hExistsWeight g r M _ c' hcSpec hG' hM hTwoDvdM (by rw [sq]) θ y k
    obtain ⟨δ, hδ, hDeltaProp, hDeltaCond, hC⟩ := hExistsDelta _ _ U _ 𝓜 hMP (mappedPoly M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := hMSpec _ ((hH _).1 (hpure _ ((hCommonInput g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : Point3 (g + r), sym (upperTriangularCoords (tau2 (sym v))) = tau2 (sym v) := fun v =>
              sym_unsym_of_transpose_eq (by rw [tau2, transpose_submatrix, sym_transpose2])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [mappedPoly, of_apply, Fin.addCases_left, ← co_none, div_eq_mul_inv (thetaGradient _ _ _)]
            exact 𝓜.mul_mem h1 hInvTheta
          · simp only [mappedPoly, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact const_mem4 _
        · simp only [mappedPoly, of_apply, Fin.addCases_right]
          exact hMP.shiftDerivation _ (𝓜.mul_mem (hMSpec _ ((hH _).1 (hHSpec M _))) hInvTheta) _)
      (𝓜.pow_mem hInvTheta _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := wt γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v hWitness => ⟨hl v (hU.mem v hWitness) (hNeZero v hWitness), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v hWitness)
        have hSpec40 := U.boundary_condition_of_approx γ hγ v hWitness
        have h7 := hNeZero v hWitness
        simp only [co_none]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have hOk2 : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, hDeltaCond v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (hNonzero v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := hOk2 v1 ⟨⟨hCover32, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, hCProp, hCSpec, hCCond, hCAux⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, hWEq, hChartProp, hChartCond, hChartSpec, hChartCompat, hChartAux⟩ := hExistsChart _ _ U v1 C δ (hMP.hAnalytic2 δ hδ) hCSpec
      (hCf ▸ (hMP.alg δ hδ hDeltaProp).mono C.sub) fun γ hγ v hWitness => ⟨hDeltaProp γ hγ v (C.sub hWitness), (hCAux γ hγ).1 v hWitness⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => hChartCompat v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, hCSpec]; exact (hMCond δ hδ).2
    have hWEqOmega : C'.W = U'.Ω := hWEq.trans e2.symm
    obtain ⟨P', hP'⟩ := hExistsP _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.chart2 v1 C'.mem⟩ (hWEqOmega ▸ C'.exists_poly_eval_ne_zero)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.hFixes, fun v hWitness => hU.mem v (hsub hWitness), ?_,
      fun v hWitness v' hv' h => e1 ▸ hU.sep v (hsub hWitness) v' (hsub hv') (funext fun j => by rw [← hChartCompat, ← hChartCompat, h]), hcon⟩,
      ⟨⟨hWEqOmega, hChartProp.trans hCProp⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (hChartAux a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v hWitness => ⟨hNonzero v (hsub hWitness) _ hc₀, fun j => (hChartCompat v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [hChartSpec, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.tagCoordMap
      refine ⟨|K|, fun v hWitness i j => (hK v (hsub hWitness) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [hChartCond]
      exact (hCAux γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v hWitness => h.2 v (hsub hWitness)⟩
    · rw [hChartCond]
      exact (hMCond _ (hCCond i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, hCSpec]
      exact hOk2 v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v hWitness h0 => ?_⟩
  obtain ⟨𝒰, hCover32, h𝒰⟩ := exists_support_of_adapted ((blockSumEmbedding g r _ c' hcSpec hG').off _ hWitness)
  obtain ⟨f, hf⟩ := (hom_isSaturated_mono g r M c 𝒯 hG).1 c₀ v hWitness h0
  choose k hk using ((blockSumEmbedding g r M c 𝒯 hG).off _ hWitness).2
  have h2 : sym (upperTriangularCoords (tau2 (sym v))) = tau2 (sym v) := sym_unsym_of_transpose_eq hWitness.2.1
  obtain ⟨y, hy⟩ := (hLevelProps g M hM hTwoDvdM).1 (upperTriangularCoords (tau2 (sym v))) (by show sym _ ∈ siegelProof g; rw [h2]; exact hWitness.2)
  rw [h2] at hy
  have hOk2 : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨hCover32, (h𝒰 _).2 (by rwa [hCoUp]), (h𝒰 _).2 (by rw [hCoUp]; exact hk none)⟩,
      ⟨hWitness, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (hExistsWeight g r M _ c' hcSpec hG' hM hTwoDvdM (by rw [sq]) _ y _).2.1 v hWitness (co_none M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, hOk2⟩, rfl⟩, hX _ v hOk2⟩

end MixedShimura2.AnalyticUniformization
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ZilberPink3 (holdsAtLevel holdsForAllData)

theorem transcendence_lower_bound_of_inputs {level8 : ℕ} :
    hNPos4 → NormalizedEvaluationBound → ImplicitDataFromFrame → SectionDataFromImplicit → SectionDataProperties → BlockDerivativeFormula → Siegel2.AnalyticUniformization.hBOne → truncationTailBound → normSliceDecomposition → WeaklySpecialLatticeStatement → GermExistenceStatement → finiteThetaChartCover level8 → LieEnvelopeDimensionCondition → transcendenceLowerBound level8 := by
  intro n1 hPeriod hAnalyticComparison hComparisonAux hSmallInput hSmall hExistsPoint hFrame hFrameBound hJointInput germ atlas fin g
  classical
  have hGood15 := fun M h1 h2 => atlas g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r T c₀ ⟨hTSpec, hs⟩ ⟨t1, htSpec, hNonzero⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := hGood15 M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (upperTriangularCoords (T t)) = T t := fun t ht => sym_unsym_of_transpose_eq (hs t ht).1
  set α : ℂ → Point3 (g + r) := fun t => upperTriangularCoords (T t) with hα
  have hSymAlphaMem : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ siegelBlockMatrices g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (hTSpec p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (hSymAlphaMem 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : LocalChartModel Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : IsGaloisCompatible2 Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.pairModel_property, Y.full.projective_chart_result_of_embedding⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := hPeriod _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h htSpec
    exact hNonzero (by rw [← hsym _ htSpec, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := hAnalyticComparison _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := hComparisonAux _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, hSmallProp, hSmallCond, hSmallAux, hRestrict⟩ := hSmall _ _ s t Y.U _ C α ρ a X
  have hSpec40 := hSmallInput _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨uPt, hu2, hsum, huSpec, hmem⟩ := hExistsPoint _ _ X.c a X.Δ X.D X.arithmetic_action_preserves_curve hcan hSmallProp hSmallCond hSmallAux
  have hw0 : a uPt ∈ X.D := X.arithmetic_action_preserves_curve.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a uPt), w ∈ X.D := X.arithmetic_action_preserves_curve.isOpenDomain.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 uPt, u ∈ X.Δ := X.arithmetic_action_preserves_curve.isOpen.mem_nhds hu2
  have hG : C.G = C.baseForm := funext fun v => by simp [LocalChartModel.G, hF.all.2]
  have hc : (fun w => 1 * X.hgZero2 w * (C.baseForm (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : matrixAnalyticOn ℂ X.hgZero2 {a uPt} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.coeff_mem6 i j _ hw0
  have hWitness : ∀ i : t, ev (sym (α uPt)) (logDeriv2 X.c (.inr i) (a uPt)) = 0 := fun i => by
    have hz := (hSpec40 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [hRestrict _ hw0 _ hz.2, ← (X.val uPt hu2).1]
    exact hFrame _ _ X.hgZero2 X.σ _ _ hg0 (X.hAnalyticLeft _ hw0) (hD.mono fun w hw => (hSpec40 w hw).2.1) (X.mem_props _ hw0).2.1 hz.1
  obtain ⟨E, hE, hESpec⟩ := hFrameBound _ s t (sym (α uPt)) (fun i => logDeriv2 X.c i (a uPt))
    (fun i => deriv (fun t => a t i) uPt) hWitness hsum (X.sigma_equivariant uPt hu2)
  have hdn : IsLocallyConstantAlongKernel X.c (a uPt) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ hSpec
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have hTendsto := (X.arithmetic_action_preserves_curve.hAnalytic2 uPt hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 uPt, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, hTendsto.eventually hSpec, hTendsto.eventually hψ.eventually_analyticAt] with u hu hk hImageUnit
      have hau := (X.arithmetic_action_preserves_curve.hAnalytic2 u hu).differentiableAt
      refine ⟨hImageUnit.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u hImageUnit.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← matrixFderiv_comp (fun i j => (hcan i j _ (X.arithmetic_action_preserves_curve.maps hu)).differentiableAt) hau,
        matrixDeriv_congr_eventually (Filter.mem_of_superset (X.arithmetic_action_preserves_curve.isOpen.mem_nhds hu) hSmallCond), matrixDeriv_const]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 uPt, ψ (a u) - ψ (a uPt) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a uPt) ε) (fun w => ψ w - ψ (a uPt)) a uPt isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a uPt)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [polyEvalAt, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.arithmetic_action_preserves_curve.ind uPt hu2) ((hTendsto.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have hFin := fin g r _ _ Y.U _ C X.Q X.D (a uPt) X.s X.hgZero2 1 Y.mu hF
    ⟨⟨X.arithmetic_action_preserves_curve.isOpenDomain, X.arithmetic_action_preserves_curve.conv, hw0⟩, ⟨X.analytic3, X.coeff_mem6⟩, fun w hw => ⟨⟨(X.frameEquations w hw).1, C.sub (X.mem_props w hw).1, fun j => by
      have := (X.frameEquations w hw).2 j
      rw [← (hSpec40 w hw).1] at this
      exact this⟩, (X.mem_props w hw).2.1⟩, by rw [Matrix.one_mul, X.extensionCandidates uPt hu2, ← hG]; exact (X.val uPt hu2).2.2⟩
  simp only [hc] at hFin
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, hNProp, hNAux⟩ := hFin hdn huSpec hmem
  rw [X.extensionCandidates uPt hu2] at hNAux
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : ParameterFiberPair (g + r) (s ⊕ t) (hNLeMul3 (g + r) × hNLeMul3 (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, hNProp _ (X.arithmetic_action_preserves_curve.maps hu), congrArg sym (X.extensionCandidates u hu)⟩
  obtain ⟨subSet, hsub, -⟩ := hn.left_combined_of_linear_input _ (hB uPt hu2)
  have g1 := (germ g r 𝔩 (sym (α uPt))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.analytic
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) uPt (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α uPt))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han hSymAlphaMem 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨hJointProp, hJointCond, hJointAux⟩ := (hJointInput g r 𝔩 _ subSet).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at hJointProp hJointCond hJointAux
  refine ⟨𝔩, hJointProp, fun u hu => by rw [hJointCond, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have hPolyProp : isAlgIndependentGerm 0 fun u (i : s) => Sum.elim (α u) (fun p => F.embed2 (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.embed2 (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := card_le_of_transcendence_bound s _ hPolyProp (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_of_transcendence_bound s _ hPolyProp (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := hNAux E hESpec
  rw [Fintype.card_coe] at hE
  omega

end MixedShimura2.AnalyticUniformization
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ZilberPink3 (holdsAtLevel holdsForAllData)

theorem subvariety_monodromy_of_inputs {level8 : ℕ} :
    growthFunctionExists level8 → MumfordTateAlgebraStatement → isBoundedMeasurable2 → uniformThetaSelfBound → ActionCocycleIdentities → ThetaRatioClosureStatement → ThetaChartExistence → TranscendenceStatement → ConnectedPrimeLocusLift → MinimalLieDataExists → MinimalLieAlgebraLeast → subvarietyMonodromy level8 := by
  intro good hCoreInput blockSumEmbedding cl hAuxInput hWeight hom_isSaturated_mono root hExistsCover hConnectedCover least g
  have hGood15 := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r W hW => ?_
  obtain ⟨c, 𝒯, hG⟩ := hGood15 M hM hd
  have hB := blockSumEmbedding g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ siegelBlockMatrices g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, hTMemW⟩ := hW.2.1
  obtain ⟨𝒰, hCover32, h𝒰⟩ := exists_support_of_adapted (hB.off T1 (hWs _ hTMemW))
  obtain ⟨c₀, hc₀⟩ := hCover32.2 none
  obtain ⟨U, ⟨hΓ, hPos22, hx⟩, hU, -⟩ := (hom_isSaturated_mono g r M c 𝒯 hG).2 𝒰 hCover32 _ hc₀
  obtain ⟨hhom, hprime⟩ := hWeight _ _ (siegelBlockMatrices g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, hpSpec⟩ := (hCoreInput g r).2.1
  obtain ⟨P, hP, hDataZ, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (hpSpec T1 (hWs _ hTMemW)).1).2.2.2 x (adapted_of_nonvanishing_product hCover32 hx0)
    rw [(hpSpec T1 (hWs _ hTMemW)).2.1] at this
    exact this hrel) W hW ⟨T1, hTMemW, hWs _ hTMemW, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have hMemAndCoord : ∀ T ∈ nonvanishingLocus (siegelBlockMatrices g r) (co M) 𝒰, upperTriangularCoords T ∈ U.Ω ∧ U.x (upperTriangularCoords T) = ratioCoords2 (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [hPos22, hx, Set.mem_preimage]
    simp only [sym_unsym_of_transpose_eq h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, hCoverSpec⟩ := hExistsCover _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := hDataZ hz
    exact ⟨_, (hMemAndCoord T hT).1, (hMemAndCoord T hT).2⟩
  have hMemOmega : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ nonvanishingLocus (siegelBlockMatrices g r) (co M) 𝒰 := fun p hp => by
    have := hMemOmega p hp
    rwa [hPos22] at this
  have hxp : ∀ v, U.x v = ratioCoords2 (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := hConnectedCover g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.hFixes γ (hle hγ)).1,
    fun p hp => hU.mem _ (hMemOmega p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, hPhiSpec⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at hPhiSpec
  have hSymMemW : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.left_combined_of_linear_input T hT).1, (hn.left_combined_of_linear_input T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hSymMemW p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, hSymMemW p hp, (hPhiSpec _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (hPhiSpec _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := hCoverSpec _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (hMemOmega p hp) _ (hMemAndCoord T h3).1 (hpx.trans (hMemAndCoord T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((hAuxInput _ _).2 γ (U.boundary_condition_of_approx γ hγ _ (hMemOmega p hp))).2.1, ← hh, sym_unsym_of_transpose_eq (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.exists_stabilize_of_monotone _ (h1 j)).2.1⟩, h2⟩

end MixedShimura2.AnalyticUniformization
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ZilberPink3 (holdsAtLevel holdsForAllData)

theorem lower_bound_and_monodromy {level8 : ℕ} (r : JetIndex) (e : Ext) (go : growthFunctionExists level8) : transcendenceLowerBound level8 ∧ subvarietyMonodromy level8 :=
  have hQMain : AnalyticityAndNormalSums := r.hQMain
  have hCMStatement : ThetaRatioClosureStatement := r.hCMStatement
  have hLink2 : CompatibilityData := r.hLink2 e.hJLeCube e.hOptimal
  have hPFirst : NonvanishingLocusConnected := r.hPFirst
  have hDerived8 : ThetaChartExistence := r.hDerived8 e.hL2 e.hOptimalInput e.hSymmetricInput e.hMFourth e.hMatrixInput e.hDim3 e.hMLeB2 e.hDepth8 hPFirst hCMStatement hLink2
  have hRootOfPow : TranscendenceStatement := r.hRootOfPow
  have hPAux4 : FiniteLiftFamily := r.hPAux4 e.hDim3 e.hDimAux2
  have hProjEmbed : RationalImageAndCanonicalHeightBound := r.hProjEmbed e.hEmbedInput
  have hPEmbedStep : InvariantFunctionDescends := r.hPEmbedStep e.hDim3 e.hEmbedInput hPAux4 hProjEmbed
  have hPHeight : AlgebraicDependenceStatement2 := r.hPHeight e.hPartitionAux4 e.exists_polynomial_family e.exists_analytic_local_inverse e.hStepInput3 e.hInput28 e.binaryField e.hPart6 hRootOfPow hPEmbedStep
  have hPReduction : LocalizedChartExtension := r.hPReduction
  have hPCount : DefiningPrimeExistence := r.hPCount e.hMonomialLiftAux e.exists_analytic_local_inverse e.binaryField
  have hStep : ClosedZeroLocusOfGrowthBound := reduction_via_analytic_algebra e.hMLeB2 e.hNPos7 hQMain hCMStatement hLink2 hDerived8 hPHeight hPReduction hPCount
  have hRStep3 : GrowthDataFromUniform := r.hRStep3 e.hUnitNondegenerate e.hNorm9
  have hRBound11 : GermExistenceStatement := r.hRBound11 e.hJLeCube e.hDPos3 e.hMFourth hRStep3
  have hRJoint : ThetaInverseGrowth := r.hRJoint e.hJointInput3 e.hJ2 e.hDim3
  have hJoinStep : LiftGrowthBound := r.hJoinStep e.hJ1 e.hJ2 e.hJLeCube e.hBlockInput
  have hRSymm : BoundedGrowthProperty := r.hRSymm e.hSymmetricInput hJoinStep
  have hCombined4 : AdmissibleAlgebraExistence := r.hCombined4 e.hOptimal hPFirst hLink2 hRJoint hRSymm hPHeight
  have hFinalStep : ThetaTransformation := r.hFinalStep e.hScaledBasis e.hStepOne e.hStepTwo e.hStepThree
  have hStage7 : DetNonvanishing := r.hStage7 e.hL2 e.hOptimalInput e.hSymmetricInput e.hDim3 e.hCountInput e.hOptimal e.hMLeB2 hLink2 hFinalStep
  have hAux : InvariantDiscriminantExistence := frame_existence_consequence e.hDim3 e.hCountInput e.hNPos7
  have hPDisc : ChartReindexing := r.hPDisc e.hNPos7 hPReduction
  have hGoStep := finite_chart_cover_of_inputs go e.hOptimal e.hMLeB2 e.hAnalyticInput7 hLink2 hDerived8 hCombined4 hFinalStep hStage7 hAux hPDisc hPCount
  have hEntropyBase2 : LinearFiberChangeCondition := r.hEntropyBase2
  have hUniform13 : StandardRepresentations := r.hUniform13 e.hUnitNondegenerate e.hJ1 e.hJLeCube e.hLambdaPowLeJ
  have hHT : uniformHeightOrSubspace := r.hHT e.hJLeCube
  have hHeightTail : PeriodDifferenceInMonodromySpan := r.hHeightTail hUniform13 hHT e.cliffordSums
  have hHeightMain : ApproximationRationality := r.hHeightMain e.hHeightInput4 hUniform13 hHT e.hHeightAux10 hHeightTail
  have hDiscBound : MonodromyNormalizesLieAlgebra := r.hDiscBound e.hJ1 e.hJLeCube e.hA1Bound e.hGradient e.hModelAux4
  have hRBase : ThetaSubgroupExists := r.hRBase
  have hRDerived : CoordinateModelExists := r.hRDerived e.hL2 e.hOptimalInput e.hSymmetricInput e.hDim3 hJoinStep hRStep3 hRBase
  have hDZeroBase : boundedFrameRescaling := r.hDZeroBase hUniform13 hHT
  have hLimitInput2 : mainStatement := r.hLimitInput2 e.hDPos3
  have hTripleNormLimit : tripleNormLimit := r.hTripleNormLimit e.hUnitNondegenerate e.hNorm9 e.hJLeCube e.hKInput2 e.cliffordSums hLimitInput2
  have hSmallHeight : MonodromyHasMeans := r.hSmallHeight hHT hDZeroBase hTripleNormLimit
  have hAnalytic23 : BoundedDescendedSections := r.hAnalytic23
  have hOrbitBase2 : CoboundaryModuloSubmodule := r.hOrbitBase2
  have hJAux8 : ShiftExistsStatement := r.hJAux8 e.hJ1 hJoinStep
  have hPGrading : SubharmonicConstancy2 := r.hPGrading e.recursiveBound2 e.hDPos3 e.hK2 hPAux4
  have hStep52 : LocalPosDefDerivativeProperty := r.hStep52 e.hUnitNondegenerate
  have hHeightAux7 : InvariantSelfAdjointProjection := r.hHeightAux7 hUniform13 hHT hTripleNormLimit
  have hHeightStep : InvariantCenterExists := r.hHeightStep e.hUnitNondegenerate e.hJ1 e.hJLeCube e.hLambdaPowLeJ hPGrading hStep52 hLimitInput2 hHeightAux7
  have hCore12 : TorsionPoints2 := r.hCore12
  have hD0 : CoordinateAlgebraTraceOrthogonality := r.hD0 hCore12 hSmallHeight hOrbitBase2 hJAux8 hHeightStep
  have hAuxBase : DifferenceSpanStable := r.hAuxBase hLimitInput2 hHeightMain
  have hOneLeW4 : hWLe3 := r.hOneLeW4 hSmallHeight hAnalytic23 hOrbitBase2 hJAux8 hHeightStep hD0 hAuxBase
  have hBlockBase : HarmonicRealPartSublinear := r.hBlockBase e.hBlockInput
  have hHeightCombine : InvariantFunctionalBound := r.hHeightCombine e.hJ1 hHeightMain hHeightAux7
  have hAckSourceAux : HolomorphicImpliesContDiffOne := r.hAckSourceAux e.hUnitNondegenerate e.hJ1 e.hJLeCube hJoinStep hPGrading hBlockBase hLimitInput2 hHeightMain hHeightCombine
  have hPowDiv3 : hPowDiv2 := r.hPowDiv3 hSmallHeight hHeightMain hAnalytic23 hJAux8 hAckSourceAux
  have hConstBase : FreezeCoefficientsInModule := r.hConstBase hCore12
  have hConstStep : BoundedDegreeAlgebraicRelations := r.hConstStep hCore12 hConstBase
  have hConstMain : ModPSpanWitness := r.hConstMain e.hML2 e.hOptimalInput hCore12 hConstStep
  have hLStep : MinimalLieDataExists := minimal_lie_data_proof e.hL2 e.lieTransport e.hML2 e.hOptimalInput e.hSymmetricInput e.hMFourth e.subvar e.subvarSpec e.hDim3 e.hModelInput3 e.hModelAux4 hHeightMain hDiscBound hRDerived hOneLeW4 hPowDiv3 hConstMain
  have hDerivedBound : CommutationCriterion := r.hDerivedBound e.hL2 e.hEnergy4 e.lieTransport e.hDerivedInput e.hOptimalInput e.hSymmetricInput
  have hEmbedBound : ConstantParametersFromGrowth := r.hEmbedBound e.hUnitNondegenerate e.hNPos7 e.hDPos3 hPEmbedStep
  have hCubeBound5 : CompatibleFromConstantParams := r.hCubeBound5 e.estimates4 e.polyBounds e.hOptimalInput
  have hStepBound6 : LogDerivativesAreUpper := r.hStepBound6 e.hUnitNondegenerate e.hNorm9 e.hML2
  have hLogLower9 : BoundedSymplecticDiagonalization := r.hLogLower9 e.hOneLeL4 e.polyBounds
  have hCubeLog : CommutingPartExists := r.hCubeLog e.estimates4 e.polyBounds
  have hFourthBound2 : QualitativeReduction := r.hFourthBound2 e.hML2 e.hMFourth e.subvarSpec hLogLower9 hCubeLog
  have hRootBound4 : uniformFromCore := r.hRootBound4 e.hML2 e.hOptimalInput e.hMFourth e.subvar hFourthBound2
  have hMidStep : LieEnvelopeDimensionCondition := lie_envelope_reduction e.hUnitNondegenerate e.hStepInput3 e.hStepAux20 e.hBLower2 e.hFinalInput3 hEntropyBase2 hRootOfPow hLStep hDerivedBound hEmbedBound hCubeBound5 hStepBound6 hRootBound4
  have hNStep := transcendence_lower_bound_of_inputs e.hN1 e.hInput29 e.hPowInput e.hPowAux2_2 e.hPowAux3_2 e.hGrowth32 e.hPowStep e.hAux40 e.hExtra4 e.hPartitionInput hRBound11 hGoStep hMidStep
  have hTailStep : ConnectedPrimeLocusLift := prime_locus_lift_reduction e.hPartitionAux4 e.exists_polynomial_family e.hStepInput3 e.hStepAux20 e.hDPos3 e.hInput28 e.hPart6 e.hFinal25
  have hSymmBound : MinimalLieAlgebraLeast := r.hSymmBound e.hL2 e.estimates4 e.lieTransport e.hML2 e.hOptimalInput e.hMFourth e.subvar e.subvarSpec
  have hGoFinal := subvariety_monodromy_of_inputs go e.hMatrixInput e.hMLeB2 e.hDepth8 e.hDim3 hCMStatement hDerived8 hRootOfPow hTailStep hLStep hSymmBound
  ⟨hNStep, hGoFinal⟩

end MixedShimura2.AnalyticUniformization
end
end
