/- Reading edition
Shows ratio coordinates and nonvanishing of chosen theta products are preserved under the
given relation between theta vectors, and assembles a chart-level implication from many
inputs.
-/

import Mathlib
import P.MixedShimura.E.ExponentialGrowthClosureAndAdmissibility
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace MixedShimura2.AnalyticUniformization
open Matrix Complex Filter Topology Metric Siegel2 Siegel2.AnalyticUniformization
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem ratio_coords_invariant_of_relation {A κ : Type} {θ : A → κ → ℂ} (c₀ : κ) (𝒰 : Finset κ) {T T' : A} (h : NonzeroScalarProportional (θ T) (θ T')) :
    (∏ k ∈ 𝒰, θ T k ≠ 0 → ∏ k ∈ 𝒰, θ T' k ≠ 0) ∧ ratioCoords2 θ c₀ 𝒰 T' = ratioCoords2 θ c₀ 𝒰 T := by
  obtain ⟨s, hs, h⟩ := h
  have h1 : ∏ k ∈ 𝒰, θ T' k = s ^ 𝒰.card * ∏ k ∈ 𝒰, θ T k := by
    simp only [h, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const]
  refine ⟨fun h0 => h1 ▸ mul_ne_zero (pow_ne_zero _ hs) h0, funext ?_⟩
  rintro (_ | k)
  · show θ T' c₀ ^ _ / _ = θ T c₀ ^ _ / _
    rw [h1, h, Pi.smul_apply, smul_eq_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hs)]
  · show θ T' k / θ T' c₀ = θ T k / θ T c₀
    rw [h, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hs]

theorem ground_chart_assembly : ThetaChartImplication := by
  intro hRouting hAux hPackedAux complex_structure_equivariance2 hCoreInput hInput hMinWeight cl hCompat hWeight hEntrywise g r M c 𝒯 hG
  classical
  have hB := hMinWeight g r M c 𝒯 hG
  obtain ⟨hLinFirst, hLinSecond, 𝓗, hH, -, -, hLinHeight, -⟩ := hEntrywise g r
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => co M (sym v) k) (HasEqualityFactorization g r) := fun k => ((hH _).1 (hLinHeight M k)).1
  have hLift : ∀ c₀, ∀ v ∈ HasEqualityFactorization g r, co M (sym v) c₀ ≠ 0 → ∃ f : archimedeanSum (g + r) → PreservesUpper g r M,
      Function.Injective (fderiv ℂ (fun y p => F.embed2 (co M) c₀ (sym y) (f p)) v) := fun c₀ v hWitness h0 => by
    have hR : ∀ k, DifferentiableAt ℂ (fun y => F.embed2 (co M) c₀ (sym y) k) v := fun k =>
      ((hA k v hWitness).div (hA c₀ v hWitness) h0).differentiableAt
    obtain ⟨f, hf⟩ := exists_subfamily_separating
      (fun k => (fderiv ℂ (fun y => F.embed2 (co M) c₀ (sym y) k) v : Point3 (g + r) →ₗ[ℂ] ℂ)) fun z hz => by
        refine sym_injective ((hB.theta_tangent_eq_zero_of_proportional (sym v) hWitness (sym z) (fderiv ℂ (fun y => co M (sym y) c₀) v z / co M (sym v) c₀)
          (sym_transpose2 z) fun k => ?_).trans symLinear.map_zero.symm)
        have h1 := deriv_line_eq (hA k v hWitness).differentiableAt (sym z)
        have h2 : ∀ t : ℂ, sym (upperTriangularCoords (sym v + t • sym z)) = sym v + t • sym z := fun t =>
          sym_unsym_of_transpose_eq (by rw [transpose_add, transpose_smul, sym_transpose2, sym_transpose2])
        have h3 : (fun y => co M (sym y) k) =ᶠ[𝓝 v] (fun y => F.embed2 (co M) c₀ (sym y) k) * fun y => co M (sym y) c₀ :=
          ((hA c₀ v hWitness).continuousAt.eventually_ne h0).mono fun y hy => (div_mul_cancel₀ _ hy).symm
        simp only [h2, unsym_sym] at h1
        rw [h1, h3.fderiv_eq, fderiv_mul (hR k) (hA c₀ v hWitness).differentiableAt]
        have h4 : fderiv ℂ (fun y => F.embed2 (co M) c₀ (sym y) k) v z = 0 := hz k
        simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h4]
        unfold F.embed2
        ring
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => hR (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z hz => hf z fun p => congrFun hz p
  refine ⟨hLift, fun 𝒰 hUProp c₀ hc₀ => ?_⟩
  set Ω : Set (Point3 (g + r)) := sym ⁻¹' nonvanishingLocus (siegelBlockMatrices g r) (co M) 𝒰 with hPos22
  have hπ : AnalyticOnNhd ℂ (fun v => ∏ k ∈ 𝒰, co M (sym v) k) (HasEqualityFactorization g r) := ((hH _).1 (finset_prod_mem _ fun k => hLinHeight M k)).1
  have hOmegaNe : ∀ v ∈ Ω, co M (sym v) c₀ ≠ 0 := fun v hWitness => Finset.prod_ne_zero_iff.1 hWitness.2 _ hc₀
  have hden : ∀ γ ∈ degree_closure_realization g r M, ∀ v ∈ HasEqualityFactorization g r, (den γ.1 (sym v)).det ≠ 0 := fun γ hγ v hWitness => by
    obtain ⟨-, γ₀, -, -, h, -⟩ := (hAux g r).2.2.1 γ ((hB.mem γ).1 hγ).1
    rw [(hPackedAux g r).2.2.1 γ ((hB.mem γ).1 hγ).1, ← h]
    exact (((hRouting g).2.1 γ₀).2 _ hWitness.2).1
  have hst : ∀ γ ∈ degree_closure_realization g r M, ∀ v ∈ Ω, act5 γ v ∈ Ω ∧ ratioCoords2 (co M) c₀ 𝒰 (sym (act5 γ v)) = ratioCoords2 (co M) c₀ 𝒰 (sym v) := by
    intro γ hγ v hWitness
    obtain ⟨h1, h2⟩ := (hB.mem γ).1 hγ
    obtain ⟨h3, h4⟩ := ratio_coords_invariant_of_relation c₀ 𝒰 (h2 _ hWitness.1)
    rw [hPos22, Set.mem_preimage, ((hInput _ v).2 γ (hden γ hγ v hWitness.1)).2.1]
    refine ⟨⟨?_, h3 hWitness.2⟩, h4⟩
    rw [(hRouting _).1]
    exact ((complex_structure_equivariance2 g r _ hWitness.1).2.2.2 _ ((hAux g r).2.2.1 γ h1).1).1
  have hSymMem : ∀ T ∈ siegelBlockMatrices g r, upperTriangularCoords T ∈ HasEqualityFactorization g r := fun T h => by show sym _ ∈ siegelBlockMatrices g r; rwa [sym_unsym_of_transpose_eq h.1]
  refine ⟨⟨degree_closure_realization g r M, Ω, fun v => ratioCoords2 (co M) c₀ 𝒰 (sym v),
    isOpen_iff_mem_nhds.2 fun v hWitness => Filter.Eventually.and (hLinFirst.mem_nhds hWitness.1)
      ((hπ v hWitness.1).continuousAt.eventually_ne hWitness.2), fun γ hγ v hWitness => hden γ hγ v hWitness.1, hst,
    fun v hWitness => analyticAt_pi_iff.2 ?_, fun v hWitness => (hLift c₀ v hWitness.1 (hOmegaNe v hWitness)).elim fun f hf => ⟨fun p => some (f p), hf⟩,
    fun K hK => ?_⟩, ⟨rfl, rfl, rfl⟩, ⟨fun γ hγ => ⟨((hB.mem γ).1 hγ).1, ?_⟩, fun v hWitness => hWitness.1, ?_,
      fun v hWitness v' hv' h => ?_, hCompat _ _ _ hLinFirst hLinSecond hπ⟩, fun hNonempty => ?_⟩
  · rintro (_ | k)
    exacts [((hA c₀ v hWitness.1).pow _).div (hπ v hWitness.1) hWitness.2, (hA k v hWitness.1).div (hA c₀ v hWitness.1) (hOmegaNe v hWitness)]
  · obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    obtain ⟨K', hK1, hK2, hKSub⟩ := hB.proper {y ∈ closedBall 0 R | 1 ≤ R * ‖∏ k ∈ 𝒰, y k‖}
      ((isCompact_closedBall _ _).of_isClosed_subset (isClosed_closedBall.isClosed_le (by fun_prop) (by fun_prop))
        fun _ h => h.1) fun y hy => adapted_of_nonvanishing_product hUProp fun h0 => by
          have := hy.2
          rw [h0, norm_zero, mul_zero] at this
          exact absurd this (by norm_num)
    have hc : IsCompact (upperTriangularCoords '' K') := hK2.image (continuous_pi fun p => continuous_apply_apply p.1.1 p.1.2)
    have hsub : upperTriangularCoords '' K' ⊆ HasEqualityFactorization g r := by
      rintro _ ⟨T, hT, rfl⟩
      exact hSymMem T (hK1 hT)
    refine ⟨{v ∈ upperTriangularCoords '' K' | ‖co M (sym v)‖ ^ 𝒰.card ≤
      ((2 + R) ^ (𝒰.card + 1)) ^ 𝒰.card * ‖∏ k ∈ 𝒰, co M (sym v) k‖}, fun v hWitness => ⟨hsub hWitness.1, fun h0 => ?_⟩,
      hc.of_isClosed_subset (hc.isClosed.isClosed_le
        (((continuousOn_pi.2 fun k => (hA k).continuousOn.mono hsub).norm).pow _)
        (continuousOn_const.mul (hπ.continuousOn.mono hsub).norm)) fun _ h => h.1, fun v hWitness hx => ?_⟩
    · obtain ⟨j, hj⟩ := (hB.off _ (hsub hWitness.1)).2 none
      have := hWitness.2
      rw [h0, norm_zero, mul_zero] at this
      exact absurd this (not_le.2 (pow_pos (norm_pos_iff.2 fun h => hj (congrFun h _)) _))
    · have hle : ∀ j, ‖ratioCoords2 (co M) c₀ 𝒰 (sym v) j‖ ≤ R := fun j => (norm_le_pi_norm _ j).trans (hR _ hx)
      obtain ⟨γ, hγ, T, hT, h1⟩ := hKSub _ hWitness.1 (co M (sym v) c₀)⁻¹ ⟨by
        rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans (hR _ hx))]
        exact fun k => (congrArg norm (div_eq_inv_mul _ _)).symm.trans_le (hle (some k)), by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hle none) (norm_nonneg _))
        have h2 := hOmegaNe v hWitness
        have h3 := hWitness.2
        rw [← norm_mul, ← norm_one (α := ℂ)]
        congr 1
        simp only [ratioCoords2, Option.elim, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, inv_pow]
        field_simp⟩
      have h2 : act5 γ⁻¹ v = upperTriangularCoords T := by
        have h3 := (hInput _ (upperTriangularCoords T)).2 γ (hden γ hγ _ (hSymMem T (hK1 hT)))
        rw [sym_injective (v := v) (h1.trans (by rw [h3.2.1, sym_unsym_of_transpose_eq (hK1 hT).1])), ← (h3.2.2.2 γ⁻¹).2, inv_mul_cancel,
          (hInput _ _).1]
      obtain ⟨h4, h5⟩ := hst γ⁻¹ ((degree_closure_realization g r M).inv_mem hγ) v hWitness
      refine ⟨γ⁻¹, (degree_closure_realization g r M).inv_mem hγ, ⟨T, hT, h2.symm⟩, ?_⟩
      rw [norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk =>
        ((theta_norm_le_ratio_bound (X := siegelBlockMatrices g r) (θ := co M) (T := sym (act5 γ⁻¹ v)) hc₀ h4).2 k hk).trans ?_
      rw [h5]
      gcongr
      exact hR _ hx
  · have hd : ((4 : ℕ) : ℤ) ∣ ((2 * M : ℕ) : ℤ) := Int.natCast_dvd_natCast.2 (hG.grading_rep.2.1.mul_left 2)
    exact (hB.hLiftCongr γ hγ).1.imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h.2 i j)
  · obtain ⟨C, hC⟩ := hB.tagCoordMap
    refine ⟨C * (((𝒰.card + 1) * 4 ^ g : ℕ) : ℝ), fun v hWitness i j => ?_⟩
    obtain ⟨-, h2⟩ := theta_norm_le_ratio_bound (X := siegelBlockMatrices g r) (θ := co M) (T := sym v) hc₀ hWitness
    obtain ⟨T, hT, hT'⟩ := hUProp.1
    rw [mul_assoc, ← Real.log_pow]
    have hTwoLe : 2 ≤ 2 + ‖ratioCoords2 (co M) c₀ 𝒰 (sym v)‖ := le_add_of_nonneg_right (norm_nonneg _)
    refine hC _ hWitness.1 T hT _ (hTwoLe.trans (le_self_pow₀ (by linarith) (by positivity))) ?_ (fun o => ?_) i j
    · rw [pow_mul, ← hG.base.card T hT, norm_prod, ← Finset.prod_const, ← Finset.prod_const, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => h2 _ (hT' j hj)
    · obtain ⟨j, hj⟩ := hUProp.2 o
      exact (h2 _ hj).trans (mul_le_mul (pow_le_pow_right₀ (by linarith) (Nat.le_mul_of_pos_right _ (by positivity)))
        (norm_le_pi_norm (fun c => co M (sym v) (o, c)) j) (norm_nonneg _) (by positivity))
  · obtain ⟨γ, hγ, h1⟩ := hB.sep _ hWitness.1 _ hv'.1 ⟨co M (sym v') c₀ / co M (sym v) c₀,
      div_ne_zero (hOmegaNe _ hv') (hOmegaNe _ hWitness), funext fun k => by
        have h3 : co M (sym v) k / _ = co M (sym v') k / _ := congrFun h (some k)
        rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, h3, div_mul_cancel₀ _ (hOmegaNe _ hv')]⟩
    exact ⟨γ, hγ, by rw [act5, ← h1, unsym_sym]⟩
  · obtain ⟨v0, hVMem : v0 ∈ Ω⟩ := hNonempty
    obtain ⟨𝔭, -, hPCore⟩ := (hCoreInput g r).2.1
    obtain ⟨P, hP, hPWitness, hiff⟩ := (hWeight _ _ (siegelBlockMatrices g r) (co M) 𝒰 _ hc₀).2 (fun x hx0 hrel => by
      have := (cl g r M c 𝒯 hG 𝔭 _ (hPCore _ hVMem.1).1).2.2.2 x (adapted_of_nonvanishing_product hUProp hx0)
      rw [(hPCore _ hVMem.1).2.1] at this
      exact this hrel) (siegelBlockMatrices g r) ⟨⟨∅, Set.empty_subset _, by simp⟩, ⟨_, hVMem.1⟩, by
        rintro _ _ ⟨𝒴, hYMem, rfl⟩ ⟨𝒵, hZMem, rfl⟩ hU
        refine or_iff_not_imp_left.2 fun hn T' hT' => ⟨hT', fun Φ' hPhiProp => ?_⟩
        obtain ⟨T, hT, hn⟩ := Set.not_subset.1 hn
        obtain ⟨Φ, hΦ, h0⟩ : ∃ Φ ∈ 𝒴, Φ T ≠ 0 := by
          by_contra h
          exact hn ⟨hT, fun Φ hΦ => by_contra fun h1 => h ⟨Φ, hΦ, h1⟩⟩
        have han : ∀ Ψ ∈ F.coordForm (co (g := g) (r := r) M), AnalyticOnNhd ℂ (fun v => Ψ (sym v)) (HasEqualityFactorization g r) := by
          rintro _ ⟨k, Q, -, -, rfl⟩ v hWitness
          exact AnalyticAt.aeval_mvPolynomial (fun k => hA k v hWitness) Q
        have := (han Φ' (hZMem hPhiProp)).eqOn_zero_of_preconnected_of_eventuallyEq_zero hLinSecond.isPreconnected (hSymMem T hT) (by
          filter_upwards [hLinFirst.mem_nhds (hSymMem T hT), (han Φ (hYMem hΦ) _ (hSymMem T hT)).continuousAt.eventually_ne
            (by rwa [sym_unsym_of_transpose_eq hT.1])] with y h1 h2
          exact ((hU h1).resolve_left fun h3 => h2 (h3.2 Φ hΦ)).2 Φ' hPhiProp) (hSymMem T' hT')
        rw [← sym_unsym_of_transpose_eq hT'.1]
        exact this⟩ ⟨_, hVMem.1, hVMem⟩
    refine ⟨P, hP, Set.Subset.antisymm (fun z hz => ?_) ?_⟩
    · obtain ⟨T, hT, rfl⟩ := hPWitness hz
      exact ⟨upperTriangularCoords T, by show sym _ ∈ nonvanishingLocus _ _ _; rwa [sym_unsym_of_transpose_eq hT.1.1], by simp only [sym_unsym_of_transpose_eq hT.1.1]⟩
    · rintro _ ⟨v, hWitness, rfl⟩
      exact (hiff _ hWitness).2 hWitness.1

end MixedShimura2.AnalyticUniformization
