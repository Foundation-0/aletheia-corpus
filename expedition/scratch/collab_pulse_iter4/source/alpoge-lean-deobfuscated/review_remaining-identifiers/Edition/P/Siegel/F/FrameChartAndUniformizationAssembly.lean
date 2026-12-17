/- Reading edition
Proves coordinate reindexing lemmas for algebraic independence and dependence, bounds a
family count by transcendence degree, and combines these ingredients to build the frame
chart and the uniformization statement.
-/

import Mathlib
import P.Siegel.A.AlgebraicLocusUniformizationBranch
import P.Siegel.F.FinalAssemblyOfArcLieBounds
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace Siegel2.AnalyticUniformization
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem isZariskiDenseOn.comp_injective3 {E d d' : Type} {D : Set E} {a : E → d → ℂ} (h : isZariskiDenseOn D a) {φ : d' → d}
    (hφ : Function.Injective φ) : isZariskiDenseOn D fun w k => a w (φ k) := fun P hP =>
  MvPolynomial.rename_injective φ hφ (by
    rw [map_zero]
    exact h _ fun w hw => by rw [MvPolynomial.eval_rename]; exact hP w hw)

theorem isAlgebraicOver.of_comp_injective2 {E d d' : Type} {D : Set E} {a : E → d → ℂ} {f : E → ℂ} {φ : d' → d}
    (hφ : Function.Injective φ) (h : isAlgebraicOver D (fun w k => a w (φ k)) f) : isAlgebraicOver D a f := by
  obtain ⟨P, hP, h0⟩ := h
  refine ⟨P.map (MvPolynomial.rename φ).toRingHom,
    (Polynomial.map_ne_zero_iff (MvPolynomial.rename_injective φ hφ)).2 hP, fun w hw => ?_⟩
  have := h0 w hw
  unfold polyEvalAt at this ⊢
  rw [Polynomial.map_map]
  convert this using 3
  ext <;> simp

theorem frame_chart_proof : FrameChartFromInputs := by
  intro grading_rep hSum8 hBaseTerm hTermDOne hBoundOne2 hRhoInvMul hBoundTwo hMemPow hGeometricRealization hGeometricBound g M 𝒯 hL c₀ v1 hWitness h0
  obtain ⟨L₁, W, hL1Pos, hW, hWBound, hWSpec⟩ := hTermDOne g (fun i => ((c₀ i : ℕ) : ℚ) / M) v1 hWitness h0
  obtain ⟨M₀, hAtlasBound, hGood15⟩ := grading_rep g
  have hk : 0 < M₀ * L₁ := Nat.mul_pos hAtlasBound hL1Pos
  obtain ⟨upLift, hL'⟩ := hGood15 (M * (M₀ * L₁)) (Nat.mul_pos hL.1 hk) ⟨M * L₁, by ring⟩
  let up : LayeredIndex g M → LayeredIndex g (M * (M₀ * L₁)) := fun c i => ⟨c i * (M₀ * L₁), Nat.mul_lt_mul_of_pos_right (c i).2 hk⟩
  have hUpCompat : ∀ τ c, thetaConstantAtLevel (M * (M₀ * L₁)) τ (up c) = thetaConstantAtLevel M τ c := fun τ c => by
    unfold thetaConstantAtLevel
    congr 1
    funext i
    have : ((M₀ * L₁ : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
    simp only [up]
    rw [Nat.cast_mul, Nat.cast_mul M, mul_div_mul_right _ _ this]
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := id hL'
  obtain ⟨T, hT, hχ⟩ := hB.ratIndicator _ hWitness
  obtain ⟨U, hU⟩ := hRhoInvMul g _ upLift hL' (up c₀) T hT
  obtain ⟨f, hf⟩ := hBoundTwo g M 𝒯 hL c₀ v1 hWitness h0
  obtain ⟨𝓜, hM, hMSpec, hinv⟩ := hMemPow g _ upLift hL' (up c₀) T hT U hU fun p => up (f p)
  obtain ⟨n, hn, hw⟩ := hBoundOne2 g _ upLift hL'
  obtain ⟨hΓ, hOmega, hx⟩ := hU
  have hxr : ∀ v p, U.x v (some (up (f p))) = valueRatio M c₀ (sym v) (f p) := fun v p => by
    rw [hx]
    simp only [thetaCoordinates3, Option.elim, valueRatio, hUpCompat]
  have hmem : ∀ v ∈ U.Ω, v ∈ heightSubmodule g ∧ thetaConstantAtLevel M (sym v) c₀ ≠ 0 := fun v h => by
    rw [hOmega] at h
    exact ⟨h.1, hUpCompat _ _ ▸ h.2.1⟩
  have hv1 : v1 ∈ U.Ω := by
    rw [hOmega]
    exact ⟨hWitness, by rw [hUpCompat]; exact h0, hχ⟩
  simp only [hUpCompat] at hinv
  obtain ⟨X, G, hF⟩ := hGeometricRealization g _ U _ 𝓜 hM v1 hv1 (fun v => (thetaConstantAtLevel M (sym v) c₀)⁻¹ • W v)
    (fun v => (thetaConstantAtLevel M (sym v) c₀)⁻¹ ^ (2 * n)) n hn (fun i j => 𝓜.mul_mem hinv (hMSpec _ (hW i j)))
    (𝓜.pow_mem hinv _) (by rw [det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hWBound)
    (pow_ne_zero _ (inv_ne_zero h0)) (fun γ hγ => by
      have hγ' : γ ∈ diagonal_equalizer_stable g (M * (M₀ * L₁)) := hΓ ▸ hγ
      have hd : ((2 * L₁ : ℕ) : ℤ) ∣ ((2 * (M * (M₀ * L₁)) : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.2 ⟨M * M₀, by ring⟩
      obtain ⟨ε, hε, hl⟩ := hWSpec γ ((hB.hLiftCongr γ hγ').imp (fun h i j => hd.trans (h i j)) fun h i j => hd.trans (h i j))
      refine ⟨ε, hε, fun v hWitness => ?_⟩
      obtain ⟨h1, h2⟩ := hmem v hWitness
      have h3 := (hmem _ (U.exists_stabilize_of_monotone γ hγ v hWitness).1).2
      have h4 : thetaConstantAtLevel M (sym v) c₀ • W (act5 γ v) =
        (ε * thetaConstantAtLevel M (sym (act5 γ v)) c₀) • (den γ.1 (sym v) * W v) := hl v h1
      constructor
      · rw [show W (act5 γ v) = (thetaConstantAtLevel M (sym v) c₀)⁻¹ • thetaConstantAtLevel M (sym v) c₀ • W (act5 γ v) from
          (inv_smul_smul₀ h2 _).symm, h4, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
        congr 1
        field_simp
      · have h5 := hw γ hγ' _ h1 (up c₀)
        rw [hUpCompat, hUpCompat, ← ((hBaseTerm g v).2 γ (U.boundary_condition_of_approx γ hγ v hWitness)).2.1] at h5
        have hGammaPow := U.boundary_condition_of_approx γ hγ v hWitness
        rw [inv_pow, inv_pow, h5]
        field_simp)
  obtain ⟨C, hC, -⟩ := hGeometricBound g _ U _ 𝓜 hM v1 hv1 (by simpa only [hxr] using hf) X G hF
  exact ⟨_, U, C, f, fun v h => (hmem v h).1, fun v p => by rw [hC]; exact hxr v p⟩

theorem lower_left_trace_eq_pp {g : ℕ} (τ : CoordinateFamily g) : anticommutingSubmodule τ = pp (evalSup τ) := by
  unfold anticommutingSubmodule pp
  rw [add_comm]
  rfl

theorem card_le_of_transcendence_bound {ι κ : Type} (s : Finset ι) (F : ℂ → ι → ℂ) (hF : isAlgIndependentGerm 0 fun u (i : s) => F u i.1)
    (t : Finset ι) (ht : t ⊆ s) (r : ℕ) (f : ℂ → κ → ℂ) (hr : HasTranscendenceDegreeAtMost r f)
    (h : ∀ i ∈ t, ∃ k, ∀ u ∈ ball (0 : ℂ) 1, F u i = f u k) : t.card ≤ r := by
  by_contra hc
  obtain ⟨e⟩ : Nonempty (Fin (r + 1) ↪ t) := Function.Embedding.nonempty_of_card_le (by simp; omega)
  choose k hk using h
  obtain ⟨P, hP, h0⟩ := hr fun i => k _ (e i).2
  let φ : Fin (r + 1) → s := fun i => ⟨(e i).1, ht (e i).2⟩
  have hφ : Function.Injective φ := fun i j hij => e.injective (Subtype.ext (congrArg (fun x : s => x.1) hij))
  refine hP (MvPolynomial.rename_injective φ hφ ?_)
  rw [map_zero]
  refine hF _ (Filter.mem_of_superset (ball_mem_nhds 0 one_pos) fun u hu => ?_)
  have := h0 u hu
  simp only [← hk _ _ u hu] at this
  show MvPolynomial.eval _ _ = 0
  rw [MvPolynomial.eval_rename]
  exact this

theorem uniformization_proof : UniformizationFromInputs := by
  intro grading_rep hSum8 hStructure hDecomp conn analytic_arc_lie_bound g
  classical
  obtain ⟨M₀, hAtlasBound, hGood15⟩ := grading_rep g
  refine ⟨M₀, hAtlasBound, fun M hM hd τ c₀ ⟨hTau, hs, t1, hTauBound, hPowNeZero⟩ h0 => ?_⟩
  obtain ⟨𝒯, hL⟩ := hGood15 M hM hd
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (upperTriangularCoords (τ t)) = τ t := fun t ht => (hSum8 g).1 _ (hs t ht)
  have hH : ∀ t ∈ ball (0 : ℂ) 1, upperTriangularCoords (τ t) ∈ heightSubmodule g := fun t ht => by
    show sym _ ∈ siegelProof g
    rw [hsym t ht]
    exact hs t ht
  have hChartEq : ∀ t ∈ ball (0 : ℂ) 1, imagPartMatrix (upperTriangularCoords (τ t)) = hcLe2 (τ t) := fun t ht => by
    unfold imagPartMatrix
    rw [hsym t ht]
    rfl
  have han : AnalyticOnNhd ℂ (fun t => upperTriangularCoords (τ t)) (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (hTau p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨L, U, C, f, hU, hx⟩ := conn g M 𝒯 hL c₀ (upperTriangularCoords (τ 0)) (hH 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  obtain ⟨𝔫, hNPos, hLieCond, hLieSpec, s, hind, hdim⟩ := analytic_arc_lie_bound g _ U (fun t => upperTriangularCoords (τ t)) C hU (han 0 hz) (fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h hTauBound
    exact hPowNeZero (by rw [← hsym _ hTauBound, ← hsym _ hz]; exact congrArg sym this))
  have h3 := hDecomp g _ _ _ (convex_ball _ _).isPreconnected han hH 0 hz hLieCond (hStructure g 𝔫).1 hLieSpec
  refine ⟨𝔫, ⟨hs 0 hz, hNPos, fun A hA => ?_⟩, fun t ht => ⟨hs t ht, ?_⟩, fun a b ha hb => ?_⟩
  · rw [← hChartEq 0 hz]
    exact hLieCond _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  · rw [← hChartEq 0 hz, ← hChartEq t ht]
    exact (h3 t ht).2.1
  · have h1 := card_le_of_transcendence_bound s _ hind (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a _ ha (by
      rintro (p | p) hp
      · exact ⟨p.1, fun u _ => rfl⟩
      · simp at hp)
    have h2 := card_le_of_transcendence_bound s _ hind (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
      rintro (p | p) hp
      · simp at hp
      · exact ⟨f p, fun u hu => by simp only [Sum.elim_inr, hx, hsym u hu]⟩)
    have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
    have h5 : pp (imagPartMatrix (upperTriangularCoords (τ 0))) = anticommutingSubmodule (τ 0) := by rw [lower_left_trace_eq_pp, imagPartMatrix, hsym 0 hz]
    unfold hFinMod project2
    rw [← h5]
    beta_reduce at hdim
    omega

end Siegel2.AnalyticUniformization
