/- Reading edition
Combines the arithmetic family inputs with the local matrix Gram representation and field
embedding transfer to deduce a further consequence for the family, stated through
undefined predicates.
-/

import P.Varieties.C.CyclicCoverAndDeformationFramework
import P.Varieties.G.GramCurvatureAssembly

noncomputable section

open MvPolynomial Filter Topology Metric UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces2 SmoothHypersurfaces2.OperatorModel

namespace ProjectiveVarieties2.OperatorModel
open GramCurvatureAssembly

theorem gram_rep_assembly : CoverAndFamilyInputs → thetaInnerProductLocalForm → thetaBoundExists := by
  intro w tg n N d a J _ θ ha hθ
  have of := w.FormFiber
  have hg := w.C1
  have hWAuxOne := w.fieldEmbedding
  have hWAuxTwo := w.cellDecomposition
  have tg := fun k => tg n N d a J θ ha hθ k
  obtain ⟨m, 𝒢, Z, Y, ε, Γ, π, Ω, K, h⟩ := hθ
  have h := fun {k : ℕ} {U : Set (E k)} {G} (F : ProjectiveVarieties2.HolomorphicSmoothFamily n d a 0 U G) t (ht : t ∈ U) => h (G t) (by
    obtain ⟨Z', ε', p⟩ := w.holomorphicCharts n N _ d a 0 J _ _ F t ht
    obtain ⟨e, γ, -, c⟩ := F.canonical
    obtain ⟨Γ', q, -⟩ := w.hOneLeY6 n N d a e J _ Z' ε' (γ t) ha p (c t ht)
    exact ⟨Z', ε', Γ', p, q⟩)
  have pj : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties2.HolomorphicSmoothFamily n d a 0 U G → ∀ t ∈ U, IsProjectiveEmbedding d (G t) (Z (G t)) (ε (G t)) :=
    fun F t ht => (h F t ht).1
  have up := fun {k : ℕ} {U : Set (E k)} {G} (F : ProjectiveVarieties2.HolomorphicSmoothFamily n d a 0 U G) t (ht : t ∈ U) =>
    (w.flatCharts n a _ _ _ _ _ (h F t ht).2.1).2.2.2.2.1
  have key : ∀ {k : ℕ} {U : Set (E k)} {G}, ProjectiveVarieties2.HolomorphicSmoothFamily n d a 0 U G → ∀ t ∈ U, ∀ v, ∃ μ, IsDeformationClass d (G t) (isVector_sum_elim d G t v) (ε (G t)) μ ∧
      IsLocallyDbarExact (μ ∘ π (G t)) ∧ ∃ β : Fin (K (G t)).subspaceRank → Completion (K (G t)).S, (K (G t)).P.IsAdaptedBasis2 β ∧
        ‖directionalPairing d θ G t v‖ = (√((K (G t)).subspaceRank : ℝ))⁻¹ * ‖exists_bounded_bezout_coefficients (selfOpMatrix β ((K (G t)).endoAction (μ ∘ π (G t))))‖ := fun {k U G} F t ht v => by
    obtain ⟨μ, hμ⟩ := (hWAuxTwo.2 n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) t ht v).1
    obtain ⟨β, ι, f, e⟩ := (h F t ht).2.2 _ rfl
    refine ⟨μ, hμ, (up F t ht μ).1 ((hWAuxTwo.1 n N d J _ _ _ _ (pj F t ht)).2.2 μ hμ).1, β, f, ?_⟩
    rw [directionalPairing, e _ μ hμ, norm_smul, ι.norm_map, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine ⟨4 / ((n : ℝ) + 1) ^ 2, by positivity, fun k U G F v w s hs => ?_, fun k U G F y hy p v => ?_,
    fun k U G G' g F F' g1 g2 y hy v => ?_, ?_⟩
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F s hs
    exact ((continuousAt_const.mul (((hg _ n r O θ' 𝓗 H).2 s o).1 v w)).congr
      (eventually_of_mem (H.isOpen.mem_nhds o) fun t ht => (e t ht v w).symm)).continuousWithinAt
  · obtain ⟨r, O, θ', 𝓗, o, H, e⟩ := tg k U G F y hy
    have e1 : ∀ t ∈ O, pairingGramDet d θ G t = (r : ℝ)⁻¹ ^ k * gramDet fun i => exists_bounded_bezout_coefficients (θ' t (Pi.single i 1)) := fun t ht => gramDet_of_inner_scaled fun i j => e t ht _ _
    have hLineAnalytic : AnalyticAt ℂ (fun s : ℂ => y + s • v) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have e2 : deriv (fun s : ℂ => y + s • v) 0 = v := (((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y).deriv.trans (one_smul _ _)
    have hLineAtZero : y + (0 : ℂ) • v = y := by rw [zero_smul, add_zero]
    rw [e1 y o] at p
    have p1 := (mul_pos_iff.1 p).resolve_right fun u => u.1.not_ge (by positivity)
    have := hWAuxOne _ n r O θ' 𝓗 H k (fun s : ℂ => y + s • v) (fun i _ => Pi.single i 1) 0 hLineAnalytic
    simp only [e2, hLineAtZero] at this
    rw [normSq2 (e y o v v)]
    refine hasLogSupport_of_eventually_const_mul ((this o (fun _ => analyticAt_const) p1.2).2 ?_) p1.1
      ((hLineAnalytic.continuousAt.eventually (H.isOpen.mem_nhds (show y + (0 : ℂ) • v ∈ O by rwa [hLineAtZero]))).mono fun t ht => e1 _ ht)
    rw [pi_eq_sum_univ' v, map_sum]
    exact Submodule.sum_mem _ fun i _ => by
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · obtain ⟨μ, v1, -, β, f, e⟩ := key F y hy v
    obtain ⟨μ', v1', k', β', f', e'⟩ := key F' y hy v
    obtain ⟨Φ, μ₀, hScaledLe, hTagCapacity, hTransport, hDbarExact⟩ := w.ProjectiveTangentTransport n N k d a 0 J U G (fun t => Z (G t)) (fun t => ε (G t)) F (pj F) G' g y v _ _ μ μ'
      F' g1 g2 hy (pj F' y hy) v1 v1'
    have hFY := (h F y hy).2.1
    have hFPrimeY := (h F' y hy).2.1
    obtain ⟨Ψ, hΨ⟩ := w.selectionChain n a _ _ _ _ _ hFY _ _ _ _ _ Φ hFPrimeY ((w.selectionToBound n a _ _ _ _ Φ hFPrimeY.compat15 hFY.compat15).1 hScaledLe)
    obtain ⟨l1, hL1, hRelation43⟩ := w.boundTransfer n a _ _ _ _ _ hFY _ _ _ _ _ Φ Ψ hFPrimeY hΨ
    have hRelation43 := hRelation43 μ μ₀ hTransport
    have hDbarExact : IsGloballyDbarExact (μ₀ ∘ π (G' y) - μ' ∘ π (G' y)) := (up F' y hy (μ₀ - μ')).2.1 hDbarExact
    obtain ⟨c1, c2⟩ := w.FrameModel n _ 𝒢 _ (K (G y)) _ (K (G' y)) Ψ (l1 hScaledLe) (hL1 hTagCapacity)
    rw [e, e', c2 _ _ β β' f f' _ _ hRelation43, (of n _ 𝒢 _ (K (G' y)) _ β' f' _ _
      (fun x => (hRelation43 x).elim fun _ u => u.elim fun W u => ⟨_, W, u.2⟩) k').2.1 hDbarExact]
    exact congrArg (fun r : ℕ => (√(r : ℝ))⁻¹ * _) c1.symm
  · obtain ⟨B, e, hBBound, hB⟩ := w.ProjectiveCurvatureBounds n N d
    refine ⟨n * B, e, 2, fun k U G F y hy v R ρ hOneLeR hParamLe h1 h2 => ?_⟩
    have hRNonneg : 0 ≤ R := zero_le_one.trans hOneLeR
    rcases hParamLe.eq_or_lt with rfl | rho4
    · rw [zero_pow two_ne_zero, mul_zero]
      positivity
    obtain ⟨μ, v1, hMuSpec, β, f, e⟩ := key F y hy v
    rw [← le_div_iff₀ (by positivity), e, mul_assoc, mul_div_assoc]
    refine inv_sqrt_mul_le_of_sq_le (Nat.cast_nonneg _) (by positivity) ((of n _ 𝒢 _ (K (G y)) _ β f _ _ hMuSpec hMuSpec).2.2 _ (by positivity) fun x u => ?_)
    rw [(h F y hy).2.1.g]
    exact hB J _ _ _ _ μ R ρ (pj F y hy) v1 hOneLeR rho4 h1 h2 _ u

end ProjectiveVarieties2.OperatorModel
