import Solution.Section3_3_JohnMeanWidth
import Solution.Background.SphericalDihedral
import Solution.Background.SphericalGreatCircle
import Solution.Background.Polytope.ShadowCurve
import Solution.Background.Polytope.Cauchy2D

open Set Metric Finset Filter MeasureTheory
open scoped Topology ENNReal Pointwise

namespace Hadwiger3D

noncomputable section

/-!
# Subsection 3.4: Average Length of the Shadow Boundary (`03/`, pp. 11–14)

Formalizes Subsection 3.4 (`\seclab{shadow-length}`, lines 682–945) of
Aiger–Har-Peled–Žužić (`03/hadwiger_3d.tex`) in exact manuscript order:
- **Lemma 3.7** (`lemma_outer_polytope`, `[Schneider14]`): outer convex polytope `P ⊂ ℝ³` with
  `0 ∈ int(P)` and `K ⊆ P ⊆ (1 + ε)K`.
- **Lemma 3.8** (`lemma_great_circle_avg`): basis independence, Borel measurability, and expectation
  identity `𝔼_ξ[𝔼_{u ∈ ξ⊥ ∩ S²}[f(u)]] = 𝔼_u[f(u)]`.
- **Observation 3.9** (`obs_polyhedral_silhouette`): exterior dihedral angles
  `θ(e) = arccos(⟨n_e, n_e'⟩) ∈ (0, π)`, generic directions `G(P) = {ξ ∈ S² | ⟨n_i, ξ⟩ ≠ 0 ∀ i}`
  open in `S²` with `σ(G(P)) = 1` and `G(P) ⊆ F(P)`, silhouette cycle
  `sh(P, ξ) = ⋃_{e ∈ E(P) : ⟨n_e, ξ⟩⟨n_e', ξ⟩ < 0} e`, and `C`-length formula
  `|sh(P, ξ)|_C = ∑_{e ∈ E(P)} ‖q_e - p_e‖_C 1_{W_e}(ξ)`.
- **Lemma 3.10** (`lemma_polyhedral_crofton`): double spherical wedges `W_e` of measure
  `σ(W_e) = θ(e) / π`, and **both** average-length identities
  `𝔼_ξ[|sh(P, ξ)|_C] = (1 / π) ∑_{e ∈ E(P)} ‖q_e - p_e‖_C θ(e)` and
  `(1 / π) ∑_{e ∈ E(P)} ‖q_e - p_e‖₂ θ(e) = 4 w̄(P)` (proved via `𝔼_ξ[‖π_ξ(v)‖₂] = (π / 4) ‖v‖₂`,
  rotational symmetry around `q_e - p_e`, Cauchy's planar perimeter formula, and Lemma 3.8).
- **Theorem 3.11** (`theorem_short_shadow_boundary`): Fatou's lemma on
  `Ω = F(K) ∩ ⋂_{k=1}^∞ G(P_k)` (extending `f_k` by `0` outside `Ω`), ray squeezing
  `π_ξ(γ_k(θ)) ∈ [1, 1 + ε_k] π_ξ(γ_ξ(θ))`, cluster-point uniqueness `γ_k(θ) → γ_ξ(θ)` in `2K`,
  and partition-supremum lower semicontinuity `|sh(K, ξ)|_Δ ≤ 12 - η < 12`.
-/

/-! ### Lemma 3.7: Outer Polytope Approximation (`03/`, lines 689–694) -/

/-- **Lemma 3.7 (`\lemlab{outer-polytope}`, `[Schneider14]`, lines 689–694)**:
For every convex body `K ⊂ ℝ³` with `0 ∈ int(K)` and every `ε > 0`, there exists a convex polytope
`P ⊂ ℝ³` (in irredundant facet form) with `0 ∈ int(P)` satisfying `K ⊆ P ⊆ (1 + ε)K`. -/
theorem lemma_outer_polytope {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : IrredundantPolytope,
      (0 : R3) ∈ interior P.carrier ∧
      K ⊆ P.carrier ∧
      P.carrier ⊆ (1 + ε) • K ∧
      (∀ x ∈ P.carrier, (1 + ε)⁻¹ • x ∈ K) := by
  obtain ⟨P, hKP, hPK', hinv⟩ := exists_outer_irredundant_polytope hK h0 hε
  exact ⟨P, P.zero_mem_interior, hKP, hPK', hinv⟩

/-! ### Lemma 3.8: Great-Circle Averages on the Sphere (`03/`, lines 696–714) -/

/-- **Lemma 3.8 (`\lemlab{great-circle}`, lines 696–714)**:
For any continuous `f : S² → ℝ`, the uniform great-circle average
`𝔼_{u ∈ ξ⊥ ∩ S²}[f(u)] = (1 / 2π) ∫_0^{2π} f(cos α e₁(ξ) + sin α e₂(ξ)) dα`
is independent of the orthonormal basis `(e₁(ξ), e₂(ξ))` of `ξ⊥`, Borel measurable in `ξ`,
and satisfies `𝔼_ξ[𝔼_{u ∈ ξ⊥ ∩ S²}[f(u)]] = 𝔼_u[f(u)]`. -/
theorem lemma_great_circle_avg {f : S2 → ℝ} (hf : Continuous f) :
    (∀ (ξ : S2) (e1 e2 : Perp ξ.1) (he : IsOrthonormalPair e1 e2),
      greatCircleAvg f ξ =
        (1 / (2 * Real.pi)) * ∫ α in (0 : ℝ)..(2 * Real.pi), f (uVecS2 he α)) ∧
    Measurable (greatCircleAvg f) ∧
    Integrable (greatCircleAvg f) σSphere ∧
    ∫ ξ : S2, greatCircleAvg f ξ ∂σSphere = ∫ u : S2, f u ∂σSphere :=
  ⟨fun ξ _ _ he => greatCircleAvg_eq_of_orthonormalPair f ξ he,
   greatCircleAvg_measurable hf,
   greatCircleAvg_integrable hf,
   greatCircleAvg_integral hf⟩

/-! ### Observation 3.9: Polyhedral Silhouette and `C`-Length (`03/`, lines 716–752) -/

/-- Double spherical wedge `W_e = {ξ ∈ S² | ⟨n_e, ξ⟩ ⟨n_e', ξ⟩ < 0}` of directions in which edge `e`
appears on the silhouette `sh(P, ξ)` (`03/`, lines 779–782). -/
def IrredundantPolytope.doubleWedge (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) : Set S2 :=
  {ξ : S2 | inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0}

/-- Polyhedral silhouette edge-length sum
`∑_{e ∈ E(P)} ‖q_e - p_e‖_C 1_{{⟨n_e, ξ⟩⟨n_e', ξ⟩ < 0}}` (`03/`, lines 749–750). -/
def IrredundantPolytope.silhouetteSum (P : IrredundantPolytope) (C : Set R3) (ξ : S2) : ℝ :=
  ∑ e ∈ P.edgeFinset,
    if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
      minkowskiNorm C (P.edgeQ e - P.edgeP e)
    else 0

lemma IrredundantPolytope.doubleWedge_isOpen (P : IrredundantPolytope) (e : Fin P.M × Fin P.M) :
    IsOpen (P.doubleWedge e) :=
  isOpen_lt
    ((continuous_const.inner (𝕜 := ℝ) continuous_subtype_val).mul
      (continuous_const.inner (𝕜 := ℝ) continuous_subtype_val))
    continuous_const

lemma IrredundantPolytope.genDirs_compl_measure_zero (P : IrredundantPolytope) :
    σSphere P.genDirsᶜ = 0 := by
  rw [P.genDirs_compl]
  refine measure_iUnion_null fun i => σSphere_greatCircle_eq_zero ?_
  intro h0
  have h1 := P.hn i
  rw [h0, norm_zero] at h1
  norm_num at h1

lemma IrredundantPolytope.genDirs_measure_one (P : IrredundantPolytope) :
    σSphere P.genDirs = 1 := by
  have h := measure_add_measure_compl P.genDirs_isOpen.measurableSet (μ := σSphere)
  rw [P.genDirs_compl_measure_zero, add_zero, measure_univ] at h
  exact h

lemma IrredundantPolytope.silhouetteSum_measurable (P : IrredundantPolytope) (C : Set R3) :
    Measurable (P.silhouetteSum C) := by
  unfold IrredundantPolytope.silhouetteSum
  refine Finset.measurable_sum P.edgeFinset fun e _ => ?_
  exact measurable_const.piecewise (P.doubleWedge_isOpen e).measurableSet measurable_const

lemma IrredundantPolytope.silhouetteSum_nonneg (P : IrredundantPolytope) (C : Set R3) (ξ : S2) :
    0 ≤ P.silhouetteSum C ξ := by
  unfold IrredundantPolytope.silhouetteSum
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs
  · exact gauge_nonneg _
  · exact le_rfl

lemma IrredundantPolytope.silhouetteSum_integrable (P : IrredundantPolytope) (C : Set R3) :
    Integrable (P.silhouetteSum C) σSphere := by
  let M : ℝ := ∑ e ∈ P.edgeFinset, minkowskiNorm C (P.edgeQ e - P.edgeP e)
  refine Integrable.of_bound (P.silhouetteSum_measurable C).aestronglyMeasurable M
    (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (P.silhouetteSum_nonneg C ξ)]
  refine Finset.sum_le_sum fun e _ => ?_
  split_ifs
  · exact le_rfl
  · exact gauge_nonneg _

/-- Helper extracting `γ '' [0, 2π] = S` from `IsSimpleClosedParam S γ 0 (2π)`. -/
private lemma image_Icc_of_isSimpleClosedParam {S : Set R3} {γ : ℝ → R3}
    (h : IsSimpleClosedParam S γ 0 (2 * Real.pi)) :
    γ '' Set.Icc 0 (2 * Real.pi) = S := by
  apply Set.Subset.antisymm
  · rintro _ ⟨θ, hθ, rfl⟩
    by_cases h2pi : θ = 2 * Real.pi
    · rw [h2pi, ← h.2.2.1]
      exact h.2.2.2.mapsTo ⟨le_rfl, h.1⟩
    · exact h.2.2.2.mapsTo ⟨hθ.1, lt_of_le_of_ne hθ.2 h2pi⟩
  · intro x hx
    obtain ⟨θ, hθ, rfl⟩ := h.2.2.2.surjOn hx
    exact ⟨θ, Set.Ico_subset_Icc_self hθ, rfl⟩

/-- **Observation 3.9 (`\obslab{polyhedral-silhouette}`, lines 716–752)**:
For any convex polytope `P ⊂ ℝ³` (`0 ∈ int(P)`):
1. Every edge `e ∈ E(P)` has exterior dihedral angle `θ(e) = arccos(⟨n_e, n_e'⟩) ∈ (0, π)`.
2. `G(P) = S² \ ⋃_{i=1}^M (n_i⊥ ∩ S²) = {ξ ∈ S² | ⟨n_i, ξ⟩ ≠ 0 ∀ i}` is open in `S²` with
   `σ(G(P)) = 1` and `G(P) ⊆ F(P)`.
3. For every `ξ ∈ G(P)`, `sh(P, ξ) = ⋃_{e ∈ E(P) : ⟨n_e, ξ⟩⟨n_e', ξ⟩ < 0} e`.
4. For every centrally symmetric convex body `C ⊂ ℝ³` with `0 ∈ int(C)` and every `ξ ∈ G(P)`,
   `|sh(P, ξ)|_C = ∑_{e ∈ E(P)} ‖q_e - p_e‖_C 1_{{⟨n_e, ξ⟩⟨n_e', ξ⟩ < 0}}`. -/
theorem obs_polyhedral_silhouette (P : IrredundantPolytope) :
    (∀ e ∈ P.edgeFinset, 0 < P.dihedralAngle e.1 e.2 ∧ P.dihedralAngle e.1 e.2 < Real.pi) ∧
    (P.genDirs = Set.univ \ ⋃ i : Fin P.M, {ξ : S2 | inner ℝ (P.n i) ξ.1 = 0} ∧
      IsOpen P.genDirs ∧
      σSphere P.genDirs = 1 ∧
      P.genDirs ⊆ segmentFreeDirs P.carrier) ∧
    (∀ {ξ : S2}, ξ ∈ P.genDirs →
      shadowBoundary P.carrier ξ.1 = ⋃ e ∈ P.shadowEdges ξ, P.edgeSegment e.1 e.2) ∧
    (∀ {C : Set R3}, IsConvexBody C → (∀ x : R3, x ∈ C ↔ -x ∈ C) → (0 : R3) ∈ interior C →
      ∀ {ξ : S2}, ξ ∈ P.genDirs →
        shadowBoundaryLength C P.carrier ξ = ENNReal.ofReal (P.silhouetteSum C ξ)) := by
  have hdihedral : ∀ e ∈ P.edgeFinset,
      0 < P.dihedralAngle e.1 e.2 ∧ P.dihedralAngle e.1 e.2 < Real.pi := fun e he =>
    P.dihedralAngle_pos_and_lt_pi (ne_of_lt ((P.mem_edgeFinset e).mp he).1)
      ⟨P.edgeP e, P.edgeP_mem_edgeSegment he⟩
  have hsh_eq : ∀ {ξ : S2}, ξ ∈ P.genDirs →
      shadowBoundary P.carrier ξ.1 = ⋃ e ∈ P.shadowEdges ξ, P.edgeSegment e.1 e.2 := by
    intro ξ hξ
    have hseg : ξ ∈ segmentFreeDirs P.carrier := P.genDirs_subset_segmentFreeDirs hξ
    obtain ⟨_, _, _, hpolar, _⟩ :=
      obs_shadow_curve_and_length P.carrier_isConvexBody P.zero_mem_interior hseg
    obtain ⟨hcont, hparam, _, hmem⟩ :=
      hpolar (polarBasis1 ξ) (polarBasis2 ξ) (polarBasis_orthonormal ξ)
    exact P.shadowBoundary_eq_biUnion_shadowEdges hξ (polarBasis_orthonormal ξ)
      hcont (image_Icc_of_isSimpleClosedParam hparam) hmem
  refine ⟨hdihedral,
    ⟨P.genDirs_eq_sdiff_greatCircles, P.genDirs_isOpen, P.genDirs_measure_one,
      P.genDirs_subset_segmentFreeDirs⟩,
    hsh_eq, ?_⟩
  intro C hC hCsym h0C ξ hξ
  have hseg : ξ ∈ segmentFreeDirs P.carrier := P.genDirs_subset_segmentFreeDirs hξ
  obtain ⟨_, _, _, hpolar, _⟩ :=
    obs_shadow_curve_and_length P.carrier_isConvexBody P.zero_mem_interior hseg
  obtain ⟨hcont, hparam, _, hmem⟩ :=
    hpolar (polarBasis1 ξ) (polarBasis2 ξ) (polarBasis_orthonormal ξ)
  unfold shadowBoundaryLength canonicalShadowCurve
  rw [cLength_eq_curveVar C _ (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact polytope_shadowCurve_var_aux P hξ (polarBasis_orthonormal ξ)
    (fun x => gauge_nonneg x)
    (fun r hr x => convexBody_gauge_smul_of_nonneg C hr x)
    (fun x => gauge_neg_of_symm hCsym x)
    (fun a b c hab hbc => curveVar_add hC h0C _ hab hbc)
    hcont (image_Icc_of_isSimpleClosedParam hparam) hmem

/-! ### Lemma 3.10: Average Length of a Polyhedral Shadow Boundary (`03/`, lines 754–835) -/

/-- **Lemma 3.10 (`\lemlab{polyhedral-crofton}`, lines 754–835)**:
For any irredundant convex polytope `P ⊂ ℝ³` (`0 ∈ int(P)`) and any centrally symmetric convex body
`C ⊂ ℝ³` with `0 ∈ int(C)`:
1. Each double spherical wedge `W_e = {ξ ∈ S² | ⟨n_e, ξ⟩⟨n_e', ξ⟩ < 0}` (`e ∈ E(P)`) has normalized
   measure `σ(W_e) = θ(e) / π`.
2. **First identity**: `𝔼_ξ[|sh(P, ξ)|_C] = (1 / π) ∑_{e ∈ E(P)} ‖q_e - p_e‖_C θ(e)`.
3. **Second identity**: `(1 / π) ∑_{e ∈ E(P)} ‖q_e - p_e‖₂ θ(e) = 4 w̄(P)`
   (proved via `𝔼_ξ[‖π_ξ(v)‖₂] = (π / 4) ‖v‖₂`, rotational symmetry around `q_e - p_e`,
   Cauchy's planar perimeter formula, and Lemma 3.8). -/
theorem lemma_polyhedral_crofton (P : IrredundantPolytope) {C : Set R3}
    (hC : IsConvexBody C) (hCsym : ∀ x : R3, x ∈ C ↔ -x ∈ C) (h0C : (0 : R3) ∈ interior C) :
    (∀ e ∈ P.edgeFinset,
      σSphere (P.doubleWedge e) = ENNReal.ofReal (P.dihedralAngle e.1 e.2 / Real.pi)) ∧
    Integrable (fun ξ : S2 => (shadowBoundaryLength C P.carrier ξ).toReal) σSphere ∧
    (∫ ξ : S2, (shadowBoundaryLength C P.carrier ξ).toReal ∂σSphere =
      (1 / Real.pi) * ∑ e ∈ P.edgeFinset,
        minkowskiNorm C (P.edgeQ e - P.edgeP e) * P.dihedralAngle e.1 e.2) ∧
    ((1 / Real.pi) * ∑ e ∈ P.edgeFinset,
      ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 = 4 * meanWidth P.carrier) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  obtain ⟨hdihedral, _, hsh_eq, hsh_len⟩ := obs_polyhedral_silhouette P
  -- Double spherical wedge measure `σ(W_e) = θ(e) / π`.
  have hwedge : ∀ e ∈ P.edgeFinset,
      σSphere (P.doubleWedge e) = ENNReal.ofReal (P.dihedralAngle e.1 e.2 / Real.pi) := by
    intro e he
    have hlt := ((P.mem_edgeFinset e).mp he).1
    exact σSphere_dihedral_wedge (P.hn e.1) (P.hn e.2)
      (fun h => (ne_of_lt hlt) (P.n_injective h))
      (P.n_ne_neg_of_nonempty_edgeSegment ⟨P.edgeP e, P.edgeP_mem_edgeSegment he⟩)
  -- Since `σ(G(P)) = 1`, `|sh(P, ξ)|_C.toReal = P.silhouetteSum C ξ` almost everywhere.
  have hgen_ae : ∀ᵐ ξ ∂σSphere, ξ ∈ P.genDirs := by
    rw [ae_iff]
    exact P.genDirs_compl_measure_zero
  have hae_len : (fun ξ : S2 => (shadowBoundaryLength C P.carrier ξ).toReal) =ᵐ[σSphere]
      P.silhouetteSum C := by
    filter_upwards [hgen_ae] with ξ hξ
    rw [hsh_len hC hCsym h0C hξ, ENNReal.toReal_ofReal (P.silhouetteSum_nonneg C ξ)]
  have hint_len : Integrable (fun ξ : S2 => (shadowBoundaryLength C P.carrier ξ).toReal) σSphere :=
    (P.silhouetteSum_integrable C).congr hae_len.symm
  -- First identity: `𝔼_ξ[|sh(P, ξ)|_C] = (1 / π) ∑_{e ∈ E(P)} ‖q_e - p_e‖_C θ(e)`.
  have hid1 : ∫ ξ : S2, (shadowBoundaryLength C P.carrier ξ).toReal ∂σSphere =
      (1 / Real.pi) * ∑ e ∈ P.edgeFinset,
        minkowskiNorm C (P.edgeQ e - P.edgeP e) * P.dihedralAngle e.1 e.2 := by
    rw [integral_congr_ae hae_len]
    unfold IrredundantPolytope.silhouetteSum
    have hint_e : ∀ e ∈ P.edgeFinset,
        Integrable (fun ξ : S2 =>
          if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
            minkowskiNorm C (P.edgeQ e - P.edgeP e) else 0) σSphere := by
      intro e _
      have heq_ind : (fun ξ : S2 =>
            if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
              minkowskiNorm C (P.edgeQ e - P.edgeP e) else 0) =
          (P.doubleWedge e).indicator
            (fun _ => minkowskiNorm C (P.edgeQ e - P.edgeP e)) := by
        funext ξ
        by_cases h : ξ ∈ P.doubleWedge e
        · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
        · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
      rw [heq_ind]
      exact (integrable_const _).indicator (P.doubleWedge_isOpen e).measurableSet
    rw [integral_finsetSum P.edgeFinset hint_e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    have heq_ind : (fun ξ : S2 =>
          if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
            minkowskiNorm C (P.edgeQ e - P.edgeP e) else 0) =
        (P.doubleWedge e).indicator
          (fun _ => minkowskiNorm C (P.edgeQ e - P.edgeP e)) := by
      funext ξ
      by_cases h : ξ ∈ P.doubleWedge e
      · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
      · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
    have hθ_nonneg : 0 ≤ P.dihedralAngle e.1 e.2 / Real.pi :=
      div_nonneg (hdihedral e he).1.le Real.pi_pos.le
    rw [heq_ind, integral_indicator_const _ (P.doubleWedge_isOpen e).measurableSet, smul_eq_mul,
      Measure.real, hwedge e he, ENNReal.toReal_ofReal hθ_nonneg]
    ring
  -- Second identity: `(1 / π) ∑_{e ∈ E(P)} ‖q_e - p_e‖₂ θ(e) = 4 w̄(P)`.
  have hid2 : (1 / Real.pi) * ∑ e ∈ P.edgeFinset,
      ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 = 4 * meanWidth P.carrier := by
    have hint_proj_e : ∀ e ∈ P.edgeFinset,
        Integrable (fun ξ : S2 =>
          if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
            ‖piW ξ.1 (P.edgeQ e - P.edgeP e)‖ else 0) σSphere := by
      intro e _
      let d : R3 := P.edgeQ e - P.edgeP e
      have hcont_proj : Continuous (fun ξ : S2 => ‖piW ξ.1 d‖) := by
        have heq_norm : (fun ξ : S2 => ‖piW ξ.1 d‖) =
            fun ξ : S2 => ‖d - inner ℝ d ξ.1 • ξ.1‖ := by
          funext ξ
          change ‖(piW ξ.1 d : R3)‖ = _
          rw [piW_coe_eq_sub_inner (mem_sphere_zero_iff_norm.mp ξ.2) d]
        rw [heq_norm]
        exact (continuous_const.sub
          ((continuous_const.inner (𝕜 := ℝ) continuous_subtype_val).smul
            continuous_subtype_val)).norm
      have heq_ind : (fun ξ : S2 =>
            if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
              ‖piW ξ.1 d‖ else 0) =
          (P.doubleWedge e).indicator (fun ξ : S2 => ‖piW ξ.1 d‖) := by
        funext ξ
        by_cases h : ξ ∈ P.doubleWedge e
        · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
        · simp [IrredundantPolytope.doubleWedge] at h ⊢; simp [h]
      rw [heq_ind]
      exact (hcont_proj.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator (P.doubleWedge_isOpen e).measurableSet
    -- Step 2a: Rotational symmetry around `q_e - p_e` and `𝔼_ξ[‖π_ξ(v)‖₂] = (π/4)‖v‖₂`.
    have hterm_wedge : ∀ e ∈ P.edgeFinset,
        ∫ ξ : S2,
          (if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
            ‖piW ξ.1 (P.edgeQ e - P.edgeP e)‖ else 0) ∂σSphere =
          (1 / 4) * ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 := by
      intro e he
      have hlt := ((P.mem_edgeFinset e).mp he).1
      obtain ⟨hd1, hd2⟩ := P.inner_n_edgeQ_sub_edgeP he
      obtain ⟨hrot, hquarter⟩ := integral_proj_norm_dihedral_wedge
        (P.hn e.1) (P.hn e.2)
        (fun h => (ne_of_lt hlt) (P.n_injective h))
        (P.n_ne_neg_of_nonempty_edgeSegment ⟨P.edgeP e, P.edgeP_mem_edgeSegment he⟩)
        hd1 hd2
      exact hrot.trans hquarter
    have hsum_quarter :
        (1 / 4) * ∑ e ∈ P.edgeFinset, ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 =
          ∫ ξ : S2, (∑ e ∈ P.edgeFinset,
            if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
              ‖piW ξ.1 (P.edgeQ e - P.edgeP e)‖ else 0) ∂σSphere := by
      rw [integral_finsetSum P.edgeFinset hint_proj_e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      rw [hterm_wedge e he]
      ring
    -- Step 2b: Cauchy's planar perimeter formula on `G(P)` (`σ(G(P)) = 1`) and Lemma 3.8.
    let hP_fn : S2 → ℝ := fun u => supportFn P.carrier u.1
    have hhP_cont : Continuous hP_fn :=
      (supportFn_continuous P.carrier_isConvexBody.isCompact
        P.carrier_isConvexBody.nonempty).comp continuous_subtype_val
    obtain ⟨hgc_basis, _, _, hgc_int⟩ := lemma_great_circle_avg hhP_cont
    have hcauchy_ae :
        (fun ξ : S2 => ∑ e ∈ P.edgeFinset,
          if inner ℝ (P.n e.1) ξ.1 * inner ℝ (P.n e.2) ξ.1 < 0 then
            ‖piW ξ.1 (P.edgeQ e - P.edgeP e)‖ else 0) =ᵐ[σSphere]
        fun ξ : S2 => (2 * Real.pi) * greatCircleAvg hP_fn ξ := by
      filter_upwards [hgen_ae] with ξ hξ
      have hcauchy := polytope_cauchy_2d_aux P hξ (polarBasis_orthonormal ξ) (hsh_eq hξ)
      have hbasis := hgc_basis ξ (polarBasis1 ξ) (polarBasis2 ξ) (polarBasis_orthonormal ξ)
      rw [hcauchy, hbasis]
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      field_simp [hpi]
      rfl
    have hsum_eq_pi_mw :
        (1 / 4) * ∑ e ∈ P.edgeFinset, ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2 =
          Real.pi * meanWidth P.carrier := by
      rw [hsum_quarter, integral_congr_ae hcauchy_ae, integral_const_mul, hgc_int,
        meanWidth_eq_two_expect_supportFn P.carrier_isConvexBody.isCompact
          P.carrier_isConvexBody.nonempty]
      dsimp only [hP_fn]
      ring
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc (1 / Real.pi) * ∑ e ∈ P.edgeFinset,
          ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2
        = (4 / Real.pi) * ((1 / 4) * ∑ e ∈ P.edgeFinset,
            ‖P.edgeQ e - P.edgeP e‖ * P.dihedralAngle e.1 e.2) := by
          field_simp [hpi_ne]
      _ = (4 / Real.pi) * (Real.pi * meanWidth P.carrier) := by rw [hsum_eq_pi_mw]
      _ = 4 * meanWidth P.carrier := by field_simp [hpi_ne]
  exact ⟨hwedge, hint_len, hid1, hid2⟩

/-! ### Theorem 3.11: Existence of a Short Shadow Boundary (`03/`, lines 846–945) -/

/-- **Theorem 3.11 (`\thmlab{short-shadow}`, lines 846–945)**:
Suppose `K ⊂ ℝ³` is a convex body with `0 ∈ int(K)`, `B³ ⊆ Δ` (`Δ = ½(K - K)`), and
`w̄(Δ) < 3`. Then there exists a segment-free direction `ξ ∈ F(K)` such that
`|sh(K, ξ)|_Δ < 12`. -/
theorem theorem_short_shadow_boundary {K : Set R3}
    (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K)
    (hB : unitBall ⊆ centralSymmetral K)
    (hmw : meanWidth (centralSymmetral K) < 3) :
    ∃ ξ ∈ segmentFreeDirs K, shadowBoundaryLength (centralSymmetral K) K ξ < 12 := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  let Δ : Set R3 := centralSymmetral K
  have hΔ : IsConvexBody Δ := centralSymmetral_isConvexBody hK
  have h0Δ : (0 : R3) ∈ interior Δ := zero_mem_interior_centralSymmetral hK
  have hΔsym : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ := centralSymmetral_symm K
  -- Step 1: `η = 12 - 4 w̄(Δ) > 0` and `0 ≤ 12 - η`.
  let η : ℝ := 12 - 4 * meanWidth Δ
  have hη_pos : 0 < η := by dsimp only [η]; linarith
  have hmw_Δ_nonneg : 0 ≤ meanWidth Δ := by
    rw [meanWidth_eq_two_expect_supportFn hΔ.isCompact hΔ.nonempty]
    refine mul_nonneg zero_le_two (integral_nonneg fun u => ?_)
    have h0_mem : (0 : R3) ∈ Δ := interior_subset h0Δ
    simpa using inner_le_supportFn hΔ.isCompact h0_mem u.1
  have h12_sub_nonneg : 0 ≤ 12 - η := by dsimp only [η]; linarith
  -- Since `B³ ⊆ Δ`, `‖v‖_Δ ≤ ‖v‖₂` for all `v ∈ ℝ³`.
  have hnorm_Δ_le : ∀ v : R3, minkowskiNorm Δ v ≤ ‖v‖ := by
    obtain ⟨R₀, hR₀⟩ := hΔ.isBounded.subset_closedBall (0 : R3)
    let R : ℝ := max 1 R₀
    have hΔ_ball : Δ ⊆ Metric.closedBall (0 : R3) R :=
      hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right 1 R₀))
    intro v
    have hb := (gauge_bounds_of_closedBalls zero_lt_one (le_max_left 1 R₀) hB hΔ_ball v).2
    simpa using hb
  -- Step 2: Outer polytopes `P_k` (`ε_k = 1 / (k + 1)`) via Lemma 3.7.
  let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k : ℕ, 0 < ε k := fun k => by dsimp only [ε]; positivity
  have hε_le1 : ∀ k : ℕ, ε k ≤ 1 := fun k => by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  choose P hP0 hKP hPK' hPinv using fun k : ℕ => lemma_outer_polytope hK h0 (hε_pos k)
  -- Support-function & mean-width comparison `w̄(P_k) ≤ (1 + ε_k) w̄(K) = (1 + ε_k) w̄(Δ)`.
  have hmw_Pk_le : ∀ k : ℕ, meanWidth (P k).carrier ≤ (1 + ε k) * meanWidth Δ := by
    intro k
    have h1ε_pos : 0 < 1 + ε k := by linarith [hε_pos k]
    have hsupp_le : ∀ u : R3, supportFn (P k).carrier u ≤ (1 + ε k) * supportFn K u := by
      intro u
      rw [supportFn_le_iff (P k).carrier_isConvexBody.isCompact (P k).carrier_isConvexBody.nonempty]
      intro x hx
      have hxK : (1 + ε k)⁻¹ • x ∈ K := hPinv k x hx
      have hle := inner_le_supportFn hK.isCompact hxK u
      rw [inner_smul_left, RCLike.conj_to_real] at hle
      have hmul := mul_le_mul_of_nonneg_left hle h1ε_pos.le
      rwa [← mul_assoc, mul_inv_cancel₀ h1ε_pos.ne', one_mul] at hmul
    -- Re-express both mean widths via `2 𝔼_u[h(u)]`.
    change meanWidth (P k).carrier ≤ (1 + ε k) * meanWidth (centralSymmetral K)
    rw [meanWidth_centralSymmetral hK,
      meanWidth_eq_two_expect_supportFn (P k).carrier_isConvexBody.isCompact
        (P k).carrier_isConvexBody.nonempty,
      meanWidth_eq_two_expect_supportFn hK.isCompact hK.nonempty]
    have hintP : Integrable (fun u : S2 => supportFn (P k).carrier u.1) σSphere :=
      ((supportFn_continuous (P k).carrier_isConvexBody.isCompact
        (P k).carrier_isConvexBody.nonempty).comp
        continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintK : Integrable (fun u : S2 => supportFn K u.1) σSphere :=
      ((supportFn_continuous hK.isCompact hK.nonempty).comp
        continuous_subtype_val).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint_le : ∫ u : S2, supportFn (P k).carrier u.1 ∂σSphere ≤
        (1 + ε k) * ∫ u : S2, supportFn K u.1 ∂σSphere := by
      rw [← integral_const_mul]
      exact integral_mono hintP (hintK.const_mul (1 + ε k)) fun u => hsupp_le u.1
    linarith
  -- Step 3: Full-measure set `Ω = F(K) ∩ ⋂_{k=0}^∞ G(P_k)` (`σ(Ω) = 1`).
  let Ω : Set S2 := segmentFreeDirs K ∩ ⋂ k : ℕ, (P k).genDirs
  have hELR := theorem_elr_segment_free_measure_zero hK
  have hΩ_meas : MeasurableSet Ω :=
    hELR.1.inter (MeasurableSet.iInter fun k => (P k).genDirs_isOpen.measurableSet)
  have hΩ_compl_zero : σSphere Ωᶜ = 0 := by
    have hcompl_eq : Ωᶜ = (Set.univ \ segmentFreeDirs K) ∪ ⋃ k : ℕ, ((P k).genDirs)ᶜ := by
      ext ξ
      simp [Ω]
      tauto
    rw [hcompl_eq]
    exact measure_union_null hELR.2.1 (measure_iUnion_null fun k => (P k).genDirs_compl_measure_zero)
  have hΩ_ae : ∀ᵐ ξ ∂σSphere, ξ ∈ Ω := by
    rw [ae_iff]
    exact hΩ_compl_zero
  -- Step 4: Step functions `f_k = 1_Ω · |sh(P_k, ·)|_Δ` (extended by `0` outside `Ω`, lines 889–890).
  let f : ℕ → S2 → ℝ := fun k =>
    Ω.indicator (fun ξ => (shadowBoundaryLength Δ (P k).carrier ξ).toReal)
  have hf_eq_sil : ∀ k : ℕ, f k = Ω.indicator ((P k).silhouetteSum Δ) := by
    intro k
    funext ξ
    by_cases hξ : ξ ∈ Ω
    · have hξ_gen : ξ ∈ (P k).genDirs := Set.mem_iInter.mp hξ.2 k
      have hlen := (obs_polyhedral_silhouette (P k)).2.2.2 hΔ hΔsym h0Δ hξ_gen
      simp only [f, Set.indicator_of_mem hξ, hlen,
        ENNReal.toReal_ofReal ((P k).silhouetteSum_nonneg Δ ξ)]
    · simp [f, Set.indicator_of_notMem hξ]
  have hf_meas : ∀ k : ℕ, Measurable (f k) := fun k => by
    rw [hf_eq_sil k]
    exact ((P k).silhouetteSum_measurable Δ).indicator hΩ_meas
  have hf_nonneg : ∀ (k : ℕ) (ξ : S2), 0 ≤ f k ξ := fun k ξ => by
    rw [hf_eq_sil k]
    by_cases hξ : ξ ∈ Ω
    · rw [Set.indicator_of_mem hξ]; exact (P k).silhouetteSum_nonneg Δ ξ
    · rw [Set.indicator_of_notMem hξ]
  have hf_int : ∀ k : ℕ, Integrable (f k) σSphere := fun k => by
    rw [hf_eq_sil k]
    exact ((P k).silhouetteSum_integrable Δ).indicator hΩ_meas
  -- Expectation bound `𝔼_ξ[f_k(ξ)] ≤ (1 + ε_k)(12 - η)` via Lemma 3.10 (both identities!).
  have hf_expect_le : ∀ k : ℕ, ∫ ξ : S2, f k ξ ∂σSphere ≤ (1 + ε k) * (12 - η) := by
    intro k
    obtain ⟨_, _, hid1, hid2⟩ := lemma_polyhedral_crofton (P k) hΔ hΔsym h0Δ
    obtain ⟨hdihedral, _, _, _⟩ := obs_polyhedral_silhouette (P k)
    have hae_fk : f k =ᵐ[σSphere] fun ξ => (shadowBoundaryLength Δ (P k).carrier ξ).toReal := by
      filter_upwards [hΩ_ae] with ξ hξ
      exact Set.indicator_of_mem hξ _
    have hsum_cmp : ∑ e ∈ (P k).edgeFinset,
        minkowskiNorm Δ ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2 ≤
      ∑ e ∈ (P k).edgeFinset,
        ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2 := by
      refine Finset.sum_le_sum fun e he => ?_
      exact mul_le_mul_of_nonneg_right (hnorm_Δ_le _) (hdihedral e he).1.le
    calc ∫ ξ : S2, f k ξ ∂σSphere
        = ∫ ξ : S2, (shadowBoundaryLength Δ (P k).carrier ξ).toReal ∂σSphere :=
          integral_congr_ae hae_fk
      _ = (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
            minkowskiNorm Δ ((P k).edgeQ e - (P k).edgeP e) * (P k).dihedralAngle e.1 e.2 := hid1
      _ ≤ (1 / Real.pi) * ∑ e ∈ (P k).edgeFinset,
            ‖(P k).edgeQ e - (P k).edgeP e‖ * (P k).dihedralAngle e.1 e.2 :=
          mul_le_mul_of_nonneg_left hsum_cmp (by positivity)
      _ = 4 * meanWidth (P k).carrier := hid2
      _ ≤ 4 * ((1 + ε k) * meanWidth Δ) := by linarith [hmw_Pk_le k]
      _ = (1 + ε k) * (12 - η) := by dsimp only [η]; ring
  -- Step 5: Apply Fatou's lemma (Lemma 2.1) and extract `ξ ∈ Ω` with `liminf f_k(ξ) ≤ 12 - η`.
  let G : S2 → ℝ≥0∞ := fun ξ => Filter.liminf (fun k => ENNReal.ofReal (f k ξ)) atTop
  have hfatou : ∫⁻ ξ : S2, G ξ ∂σSphere ≤ ENNReal.ofReal (12 - η) := by
    refine (lemma_fatou_sphere_real hf_meas hf_nonneg hf_int).trans ?_
    have hmono : Filter.liminf (fun k => ENNReal.ofReal (∫ ξ : S2, f k ξ ∂σSphere)) atTop ≤
        Filter.liminf (fun k => ENNReal.ofReal ((1 + ε k) * (12 - η))) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall fun k => ENNReal.ofReal_le_ofReal (hf_expect_le k))
    have htend : Tendsto (fun k => ENNReal.ofReal ((1 + ε k) * (12 - η))) atTop
        (𝓝 (ENNReal.ofReal (12 - η))) := by
      have hreal0 : Tendsto (fun k => (1 + ε k) * (12 - η)) atTop
          (𝓝 ((1 + 0) * (12 - η))) :=
        ((tendsto_const_nhds (x := (1 : ℝ))).add hε_tendsto).mul
          (tendsto_const_nhds (x := 12 - η))
      have hreal : Tendsto (fun k => (1 + ε k) * (12 - η)) atTop (𝓝 (12 - η)) := by
        simpa using hreal0
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal
    exact hmono.trans_eq htend.liminf_eq
  have hex_ξ : ∃ ξ ∈ Ω, G ξ ≤ ENNReal.ofReal (12 - η) := by
    by_contra hall
    push Not at hall
    let c : ℝ≥0∞ := ENNReal.ofReal (12 - η)
    have hc_ne_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
    have hG_meas : Measurable G := Measurable.liminf fun k => (hf_meas k).ennreal_ofReal
    let H : S2 → ℝ≥0∞ := fun ξ => G ξ - c
    have hH_meas : Measurable H := hG_meas.sub measurable_const
    have hG_ae_eq : G =ᵐ[σSphere] fun ξ => H ξ + c := by
      filter_upwards [hΩ_ae] with ξ hξ
      exact (tsub_add_cancel_of_le (hall ξ hξ).le).symm
    have hlin : (∫⁻ ξ : S2, H ξ ∂σSphere) + c ≤ c := by
      have h1 : ∫⁻ ξ : S2, (H ξ + c) ∂σSphere = (∫⁻ ξ : S2, H ξ ∂σSphere) + c := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rw [← h1, ← lintegral_congr_ae hG_ae_eq]
      exact hfatou
    have hH_le0 : ∫⁻ ξ : S2, H ξ ∂σSphere ≤ 0 :=
      (ENNReal.add_le_add_iff_right hc_ne_top).mp (by simpa using hlin)
    have hH_ae0 : H =ᵐ[σSphere] 0 :=
      (lintegral_eq_zero_iff hH_meas).mp (nonpos_iff_eq_zero.mp hH_le0)
    obtain ⟨ξ, hξΩ, hH0⟩ := (hΩ_ae.and hH_ae0).exists
    exact not_lt_of_ge (tsub_eq_zero_iff_le.mp hH0) (hall ξ hξΩ)
  obtain ⟨ξ, hξΩ, hG_le⟩ := hex_ξ
  have hξK : ξ ∈ segmentFreeDirs K := hξΩ.1
  have hξP_gen : ∀ k : ℕ, ξ ∈ (P k).genDirs := fun k => Set.mem_iInter.mp hξΩ.2 k
  have hξP_seg : ∀ k : ℕ, ξ ∈ segmentFreeDirs (P k).carrier := fun k =>
    (P k).genDirs_subset_segmentFreeDirs (hξP_gen k)
  -- Step 6: Ray squeezing `π_ξ(γ_k(θ)) ∈ [1, 1 + ε_k] π_ξ(γ_ξ(θ))` and pointwise convergence
  -- `γ_k(θ) → γ_ξ(θ)` on `[0, 2π]` via cluster-point uniqueness in `2K` (lines 915–931).
  let e1 : Perp ξ.1 := polarBasis1 ξ
  let e2 : Perp ξ.1 := polarBasis2 ξ
  have he : IsOrthonormalPair e1 e2 := polarBasis_orthonormal ξ
  let γ₀ : ℝ → R3 := canonicalShadowCurve K ξ
  let γ : ℕ → ℝ → R3 := fun k => canonicalShadowCurve (P k).carrier ξ
  let D : Set (Perp ξ.1) := projPlane K ξ.1
  let Dk : ℕ → Set (Perp ξ.1) := fun k => projPlane (P k).carrier ξ.1
  have hD_body : IsConvexBody D := (projPlane_isConvexBody hK ξ).1
  have h0D : (0 : Perp ξ.1) ∈ interior D := (obs_outside_shadow hK ξ).2.2.1 h0
  have hDk_body : ∀ k : ℕ, IsConvexBody (Dk k) := fun k =>
    (projPlane_isConvexBody (P k).carrier_isConvexBody ξ).1
  have h0Dk : ∀ k : ℕ, (0 : Perp ξ.1) ∈ interior (Dk k) := fun k =>
    (obs_outside_shadow (P k).carrier_isConvexBody ξ).2.2.1 (hP0 k)
  have hγ₀_sb : ∀ θ : ℝ, γ₀ θ ∈ shadowBoundary K ξ.1 ∧
      piW ξ.1 (γ₀ θ) = polarShadowProj K ξ.1 e1 e2 θ :=
    ((obs_shadow_curve_and_length hK h0 hξK).2.2.2.1 e1 e2 he).2.2.2
  have hγk_sb : ∀ (k : ℕ) (θ : ℝ), γ k θ ∈ shadowBoundary (P k).carrier ξ.1 ∧
      piW ξ.1 (γ k θ) = polarShadowProj (P k).carrier ξ.1 e1 e2 θ := fun k =>
    ((obs_shadow_curve_and_length (P k).carrier_isConvexBody (hP0 k) (hξP_seg k)).2.2.2.1
      e1 e2 he).2.2.2
  have h2K_comp : IsCompact ((2 : ℝ) • K) := by
    have heq : (2 : ℝ) • K = (fun x : R3 => (2 : ℝ) • x) '' K := rfl
    rw [heq]
    exact hK.isCompact.image (((continuous_const : Continuous fun _ : R3 => (2 : ℝ))).smul continuous_id)
  have h0_mem_K : (0 : R3) ∈ K := interior_subset h0
  have hPk_sub_2K : ∀ k : ℕ, (P k).carrier ⊆ (2 : ℝ) • K := by
    intro k x hx
    rcases hPK' k hx with ⟨y, hyK, rfl⟩
    let α : ℝ := (1 + ε k) / 2
    have hα0 : 0 ≤ α := by dsimp only [α]; linarith [hε_pos k]
    have hα1 : α ≤ 1 := by dsimp only [α]; linarith [hε_le1 k]
    have hcomb : (1 - α) • (0 : R3) + α • y ∈ K :=
      hK.convex h0_mem_K hyK (sub_nonneg.mpr hα1) hα0 (sub_add_cancel 1 α)
    refine ⟨(1 - α) • (0 : R3) + α • y, hcomb, ?_⟩
    simp only [smul_zero, zero_add, smul_smul, α]
    have hmul : 2 * ((1 + ε k) / 2) = 1 + ε k := by ring
    rw [hmul]
  have hγ_tendsto : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      Tendsto (fun k => γ k θ) atTop (𝓝 (γ₀ θ)) := by
    intro θ _
    let u : Perp ξ.1 := uVec e1 e2 θ
    have hu_ne : u ≠ 0 := by
      intro hu0
      have h1 : ‖u‖ = 1 := norm_uVec_perp he θ
      rw [hu0, norm_zero] at h1
      norm_num at h1
    have hgD_pos : 0 < gauge D u := gauge_pos_of_ne_zero hD_body h0D hu_ne
    have hgDk_pos : ∀ k : ℕ, 0 < gauge (Dk k) u := fun k =>
      gauge_pos_of_ne_zero (hDk_body k) (h0Dk k) hu_ne
    -- Ray squeezing `1 ≤ gauge D u / gauge (Dk k) u ≤ 1 + ε k`.
    have hray_squeeze : ∀ k : ℕ,
        gauge (Dk k) u ≤ gauge D u ∧ gauge D u ≤ (1 + ε k) * gauge (Dk k) u := by
      intro k
      have h1ε_pos : 0 < 1 + ε k := by linarith [hε_pos k]
      have hmemD : (gauge D u)⁻¹ • u ∈ D := by
        rw [mem_iff_gauge_le_one hD_body h0D,
          convexBody_gauge_smul_of_nonneg D (inv_nonneg.mpr hgD_pos.le),
          inv_mul_cancel₀ hgD_pos.ne']
      have hmemDk1 : (gauge D u)⁻¹ • u ∈ Dk k := Set.image_mono (hKP k) hmemD
      have hle1 : gauge (Dk k) u ≤ gauge D u := by
        have h := (mem_iff_gauge_le_one (hDk_body k) (h0Dk k) _).mp hmemDk1
        rw [convexBody_gauge_smul_of_nonneg (Dk k) (inv_nonneg.mpr hgD_pos.le)] at h
        have hmul := mul_le_mul_of_nonneg_left h hgD_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hgD_pos.ne', one_mul, mul_one] at hmul
      have hmemDk2 : (gauge (Dk k) u)⁻¹ • u ∈ Dk k := by
        rw [mem_iff_gauge_le_one (hDk_body k) (h0Dk k),
          convexBody_gauge_smul_of_nonneg (Dk k) (inv_nonneg.mpr (hgDk_pos k).le),
          inv_mul_cancel₀ (hgDk_pos k).ne']
      rcases hmemDk2 with ⟨x, hxPk, hx_eq⟩
      have hx_inv_K : (1 + ε k)⁻¹ • x ∈ K := hPinv k x hxPk
      have hmemD2 : ((1 + ε k)⁻¹ * (gauge (Dk k) u)⁻¹) • u ∈ D := by
        refine ⟨(1 + ε k)⁻¹ • x, hx_inv_K, ?_⟩
        rw [map_smul, hx_eq, smul_smul]
      have hle2 : gauge D u ≤ (1 + ε k) * gauge (Dk k) u := by
        have h := (mem_iff_gauge_le_one hD_body h0D _).mp hmemD2
        have hnn : 0 ≤ (1 + ε k)⁻¹ * (gauge (Dk k) u)⁻¹ :=
          mul_nonneg (inv_nonneg.mpr h1ε_pos.le) (inv_nonneg.mpr (hgDk_pos k).le)
        rw [convexBody_gauge_smul_of_nonneg D hnn] at h
        have hprod_pos : 0 < (1 + ε k) * gauge (Dk k) u := mul_pos h1ε_pos (hgDk_pos k)
        have hmul := mul_le_mul_of_nonneg_left h hprod_pos.le
        have hcancel : ((1 + ε k) * gauge (Dk k) u) *
            (((1 + ε k)⁻¹ * (gauge (Dk k) u)⁻¹) * gauge D u) = gauge D u := by
          field_simp [h1ε_pos.ne', (hgDk_pos k).ne']
        rwa [hcancel, mul_one] at hmul
      exact ⟨hle1, hle2⟩
    let r_scale : ℕ → ℝ := fun k => gauge D u / gauge (Dk k) u
    have hr_ge1 : ∀ k : ℕ, 1 ≤ r_scale k := fun k =>
      (one_le_div (hgDk_pos k)).mpr (hray_squeeze k).1
    have hr_le : ∀ k : ℕ, r_scale k ≤ 1 + ε k := fun k =>
      (div_le_iff₀ (hgDk_pos k)).mpr (hray_squeeze k).2
    have hpi_scale : ∀ k : ℕ, piW ξ.1 (γ k θ) = r_scale k • piW ξ.1 (γ₀ θ) := by
      intro k
      rw [(hγk_sb k θ).2, (hγ₀_sb θ).2]
      unfold polarShadowProj
      rw [smul_smul]
      congr 1
      dsimp only [r_scale, u, D, Dk]
      have h1 : gauge (projPlane K ξ.1) (uVec e1 e2 θ) ≠ 0 := hgD_pos.ne'
      have h2 : gauge (projPlane (P k).carrier ξ.1) (uVec e1 e2 θ) ≠ 0 := (hgDk_pos k).ne'
      field_simp [h1, h2]
    have hr_tendsto : Tendsto r_scale atTop (𝓝 1) := by
      have h1ε_tend : Tendsto (fun k => 1 + ε k) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add hε_tendsto
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1ε_tend hr_ge1 hr_le
    have hpi_tendsto : Tendsto (fun k => piW ξ.1 (γ k θ)) atTop (𝓝 (piW ξ.1 (γ₀ θ))) := by
      simp_rw [hpi_scale]
      simpa using hr_tendsto.smul_const (piW ξ.1 (γ₀ θ))
    -- Cluster-point uniqueness in `2K` forces `γ k θ → γ₀ θ`.
    by_contra hnot_tend
    rw [Metric.tendsto_atTop] at hnot_tend
    push Not at hnot_tend
    rcases hnot_tend with ⟨δ₀, hδ₀_pos, hfreq⟩
    choose next_k hnext_ge hnext_dist using hfreq
    let φ : ℕ → ℕ := fun j => Nat.rec (next_k 0) (fun _ prev => next_k (prev + 1)) j
    have hφ_strict : StrictMono φ :=
      strictMono_nat_of_lt_succ fun j => Nat.lt_of_succ_le (hnext_ge (φ j + 1))
    have hφ_dist : ∀ j : ℕ, δ₀ ≤ dist (γ (φ j) θ) (γ₀ θ) := by
      intro j
      cases j with
      | zero => exact hnext_dist 0
      | succ m => exact hnext_dist (φ m + 1)
    have hφ_in_2K : ∀ j : ℕ, γ (φ j) θ ∈ (2 : ℝ) • K := fun j => by
      have hfr := (shadowBoundary_eq_frontier_inter_preimage
        (P (φ j)).carrier_isConvexBody ξ ▸ (hγk_sb (φ j) θ).1).1
      have hmemP : γ (φ j) θ ∈ (P (φ j)).carrier :=
        (convexBody_frontier_eq (P (φ j)).carrier_isConvexBody ▸ hfr).1
      exact hPk_sub_2K (φ j) hmemP
    obtain ⟨x_inf, _, ψ, hψ_strict, hx_tend⟩ := h2K_comp.tendsto_subseq hφ_in_2K
    have hinv_tend : Tendsto (fun j => (1 + ε (φ (ψ j)))⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun j => 1 + ε (φ (ψ j))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add
          (hε_tendsto.comp (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop))
      simpa using h1.inv₀ one_ne_zero
    have hx_inf_K : x_inf ∈ K := by
      have hseq_K : ∀ j : ℕ, (1 + ε (φ (ψ j)))⁻¹ • γ (φ (ψ j)) θ ∈ K := fun j => by
        have hfr := (shadowBoundary_eq_frontier_inter_preimage
          (P (φ (ψ j))).carrier_isConvexBody ξ ▸ (hγk_sb (φ (ψ j)) θ).1).1
        have hmemP : γ (φ (ψ j)) θ ∈ (P (φ (ψ j))).carrier :=
          (convexBody_frontier_eq (P (φ (ψ j))).carrier_isConvexBody ▸ hfr).1
        exact hPinv (φ (ψ j)) _ hmemP
      have hsmul_tend : Tendsto (fun j => (1 + ε (φ (ψ j)))⁻¹ • γ (φ (ψ j)) θ) atTop (𝓝 x_inf) := by
        simpa using hinv_tend.smul hx_tend
      exact hK.isClosed.mem_of_tendsto hsmul_tend (Eventually.of_forall hseq_K)
    have hpi_x_eq : piW ξ.1 x_inf = piW ξ.1 (γ₀ θ) :=
      tendsto_nhds_unique ((piW ξ.1).continuous.tendsto x_inf |>.comp hx_tend)
        (hpi_tendsto.comp (hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop))
    have hγ₀_frD : piW ξ.1 (γ₀ θ) ∈ frontier D :=
      (shadowBoundary_eq_frontier_inter_preimage hK ξ ▸ (hγ₀_sb θ).1).2
    have hγ₀_K : γ₀ θ ∈ K :=
      (convexBody_frontier_eq hK ▸
        (shadowBoundary_eq_frontier_inter_preimage hK ξ ▸ (hγ₀_sb θ).1).1).1
    have hx_eq_γ₀ : x_inf = γ₀ θ :=
      (shadowBoundary_fiber_unique hK hξK hγ₀_frD).unique ⟨hx_inf_K, hpi_x_eq⟩ ⟨hγ₀_K, rfl⟩
    have hdist_zero : Tendsto (fun j => dist (γ (φ (ψ j)) θ) (γ₀ θ)) atTop (𝓝 0) := by
      have h1 := hx_tend.dist (tendsto_const_nhds (x := γ₀ θ))
      simpa [hx_eq_γ₀] using h1
    have hge_δ₀ : δ₀ ≤ 0 :=
      ge_of_tendsto hdist_zero (Eventually.of_forall fun j => hφ_dist (ψ j))
    linarith
  -- Step 7: Partition-supremum lower semicontinuity yields `|sh(K, ξ)|_Δ ≤ 12 - η < 12`.
  have hlen_Pk_eq : ∀ k : ℕ,
      cLength Δ (γ k) 0 (2 * Real.pi) = ENNReal.ofReal (f k ξ) := by
    intro k
    have hlen := (obs_polyhedral_silhouette (P k)).2.2.2 hΔ hΔsym h0Δ (hξP_gen k)
    dsimp only [f]
    rw [Set.indicator_of_mem hξΩ, hlen,
      ENNReal.toReal_ofReal ((P k).silhouetteSum_nonneg Δ ξ)]
    exact hlen
  have hlsc : shadowBoundaryLength Δ K ξ ≤ ENNReal.ofReal (12 - η) := by
    calc shadowBoundaryLength Δ K ξ
        = cLength Δ γ₀ 0 (2 * Real.pi) := rfl
      _ ≤ Filter.liminf (fun k => cLength Δ (γ k) 0 (2 * Real.pi)) atTop :=
          cLength_le_liminf hΔ h0Δ hγ_tendsto
      _ = G ξ := by dsimp only [G]; simp_rw [hlen_Pk_eq]
      _ ≤ ENNReal.ofReal (12 - η) := hG_le
  have hlt12 : ENNReal.ofReal (12 - η) < (12 : ℝ≥0∞) := by
    have h12 : (12 : ℝ≥0∞) = ENNReal.ofReal 12 := by norm_num
    rw [h12]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 12)).mpr (by linarith)
  exact ⟨ξ, hξK, hlsc.trans_lt hlt12⟩

end

end Hadwiger3D
