import Solution.Section2_Prelims

open Set Metric Filter Finset
open scoped Topology ENNReal Pointwise

namespace Hadwiger3D

noncomputable section

/-!
# Subsection 3.2: Illuminating Outside the Shadow Boundary (`03/`, Observations 3.2 & 3.3, p. 8)

Formalizes Subsection 3.2 of `03/hadwiger_3d.tex` verbatim:
- **Observation 3.2** (`obs_outside_shadow`):
  - Planar projection `D = π_ξ(K) ⊂ ξ⊥` is a `2`-dimensional convex body (`dim_ℝ ξ⊥ = 2`,
    `0 ∈ int_{ξ⊥}(D)` when `0 ∈ int(K)`),
  - `π_ξ(int(K)) = int_{ξ⊥}(D)`,
  - `sh(K, ξ) = ∂K ∩ π_ξ⁻¹(∂_{ξ⊥}(D))` (proved directly from the tangent-line Definition 2.11!),
  - Every `x ∈ ∂K \ sh(K, ξ)` lies on a line `x + ℝ ξ` meeting `int(K)` and is illuminated
    by `+ξ` or `-ξ`,
  - When `ξ ∈ F(K)`, for every `z ∈ ∂_{ξ⊥}(D)` the fiber `K ∩ π_ξ⁻¹({z})` is a singleton `{x}`
    with `x ∈ sh(K, ξ)`.
- **Observation 3.3** (`obs_shadow_curve_and_length`):
  - When `ξ ∈ F(K)`, `sh(K, ξ)` is compact and `π_ξ|_{sh(K, ξ)} : sh(K, ξ) ≃ₜ ∂_{ξ⊥}(D)` is
    a homeomorphism (and `∂_{ξ⊥}(D) ≃ₜ (ξ⊥ ∩ S²)`, so `sh(K, ξ)` is a simple closed curve),
  - Polar parameterization `γ_ξ : [0, 2π] → sh(K, ξ)` is continuous, bijective on `[0, 2π)`,
    satisfies `γ_ξ(0) = γ_ξ(2π)`, and `γ_ξ(θ)` is the unique point of `sh(K, ξ)` whose
    projection `π_ξ(γ_ξ(θ)) ∈ ∂_{ξ⊥}(D)` lies on the ray from `0` at angle `θ`,
  - Full parameterization independence: for any centrally symmetric convex body `C ⊂ ℝ³` with
    `0 ∈ int(C)`, `|η|_C` is identical across all continuous simple closed parameterizations
    `η : [α, β] → sh(K, ξ)` (`cLength_eq_of_isSimpleClosedParam`), justifying the notation
    `shadowBoundaryLength C K ξ = |γ_ξ|_C`.
-/

/-! ### Orthogonal Projection Helpers on `ξ⊥` -/

/-- Planar projection `D = π_ξ(K) ⊂ ξ⊥` of `K ⊂ ℝ³`. -/
def projPlane (K : Set R3) (ξ : R3) : Set (Perp ξ) :=
  piW ξ '' K

lemma piW_self (ξ : R3) : piW ξ ξ = 0 := by
  apply Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal
  intro x hx
  rw [real_inner_comm]
  exact hx ξ (Submodule.subset_span (mem_singleton ξ))

lemma piW_of_mem_perp {ξ : R3} (z : Perp ξ) : piW ξ (z : R3) = z :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self z

lemma piW_eq_iff_sub_smul (ξ : S2) (x y : R3) :
    piW ξ.1 x = piW ξ.1 y ↔ ∃ s : ℝ, x - y = s • ξ.1 := by
  have hξ_norm : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
  constructor
  · intro h
    have hcoe : (piW ξ.1 x : R3) = (piW ξ.1 y : R3) := congrArg Subtype.val h
    rw [piW_coe_eq_sub_inner hξ_norm x, piW_coe_eq_sub_inner hξ_norm y] at hcoe
    refine ⟨inner ℝ (x - y) ξ.1, ?_⟩
    rw [inner_sub_left, sub_smul]
    calc x - y = (x - inner ℝ x ξ.1 • ξ.1) - (y - inner ℝ y ξ.1 • ξ.1) +
          (inner ℝ x ξ.1 • ξ.1 - inner ℝ y ξ.1 • ξ.1) := by abel
      _ = 0 + (inner ℝ x ξ.1 • ξ.1 - inner ℝ y ξ.1 • ξ.1) := by rw [sub_eq_zero.mpr hcoe]
      _ = inner ℝ x ξ.1 • ξ.1 - inner ℝ y ξ.1 • ξ.1 := zero_add _
  · rintro ⟨s, hs⟩
    have hsub : piW ξ.1 (x - y) = 0 := by rw [hs, map_smul, piW_self, smul_zero]
    rw [map_sub] at hsub
    exact sub_eq_zero.mp hsub

lemma ball_subset_piW_image_ball (ξ p : R3) {r : ℝ} :
    Metric.ball (piW ξ p) r ⊆ piW ξ '' Metric.ball p r := by
  intro z hz
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let q : R3 := p + ((z - piW ξ p : Perp ξ) : R3)
  refine ⟨q, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    have hsub : q - p = ((z - piW ξ p : Perp ξ) : R3) := by simp [q]
    rw [hsub]; simpa using hz
  · simp [q, piW_of_mem_perp]

lemma isOpen_piW_image (ξ : R3) {U : Set R3} (hU : IsOpen U) : IsOpen (piW ξ '' U) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨p, hpU, rfl⟩
  rcases Metric.isOpen_iff.mp hU p hpU with ⟨r, hr, hball⟩
  exact ⟨r, hr, (ball_subset_piW_image_ball ξ p).trans (image_mono hball)⟩

/-! ### Observation 3.2 -/

/-- Exact interior projection identity: `π_ξ(int(K)) = int_{ξ⊥}(π_ξ(K))` for every convex body `K`. -/
theorem piW_image_interior_eq {K : Set R3} (hK : IsConvexBody K) (ξ : S2) :
    piW ξ.1 '' interior K = interior (projPlane K ξ.1) := by
  apply Set.Subset.antisymm
  · exact interior_maximal (image_mono interior_subset) (isOpen_piW_image ξ.1 isOpen_interior)
  · intro z hz_int
    obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
    let z₀ : Perp ξ.1 := piW ξ.1 p₀
    by_cases hzz₀ : z = z₀
    · exact ⟨p₀, hp₀, hzz₀.symm⟩
    · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz_int)
      have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzz₀)
      let δ : ℝ := r / (2 * ‖z - z₀‖)
      have hδ : 0 < δ := div_pos hr (by positivity)
      let z' : Perp ξ.1 := z + δ • (z - z₀)
      have hz'_D : z' ∈ projPlane K ξ.1 := by
        apply hball
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : z' - z = δ • (z - z₀) := by simp [z']
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hδ]
        dsimp only [δ]
        have hne : ‖z - z₀‖ ≠ 0 := hpos.ne'
        field_simp; linarith
      rcases hz'_D with ⟨y', hy'K, hy'eq⟩
      have hden : 0 < 1 + δ := by linarith
      let t : ℝ := δ / (1 + δ)
      have ht0 : 0 < t := div_pos hδ hden
      have ht1 : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      let p : R3 := (1 - t) • y' + t • p₀
      have hp_int : p ∈ interior K :=
        convex_interior_segment_of_mem hK.convex hp₀ hy'K ht0 ht1
      refine ⟨p, hp_int, ?_⟩
      dsimp only [p]
      rw [map_add, map_smul, map_smul, hy'eq]
      have h1mt : 1 - t = 1 / (1 + δ) := by dsimp only [t]; field_simp; ring
      rw [h1mt]
      dsimp only [z', z₀, t]
      rw [smul_add, smul_smul, smul_sub]
      have hc1 : (1 / (1 + δ)) * δ = δ / (1 + δ) := by ring
      have hc2 : 1 / (1 + δ) + δ / (1 + δ) = 1 := by field_simp
      rw [hc1]
      calc (1 / (1 + δ)) • z + ((δ / (1 + δ)) • z - (δ / (1 + δ)) • piW ξ.1 p₀) +
            (δ / (1 + δ)) • piW ξ.1 p₀
          = (1 / (1 + δ) + δ / (1 + δ)) • z := by rw [add_smul]; abel
        _ = z := by rw [hc2, one_smul]

/-- Planar projection `D = π_ξ(K) ⊂ ξ⊥` is a `2`-dimensional convex body. -/
theorem projPlane_isConvexBody {K : Set R3} (hK : IsConvexBody K) (ξ : S2) :
    IsConvexBody (projPlane K ξ.1) ∧ Module.finrank ℝ (Perp ξ.1) = 2 := by
  refine ⟨⟨hK.isCompact.image (piW ξ.1).continuous,
    hK.convex.linear_image (piW ξ.1).toLinearMap, ?_⟩, finrank_perp_eq_two ξ⟩
  rw [← piW_image_interior_eq hK ξ]
  exact hK.interior_nonempty.image (piW ξ.1)

/-- Projection characterization of `sh(K, ξ)`:
`sh(K, ξ) = ∂K ∩ π_ξ⁻¹(∂_{ξ⊥}(D))`. -/
theorem shadowBoundary_eq_frontier_inter_preimage {K : Set R3} (hK : IsConvexBody K) (ξ : S2) :
    shadowBoundary K ξ.1 = frontier K ∩ (piW ξ.1) ⁻¹' frontier (projPlane K ξ.1) := by
  have hD := (projPlane_isConvexBody hK ξ).1
  ext x
  simp only [shadowBoundary, mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
  refine and_congr_right fun hxfr => ?_
  have hxK : x ∈ K := (convexBody_frontier_eq hK ▸ hxfr).1
  have hpx_D : piW ξ.1 x ∈ projPlane K ξ.1 := ⟨x, hxK, rfl⟩
  change dirLine x ξ.1 ∩ interior K = ∅ ↔ piW ξ.1 x ∈ frontier (projPlane K ξ.1)
  rw [convexBody_frontier_eq hD, Set.mem_sdiff, and_iff_right hpx_D, ← piW_image_interior_eq hK ξ]
  constructor
  · intro hdisj ⟨y, hy_int, hy_eq⟩
    obtain ⟨s, hs⟩ := (piW_eq_iff_sub_smul ξ y x).mp hy_eq
    have hy_line : y ∈ dirLine x ξ.1 := ⟨s, eq_add_of_sub_eq' hs⟩
    have hmem : y ∈ dirLine x ξ.1 ∩ interior K := ⟨hy_line, hy_int⟩
    rw [hdisj] at hmem
    exact hmem
  · intro hnot
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    rintro y ⟨⟨t, rfl⟩, hy_int⟩
    exfalso
    apply hnot
    refine ⟨x + t • ξ.1, hy_int, ?_⟩
    rw [map_add, map_smul, piW_self, smul_zero, add_zero]

/-- Singleton fiber property for `ξ ∈ F(K)` and `z ∈ ∂_{ξ⊥}(D)`. -/
theorem shadowBoundary_fiber_unique {K : Set R3} (hK : IsConvexBody K) {ξ : S2}
    (hξ : ξ ∈ segmentFreeDirs K) {z : Perp ξ.1} (hz : z ∈ frontier (projPlane K ξ.1)) :
    ∃! x : R3, x ∈ K ∧ piW ξ.1 x = z := by
  have hD := (projPlane_isConvexBody hK ξ).1
  have hzD : z ∈ projPlane K ξ.1 := (convexBody_frontier_eq hD ▸ hz).1
  rcases hzD with ⟨x₀, hx₀K, hx₀eq⟩
  have hsb_fr : ∀ y ∈ K, piW ξ.1 y = z → y ∈ frontier K := by
    intro y hyK hyeq
    rw [convexBody_frontier_eq hK]
    refine ⟨hyK, fun hy_int => hz.2 ?_⟩
    rw [← piW_image_interior_eq hK ξ]
    exact ⟨y, hy_int, hyeq⟩
  refine ⟨x₀, ⟨hx₀K, hx₀eq⟩, ?_⟩
  rintro x ⟨hxK, hxeq⟩
  by_contra hne
  have hx₀_fr : x₀ ∈ frontier K := hsb_fr x₀ hx₀K hx₀eq
  have hx_fr : x ∈ frontier K := hsb_fr x hxK hxeq
  have hseg : segment ℝ x x₀ ⊆ frontier K := by
    rintro y ⟨a, b, ha, hb, hab, rfl⟩
    refine hsb_fr _ (hK.convex hxK hx₀K ha hb hab) ?_
    rw [map_add, map_smul, map_smul, hxeq, hx₀eq, ← add_smul, hab, one_smul]
  exact hξ x hx_fr x₀ hx₀_fr hne hseg ((piW_eq_iff_sub_smul ξ x₀ x).mp (hx₀eq.trans hxeq.symm))

/-- **Observation 3.2 (`\obslab{outside-shadow-obs}`)**:
Full bundle of all properties in Observation 3.2 of `03/`. -/
theorem obs_outside_shadow {K : Set R3} (hK : IsConvexBody K) (ξ : S2) :
    let D := projPlane K ξ.1
    IsConvexBody D ∧
    Module.finrank ℝ (Perp ξ.1) = 2 ∧
    ((0 : R3) ∈ interior K → (0 : Perp ξ.1) ∈ interior D) ∧
    piW ξ.1 '' interior K = interior D ∧
    shadowBoundary K ξ.1 = frontier K ∩ (piW ξ.1) ⁻¹' frontier D ∧
    (∀ x ∈ frontier K,
      (x ∈ frontier K \ shadowBoundary K ξ.1 ↔
        (dirLine x ξ.1 ∩ interior K).Nonempty) ∧
      (x ∈ frontier K \ shadowBoundary K ξ.1 ↔
        (IlluminatesPoint K ξ.1 x ∨ IlluminatesPoint K (-ξ.1) x))) ∧
    (ξ ∈ segmentFreeDirs K →
      ∀ z ∈ frontier D, ∃! x : R3,
        x ∈ shadowBoundary K ξ.1 ∧ K ∩ (piW ξ.1) ⁻¹' {z} = {x}) := by
  dsimp only
  have hD := projPlane_isConvexBody hK ξ
  have hint_eq := piW_image_interior_eq hK ξ
  have hsb_eq := shadowBoundary_eq_frontier_inter_preimage hK ξ
  have hξ_ne : ξ.1 ≠ 0 := by
    intro h0
    have h1 : ‖ξ.1‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    rw [h0, norm_zero] at h1; norm_num at h1
  refine ⟨hD.1, hD.2,
    fun h0 => hint_eq ▸ ⟨0, h0, map_zero _⟩,
    hint_eq, hsb_eq, ?_, ?_⟩
  · intro x hxfr
    have hx_not_int : x ∉ interior K := hxfr.2
    have hline_iff : x ∈ frontier K \ shadowBoundary K ξ.1 ↔
        (dirLine x ξ.1 ∩ interior K).Nonempty := by
      simp only [Set.mem_sdiff, shadowBoundary, mem_ofPred_eq]
      exact ⟨fun ⟨_, h⟩ => Set.nonempty_iff_ne_empty.mpr fun he => h ⟨hxfr, he⟩,
        fun hne => ⟨hxfr, fun ⟨_, he⟩ => hne.ne_empty he⟩⟩
    refine ⟨hline_iff, hline_iff.trans ?_⟩
    constructor
    · rintro ⟨y, ⟨t, rfl⟩, hy_int⟩
      have ht_ne : t ≠ 0 := by
        intro ht0; rw [ht0, zero_smul, add_zero] at hy_int; exact hx_not_int hy_int
      rcases lt_or_gt_of_ne ht_ne with hneg | hpos
      · right
        exact ⟨neg_ne_zero.mpr hξ_ne, -t, neg_pos.mpr hneg,
          by simpa [smul_neg, neg_smul] using hy_int⟩
      · left
        exact ⟨hξ_ne, t, hpos, hy_int⟩
    · rintro (⟨_, t, _, hy_int⟩ | ⟨_, t, _, hy_int⟩)
      · exact ⟨x + t • ξ.1, ⟨t, rfl⟩, hy_int⟩
      · exact ⟨x + (-t) • ξ.1, ⟨-t, rfl⟩, by simpa [smul_neg, neg_smul] using hy_int⟩
  · intro hξ z hz
    obtain ⟨x₀, ⟨hx₀K, hx₀z⟩, huniq⟩ := shadowBoundary_fiber_unique hK hξ hz
    have hx₀_fr : x₀ ∈ frontier K := by
      rw [convexBody_frontier_eq hK]
      refine ⟨hx₀K, fun hx₀_int => hz.2 ?_⟩
      rw [← hint_eq]
      exact ⟨x₀, hx₀_int, hx₀z⟩
    have hx₀_sb : x₀ ∈ shadowBoundary K ξ.1 := by
      rw [hsb_eq]
      exact ⟨hx₀_fr, by simpa [hx₀z] using hz⟩
    have hset : K ∩ (piW ξ.1) ⁻¹' {z} = {x₀} := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      exact ⟨fun hy => huniq y hy, fun hy => hy ▸ ⟨hx₀K, hx₀z⟩⟩
    refine ⟨x₀, ⟨hx₀_sb, hset⟩, ?_⟩
    rintro y ⟨_, hyset⟩
    have hy_in : y ∈ K ∩ (piW ξ.1) ⁻¹' {z} := by
      rw [hyset]
      exact Set.mem_singleton y
    rw [hset] at hy_in
    exact Set.mem_singleton_iff.mp hy_in

/-! ### Observation 3.3: Polar Parameterization and Simple-Closed-Curve Invariance -/

/-- Every `ξ ∈ S²` admits an orthonormal basis `(e₁, e₂)` of `ξ⊥`. -/
theorem exists_orthonormalPair_perp (ξ : S2) :
    ∃ e1 e2 : Perp ξ.1, IsOrthonormalPair e1 e2 := by
  have hfin : Module.finrank ℝ (Perp ξ.1) = 2 := finrank_perp_eq_two ξ
  let b : OrthonormalBasis (Fin 2) ℝ (Perp ξ.1) :=
    (stdOrthonormalBasis ℝ (Perp ξ.1)).reindex (finCongr hfin)
  exact ⟨b 0, b 1, b.orthonormal.1 0, b.orthonormal.1 1,
    b.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)⟩

lemma norm_uVec_perp {ξ : R3} {e1 e2 : Perp ξ} (he : IsOrthonormalPair e1 e2) (θ : ℝ) :
    ‖uVec e1 e2 θ‖ = 1 := by
  rcases he with ⟨he1, he2, h12⟩
  have hsq : ‖uVec e1 e2 θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    unfold uVec
    rw [inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm e1 e2, h12, he1, he2]
    nlinarith [Real.cos_sq_add_sin_sq θ]
  nlinarith [norm_nonneg (uVec e1 e2 θ)]

private lemma exists_unique_angle_Ico_uVec {ξ : S2} {e1 e2 : Perp ξ.1}
    (he : IsOrthonormalPair e1 e2) :
    Set.BijOn (uVec e1 e2) (Set.Ico 0 (2 * Real.pi)) (Metric.sphere (0 : Perp ξ.1) 1) := by
  have hfin : Module.finrank ℝ (Perp ξ.1) = 2 := finrank_perp_eq_two ξ
  refine ⟨?_, ?_, ?_⟩
  · intro θ _
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_uVec_perp he θ
  · intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hcos : Real.cos θ₁ = Real.cos θ₂ := by
      have h := congrArg (fun v : Perp ξ.1 => inner ℝ e1 v) heq
      dsimp only [uVec] at h
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he.1, he.2.2] at h
      linarith
    have hsin : Real.sin θ₁ = Real.sin θ₂ := by
      have h := congrArg (fun v : Perp ξ.1 => inner ℝ e2 v) heq
      dsimp only [uVec] at h
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he.2.1, real_inner_comm e1 e2, he.2.2] at h
      linarith
    have hexp : Complex.exp ((θ₁ : ℂ) * Complex.I) = Complex.exp ((θ₂ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    have hreal : θ₁ = (k : ℝ) * (2 * Real.pi) + θ₂ := by
      have hre := congrArg (fun z : ℂ => (z * (-Complex.I)).re) hk
      simpa [add_mul, mul_assoc] using hre
    have hk0 : k = 0 := by
      have hpi : 0 < 2 * Real.pi := by positivity
      have hlt1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [hθ₁.2, hθ₂.1]
      have hgt1 : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi) := by linarith [hθ₁.1, hθ₂.2]
      have hk_lt : (k : ℝ) < 1 := lt_of_mul_lt_mul_right hlt1 hpi.le
      have hk_gt : (-1 : ℝ) < (k : ℝ) := lt_of_mul_lt_mul_right hgt1 hpi.le
      have hk_lt' : k < 1 := by exact_mod_cast hk_lt
      have hk_gt' : -1 < k := by exact_mod_cast hk_gt
      omega
    subst hk0
    simp at hreal
    exact hreal
  · intro u hu
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    let v : Fin 2 → Perp ξ.1 := ![e1, e2]
    have horth : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j
      · change inner ℝ e1 e1 = 1; rw [real_inner_self_eq_norm_sq, he.1, one_pow]
      · exact he.2.2
      · change inner ℝ e2 e1 = 0; rw [real_inner_comm e1 e2, he.2.2]
      · change inner ℝ e2 e2 = 1; rw [real_inner_self_eq_norm_sq, he.2.1, one_pow]
    let bas : Module.Basis (Fin 2) ℝ (Perp ξ.1) :=
      basisOfLinearIndependentOfCardEqFinrank horth.linearIndependent (by simp [hfin])
    have hu_basis : u = (bas.repr u 0) • e1 + (bas.repr u 1) • e2 := by
      have hsum := (bas.sum_repr u).symm
      rw [Fin.sum_univ_two] at hsum
      simpa [bas, v] using hsum
    have hcoef0 : bas.repr u 0 = inner ℝ e1 u := by
      conv_rhs => rw [hu_basis]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he.1, he.2.2]; ring
    have hcoef1 : bas.repr u 1 = inner ℝ e2 u := by
      conv_rhs => rw [hu_basis]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he.2.1, real_inner_comm e1 e2, he.2.2]; ring
    have hu_repr : u = (inner ℝ e1 u) • e1 + (inner ℝ e2 u) • e2 := by
      rw [← hcoef0, ← hcoef1]; exact hu_basis
    let a : ℝ := inner ℝ e1 u
    let b' : ℝ := inner ℝ e2 u
    have hab : a ^ 2 + b' ^ 2 = 1 := by
      have hnorm : ‖u‖ ^ 2 = 1 := by rw [hu_norm]; norm_num
      rw [← real_inner_self_eq_norm_sq, hu_repr] at hnorm
      rw [inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
        real_inner_comm e1 e2, he.2.2, he.1, he.2.1] at hnorm
      nlinarith
    let c : ℂ := ⟨a, b'⟩
    have hc_norm : ‖c‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      simp [c]; nlinarith [Real.sqrt_one]
    have hc_ne : c ≠ 0 := by intro h0; rw [h0, norm_zero] at hc_norm; norm_num at hc_norm
    have hcos : Real.cos c.arg = a := by rw [Complex.cos_arg hc_ne, hc_norm, div_one]
    have hsin : Real.sin c.arg = b' := by rw [Complex.sin_arg, hc_norm, div_one]
    by_cases harg : 0 ≤ c.arg
    · refine ⟨c.arg, ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi c) (by linarith [Real.pi_pos])⟩, ?_⟩
      unfold uVec; rw [hcos, hsin, ← hu_repr]
    · push Not at harg
      refine ⟨c.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg c, Real.pi_pos],
        by linarith⟩, ?_⟩
      unfold uVec; rw [Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin, ← hu_repr]

/-- Radial boundary projection `(gauge D (uVec e₁ e₂ θ))⁻¹ • uVec e₁ e₂ θ ∈ ∂_{ξ⊥}(D)`. -/
def polarShadowProj (K : Set R3) (ξ : R3) (e1 e2 : Perp ξ) (θ : ℝ) : Perp ξ :=
  (gauge (projPlane K ξ) (uVec e1 e2 θ))⁻¹ • uVec e1 e2 θ

/-- Polar shadow-boundary curve `γ_ξ : ℝ → ℝ³` with respect to an orthonormal basis `(e₁, e₂)`
of `ξ⊥` (Observation 3.3). -/
def polarShadowCurve (K : Set R3) (ξ : R3) (e1 e2 : Perp ξ) (θ : ℝ) : R3 :=
  Classical.epsilon (fun x : R3 => x ∈ K ∧ piW ξ x = polarShadowProj K ξ e1 e2 θ)

/-- Canonical orthonormal basis `(polarBasis1 ξ, polarBasis2 ξ)` of `ξ⊥`. -/
def polarBasis1 (ξ : S2) : Perp ξ.1 := (exists_orthonormalPair_perp ξ).choose

def polarBasis2 (ξ : S2) : Perp ξ.1 := (exists_orthonormalPair_perp ξ).choose_spec.choose

lemma polarBasis_orthonormal (ξ : S2) : IsOrthonormalPair (polarBasis1 ξ) (polarBasis2 ξ) :=
  (exists_orthonormalPair_perp ξ).choose_spec.choose_spec

/-- Canonical polar parameterization `γ_ξ : ℝ → ℝ³` of `sh(K, ξ)`. -/
def canonicalShadowCurve (K : Set R3) (ξ : S2) : ℝ → R3 :=
  polarShadowCurve K ξ.1 (polarBasis1 ξ) (polarBasis2 ξ)

/-! ### Simple Closed Parameterization Invariance of `|sh(K, ξ)|_C` -/

/-- A continuous simple closed parameterization `η : [α, β] → S` (`α < β`, `η(α) = η(β)`,
continuous on `[α, β]`, and bijective on `[α, β) → S`). -/
def IsSimpleClosedParam (S : Set R3) (η : ℝ → R3) (α β : ℝ) : Prop :=
  α < β ∧ ContinuousOn η (Set.Icc α β) ∧ η α = η β ∧ Set.BijOn η (Set.Ico α β) S

theorem cLength_congr_eqOn (C : Set R3) {η₁ η₂ : ℝ → R3} {α β : ℝ}
    (heq : Set.EqOn η₁ η₂ (Set.Icc α β)) :
    cLength C η₁ α β = cLength C η₂ α β := by
  unfold cLength
  refine iSup_congr fun P => Finset.sum_congr rfl fun r _ => ?_
  have hmem : ∀ i : Fin (P.N + 1), P.t i ∈ Set.Icc α β := fun i =>
    ⟨P.head_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le i)),
     (P.strictMono.monotone (Fin.le_last i)).trans P.last_eq.le⟩
  rw [heq (hmem r.succ), heq (hmem r.castSucc)]

theorem cLength_shift_add (C : Set R3) (η : ℝ → R3) (α β c : ℝ) :
    cLength C (fun t => η (t + c)) α β = cLength C η (α + c) (β + c) := by
  let shiftFwd : StrictPartition α β → StrictPartition (α + c) (β + c) := fun P =>
    { N := P.N
      hN := P.hN
      t := fun i => P.t i + c
      strictMono := fun i j hij => by dsimp only; linarith [P.strictMono hij]
      head_eq := by simp [P.head_eq]
      last_eq := by simp [P.last_eq] }
  let shiftBwd : StrictPartition (α + c) (β + c) → StrictPartition α β := fun Q =>
    { N := Q.N
      hN := Q.hN
      t := fun i => Q.t i - c
      strictMono := fun i j hij => by dsimp only; linarith [Q.strictMono hij]
      head_eq := by linarith [Q.head_eq]
      last_eq := by linarith [Q.last_eq] }
  apply le_antisymm
  · refine iSup_le fun P => ?_
    exact le_iSup_of_le (shiftFwd P) le_rfl
  · refine iSup_le fun Q => ?_
    refine le_iSup_of_le (shiftBwd Q) ?_
    have heq : ∑ r : Fin Q.N,
        ENNReal.ofReal (minkowskiNorm C (η (Q.t r.succ) - η (Q.t r.castSucc))) =
      ∑ r : Fin (shiftBwd Q).N,
        ENNReal.ofReal (minkowskiNorm C (η ((shiftBwd Q).t r.succ + c) -
          η ((shiftBwd Q).t r.castSucc + c))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [shiftBwd]
      simp only [sub_add_cancel]
    exact heq.le

/-- Cyclic basepoint shift of a simple closed parameterization preserves `IsSimpleClosedParam`
and `cLength`. -/
private lemma cyclic_shift_simpleClosedParam {C S : Set R3}
    (hC : IsConvexBody C) (h0C : (0 : R3) ∈ interior C)
    {η : ℝ → R3} {α β : ℝ} (hη : IsSimpleClosedParam S η α β)
    {s : ℝ} (hs : s ∈ Set.Ico α β) :
    let T : ℝ := β - α
    let d : ℝ := β - s
    let η_rot : ℝ → R3 := fun u => if u ≤ d then η (u + s) else η (u + (α - d))
    IsSimpleClosedParam S η_rot 0 T ∧
    η_rot 0 = η s ∧
    cLength C η_rot 0 T = cLength C η α β := by
  rcases hη with ⟨hαβ, hcont, hper, hbij⟩
  intro T d η_rot
  have hT_pos : 0 < T := sub_pos.mpr hαβ
  have hd_pos : 0 < d := sub_pos.mpr hs.2
  have hd_le_T : d ≤ T := by dsimp only [d, T]; linarith [hs.1]
  have heq_left : Set.EqOn η_rot (fun u => η (u + s)) (Set.Icc 0 d) := fun u hu =>
    if_pos hu.2
  have heq_right : Set.EqOn η_rot (fun u => η (u + (α - d))) (Set.Icc d T) := by
    intro u hu
    dsimp only [η_rot]
    split_ifs with hud
    · have hu_eq : u = d := le_antisymm hud hu.1
      subst hu_eq
      have h1 : d + s = β := by dsimp only [d]; ring
      have h2 : d + (α - d) = α := by ring
      rw [h1, h2, hper]
    · rfl
  have hcont_left : ContinuousOn (fun u => η (u + s)) (Set.Icc 0 d) :=
    hcont.comp (continuousOn_id.add continuousOn_const) fun u hu => by
      rw [Set.mem_Icc] at hu ⊢
      exact ⟨by linarith [hs.1], by dsimp only [d] at hu; linarith⟩
  have hcont_right : ContinuousOn (fun u => η (u + (α - d))) (Set.Icc d T) :=
    hcont.comp (continuousOn_id.add continuousOn_const) fun u hu => by
      rw [Set.mem_Icc] at hu ⊢
      exact ⟨by linarith, by dsimp only [d, T] at hu ⊢; linarith [hs.2]⟩
  have hcont_rot : ContinuousOn η_rot (Set.Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro u₀ hu₀ ε hε
    by_cases hu₀_lt : u₀ < d
    · obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousOn_iff.mp hcont_left u₀ ⟨hu₀.1, hu₀_lt.le⟩ ε hε
      refine ⟨min δ₁ (d - u₀), lt_min hδ₁ (sub_pos.mpr hu₀_lt), fun u hu hdist => ?_⟩
      have hud : u ≤ d := by
        rw [Real.dist_eq] at hdist
        have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).2
        linarith
      rw [heq_left ⟨hu.1, hud⟩, heq_left ⟨hu₀.1, hu₀_lt.le⟩]
      exact hb₁ u ⟨hu.1, hud⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
    · push Not at hu₀_lt
      by_cases hu₀_gt : d < u₀
      · obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousOn_iff.mp hcont_right u₀ ⟨hu₀_gt.le, hu₀.2⟩ ε hε
        refine ⟨min δ₂ (u₀ - d), lt_min hδ₂ (sub_pos.mpr hu₀_gt), fun u hu hdist => ?_⟩
        have hdu : d ≤ u := by
          rw [Real.dist_eq] at hdist
          have := (abs_lt.mp (lt_of_lt_of_le hdist (min_le_right _ _))).1
          linarith
        rw [heq_right ⟨hdu, hu.2⟩, heq_right ⟨hu₀_gt.le, hu₀.2⟩]
        exact hb₂ u ⟨hdu, hu.2⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
      · have hu₀_eq : u₀ = d := le_antisymm (not_lt.mp hu₀_gt) hu₀_lt
        subst hu₀_eq
        obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.continuousOn_iff.mp hcont_left d ⟨hd_pos.le, le_rfl⟩ ε hε
        obtain ⟨δ₂, hδ₂, hb₂⟩ := Metric.continuousOn_iff.mp hcont_right d ⟨le_rfl, hd_le_T⟩ ε hε
        refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu hdist => ?_⟩
        rcases le_total u d with hud | hdu
        · rw [heq_left ⟨hu.1, hud⟩, heq_left ⟨hd_pos.le, le_rfl⟩]
          exact hb₁ u ⟨hu.1, hud⟩ (lt_of_lt_of_le hdist (min_le_left _ _))
        · rw [heq_right ⟨hdu, hu.2⟩, heq_right ⟨le_rfl, hd_le_T⟩]
          exact hb₂ u ⟨hdu, hu.2⟩ (lt_of_lt_of_le hdist (min_le_right _ _))
  have h0_val : η_rot 0 = η s := by
    dsimp only [η_rot]
    rw [if_pos hd_pos.le, zero_add]
  have hT_val : η_rot T = η s := by
    rw [heq_right ⟨hd_le_T, le_rfl⟩]
    dsimp only
    have : T + (α - d) = s := by dsimp only [T, d]; ring
    rw [this]
  have hbij_rot : Set.BijOn η_rot (Set.Ico 0 T) S := by
    let rotIdx : ℝ → ℝ := fun u => if u < d then u + s else u + (α - d)
    have hrot_eq : ∀ u ∈ Set.Ico 0 T, η_rot u = η (rotIdx u) := by
      intro u hu
      dsimp only [η_rot, rotIdx]
      by_cases hlt : u < d
      · rw [if_pos hlt.le, if_pos hlt]
      · by_cases heq : u = d
        · subst heq
          rw [if_pos le_rfl, if_neg (lt_irrefl d)]
          have h1 : d + s = β := by dsimp only [d]; ring
          have h2 : d + (α - d) = α := by ring
          rw [h1, h2, hper]
        · have hgt : d < u := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          rw [if_neg (not_le.mpr hgt), if_neg hlt]
    have hrot_bij : Set.BijOn rotIdx (Set.Ico 0 T) (Set.Ico α β) := by
      refine ⟨?_, ?_, ?_⟩
      · intro u hu
        dsimp only [rotIdx]
        split_ifs with hlt
        · exact ⟨by linarith [hs.1, hu.1], by dsimp only [d] at hlt; linarith⟩
        · exact ⟨by linarith, by dsimp only [T, d] at hu ⊢; linarith [hu.2, hs.2]⟩
      · intro u₁ hu₁ u₂ hu₂ heq_r
        dsimp only [rotIdx] at heq_r
        split_ifs at heq_r with h1 h2 h2
        · linarith
        · exfalso; dsimp only [T, d] at hu₂; linarith [hu₁.1, hu₂.2]
        · exfalso; dsimp only [T, d] at hu₁; linarith [hu₂.1, hu₁.2]
        · linarith
      · intro t ht
        by_cases hst : s ≤ t
        · refine ⟨t - s, ⟨by linarith, by dsimp only [T]; linarith [ht.2, hs.1]⟩, ?_⟩
          dsimp only [rotIdx]
          rw [if_pos (by dsimp only [d]; linarith [ht.2])]
          ring
        · push Not at hst
          refine ⟨d + (t - α), ⟨by linarith [ht.1], by dsimp only [T, d]; linarith⟩, ?_⟩
          dsimp only [rotIdx]
          rw [if_neg (by linarith [ht.1])]
          ring
    exact (hbij.comp hrot_bij).congr fun u hu => (hrot_eq u hu).symm
  have hlen_eq : cLength C η_rot 0 T = cLength C η α β := by
    rw [cLength_add hC h0C η_rot hd_pos.le hd_le_T,
      cLength_congr_eqOn C heq_left, cLength_shift_add C η 0 d s,
      cLength_congr_eqOn C heq_right, cLength_shift_add C η d T (α - d)]
    have h1 : 0 + s = s := zero_add s
    have h2 : d + s = β := by dsimp only [d]; ring
    have h3 : d + (α - d) = α := by ring
    have h4 : T + (α - d) = s := by dsimp only [T, d]; ring
    rw [h1, h2, h3, h4, add_comm, ← cLength_add hC h0C η hs.1 hs.2.le]
  exact ⟨⟨hT_pos, hcont_rot, h0_val.trans hT_val.symm, hbij_rot⟩, h0_val, hlen_eq⟩

/-- Continuous injection on an open interval `(α, β)` is either strictly monotone or strictly
anti-monotone (proved via the Intermediate Value Theorem). -/
private lemma continuousOn_injOn_Ioo_strictMono_or_strictAnti {α β : ℝ} (hαβ : α < β)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Ioo α β)) (hinj : Set.InjOn φ (Set.Ioo α β)) :
    StrictMonoOn φ (Set.Ioo α β) ∨ StrictAntiOn φ (Set.Ioo α β) := by
  have htriple : ∀ {a b c : ℝ}, a ∈ Set.Ioo α β → b ∈ Set.Ioo α β → c ∈ Set.Ioo α β →
      a < b → b < c → (φ a < φ b ∧ φ b < φ c) ∨ (φ c < φ b ∧ φ b < φ a) := by
    intro a b c ha hb hc hab hbc
    have hne_ab : φ a ≠ φ b := fun h => hab.ne (hinj ha hb h)
    have hne_bc : φ b ≠ φ c := fun h => hbc.ne (hinj hb hc h)
    have hne_ac : φ a ≠ φ c := fun h => (hab.trans hbc).ne (hinj ha hc h)
    have hcont_ab : ContinuousOn φ (Set.Icc a b) :=
      hcont.mono fun x hx => ⟨lt_of_lt_of_le ha.1 hx.1, lt_of_le_of_lt hx.2 hb.2⟩
    have hcont_bc : ContinuousOn φ (Set.Icc b c) :=
      hcont.mono fun x hx => ⟨lt_of_lt_of_le hb.1 hx.1, lt_of_le_of_lt hx.2 hc.2⟩
    rcases lt_or_gt_of_ne hne_ab with hab' | hab' <;>
      rcases lt_or_gt_of_ne hne_bc with hbc' | hbc'
    · exact Or.inl ⟨hab', hbc'⟩
    · exfalso
      rcases lt_or_gt_of_ne hne_ac with hac' | hac'
      · obtain ⟨z, hz_mem, hφz⟩ := intermediate_value_Icc hab.le hcont_ab ⟨hac'.le, hbc'.le⟩
        have hz_Ioo : z ∈ Set.Ioo α β := ⟨lt_of_lt_of_le ha.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hb.2⟩
        exact (lt_of_le_of_lt hz_mem.2 hbc).ne (hinj hz_Ioo hc hφz)
      · obtain ⟨z, hz_mem, hφz⟩ := intermediate_value_Icc' hbc.le hcont_bc ⟨hac'.le, hab'.le⟩
        have hz_Ioo : z ∈ Set.Ioo α β := ⟨lt_of_lt_of_le hb.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hc.2⟩
        exact (lt_of_lt_of_le hab hz_mem.1).ne (hinj ha hz_Ioo hφz.symm)
    · exfalso
      rcases lt_or_gt_of_ne hne_ac with hac' | hac'
      · obtain ⟨z, hz_mem, hφz⟩ := intermediate_value_Icc hbc.le hcont_bc ⟨hab'.le, hac'.le⟩
        have hz_Ioo : z ∈ Set.Ioo α β := ⟨lt_of_lt_of_le hb.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hc.2⟩
        exact (lt_of_lt_of_le hab hz_mem.1).ne (hinj ha hz_Ioo hφz.symm)
      · obtain ⟨z, hz_mem, hφz⟩ := intermediate_value_Icc' hab.le hcont_ab ⟨hbc'.le, hac'.le⟩
        have hz_Ioo : z ∈ Set.Ioo α β := ⟨lt_of_lt_of_le ha.1 hz_mem.1, lt_of_le_of_lt hz_mem.2 hb.2⟩
        exact (lt_of_le_of_lt hz_mem.2 hbc).ne (hinj hz_Ioo hc hφz)
    · exact Or.inr ⟨hbc', hab'⟩
  have hiff_triple : ∀ {a b c : ℝ}, a ∈ Set.Ioo α β → b ∈ Set.Ioo α β → c ∈ Set.Ioo α β →
      a < b → b < c → (φ a < φ b ↔ φ b < φ c) ∧ (φ a < φ b ↔ φ a < φ c) := by
    intro a b c ha hb hc hab hbc
    rcases htriple ha hb hc hab hbc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨⟨fun _ => h2, fun _ => h1⟩, ⟨fun _ => h1.trans h2, fun _ => h1⟩⟩
    · exact ⟨⟨fun h => absurd h (not_lt.mpr h2.le), fun h => absurd h (not_lt.mpr h1.le)⟩,
        ⟨fun h => absurd h (not_lt.mpr h2.le), fun h => absurd h (not_lt.mpr (h1.trans h2).le)⟩⟩
  let m₁ : ℝ := (2 * α + β) / 3
  let m₂ : ℝ := (α + 2 * β) / 3
  have hm₁ : m₁ ∈ Set.Ioo α β := ⟨by dsimp [m₁]; linarith, by dsimp [m₁]; linarith⟩
  have hm₂ : m₂ ∈ Set.Ioo α β := ⟨by dsimp [m₂]; linarith, by dsimp [m₂]; linarith⟩
  have hm12 : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
  have hsame : ∀ {x y : ℝ}, x ∈ Set.Ioo α β → y ∈ Set.Ioo α β → x < y →
      (φ x < φ y ↔ φ m₁ < φ m₂) := by
    intro x y hx hy hxy
    let p : ℝ := (α + min x m₁) / 2
    have hp_lt_x : p < x := by dsimp [p]; linarith [hx.1, min_le_left x m₁]
    have hp_lt_m1 : p < m₁ := by dsimp [p]; linarith [hm₁.1, min_le_right x m₁]
    have hp : p ∈ Set.Ioo α β := ⟨by dsimp [p]; linarith [lt_min hx.1 hm₁.1], hp_lt_x.trans hx.2⟩
    have h1 := (hiff_triple hp hx hy hp_lt_x hxy).1
    have h2 := (hiff_triple hp hm₁ hm₂ hp_lt_m1 hm12).1
    have h3 : φ p < φ x ↔ φ p < φ m₁ := by
      rcases lt_trichotomy x m₁ with hlt | rfl | hgt
      · exact (hiff_triple hp hx hm₁ hp_lt_x hlt).2
      · exact Iff.rfl
      · exact (hiff_triple hp hm₁ hx hp_lt_m1 hgt).2.symm
    exact h1.symm.trans (h3.trans h2)
  have hne_m : φ m₁ ≠ φ m₂ := fun h => hm12.ne (hinj hm₁ hm₂ h)
  rcases lt_or_gt_of_ne hne_m with hpos | hneg
  · left
    intro x hx y hy hxy
    exact (hsame hx hy hxy).mpr hpos
  · right
    intro x hx y hy hxy
    have hnot : ¬ φ x < φ y := fun h => not_lt_of_gt hneg ((hsame hx hy hxy).mp h)
    exact lt_of_le_of_ne (not_lt.mp hnot) fun heq => hxy.ne (hinj hx hy heq.symm)

/-- Basepoint-aligned reparameterization inequality: if two simple closed parameterizations
`(η₁, α₁, β₁)` and `(η₂, α₂, β₂)` of `S` share the same basepoint `η₁ α₁ = η₂ α₂`, and
`C = -C`, then `cLength C η₁ α₁ β₁ ≤ cLength C η₂ α₂ β₂`. -/
private lemma cLength_le_of_matching_basepoint {C S : Set R3}
    (hC_symm : ∀ x : R3, x ∈ C ↔ -x ∈ C)
    {η₁ η₂ : ℝ → R3} {α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : IsSimpleClosedParam S η₁ α₁ β₁)
    (h₂ : IsSimpleClosedParam S η₂ α₂ β₂)
    (hbase : η₁ α₁ = η₂ α₂) :
    cLength C η₁ α₁ β₁ ≤ cLength C η₂ α₂ β₂ := by
  rcases h₁ with ⟨hαβ₁, hcont₁, hper₁, hbij₁⟩
  rcases h₂ with ⟨hαβ₂, hcont₂, hper₂, hbij₂⟩
  -- For `t ∈ (α₁, β₁)`, let `φ t` be the unique parameter in `[α₂, β₂)` with `η₂ (φ t) = η₁ t`.
  have hex_φ : ∀ t ∈ Set.Ioo α₁ β₁, ∃ u ∈ Set.Ioo α₂ β₂, η₂ u = η₁ t := by
    intro t ht
    have ht_Ico : t ∈ Set.Ico α₁ β₁ := ⟨ht.1.le, ht.2⟩
    obtain ⟨u, hu_Ico, hu_eq⟩ := hbij₂.surjOn (hbij₁.mapsTo ht_Ico)
    have hu_ne : u ≠ α₂ := by
      intro huα
      subst huα
      have : η₁ t = η₁ α₁ := hu_eq.symm.trans hbase.symm
      exact ht.1.ne' (hbij₁.injOn ht_Ico ⟨le_rfl, hαβ₁⟩ this)
    exact ⟨u, ⟨lt_of_le_of_ne hu_Ico.1 hu_ne.symm, hu_Ico.2⟩, hu_eq⟩
  let φ : ℝ → ℝ := fun t =>
    if ht : t ∈ Set.Ioo α₁ β₁ then (hex_φ t ht).choose else α₂
  have hφ_mem : ∀ {t : ℝ}, t ∈ Set.Ioo α₁ β₁ → φ t ∈ Set.Ioo α₂ β₂ := by
    intro t ht; dsimp only [φ]; rw [dif_pos ht]; exact (hex_φ t ht).choose_spec.1
  have hφ_eq : ∀ {t : ℝ}, t ∈ Set.Ioo α₁ β₁ → η₂ (φ t) = η₁ t := by
    intro t ht; dsimp only [φ]; rw [dif_pos ht]; exact (hex_φ t ht).choose_spec.2
  have hφ_inj : Set.InjOn φ (Set.Ioo α₁ β₁) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have hη_eq : η₁ t₁ = η₁ t₂ := (hφ_eq ht₁).symm.trans ((congrArg η₂ heq).trans (hφ_eq ht₂))
    exact hbij₁.injOn ⟨ht₁.1.le, ht₁.2⟩ ⟨ht₂.1.le, ht₂.2⟩ hη_eq
  -- Sequential compactness of `[α₂, β₂]` proves continuity of `φ` on `(α₁, β₁)`.
  have hφ_cont : ContinuousOn φ (Set.Ioo α₁ β₁) := by
    intro t₀ ht₀
    rw [continuousWithinAt_iff_continuousAt (isOpen_Ioo.mem_nhds ht₀)]
    rw [ContinuousAt, tendsto_iff_seq_tendsto]
    intro tseq htseq_tend
    by_contra hnot_tend
    rw [Metric.tendsto_atTop] at hnot_tend
    push Not at hnot_tend
    rcases hnot_tend with ⟨ε, hε, hbad⟩
    have hev_in : ∀ᶠ n in atTop, tseq n ∈ Set.Ioo α₁ β₁ :=
      htseq_tend.eventually (isOpen_Ioo.mem_nhds ht₀)
    rcases Filter.eventually_atTop.mp hev_in with ⟨N₀, hN₀⟩
    have hpick : ∀ k : ℕ, ∃ n : ℕ, N₀ + k ≤ n ∧ ε ≤ dist (φ (tseq n)) (φ t₀) :=
      fun k => hbad (N₀ + k)
    choose nseq hn_ge hn_dist using hpick
    have hu_in_Icc : ∀ k : ℕ, φ (tseq (nseq k)) ∈ Set.Icc α₂ β₂ := fun k => by
      have hn_k := hn_ge k
      have ht_in := hN₀ (nseq k) (by omega)
      exact ⟨(hφ_mem ht_in).1.le, (hφ_mem ht_in).2.le⟩
    obtain ⟨u_star, hu_star_Icc, ψ, hψ_mono, hu_tend⟩ :=
      isCompact_Icc.tendsto_subseq hu_in_Icc
    have ht_sub_tend : Tendsto (fun k => tseq (nseq (ψ k))) atTop (𝓝 t₀) :=
      htseq_tend.comp (tendsto_atTop_mono (fun k => by
        have h1 : k ≤ ψ k := hψ_mono.id_le k
        have h2 := hn_ge (ψ k)
        change k ≤ nseq (ψ k)
        omega) tendsto_id)
    have hη2_tend : Tendsto (fun k => η₂ (φ (tseq (nseq (ψ k))))) atTop (𝓝 (η₂ u_star)) :=
      (hcont₂.continuousWithinAt hu_star_Icc).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
          (Eventually.of_forall fun k => hu_in_Icc (ψ k)))
    have hη1_tend : Tendsto (fun k => η₁ (tseq (nseq (ψ k)))) atTop (𝓝 (η₁ t₀)) :=
      (hcont₁.continuousWithinAt ⟨ht₀.1.le, ht₀.2.le⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_sub_tend
          (Eventually.of_forall fun k => by
            have h2 := hn_ge (ψ k)
            have h := hN₀ (nseq (ψ k)) (by omega)
            exact ⟨h.1.le, h.2.le⟩))
    have hval_eq : ∀ k : ℕ, η₂ (φ (tseq (nseq (ψ k)))) = η₁ (tseq (nseq (ψ k))) := fun k => by
      have h2 := hn_ge (ψ k)
      exact hφ_eq (hN₀ (nseq (ψ k)) (by omega))
    have hη_star : η₂ u_star = η₁ t₀ :=
      tendsto_nhds_unique hη2_tend (by simpa [hval_eq] using hη1_tend)
    have hu_star_ne_β : u_star ≠ β₂ := by
      intro hub
      subst hub
      have : η₁ t₀ = η₁ α₁ := hη_star.symm.trans (hper₂.symm.trans hbase.symm)
      exact ht₀.1.ne' (hbij₁.injOn ⟨ht₀.1.le, ht₀.2⟩ ⟨le_rfl, hαβ₁⟩ this)
    have hu_star_Ico : u_star ∈ Set.Ico α₂ β₂ :=
      ⟨hu_star_Icc.1, lt_of_le_of_ne hu_star_Icc.2 hu_star_ne_β⟩
    have hu_eq_φt0 : u_star = φ t₀ :=
      hbij₂.injOn hu_star_Ico ⟨(hφ_mem ht₀).1.le, (hφ_mem ht₀).2⟩
        (hη_star.trans (hφ_eq ht₀).symm)
    have hdist_ge : ε ≤ dist u_star (φ t₀) :=
      ge_of_tendsto (hu_tend.dist tendsto_const_nhds)
        (Eventually.of_forall fun k => hn_dist (ψ k))
    rw [hu_eq_φt0, dist_self] at hdist_ge
    linarith
  -- Apply IVT monotonicity dichotomy to transport every `StrictPartition α₁ β₁` to `StrictPartition α₂ β₂`.
  rcases continuousOn_injOn_Ioo_strictMono_or_strictAnti hαβ₁ hφ_cont hφ_inj with hmono | hanti
  · refine iSup_le fun P => ?_
    let q : Fin (P.N + 1) → ℝ := fun i =>
      if hi0 : i = 0 then α₂
      else if hil : i = Fin.last P.N then β₂
      else φ (P.t i)
    have hP_int : ∀ {i : Fin (P.N + 1)}, i ≠ 0 → i ≠ Fin.last P.N → P.t i ∈ Set.Ioo α₁ β₁ := by
      intro i hi0 hil
      have h0i : 0 < i := Fin.pos_iff_ne_zero.mpr hi0
      have hil' : i < Fin.last P.N := lt_of_le_of_ne (Fin.le_last i) hil
      exact ⟨by linarith [P.head_eq, P.strictMono h0i],
        by linarith [P.last_eq, P.strictMono hil']⟩
    have hq_strict : StrictMono q := by
      intro i j hij
      have hj0 : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
      have hil : i ≠ Fin.last P.N := (lt_of_lt_of_le hij (Fin.le_last j)).ne
      dsimp only [q]
      rw [dif_neg hil, dif_neg hj0]
      by_cases hi0 : i = 0
      · rw [dif_pos hi0]
        by_cases hjl : j = Fin.last P.N
        · rw [dif_pos hjl]; exact hαβ₂
        · rw [dif_neg hjl]; exact (hφ_mem (hP_int hj0 hjl)).1
      · rw [dif_neg hi0]
        by_cases hjl : j = Fin.last P.N
        · rw [dif_pos hjl]; exact (hφ_mem (hP_int hi0 hil)).2
        · rw [dif_neg hjl]; exact hmono (hP_int hi0 hil) (hP_int hj0 hjl) (P.strictMono hij)
    have hq0 : q 0 = α₂ := by simp [q]
    have hqlast : q (Fin.last P.N) = β₂ := by
      dsimp only [q]
      have hne : (Fin.last P.N : Fin (P.N + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; have := P.hN; omega
      simp [hne]
    let Q : StrictPartition α₂ β₂ := ⟨P.N, P.hN, q, hq_strict, hq0, hqlast⟩
    have hval : ∀ i : Fin (P.N + 1), η₂ (q i) = η₁ (P.t i) := by
      intro i
      dsimp only [q]
      split_ifs with hi0 hil
      · subst hi0; rw [P.head_eq, hbase]
      · subst hil; rw [P.last_eq, ← hper₂, ← hbase, hper₁]
      · exact hφ_eq (hP_int hi0 hil)
    have hsum_eq : ∑ r : Fin P.N, ENNReal.ofReal (minkowskiNorm C (η₁ (P.t r.succ) - η₁ (P.t r.castSucc))) =
        ∑ r : Fin Q.N, ENNReal.ofReal (minkowskiNorm C (η₂ (Q.t r.succ) - η₂ (Q.t r.castSucc))) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [Q]
      rw [hval r.succ, hval r.castSucc]
    rw [hsum_eq]
    exact le_iSup (fun R : StrictPartition α₂ β₂ =>
      ∑ r : Fin R.N, ENNReal.ofReal (minkowskiNorm C (η₂ (R.t r.succ) - η₂ (R.t r.castSucc)))) Q
  · refine iSup_le fun P => ?_
    let revIdx : Fin (P.N + 1) → Fin (P.N + 1) := fun i => ⟨P.N - i.val, by omega⟩
    let q : Fin (P.N + 1) → ℝ := fun i =>
      if hi0 : i = 0 then α₂
      else if hil : i = Fin.last P.N then β₂
      else φ (P.t (revIdx i))
    have hrev_int : ∀ {i : Fin (P.N + 1)}, i ≠ 0 → i ≠ Fin.last P.N →
        P.t (revIdx i) ∈ Set.Ioo α₁ β₁ := by
      intro i hi0 hil
      have hi_pos : 0 < i.val := Nat.pos_of_ne_zero fun h => hi0 (Fin.ext h)
      have hi_lt : i.val < P.N := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) fun h => hil (Fin.ext h)
      have h0r : (0 : Fin (P.N + 1)) < revIdx i := by change 0 < P.N - i.val; omega
      have hrl : revIdx i < Fin.last P.N := by change P.N - i.val < P.N; omega
      exact ⟨by linarith [P.head_eq, P.strictMono h0r],
        by linarith [P.last_eq, P.strictMono hrl]⟩
    have hq_strict : StrictMono q := by
      intro i j hij
      have hj0 : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le i) hij).ne'
      have hil : i ≠ Fin.last P.N := (lt_of_lt_of_le hij (Fin.le_last j)).ne
      dsimp only [q]
      rw [dif_neg hil, dif_neg hj0]
      by_cases hi0 : i = 0
      · rw [dif_pos hi0]
        by_cases hjl : j = Fin.last P.N
        · rw [dif_pos hjl]; exact hαβ₂
        · rw [dif_neg hjl]; exact (hφ_mem (hrev_int hj0 hjl)).1
      · rw [dif_neg hi0]
        by_cases hjl : j = Fin.last P.N
        · rw [dif_pos hjl]; exact (hφ_mem (hrev_int hi0 hil)).2
        · rw [dif_neg hjl]
          have hrev_gt : revIdx j < revIdx i := by
            have hij_v : i.val < j.val := hij
            have hj_le : j.val ≤ P.N := Nat.le_of_lt_succ j.isLt
            change P.N - j.val < P.N - i.val
            omega
          exact hanti (hrev_int hj0 hjl) (hrev_int hi0 hil) (P.strictMono hrev_gt)
    have hq0 : q 0 = α₂ := by simp [q]
    have hqlast : q (Fin.last P.N) = β₂ := by
      dsimp only [q]
      have hne : (Fin.last P.N : Fin (P.N + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; have := P.hN; omega
      simp [hne]
    let Q : StrictPartition α₂ β₂ := ⟨P.N, P.hN, q, hq_strict, hq0, hqlast⟩
    have hval : ∀ i : Fin (P.N + 1), η₂ (q i) = η₁ (P.t (revIdx i)) := by
      intro i
      dsimp only [q]
      split_ifs with hi0 hil
      · subst hi0
        have hr0 : revIdx 0 = Fin.last P.N := by ext; simp [revIdx]
        rw [hr0, P.last_eq, ← hper₁, hbase]
      · subst hil
        have hrl : revIdx (Fin.last P.N) = 0 := by ext; simp [revIdx]
        rw [hrl, P.head_eq, ← hper₂, ← hbase]
      · exact hφ_eq (hrev_int hi0 hil)
    let eRev : Fin P.N ≃ Fin P.N :=
      { toFun := fun r => ⟨P.N - 1 - r.val, by omega⟩
        invFun := fun r => ⟨P.N - 1 - r.val, by omega⟩
        left_inv := fun r => by ext; dsimp only; omega
        right_inv := fun r => by ext; dsimp only; omega }
    have hsum_eq : ∑ r : Fin P.N, ENNReal.ofReal (minkowskiNorm C (η₁ (P.t r.succ) - η₁ (P.t r.castSucc))) =
        ∑ r : Fin Q.N, ENNReal.ofReal (minkowskiNorm C (η₂ (Q.t r.succ) - η₂ (Q.t r.castSucc))) := by
      dsimp only [Q]
      rw [← Equiv.sum_comp eRev]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hval r.succ, hval r.castSucc]
      have hs1 : revIdx r.succ = (eRev r).castSucc := by
        ext; simp only [revIdx, eRev, Equiv.coe_fn_mk, Fin.val_succ, Fin.val_castSucc]; omega
      have hs2 : revIdx r.castSucc = (eRev r).succ := by
        ext; simp only [revIdx, eRev, Equiv.coe_fn_mk, Fin.val_succ, Fin.val_castSucc]; omega
      rw [hs1, hs2]
      unfold minkowskiNorm
      rw [gauge_sub_symm hC_symm]
    rw [hsum_eq]
    exact le_iSup (fun R : StrictPartition α₂ β₂ =>
      ∑ r : Fin R.N, ENNReal.ofReal (minkowskiNorm C (η₂ (R.t r.succ) - η₂ (R.t r.castSucc)))) Q

/-- **Full parameterization independence of `|sh(K, ξ)|_C`** (Observation 3.3, lines 578–581):
For any centrally symmetric convex body `C ⊂ ℝ³` with `0 ∈ int(C)` and any two continuous simple
closed parameterizations `(η₁, α₁, β₁)` and `(η₂, α₂, β₂)` of the same curve `S ⊂ ℝ³`,
`cLength C η₁ α₁ β₁ = cLength C η₂ α₂ β₂`. -/
theorem cLength_eq_of_isSimpleClosedParam {C S : Set R3}
    (hC : IsConvexBody C) (hC_symm : ∀ x : R3, x ∈ C ↔ -x ∈ C)
    (h0C : (0 : R3) ∈ interior C)
    {η₁ η₂ : ℝ → R3} {α₁ β₁ α₂ β₂ : ℝ}
    (h₁ : IsSimpleClosedParam S η₁ α₁ β₁)
    (h₂ : IsSimpleClosedParam S η₂ α₂ β₂) :
    cLength C η₁ α₁ β₁ = cLength C η₂ α₂ β₂ := by
  have hα₁_S : η₁ α₁ ∈ S := h₁.2.2.2.mapsTo ⟨le_rfl, h₁.1⟩
  obtain ⟨s₂, hs₂, hs₂_eq⟩ := h₂.2.2.2.surjOn hα₁_S
  obtain ⟨h₂_rot, hbase_rot, hlen_rot⟩ := cyclic_shift_simpleClosedParam hC h0C h₂ hs₂
  have hbase_match : η₁ α₁ = _ := hs₂_eq.symm.trans hbase_rot.symm
  rw [← hlen_rot]
  exact le_antisymm
    (cLength_le_of_matching_basepoint hC_symm h₁ h₂_rot hbase_match)
    (cLength_le_of_matching_basepoint hC_symm h₂_rot h₁ hbase_match.symm)

/-- **`C`-length of the shadow boundary `|sh(K, ξ)|_C`** (Observation 3.3):
Defined via the canonical polar parameterization `γ_ξ : [0, 2π] → sh(K, ξ)`, and proved below
to be independent of the choice of simple closed parameterization of `sh(K, ξ)`. -/
def shadowBoundaryLength (C K : Set R3) (ξ : S2) : ℝ≥0∞ :=
  cLength C (canonicalShadowCurve K ξ) 0 (2 * Real.pi)

/-- **Observation 3.3 (`\obslab{outside-shadow}`)**:
Complete formalization of Observation 3.3 of `03/`:
1. `sh(K, ξ)` is compact and `π_ξ|_{sh(K, ξ)} : sh(K, ξ) ≃ₜ ∂_{ξ⊥}(D)` is a homeomorphism
   (with `∂_{ξ⊥}(D) ≃ₜ (ξ⊥ ∩ S²)`, so `sh(K, ξ)` is homeomorphic to a circle).
2. For every orthonormal basis `(e₁, e₂)` of `ξ⊥`, `polarShadowCurve K ξ.1 e₁ e₂` is continuous,
   satisfies `IsSimpleClosedParam (shadowBoundary K ξ.1) (polarShadowCurve K ξ.1 e₁ e₂) 0 (2π)`
   (continuous on `[0, 2π]`, bijective on `[0, 2π)`, `γ_ξ(0) = γ_ξ(2π)`), and `γ_ξ(θ)` is the
   unique point of `sh(K, ξ)` whose projection `π_ξ(γ_ξ(θ)) ∈ ∂_{ξ⊥}(D)` lies on the open ray
   `{r • uVec e₁ e₂ θ | r > 0}`.
3. For every centrally symmetric convex body `C ⊂ ℝ³` with `0 ∈ int(C)` and every simple closed
   parameterization `η : [α, β] → sh(K, ξ)`, `shadowBoundaryLength C K ξ = cLength C η α β`. -/
theorem obs_shadow_curve_and_length {K : Set R3} (hK : IsConvexBody K)
    (h0 : (0 : R3) ∈ interior K) {ξ : S2} (hξ : ξ ∈ segmentFreeDirs K) :
    let D := projPlane K ξ.1
    IsCompact (shadowBoundary K ξ.1) ∧
    (∃ (homeoProj : shadowBoundary K ξ.1 ≃ₜ frontier D),
      ∀ x : shadowBoundary K ξ.1, (homeoProj x).1 = piW ξ.1 x.1) ∧
    Nonempty (shadowBoundary K ξ.1 ≃ₜ Metric.sphere (0 : Perp ξ.1) 1) ∧
    (∀ (e1 e2 : Perp ξ.1), IsOrthonormalPair e1 e2 →
      Continuous (polarShadowCurve K ξ.1 e1 e2) ∧
      IsSimpleClosedParam (shadowBoundary K ξ.1) (polarShadowCurve K ξ.1 e1 e2) 0 (2 * Real.pi) ∧
      (∀ θ : ℝ, ∃! x : R3, x ∈ shadowBoundary K ξ.1 ∧
        ∃ r : ℝ, 0 < r ∧ piW ξ.1 x = r • uVec e1 e2 θ) ∧
      (∀ θ : ℝ, polarShadowCurve K ξ.1 e1 e2 θ ∈ shadowBoundary K ξ.1 ∧
        piW ξ.1 (polarShadowCurve K ξ.1 e1 e2 θ) = polarShadowProj K ξ.1 e1 e2 θ)) ∧
    (∀ {C : Set R3}, IsConvexBody C → (∀ x : R3, x ∈ C ↔ -x ∈ C) → (0 : R3) ∈ interior C →
      ∀ {η : ℝ → R3} {α β : ℝ}, IsSimpleClosedParam (shadowBoundary K ξ.1) η α β →
        shadowBoundaryLength C K ξ = cLength C η α β) := by
  dsimp only
  let D : Set (Perp ξ.1) := projPlane K ξ.1
  have hD : IsConvexBody D := (projPlane_isConvexBody hK ξ).1
  have h0D : (0 : Perp ξ.1) ∈ interior D := (obs_outside_shadow hK ξ).2.2.1 h0
  have h0nhds : D ∈ 𝓝 (0 : Perp ξ.1) := mem_interior_iff_mem_nhds.mp h0D
  have hDabs : Absorbent ℝ D := absorbent_nhds_zero h0nhds
  have hsb_eq := shadowBoundary_eq_frontier_inter_preimage hK ξ
  have hsb_closed : IsClosed (shadowBoundary K ξ.1) := by
    rw [hsb_eq]
    exact isClosed_frontier.inter (isClosed_frontier.preimage (piW ξ.1).continuous)
  have hsb_comp : IsCompact (shadowBoundary K ξ.1) :=
    hK.isCompact.of_isClosed_subset hsb_closed fun x hx =>
      (convexBody_frontier_eq hK ▸ hx.1).1
  have : CompactSpace (shadowBoundary K ξ.1) := isCompact_iff_compactSpace.mp hsb_comp
  -- Homeomorphism `π_ξ|_{sh(K, ξ)} : sh(K, ξ) ≃ₜ ∂_{ξ⊥}(D)`.
  have hsb_proj_fr : ∀ x : shadowBoundary K ξ.1, piW ξ.1 x.1 ∈ frontier D := fun x => by
    let y : R3 := x.1
    have hx_mem : y ∈ shadowBoundary K ξ.1 := x.2
    rw [hsb_eq] at hx_mem
    exact hx_mem.2
  let f : shadowBoundary K ξ.1 → frontier D := fun x => ⟨piW ξ.1 x.1, hsb_proj_fr x⟩
  have hf_cont : Continuous f := ((piW ξ.1).continuous.comp continuous_subtype_val).subtype_mk _
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hfeq
      have huniq := shadowBoundary_fiber_unique hK hξ (hsb_proj_fr ⟨x₁, hx₁⟩)
      have hx₁K : x₁ ∈ K := (convexBody_frontier_eq hK ▸ hx₁.1).1
      have hx₂K : x₂ ∈ K := (convexBody_frontier_eq hK ▸ hx₂.1).1
      exact Subtype.ext (huniq.unique ⟨hx₁K, rfl⟩ ⟨hx₂K, (congrArg Subtype.val hfeq).symm⟩)
    · rintro ⟨z, hz⟩
      obtain ⟨x, ⟨hxK, hpx⟩, _⟩ := shadowBoundary_fiber_unique hK hξ hz
      have hxfr : x ∈ frontier K := by
        rw [convexBody_frontier_eq hK]
        refine ⟨hxK, fun hxint => hz.2 ?_⟩
        rw [← piW_image_interior_eq hK ξ]
        exact ⟨x, hxint, hpx⟩
      have hxsb : x ∈ shadowBoundary K ξ.1 := by
        rw [hsb_eq]
        refine ⟨hxfr, ?_⟩
        change piW ξ.1 x ∈ frontier D
        rwa [hpx]
      exact ⟨⟨x, hxsb⟩, Subtype.ext hpx⟩
  let homeoProj : shadowBoundary K ξ.1 ≃ₜ frontier D :=
    hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  -- Radial homeomorphism `(ξ⊥ ∩ S²) ≃ₜ ∂_{ξ⊥}(D)`.
  obtain ⟨R₀, hR₀⟩ := hD.isBounded.subset_closedBall (0 : Perp ξ.1)
  let R : ℝ := max R₀ 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hD_ball : D ⊆ Metric.closedBall (0 : Perp ξ.1) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hg_pos : ∀ {z : Perp ξ.1}, z ≠ 0 → 0 < gauge D z := fun {z} hz =>
    lt_of_lt_of_le (div_pos (norm_pos_iff.mpr hz) hR_pos)
      (le_gauge_of_subset_closedBall hDabs hR_pos.le hD_ball)
  have hg_cont : Continuous (gauge D) := continuous_gauge hD.convex h0nhds
  have hrad_fr : ∀ {u : Perp ξ.1}, u ≠ 0 → (gauge D u)⁻¹ • u ∈ frontier D := by
    intro u hu
    have hpos := hg_pos hu
    have hgeq : gauge D ((gauge D u)⁻¹ • u) = 1 := by
      rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    exact (gauge_eq_one_iff_mem_frontier hD.convex h0nhds).mp hgeq
  have hfr_ne0 : ∀ {z : Perp ξ.1}, z ∈ frontier D → z ≠ 0 :=
    fun hz h0eq => hz.2 (h0eq.symm ▸ h0D)
  let radTo : Metric.sphere (0 : Perp ξ.1) 1 → frontier D := fun u =>
    ⟨(gauge D u.1)⁻¹ • u.1, hrad_fr (by
      intro h0; have := mem_sphere_zero_iff_norm.mp u.2; rw [h0, norm_zero] at this; norm_num at this)⟩
  let radInv : frontier D → Metric.sphere (0 : Perp ξ.1) 1 := fun z =>
    ⟨‖z.1‖⁻¹ • z.1, by
      have hpos : 0 < ‖z.1‖ := norm_pos_iff.mpr (hfr_ne0 z.2)
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']⟩
  have homeoRad_left : Function.LeftInverse radInv radTo := by
    intro u
    apply Subtype.ext
    have hu_norm : ‖u.1‖ = 1 := mem_sphere_zero_iff_norm.mp u.2
    have hu_ne : u.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
    have hpos : 0 < (gauge D u.1)⁻¹ := inv_pos.mpr (hg_pos hu_ne)
    change ‖(gauge D u.1)⁻¹ • u.1‖⁻¹ • ((gauge D u.1)⁻¹ • u.1) = u.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hu_norm, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ (hg_pos hu_ne).ne', one_smul]
  have homeoRad_right : Function.RightInverse radInv radTo := by
    intro z
    apply Subtype.ext
    have hz_ne : z.1 ≠ 0 := hfr_ne0 z.2
    have hpos : 0 < ‖z.1‖ := norm_pos_iff.mpr hz_ne
    have hgz : gauge D z.1 = 1 := (gauge_eq_one_iff_mem_frontier hD.convex h0nhds).mpr z.2
    change (gauge D (‖z.1‖⁻¹ • z.1))⁻¹ • (‖z.1‖⁻¹ • z.1) = z.1
    rw [gauge_smul_of_nonneg (inv_nonneg.mpr hpos.le), smul_eq_mul, hgz, mul_one, inv_inv,
      smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  let homeoRad : Metric.sphere (0 : Perp ξ.1) 1 ≃ₜ frontier D :=
    { toFun := radTo
      invFun := radInv
      left_inv := homeoRad_left
      right_inv := homeoRad_right
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        have hinv : Continuous (fun u : Metric.sphere (0 : Perp ξ.1) 1 => (gauge D u.1)⁻¹) := by
          refine (hg_cont.comp continuous_subtype_val).inv₀ fun u => (hg_pos ?_).ne'
          intro h0; have := mem_sphere_zero_iff_norm.mp u.2; rw [h0, norm_zero] at this; norm_num at this
        exact hinv.smul continuous_subtype_val
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have hinv : Continuous (fun z : frontier D => ‖z.1‖⁻¹) :=
          (continuous_subtype_val.norm).inv₀ fun z => norm_ne_zero_iff.mpr (hfr_ne0 z.2)
        exact hinv.smul continuous_subtype_val }
  -- Polar curve properties for any orthonormal pair `(e₁, e₂)` of `ξ⊥`.
  have hpolar_all : ∀ (e1 e2 : Perp ξ.1), IsOrthonormalPair e1 e2 →
      Continuous (polarShadowCurve K ξ.1 e1 e2) ∧
      IsSimpleClosedParam (shadowBoundary K ξ.1) (polarShadowCurve K ξ.1 e1 e2) 0 (2 * Real.pi) ∧
      (∀ θ : ℝ, ∃! x : R3, x ∈ shadowBoundary K ξ.1 ∧
        ∃ r : ℝ, 0 < r ∧ piW ξ.1 x = r • uVec e1 e2 θ) ∧
      (∀ θ : ℝ, polarShadowCurve K ξ.1 e1 e2 θ ∈ shadowBoundary K ξ.1 ∧
        piW ξ.1 (polarShadowCurve K ξ.1 e1 e2 θ) = polarShadowProj K ξ.1 e1 e2 θ) := by
    intro e1 e2 he
    have hu_ne : ∀ θ, uVec e1 e2 θ ≠ 0 := fun θ h0 => by
      have := norm_uVec_perp he θ; rw [h0, norm_zero] at this; norm_num at this
    have hproj_fr : ∀ θ, polarShadowProj K ξ.1 e1 e2 θ ∈ frontier D := fun θ =>
      hrad_fr (hu_ne θ)
    have hcurve_prop : ∀ θ, polarShadowCurve K ξ.1 e1 e2 θ ∈ K ∧
        piW ξ.1 (polarShadowCurve K ξ.1 e1 e2 θ) = polarShadowProj K ξ.1 e1 e2 θ := fun θ =>
      Classical.epsilon_spec (shadowBoundary_fiber_unique hK hξ (hproj_fr θ)).exists
    have hcurve_sb : ∀ θ, polarShadowCurve K ξ.1 e1 e2 θ ∈ shadowBoundary K ξ.1 ∧
        piW ξ.1 (polarShadowCurve K ξ.1 e1 e2 θ) = polarShadowProj K ξ.1 e1 e2 θ := by
      intro θ
      have hfrK : polarShadowCurve K ξ.1 e1 e2 θ ∈ frontier K := by
        rw [convexBody_frontier_eq hK]
        refine ⟨(hcurve_prop θ).1, fun hint => (hproj_fr θ).2 ?_⟩
        rw [← piW_image_interior_eq hK ξ]
        exact ⟨_, hint, (hcurve_prop θ).2⟩
      refine ⟨?_, (hcurve_prop θ).2⟩
      rw [hsb_eq]
      refine ⟨hfrK, ?_⟩
      change piW ξ.1 (polarShadowCurve K ξ.1 e1 e2 θ) ∈ frontier D
      rw [(hcurve_prop θ).2]
      exact hproj_fr θ
    have hproj_cont : Continuous (polarShadowProj K ξ.1 e1 e2) := by
      unfold polarShadowProj
      have hu_cont : Continuous (uVec e1 e2) :=
        (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
      exact ((hg_cont.comp hu_cont).inv₀ fun θ => (hg_pos (hu_ne θ)).ne').smul hu_cont
    have hcurve_eq : polarShadowCurve K ξ.1 e1 e2 =
        fun θ => (homeoProj.symm ⟨polarShadowProj K ξ.1 e1 e2 θ, hproj_fr θ⟩).1 := by
      funext θ
      have h1 := hcurve_sb θ
      have h2 : homeoProj ⟨polarShadowCurve K ξ.1 e1 e2 θ, h1.1⟩ =
          ⟨polarShadowProj K ξ.1 e1 e2 θ, hproj_fr θ⟩ := Subtype.ext h1.2
      have h3 := congrArg homeoProj.symm h2
      rw [Homeomorph.symm_apply_apply] at h3
      exact congrArg Subtype.val h3
    have hcurve_cont : Continuous (polarShadowCurve K ξ.1 e1 e2) := by
      rw [hcurve_eq]
      exact continuous_subtype_val.comp
        (homeoProj.symm.continuous.comp (hproj_cont.subtype_mk hproj_fr))
    have hper : polarShadowCurve K ξ.1 e1 e2 0 = polarShadowCurve K ξ.1 e1 e2 (2 * Real.pi) := by
      have hp0 : polarShadowProj K ξ.1 e1 e2 0 = polarShadowProj K ξ.1 e1 e2 (2 * Real.pi) := by
        simp [polarShadowProj, uVec]
      exact (shadowBoundary_fiber_unique hK hξ (hproj_fr 0)).unique (hcurve_prop 0)
        ⟨(hcurve_prop (2 * Real.pi)).1, (hcurve_prop (2 * Real.pi)).2.trans hp0.symm⟩
    have hbij_u := exists_unique_angle_Ico_uVec he
    have hbij_curve : Set.BijOn (polarShadowCurve K ξ.1 e1 e2)
        (Set.Ico 0 (2 * Real.pi)) (shadowBoundary K ξ.1) := by
      refine ⟨fun θ _ => (hcurve_sb θ).1, ?_, ?_⟩
      · intro θ₁ hθ₁ θ₂ hθ₂ heq
        have hproj_eq : polarShadowProj K ξ.1 e1 e2 θ₁ = polarShadowProj K ξ.1 e1 e2 θ₂ :=
          (hcurve_prop θ₁).2.symm.trans ((congrArg (piW ξ.1) heq).trans (hcurve_prop θ₂).2)
        have hu1_sph : uVec e1 e2 θ₁ ∈ Metric.sphere (0 : Perp ξ.1) 1 := hbij_u.mapsTo hθ₁
        have hu2_sph : uVec e1 e2 θ₂ ∈ Metric.sphere (0 : Perp ξ.1) 1 := hbij_u.mapsTo hθ₂
        have hrad_eq : radTo ⟨uVec e1 e2 θ₁, hu1_sph⟩ = radTo ⟨uVec e1 e2 θ₂, hu2_sph⟩ :=
          Subtype.ext hproj_eq
        have hu_eq : uVec e1 e2 θ₁ = uVec e1 e2 θ₂ :=
          congrArg Subtype.val (homeoRad.injective hrad_eq)
        exact hbij_u.injOn hθ₁ hθ₂ hu_eq
      · intro x hx
        have hpx_fr : piW ξ.1 x ∈ frontier D := hsb_proj_fr ⟨x, hx⟩
        let u_sph : Metric.sphere (0 : Perp ξ.1) 1 := radInv ⟨piW ξ.1 x, hpx_fr⟩
        obtain ⟨θ, hθ, hθeq⟩ := hbij_u.surjOn u_sph.2
        have hz_eq : polarShadowProj K ξ.1 e1 e2 θ = piW ξ.1 x := by
          unfold polarShadowProj
          rw [hθeq]
          exact congrArg Subtype.val (homeoRad_right ⟨piW ξ.1 x, hpx_fr⟩)
        refine ⟨θ, hθ, ?_⟩
        exact (shadowBoundary_fiber_unique hK hξ hpx_fr).unique
          ⟨(hcurve_prop θ).1, (hcurve_prop θ).2.trans hz_eq⟩
          ⟨(convexBody_frontier_eq hK ▸ hx.1).1, rfl⟩
    have hray_uniq : ∀ θ : ℝ, ∃! x : R3, x ∈ shadowBoundary K ξ.1 ∧
        ∃ r : ℝ, 0 < r ∧ piW ξ.1 x = r • uVec e1 e2 θ := by
      intro θ
      refine ⟨polarShadowCurve K ξ.1 e1 e2 θ,
        ⟨(hcurve_sb θ).1, (gauge D (uVec e1 e2 θ))⁻¹, inv_pos.mpr (hg_pos (hu_ne θ)),
          (hcurve_sb θ).2⟩, ?_⟩
      rintro y ⟨hysb, r, hr, hy_ray⟩
      have hy_frD : piW ξ.1 y ∈ frontier D := hsb_proj_fr ⟨y, hysb⟩
      have hgy : gauge D (piW ξ.1 y) = 1 :=
        (gauge_eq_one_iff_mem_frontier hD.convex h0nhds).mpr hy_frD
      rw [hy_ray, gauge_smul_of_nonneg hr.le, smul_eq_mul] at hgy
      have hr_eq : r = (gauge D (uVec e1 e2 θ))⁻¹ :=
        eq_inv_of_mul_eq_one_left hgy
      have hy_proj : piW ξ.1 y = polarShadowProj K ξ.1 e1 e2 θ := by
        rw [hy_ray, hr_eq]; rfl
      exact (shadowBoundary_fiber_unique hK hξ (hproj_fr θ)).unique
        ⟨(convexBody_frontier_eq hK ▸ hysb.1).1, hy_proj⟩ (hcurve_prop θ)
    exact ⟨hcurve_cont, ⟨by positivity, hcurve_cont.continuousOn, hper, hbij_curve⟩,
      hray_uniq, hcurve_sb⟩
  refine ⟨hsb_comp, ⟨homeoProj, fun _ => rfl⟩, ⟨homeoProj.trans homeoRad.symm⟩,
    hpolar_all, ?_⟩
  intro C hC hC_symm h0C η α β hη
  have hcanon := (hpolar_all (polarBasis1 ξ) (polarBasis2 ξ) (polarBasis_orthonormal ξ)).2.1
  exact cLength_eq_of_isSimpleClosedParam hC hC_symm h0C hcanon hη

end

end Hadwiger3D
