import Solution.Background.SphericalApplications
import Solution.Background.Sym3
import Solution.Background.ELR.SegmentFree

open Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal Pointwise

namespace Hadwiger3D

noncomputable section

/-!
# Section 2: Preliminaries and Illumination Equivalence (`03/`, pp. 3–7)

Formalizes Section 2 of Aiger–Har-Peled–Žužić (`03/hadwiger_3d.tex`) in manuscript order:
- Equations (2.1)–(2.2) & spherical cap positivity (`σSphere_cap_eq`, `σSphere_cap_pos`).
- **Lemma 2.1** (`lemma_fatou_sphere`, `lemma_fatou_sphere_real`): Fatou's lemma on `S²`.
- **Definition 2.2** (`IsConvexBody`): compact convex set with nonempty interior.
- **Definition 2.3** (`posHomothet`, `CoveredByHomothets`, `coveringNumber`): smaller positive
  homothets and the covering number `c(K)`.
- **Definition 2.4** (`unitCube`, `IsAffineCube`): affine cubes `M([-1, 1]³) + b`.
- **Definition 2.5** (`IlluminatesPoint`, `IlluminatesBoundary`): boundary illumination by
  nonzero vectors `u₁, …, u_m ∈ ℝ³ \ {0}`.
- **Definition 2.6** (`supportFn`, `widthDir`, `meanWidth`, `meanWidth_eq_two_expect_supportFn`):
  support function and mean width `w̄(C) = 𝔼_u[h_C(u) + h_C(-u)] = 2 𝔼_u[h_C(u)]`.
- **Definition 2.7** & **Lemma 2.8** (`minkowskiGauge`, `minkowskiNorm`, `lemma_gauge_props`):
  Minkowski gauge `μ_C` and norm `‖·‖_C` and all properties in Lemma 2.8.
- **Definition 2.9** (`centralSymmetral`, `meanWidth_centralSymmetral`): central symmetral
  `Δ = ½(K - K)` with `Δ = -Δ`, `0 ∈ int(Δ)`, `h_Δ(u) = ½(h_K(u) + h_K(-u))`, and `w̄(Δ) = w̄(K)`.
- **Definition 2.10** (`StrictPartition`, `cLength`): `C`-length `|γ|_C` over strictly
  increasing partitions `α = t₀ < t₁ < … < t_N = β`, plus subcurve additivity, continuity,
  and lower semicontinuity.
- **Definition 2.11** (`IsTangentLine`, `shadowBoundary`): shadow boundary `sh(K, ξ)` defined via
  tangent lines `{x ∈ ∂K : (x + ℝ ξ) ∩ int(K) = ∅}`.
- **Definition 2.12** (`IsSegmentFree`, `segmentFreeDirs`) & **Theorem 2.13**
  (`theorem_elr_segment_free_measure_zero`): Ewald–Larman–Rogers theorem `σ(S² \ F(K)) = 0`.
- **Lemma 2.14 (i)–(ii)** (`lemma_separation_closest_point`, `lemma_supporting_hyperplane`).
- **Proposition 2.15** (`Prop215_i`–`Prop215_iv`; full 4-way proof in
  `Solution/AppendixA1_IlluminationEquiv.lean`).
- **Fact 2.16** (`fact_coveringNumber_affine_invariant`): `c(Φ(K)) = c(K)`.
- **Observation 2.17** (`obs_affineCube_coveringNumber_eq_eight`): `c(K) = 8` for affine cubes.
-/

/-! ### Equations (2.1)–(2.2): Spherical Coordinates and Cap Positivity -/

/-- Strict positivity of spherical cap measure (from Equation (2.2), `σ(S² ∩ B̄(u₀, δ)) = δ² / 4`):
for every `u₀ ∈ S²` and `δ ∈ (0, 2]`, `σ(S² ∩ B̄(u₀, δ)) = ENNReal.ofReal (δ² / 4)` with `δ² / 4 > 0`. -/
theorem σSphere_cap_pos (u₀ : S2) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    σSphere {u : S2 | dist u.1 u₀.1 ≤ δ} = ENNReal.ofReal (δ ^ 2 / 4) ∧
    0 < δ ^ 2 / 4 :=
  ⟨σSphere_cap_eq u₀ hδ0.le hδ2, by positivity⟩

/-! ### Lemma 2.1: Fatou's Lemma on `S²` -/

/-- **Lemma 2.1 (Fatou's lemma on `S²`, `ℝ≥0∞`-valued)**:
For any sequence of measurable functions `f : ℕ → S² → [0, ∞]`,
`∫⁻ ξ, liminf_{k → ∞} f_k(ξ) dσ(ξ) ≤ liminf_{k → ∞} ∫⁻ ξ, f_k(ξ) dσ(ξ)`. -/
theorem lemma_fatou_sphere {f : ℕ → S2 → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    ∫⁻ ξ : S2, Filter.liminf (fun k => f k ξ) atTop ∂σSphere ≤
      Filter.liminf (fun k => ∫⁻ ξ : S2, f k ξ ∂σSphere) atTop :=
  MeasureTheory.lintegral_liminf_le hf

/-- **Lemma 2.1 (Fatou's lemma on `S²`, nonnegative real functions `S² → [0, ∞)`)**:
For any sequence of nonnegative measurable `σ`-integrable functions `f_k : S² → [0, ∞)`,
`∫⁻ ξ, liminf_{k → ∞} ENNReal.ofReal (f_k ξ) dσ(ξ) ≤ liminf_{k → ∞} ENNReal.ofReal (𝔼_ξ[f_k(ξ)])`. -/
theorem lemma_fatou_sphere_real {f : ℕ → S2 → ℝ}
    (hf_meas : ∀ k, Measurable (f k))
    (hf_nonneg : ∀ k ξ, 0 ≤ f k ξ)
    (hf_int : ∀ k, Integrable (f k) σSphere) :
    ∫⁻ ξ : S2, Filter.liminf (fun k => ENNReal.ofReal (f k ξ)) atTop ∂σSphere ≤
      Filter.liminf (fun k => ENNReal.ofReal (∫ ξ : S2, f k ξ ∂σSphere)) atTop := by
  have h1 := lemma_fatou_sphere (fun k => (hf_meas k).ennreal_ofReal)
  have h2 : (fun k => ∫⁻ ξ : S2, ENNReal.ofReal (f k ξ) ∂σSphere) =
      fun k => ENNReal.ofReal (∫ ξ : S2, f k ξ ∂σSphere) := by
    funext k
    exact (ofReal_integral_eq_lintegral_ofReal (hf_int k)
      (Eventually.of_forall (hf_nonneg k))).symm
  rwa [h2] at h1

/-! ### Definition 2.2: Convex Body and Basic Topological Properties -/

/-- **Definition 2.2 (Convex body)**:
A subset `K` of a normed real vector space is a *convex body* if `K` is compact, convex,
and has nonempty interior `int(K) ≠ ∅`. -/
def IsConvexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : Set E) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

lemma IsConvexBody.isCompact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : IsCompact C := hC.1

lemma IsConvexBody.convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : Convex ℝ C := hC.2.1

lemma IsConvexBody.interior_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : (interior C).Nonempty := hC.2.2

lemma IsConvexBody.isClosed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : IsClosed C := hC.1.isClosed

lemma IsConvexBody.isBounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : Bornology.IsBounded C := hC.1.isBounded

lemma IsConvexBody.nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : C.Nonempty := hC.2.2.mono interior_subset

lemma IsConvexBody.convex_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : Convex ℝ (interior C) := hC.2.1.interior

theorem convex_interior_segment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {p x : E}
    (hp : p ∈ interior C) (hx : x ∈ closure C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C :=
  hC.combo_closure_interior_mem_interior hx hp (sub_nonneg.mpr ht1) ht0 (sub_add_cancel 1 t)

theorem convex_interior_segment_of_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : Convex ℝ C) {p x : E}
    (hp : p ∈ interior C) (hx : x ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C :=
  convex_interior_segment hC hp (subset_closure hx) ht0 ht1

theorem convexBody_closure_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : closure (interior C) = C := by
  rw [hC.convex.closure_interior_eq_closure_of_nonempty_interior hC.interior_nonempty,
    hC.isClosed.closure_eq]

theorem convexBody_frontier_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) : frontier C = C \ interior C := by
  rw [frontier, hC.isClosed.closure_eq]

theorem convexBody_frontier_compact_nonempty {C : Set R3} (hC : IsConvexBody C) :
    IsCompact (frontier C) ∧ (frontier C).Nonempty := by
  refine ⟨hC.isCompact.of_isClosed_subset isClosed_frontier
    (by rw [convexBody_frontier_eq hC]; exact sdiff_subset), ?_⟩
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have hopen : IsOpen C := by
    have hsub : C ⊆ interior C := fun x hx => by
      by_contra hnot
      have : x ∈ frontier C := by rw [convexBody_frontier_eq hC]; exact ⟨hx, hnot⟩
      rw [hne] at this; exact this
    exact interior_eq_iff_isOpen.mp (subset_antisymm interior_subset hsub)
  rcases isClopen_iff.mp ⟨hC.isClosed, hopen⟩ with hCempty | hCuniv
  · exact hC.nonempty.ne_empty hCempty
  · obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : R3)
    let e0 : R3 := EuclideanSpace.single 0 1
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let y : R3 := (|R| + 1) • e0
    have hy : y ∈ C := by rw [hCuniv]; trivial
    have hle : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hy
    have hy_norm : ‖y‖ = |R| + 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he0, mul_one]
    linarith [le_abs_self R]

theorem IsConvexBody.affine_image {K : Set R3} (hK : IsConvexBody K)
    (M : R3 ≃L[ℝ] R3) (b : R3) :
    IsConvexBody ((fun x => M x + b) '' K) := by
  let f : R3 ≃ₜ R3 := M.toHomeomorph.trans (Homeomorph.addRight b)
  have hf_eq : (fun x => M x + b) = f := rfl
  refine ⟨hK.isCompact.image f.continuous, ?_, ?_⟩
  · have hlin : Convex ℝ (M '' K) := hK.convex.linear_image M.toLinearMap
    simpa [Set.image_image, Function.comp, add_comm] using hlin.translate b
  · rw [hf_eq, ← f.image_interior]
    exact hK.interior_nonempty.image f

theorem IsConvexBody.linear_image {K : Set R3} (hK : IsConvexBody K) (M : R3 ≃L[ℝ] R3) :
    IsConvexBody (M '' K) := by
  simpa using hK.affine_image M 0

theorem IsConvexBody.translate {K : Set R3} (hK : IsConvexBody K) (b : R3) :
    IsConvexBody ((fun x => x + b) '' K) := by
  simpa using hK.affine_image (ContinuousLinearEquiv.refl ℝ R3) b

/-! ### Definition 2.3: Smaller Positive Homothets and Covering Number `c(K)` -/

/-- A positive homothet `λ K + v = {λ x + v | x ∈ K}` of `K ⊂ ℝ³`. -/
def posHomothet (K : Set R3) (lam : ℝ) (v : R3) : Set R3 :=
  (fun x => lam • x + v) '' K

/-- Predicate that `S` is a *smaller positive homothet* of `K`: `S = λ K + v` with `λ ∈ (0, 1)`. -/
def IsSmallerPosHomothet (K S : Set R3) : Prop :=
  ∃ (lam : ℝ) (v : R3), 0 < lam ∧ lam < 1 ∧ S = posHomothet K lam v

/-- Predicate that `K` is covered by `m ≥ 1` smaller positive homothets `λ_i K + v_i`
with `λ_1, …, λ_m ∈ (0, 1)`. -/
def CoveredByHomothets (K : Set R3) (m : ℕ) : Prop :=
  1 ≤ m ∧ ∃ (lam : Fin m → ℝ) (v : Fin m → R3),
    (∀ i : Fin m, 0 < lam i ∧ lam i < 1) ∧
    K ⊆ ⋃ i : Fin m, posHomothet K (lam i) (v i)

/-- **Definition 2.3 (Covering number `c(K)`)**:
The smallest integer `m ≥ 1` for which `K` is covered by `m` smaller positive homothets
`λ₁ K + v₁, …, λ_m K + v_m` with `λ_i ∈ (0, 1)`. -/
def coveringNumber (K : Set R3) : ℕ :=
  sInf {m : ℕ | CoveredByHomothets K m}

/-- Every convex body `K ⊂ ℝ³` admits a finite covering by smaller positive homothets,
ensuring `c(K)` is always attained on `{m ≥ 1 | CoveredByHomothets K m}`. -/
theorem exists_coveredByHomothets {K : Set R3} (hK : IsConvexBody K) :
    ∃ m : ℕ, CoveredByHomothets K m := by
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  let U : R3 → Set R3 := fun c => Metric.ball c (r / 2)
  have hcover : K ⊆ ⋃ c ∈ K, U c := fun x hx =>
    mem_biUnion hx (Metric.mem_ball_self (half_pos hr))
  obtain ⟨F, hFK, hF_fin, hF_cov⟩ :=
    hK.isCompact.elim_finite_subcover_image (fun c _ => Metric.isOpen_ball) hcover
  classical
  let s : Finset R3 := hF_fin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK.nonempty
    have hx_mem := hF_cov hx₀
    rw [mem_iUnion₂] at hx_mem
    obtain ⟨c, hcF, _⟩ := hx_mem
    exact ⟨c, hF_fin.mem_toFinset.mpr hcF⟩
  let m : ℕ := Fintype.card s
  have hm : 1 ≤ m := by
    dsimp only [m]
    rw [Fintype.card_coe]
    exact Finset.card_pos.mpr hs_ne
  let e : Fin m ≃ s := (Fintype.equivFin s).symm
  refine ⟨m, hm, fun _ => 1 / 2, fun i => (e i).1 - (1 / 2 : ℝ) • p₀,
    fun _ => ⟨by norm_num, by norm_num⟩, ?_⟩
  intro x hxK
  have hx_mem := hF_cov hxK
  rw [mem_iUnion₂] at hx_mem
  obtain ⟨c, hcF, hxc⟩ := hx_mem
  let idx : Fin m := e.symm ⟨c, hF_fin.mem_toFinset.mpr hcF⟩
  have hce : (e idx).1 = c := by simp [idx]
  rw [mem_iUnion]
  refine ⟨idx, p₀ + (2 : ℝ) • (x - c), ?_, ?_⟩
  · apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : p₀ + (2 : ℝ) • (x - c) - p₀ = (2 : ℝ) • (x - c) := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    rw [Metric.mem_ball, dist_eq_norm] at hxc
    linarith
  · dsimp only
    rw [hce]
    ext j
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

theorem coveringNumber_spec {K : Set R3} (hK : IsConvexBody K) :
    CoveredByHomothets K (coveringNumber K) ∧
    (∀ m : ℕ, CoveredByHomothets K m → coveringNumber K ≤ m) :=
  ⟨Nat.sInf_mem (exists_coveredByHomothets hK), fun _ hm => Nat.sInf_le hm⟩

theorem coveringNumber_eq_iff {K : Set R3} (hK : IsConvexBody K) {n : ℕ} :
    coveringNumber K = n ↔
      CoveredByHomothets K n ∧ ∀ m : ℕ, m < n → ¬ CoveredByHomothets K m := by
  obtain ⟨hmem, hmin⟩ := coveringNumber_spec hK
  constructor
  · rintro rfl
    exact ⟨hmem, fun m hm hc => not_le_of_gt hm (hmin m hc)⟩
  · rintro ⟨hn, hlt⟩
    apply le_antisymm (hmin n hn)
    by_contra hgt
    push Not at hgt
    exact hlt (coveringNumber K) hgt hmem

/-! ### Definition 2.4: Affine Cubes (Parallelepipeds) -/

/-- The standard centered cube `[-1, 1]³ ⊂ ℝ³`. -/
def unitCube : Set R3 :=
  {x : R3 | ∀ i : Fin 3, |x i| ≤ 1}

/-- **Definition 2.4 (Affine cube / parallelepiped)**:
`K = M([-1, 1]³) + b` for some invertible linear map `M ∈ GL₃(ℝ)` and `b ∈ ℝ³`. -/
def IsAffineCube (K : Set R3) : Prop :=
  ∃ (M : R3 ≃L[ℝ] R3) (b : R3), K = (fun x => M x + b) '' unitCube

lemma unitCube_eq_pi :
    unitCube = (WithLp.equiv 2 (Fin 3 → ℝ)) ⁻¹' Set.pi Set.univ (fun _ => Set.Icc (-1 : ℝ) 1) := by
  ext x
  simp only [unitCube, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, abs_le]
  rfl

lemma isCompact_unitCube : IsCompact unitCube := by
  rw [unitCube_eq_pi]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ => isCompact_Icc)

lemma convex_unitCube : Convex ℝ unitCube := by
  intro x hx y hy a b ha hb hab i
  calc |(a • x + b • y) i|
      = |a * x i + b * y i| := rfl
    _ ≤ |a * x i| + |b * y i| := abs_add_le _ _
    _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * 1 + b * 1 := by gcongr; exacts [hx i, hy i]
    _ = 1 := by linarith

lemma closedBall_subset_unitCube : unitBall ⊆ unitCube := by
  intro x hx i
  rw [unitBall, Metric.mem_closedBall, dist_zero_right] at hx
  exact (PiLp.norm_apply_le x i).trans hx

lemma isConvexBody_unitCube : IsConvexBody unitCube := by
  refine ⟨isCompact_unitCube, convex_unitCube, 0, ?_⟩
  exact mem_interior.mpr ⟨Metric.ball 0 1,
    Metric.ball_subset_closedBall.trans closedBall_subset_unitCube,
    Metric.isOpen_ball, Metric.mem_ball_self zero_lt_one⟩

/-! ### Definition 2.5: Boundary Illumination -/

/-- **Definition 2.5 (Point illumination)**:
A nonzero vector `u ∈ ℝ³ \ {0}` illuminates `x ∈ ∂K` if `x + t u ∈ int(K)` for some `t > 0`. -/
def IlluminatesPoint (K : Set R3) (u x : R3) : Prop :=
  u ≠ 0 ∧ ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K

/-- **Definition 2.5 (Boundary illumination)**:
A family `u : Fin m → ℝ³` of nonzero vectors illuminates `∂K` if `u_i ≠ 0` for all `i`
and every `x ∈ ∂K` is illuminated by at least one `u_i`. -/
def IlluminatesBoundary {m : ℕ} (K : Set R3) (u : Fin m → R3) : Prop :=
  (∀ i : Fin m, u i ≠ 0) ∧ ∀ x ∈ frontier K, ∃ i : Fin m, IlluminatesPoint K (u i) x

/-! ### Definition 2.6: Support Function and Mean Width -/

/-- **Definition 2.6 (Support function)**:
For a nonempty compact `C`, `h_C(u) = sup_{x ∈ C} ⟨x, u⟩` (attained by compactness). -/
def supportFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (C : Set E) (u : E) : ℝ :=
  sSup ((fun x : E => inner ℝ x u) '' C)

/-- Width of `C ⊂ ℝ³` in direction `u`: `h_C(u) + h_C(-u)`. -/
def widthDir (C : Set R3) (u : R3) : ℝ :=
  supportFn C u + supportFn C (-u)

/-- **Definition 2.6 (Mean width)**:
`w̄(C) = 𝔼_u[h_C(u) + h_C(-u)] = ∫_{S²} (h_C(u) + h_C(-u)) dσ(u)`. -/
def meanWidth (C : Set R3) : ℝ :=
  ∫ u : S2, (supportFn C u.1 + supportFn C (-u.1)) ∂σSphere

lemma supportFn_bddAbove {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (u : E) :
    BddAbove ((fun x : E => inner ℝ x u) '' C) :=
  (hC.image (continuous_id.inner (𝕜 := ℝ) continuous_const)).bddAbove

theorem exists_mem_supportFn_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty) (u : E) :
    ∃ x ∈ C, inner ℝ x u = supportFn C u := by
  obtain ⟨x, hxC, hxmax⟩ :=
    hC.exists_isMaxOn hCne (continuous_id.inner (𝕜 := ℝ) continuous_const).continuousOn
  refine ⟨x, hxC, le_antisymm ?_ ?_⟩
  · exact le_csSup (supportFn_bddAbove hC u) (mem_image_of_mem _ hxC)
  · refine csSup_le (hCne.image _) ?_
    rintro _ ⟨y, hyC, rfl⟩
    exact hxmax hyC

theorem inner_le_supportFn {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) {x : E} (hx : x ∈ C) (u : E) :
    inner ℝ x u ≤ supportFn C u :=
  le_csSup (supportFn_bddAbove hC u) (mem_image_of_mem _ hx)

theorem supportFn_le_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty) (u : E) (c : ℝ) :
    supportFn C u ≤ c ↔ ∀ x ∈ C, inner ℝ x u ≤ c := by
  constructor
  · intro h x hx
    exact (inner_le_supportFn hC hx u).trans h
  · intro h
    refine csSup_le (hCne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact h x hx

theorem supportFn_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C₁ C₂ : Set E} (hC₁ne : C₁.Nonempty) (hC₂ : IsCompact C₂)
    (hsub : C₁ ⊆ C₂) (u : E) :
    supportFn C₁ u ≤ supportFn C₂ u := by
  refine csSup_le (hC₁ne.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact inner_le_supportFn hC₂ (hsub hx) u

theorem supportFn_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hCne : C.Nonempty) :
    supportFn C 0 = 0 := by
  unfold supportFn
  have hImg : (fun x : E => inner ℝ x (0 : E)) '' C = {0} := by
    ext r
    simp only [mem_image, inner_zero_right, mem_singleton_iff]
    exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun h => by subst h; rcases hCne with ⟨x, hx⟩; exact ⟨x, hx, rfl⟩⟩
  rw [hImg, csSup_singleton]

theorem supportFn_smul_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty)
    {α : ℝ} (hα : 0 ≤ α) (u : E) :
    supportFn C (α • u) = α * supportFn C u := by
  apply le_antisymm
  · rw [supportFn_le_iff hC hCne]
    intro x hx
    rw [inner_smul_right]
    exact mul_le_mul_of_nonneg_left (inner_le_supportFn hC hx u) hα
  · obtain ⟨x, hx, hxu⟩ := exists_mem_supportFn_eq hC hCne u
    have hle := inner_le_supportFn hC hx (α • u)
    rw [inner_smul_right, hxu] at hle
    exact hle

theorem supportFn_add_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty) (u v : E) :
    supportFn C (u + v) ≤ supportFn C u + supportFn C v := by
  rw [supportFn_le_iff hC hCne]
  intro x hx
  rw [inner_add_right]
  exact add_le_add (inner_le_supportFn hC hx u) (inner_le_supportFn hC hx v)

theorem supportFn_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : Set E} (hC : IsCompact C) (hCne : C.Nonempty) :
    Continuous (supportFn C) := by
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : E)
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right R₀ 0
  have hbound : ∀ x ∈ C, ‖x‖ ≤ R := fun x hx =>
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hx : ‖x‖ ≤ R₀).trans (le_max_left R₀ 0)
  let R_nn : ℝ≥0 := ⟨R, hR_nonneg⟩
  have hlip : LipschitzWith R_nn (supportFn C) := by
    refine LipschitzWith.of_dist_le_mul fun u v => ?_
    rw [Real.dist_eq, dist_eq_norm]
    change |supportFn C u - supportFn C v| ≤ R * ‖u - v‖
    have hstep : ∀ a b : E, supportFn C a - supportFn C b ≤ R * ‖a - b‖ := by
      intro a b
      obtain ⟨x, hxC, hxa⟩ := exists_mem_supportFn_eq hC hCne a
      have hxb : inner ℝ x b ≤ supportFn C b := inner_le_supportFn hC hxC b
      calc supportFn C a - supportFn C b
          ≤ inner ℝ x a - inner ℝ x b := by linarith
        _ = inner ℝ x (a - b) := by rw [inner_sub_right]
        _ ≤ ‖x‖ * ‖a - b‖ := real_inner_le_norm x (a - b)
        _ ≤ R * ‖a - b‖ := mul_le_mul_of_nonneg_right (hbound x hxC) (norm_nonneg _)
    rw [abs_le]
    refine ⟨?_, hstep u v⟩
    have := hstep v u
    rw [norm_sub_rev] at this
    linarith
  exact hlip.continuous

/-- **Definition 2.6 (Symmetry identity for mean width)**:
`w̄(C) = 𝔼_u[h_C(u) + h_C(-u)] = 2 𝔼_u[h_C(u)]`, using antipodal invariance `u ↦ -u` of `σ`. -/
theorem meanWidth_eq_two_expect_supportFn {C : Set R3} (hC : IsCompact C) (hCne : C.Nonempty) :
    meanWidth C = 2 * ∫ u : S2, supportFn C u.1 ∂σSphere := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  have hcont_pos : Continuous (fun u : S2 => supportFn C u.1) :=
    (supportFn_continuous hC hCne).comp continuous_subtype_val
  have hcont_neg : Continuous (fun u : S2 => supportFn C (-u.1)) :=
    (supportFn_continuous hC hCne).comp continuous_subtype_val.neg
  have hint_pos : Integrable (fun u : S2 => supportFn C u.1) σSphere :=
    hcont_pos.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_neg : Integrable (fun u : S2 => supportFn C (-u.1)) σSphere :=
    hcont_neg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold meanWidth
  rw [integral_add hint_pos hint_neg]
  have hneg_eq : ∫ u : S2, supportFn C (-u.1) ∂σSphere = ∫ u : S2, supportFn C u.1 ∂σSphere :=
    integral_comp_sphereMap (LinearIsometryEquiv.neg ℝ (E := R3)) (fun u : S2 => supportFn C u.1)
  rw [hneg_eq, two_mul]

/-! ### Definition 2.7 & Lemma 2.8: Minkowski Gauge `μ_C` and Minkowski Norm `‖·‖_C` -/

/-- **Definition 2.7 (Minkowski gauge `μ_C`)**:
`minkowskiGauge C x = inf {t > 0 | x ∈ t C}` (Mathlib's `gauge C x`). -/
abbrev minkowskiGauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (x : E) : ℝ :=
  gauge C x

/-- **Definition 2.7 (Minkowski norm `‖·‖_C`)**:
When `C = -C` is centrally symmetric, we also write `minkowskiNorm C x = μ_C(x)`. -/
abbrev minkowskiNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (x : E) : ℝ :=
  gauge C x

lemma minkowskiGauge_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) (x : E) :
    minkowskiGauge C x = sInf {t : ℝ | 0 < t ∧ x ∈ t • C} := rfl

theorem convexBody_exists_balls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) :
    ∃ r R : ℝ, 0 < r ∧ r ≤ R ∧ Metric.closedBall (0 : E) r ⊆ C ∧
      C ⊆ Metric.closedBall (0 : E) R := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  obtain ⟨R₀, hR₀⟩ := hC.isBounded.subset_closedBall (0 : E)
  let r : ℝ := r₀ / 2
  let R : ℝ := max r R₀
  have hr : 0 < r := half_pos hr₀
  refine ⟨r, R, hr, le_max_left r R₀, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
  · exact hR₀.trans (Metric.closedBall_subset_closedBall (le_max_right r R₀))

lemma convexBody_absorbent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (h0 : (0 : E) ∈ interior C) : Absorbent ℝ C :=
  absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp h0)

theorem gauge_bounds_of_closedBalls {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hball : Metric.closedBall (0 : E) r ⊆ C) (hclosed : C ⊆ Metric.closedBall (0 : E) R) (x : E) :
    (1 / R) * ‖x‖ ≤ gauge C x ∧ gauge C x ≤ (1 / r) * ‖x‖ := by
  have hR : 0 < R := hr.trans_le hrR
  have hopen : Metric.ball (0 : E) r ⊆ C := Metric.ball_subset_closedBall.trans hball
  refine ⟨?_, ?_⟩
  · simpa [one_div, div_eq_inv_mul] using
      le_gauge_of_subset_closedBall ((absorbent_ball_zero hr).mono hopen) hR.le hclosed
  · have h := mul_gauge_le_norm (x := x) hopen
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hr, mul_comm]
    exact h

theorem convexBody_gauge_add_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) (x y : E) :
    gauge C (x + y) ≤ gauge C x + gauge C y :=
  gauge_add_le hC.convex (convexBody_absorbent h0) x y

theorem convexBody_gauge_smul_of_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set E) {α : ℝ} (hα : 0 ≤ α) (x : E) :
    gauge C (α • x) = α * gauge C x := by
  simpa [smul_eq_mul] using gauge_smul_of_nonneg (s := C) hα x

theorem convexBody_gauge_lipschitz_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) {r : ℝ} (hr : 0 < r)
    (hball : Metric.closedBall (0 : E) r ⊆ C) (x y : E) :
    |gauge C x - gauge C y| ≤ (1 / r) * ‖x - y‖ := by
  let r' : ℝ≥0 := ⟨r, hr.le⟩
  have hr' : (0 : ℝ≥0) < r' := hr
  have hlip : LipschitzWith r'⁻¹ (gauge C) :=
    hC.convex.lipschitzWith_gauge hr' (Metric.ball_subset_closedBall.trans hball)
  have hdist := hlip.dist_le_mul x y
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_inv] at hdist
  change |gauge C x - gauge C y| ≤ r⁻¹ * ‖x - y‖ at hdist
  simpa [one_div] using hdist

theorem convexBody_gauge_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) :
    Continuous (gauge C) :=
  continuous_gauge hC.convex (mem_interior_iff_mem_nhds.mp h0)

theorem mem_iff_gauge_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) (x : E) :
    x ∈ C ↔ gauge C x ≤ 1 := by
  have h := gauge_le_one_iff_mem_closure hC.convex (mem_interior_iff_mem_nhds.mp h0) (x := x)
  rw [hC.isClosed.closure_eq] at h
  exact h.symm

theorem mem_smul_iff_gauge_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C)
    {lam : ℝ} (hlam : 0 < lam) (x : E) :
    x ∈ lam • C ↔ gauge C x ≤ lam := by
  constructor
  · rintro ⟨y, hyC, rfl⟩
    rw [convexBody_gauge_smul_of_nonneg C hlam.le]
    have hy : gauge C y ≤ 1 := (mem_iff_gauge_le_one hC h0 y).mp hyC
    nlinarith
  · intro hle
    have hscaled : gauge C (lam⁻¹ • x) ≤ 1 := by
      rw [convexBody_gauge_smul_of_nonneg C (inv_nonneg.mpr hlam.le)]
      exact (inv_mul_le_iff₀' hlam).mpr (by simpa [mul_comm] using hle)
    refine ⟨lam⁻¹ • x, (mem_iff_gauge_le_one hC h0 _).mpr hscaled, ?_⟩
    exact smul_inv_smul₀ hlam.ne' x

theorem mem_interior_iff_gauge_lt_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) (x : E) :
    x ∈ interior C ↔ gauge C x < 1 :=
  (gauge_lt_one_iff_mem_interior hC.convex (mem_interior_iff_mem_nhds.mp h0)).symm

theorem mem_frontier_iff_gauge_eq_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) (x : E) :
    x ∈ frontier C ↔ gauge C x = 1 :=
  (gauge_eq_one_iff_mem_frontier hC.convex (mem_interior_iff_mem_nhds.mp h0)).symm

theorem gauge_pos_of_ne_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) {x : E} (hx : x ≠ 0) :
    0 < gauge C x := by
  obtain ⟨r, R, hr, hrR, hball, hclosed⟩ := convexBody_exists_balls hC h0
  have hR : 0 < R := hr.trans_le hrR
  have hlb := (gauge_bounds_of_closedBalls hr hrR hball hclosed x).1
  exact lt_of_lt_of_le (mul_pos (one_div_pos.mpr hR) (norm_pos_iff.mpr hx)) hlb

theorem gauge_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C) (x : E) :
    gauge C x = 0 ↔ x = 0 := by
  refine ⟨fun h => by by_contra hx; exact (gauge_pos_of_ne_zero hC h0 hx).ne' h, ?_⟩
  rintro rfl; exact gauge_zero

theorem gauge_neg_of_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (x : E) :
    gauge C (-x) = gauge C x :=
  gauge_neg (fun y hy => (hsymm y).mp hy) x

theorem gauge_sub_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (x y : E) :
    gauge C (x - y) = gauge C (y - x) := by
  rw [← neg_sub y x, gauge_neg_of_symm hsymm]

theorem gauge_smul_abs_of_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hsymm : ∀ x, x ∈ C ↔ -x ∈ C) (a : ℝ) (x : E) :
    gauge C (a • x) = |a| * gauge C x := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha, convexBody_gauge_smul_of_nonneg C ha x]
  · have hneg : 0 ≤ -a := by linarith
    have heq : a • x = -((-a) • x) := by simp
    rw [heq, gauge_neg_of_symm hsymm, convexBody_gauge_smul_of_nonneg C hneg x, abs_of_neg ha]

/-- **Lemma 2.8 (Properties of the Minkowski gauge `μ_C` and norm `‖·‖_C`)**:
Collects every inequality, equivalence, and norm axiom stated in Lemma 2.8 of `03/`. -/
theorem lemma_gauge_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C : Set E} (hC : IsConvexBody C) (h0 : (0 : E) ∈ interior C)
    {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
    (hball : Metric.closedBall (0 : E) r ⊆ C) (hclosed : C ⊆ Metric.closedBall (0 : E) R) :
    (∀ x : E, (1 / R) * ‖x‖ ≤ minkowskiGauge C x ∧ minkowskiGauge C x ≤ (1 / r) * ‖x‖) ∧
    (∀ (α : ℝ) (x : E), 0 ≤ α → minkowskiGauge C (α • x) = α * minkowskiGauge C x) ∧
    (∀ x y : E, minkowskiGauge C (x + y) ≤ minkowskiGauge C x + minkowskiGauge C y) ∧
    (∀ x y : E, |minkowskiGauge C x - minkowskiGauge C y| ≤ (1 / r) * ‖x - y‖) ∧
    (∀ (lam : ℝ) (x : E), 0 < lam → (x ∈ lam • C ↔ minkowskiGauge C x ≤ lam)) ∧
    (∀ x : E, x ∈ interior C ↔ minkowskiGauge C x < 1) ∧
    ((∀ x : E, x ∈ C ↔ -x ∈ C) →
      (∀ x : E, minkowskiNorm C x = 0 ↔ x = 0) ∧
      (∀ (a : ℝ) (x : E), minkowskiNorm C (a • x) = |a| * minkowskiNorm C x) ∧
      (∀ x y : E, minkowskiNorm C (x + y) ≤ minkowskiNorm C x + minkowskiNorm C y)) :=
  ⟨gauge_bounds_of_closedBalls hr hrR hball hclosed,
   fun _ x hα => convexBody_gauge_smul_of_nonneg C hα x,
   convexBody_gauge_add_le hC h0,
   convexBody_gauge_lipschitz_closedBall hC hr hball,
   fun _ x hlam => mem_smul_iff_gauge_le hC h0 hlam x,
   mem_interior_iff_gauge_lt_one hC h0,
   fun hsymm =>
     ⟨gauge_eq_zero_iff hC h0,
      gauge_smul_abs_of_symm hsymm,
      convexBody_gauge_add_le hC h0⟩⟩

/-! ### Definition 2.9: Central Symmetral `Δ = ½(K - K)` -/

/-- **Definition 2.9 (Central symmetral / halved difference body)**:
`centralSymmetral K = ½(K - K) = {½(x - y) | x, y ∈ K}`. -/
def centralSymmetral (K : Set R3) : Set R3 :=
  {z : R3 | ∃ x ∈ K, ∃ y ∈ K, z = (1 / 2 : ℝ) • (x - y)}

lemma centralSymmetral_eq_image (K : Set R3) :
    centralSymmetral K = (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) '' (K ×ˢ K) := by
  ext z
  simp only [centralSymmetral, mem_ofPred_eq, mem_image, mem_prod, Prod.exists]
  exact ⟨fun ⟨x, hx, y, hy, hz⟩ => ⟨x, y, ⟨hx, hy⟩, hz.symm⟩,
    fun ⟨x, y, ⟨hx, hy⟩, hz⟩ => ⟨x, hx, y, hy, hz.symm⟩⟩

theorem centralSymmetral_symm (K : Set R3) (z : R3) :
    z ∈ centralSymmetral K ↔ -z ∈ centralSymmetral K := by
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨y, hy, x, hx, by rw [← smul_neg, neg_sub]⟩
  · rintro ⟨x, hx, y, hy, h⟩
    refine ⟨y, hy, x, hx, ?_⟩
    have h' : z = -((1 / 2 : ℝ) • (x - y)) := by
      have := congrArg Neg.neg h
      simpa using this
    rw [h', ← smul_neg, neg_sub]

theorem neg_centralSymmetral (K : Set R3) :
    -centralSymmetral K = centralSymmetral K := by
  ext z
  simp only [Set.mem_neg]
  exact (centralSymmetral_symm K z).symm

theorem zero_mem_interior_centralSymmetral {K : Set R3} (hK : IsConvexBody K) :
    (0 : R3) ∈ interior (centralSymmetral K) := by
  obtain ⟨p₀, hp₀⟩ := hK.interior_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp₀)
  have hsub : Metric.ball (0 : R3) r ⊆ centralSymmetral K := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have hplus : p₀ + z ∈ K := hball (by simpa [Metric.mem_ball, dist_eq_norm] using hz)
    have hminus : p₀ - z ∈ K := hball (by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hz)
    refine ⟨p₀ + z, hplus, p₀ - z, hminus, ?_⟩
    have hdiff : (p₀ + z) - (p₀ - z) = (2 : ℝ) • z := by rw [two_smul]; abel
    rw [hdiff, smul_smul]; norm_num
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hsub)

theorem centralSymmetral_isConvexBody {K : Set R3} (hK : IsConvexBody K) :
    IsConvexBody (centralSymmetral K) := by
  let L : R3 × R3 →ₗ[ℝ] R3 :=
    { toFun := fun p => (1 / 2 : ℝ) • (p.1 - p.2)
      map_add' := fun p q => by simp only [Prod.fst_add, Prod.snd_add, add_sub_add_comm, smul_add]
      map_smul' := fun c p => by simp only [Prod.smul_fst, Prod.smul_snd, ← smul_sub, smul_comm c, RingHom.id_apply] }
  have himg : centralSymmetral K = L '' (K ×ˢ K) := centralSymmetral_eq_image K
  have hcont : Continuous (fun p : R3 × R3 => (1 / 2 : ℝ) • (p.1 - p.2)) :=
    ((continuous_const : Continuous fun _ : R3 × R3 => (1 / 2 : ℝ))).smul
      (continuous_fst.sub continuous_snd)
  refine ⟨?_, ?_, ⟨0, zero_mem_interior_centralSymmetral hK⟩⟩
  · rw [centralSymmetral_eq_image]; exact (hK.isCompact.prod hK.isCompact).image hcont
  · rw [himg]; exact (hK.convex.prod hK.convex).linear_image L

theorem supportFn_centralSymmetral {K : Set R3} (hK : IsCompact K) (hKne : K.Nonempty) (u : R3) :
    supportFn (centralSymmetral K) u = (supportFn K u + supportFn K (-u)) / 2 := by
  have hS_compact : IsCompact (centralSymmetral K) := by
    rw [centralSymmetral_eq_image]
    exact (hK.prod hK).image
      (((continuous_const : Continuous fun _ : R3 × R3 => (1 / 2 : ℝ))).smul
        (continuous_fst.sub continuous_snd))
  have hSne : (centralSymmetral K).Nonempty := by
    obtain ⟨x, hx⟩ := hKne
    exact ⟨0, x, hx, x, hx, by simp⟩
  apply le_antisymm
  · rw [supportFn_le_iff hS_compact hSne]
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left]
    have hx' : inner ℝ x u ≤ supportFn K u := inner_le_supportFn hK hx u
    have hy' : -inner ℝ y u ≤ supportFn K (-u) := by
      rw [← inner_neg_right]; exact inner_le_supportFn hK hy (-u)
    linarith
  · obtain ⟨x, hx, hxu⟩ := exists_mem_supportFn_eq hK hKne u
    obtain ⟨y, hy, hyu⟩ := exists_mem_supportFn_eq hK hKne (-u)
    have hz : (1 / 2 : ℝ) • (x - y) ∈ centralSymmetral K := ⟨x, hx, y, hy, rfl⟩
    have hle := inner_le_supportFn hS_compact hz u
    rw [inner_smul_left, RCLike.conj_to_real, inner_sub_left] at hle
    have hyu' : inner ℝ y u = -supportFn K (-u) := by rw [← hyu, inner_neg_right, neg_neg]
    linarith

/-- **Definition 2.9 (Mean-width preservation)**: `w̄(Δ) = w̄(K)`. -/
theorem meanWidth_centralSymmetral {K : Set R3} (hK : IsConvexBody K) :
    meanWidth (centralSymmetral K) = meanWidth K := by
  have hΔ := centralSymmetral_isConvexBody hK
  rw [meanWidth_eq_two_expect_supportFn hΔ.isCompact hΔ.nonempty]
  unfold meanWidth
  have heq : (fun u : S2 => supportFn (centralSymmetral K) u.1) =
      fun u : S2 => (1 / 2 : ℝ) * (supportFn K u.1 + supportFn K (-u.1)) := by
    funext u
    rw [supportFn_centralSymmetral hK.isCompact hK.nonempty u.1]
    ring
  rw [heq, integral_const_mul]
  ring

theorem centralSymmetral_image_affine (K : Set R3) (M : R3 ≃L[ℝ] R3) (b : R3) :
    centralSymmetral ((fun x => M x + b) '' K) = M '' centralSymmetral K := by
  ext z
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨(1 / 2 : ℝ) • (x - y), ⟨x, hx, y, hy, rfl⟩, ?_⟩
    rw [map_smul, map_sub, add_sub_add_right_eq_sub]
  · rintro ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    refine ⟨M x + b, ⟨x, hx, rfl⟩, M y + b, ⟨y, hy, rfl⟩, ?_⟩
    rw [map_smul, map_sub, add_sub_add_right_eq_sub]

theorem centralSymmetral_image_linearEquiv (K : Set R3) (M : R3 ≃L[ℝ] R3) :
    centralSymmetral (M '' K) = M '' centralSymmetral K := by
  simpa using centralSymmetral_image_affine K M 0

theorem centralSymmetral_translate (K : Set R3) (p₀ : R3) :
    centralSymmetral ((fun x => x - p₀) '' K) = centralSymmetral K := by
  have h := centralSymmetral_image_affine K (ContinuousLinearEquiv.refl ℝ R3) (-p₀)
  simpa [sub_eq_add_neg] using h

theorem centralSymmetral_unitCube : centralSymmetral unitCube = unitCube := by
  ext z
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩ i
    have hxi : |x i| ≤ 1 := hx i
    have hyi : |y i| ≤ 1 := hy i
    change |(1 / 2 : ℝ) * (x i - y i)| ≤ 1
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hsub : |x i - y i| ≤ |x i| + |y i| := abs_sub _ _
    linarith
  · intro hz
    refine ⟨z, hz, -z, fun i => by simpa using hz i, ?_⟩
    ext i
    change z i = (1 / 2 : ℝ) * (z i - -z i)
    ring

/-! ### Definition 2.10: `C`-Length of a Continuous Curve `|γ|_C` -/

/-- Strictly increasing partition `α = t₀ < t₁ < … < t_N = β` (`N ≥ 1`) of `[α, β]`. -/
structure StrictPartition (α β : ℝ) where
  N : ℕ
  hN : 1 ≤ N
  t : Fin (N + 1) → ℝ
  strictMono : StrictMono t
  head_eq : t 0 = α
  last_eq : t (Fin.last N) = β

/-- **Definition 2.10 (`C`-length of a curve)**:
`cLength C γ α β = sup_{α = t₀ < t₁ < … < t_N = β} ∑_{r=1}^N ‖γ(t_r) - γ(t_{r-1})‖_C ∈ [0, ∞]`. -/
def cLength (C : Set R3) (γ : ℝ → R3) (α β : ℝ) : ℝ≥0∞ :=
  ⨆ P : StrictPartition α β,
    ∑ r : Fin P.N, ENNReal.ofReal (minkowskiNorm C (γ (P.t r.succ) - γ (P.t r.castSucc)))

/-- Auxiliary monotone-partition variation on `[a, b]` (equal to `cLength C γ a b` for `a ≤ b`). -/
def curveVar (C : Set R3) (γ : ℝ → R3) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (t : Fin (n + 1) → ℝ) (_ : Monotone t) (_ : ∀ i, t i ∈ Set.Icc a b),
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))

theorem curveVar_sum_le (C : Set R3) (γ : ℝ → R3) {a b : ℝ} {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (htab : ∀ i, t i ∈ Set.Icc a b) :
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ curveVar C γ a b :=
  le_iSup_of_le n <| le_iSup_of_le t <| le_iSup_of_le ht <| le_iSup_of_le htab le_rfl

theorem curveVar_le_iff (C : Set R3) (γ : ℝ → R3) (a b : ℝ) (M : ℝ≥0∞) :
    curveVar C γ a b ≤ M ↔
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ), Monotone t → (∀ i, t i ∈ Set.Icc a b) →
        ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ M := by
  simp only [curveVar, iSup_le_iff]

theorem curveVar_self (C : Set R3) (γ : ℝ → R3) (a : ℝ) :
    curveVar C γ a a = 0 := by
  apply nonpos_iff_eq_zero.mp
  rw [curveVar_le_iff]
  intro n t _ htaa
  have hzero : ∀ i : Fin n,
      ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) = 0 := fun i => by
    have h1 : t i.succ = a := le_antisymm (htaa i.succ).2 (htaa i.succ).1
    have h2 : t i.castSucc = a := le_antisymm (htaa i.castSucc).2 (htaa i.castSucc).1
    rw [h1, h2, sub_self, gauge_zero, ENNReal.ofReal_zero]
  simp [hzero]

theorem curveVar_mono_subinterval (C : Set R3) (γ : ℝ → R3) {a a' b' b : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) :
    curveVar C γ a' b' ≤ curveVar C γ a b := by
  rw [curveVar_le_iff]
  intro n t ht htab
  exact curveVar_sum_le C γ ht fun i => ⟨ha.trans (htab i).1, (htab i).2.trans hb⟩

private lemma exists_strictPartition_eq_sum (C : Set R3) (γ : ℝ → R3) {α β : ℝ} (hαβ : α < β) :
    ∀ (n : ℕ) (τ : Fin (n + 1) → ℝ), Monotone τ → τ 0 = α → τ (Fin.last n) = β →
      ∃ P : StrictPartition α β,
        ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) =
        ∑ r : Fin P.N, ENNReal.ofReal (gauge C (γ (P.t r.succ) - γ (P.t r.castSucc))) := by
  intro n
  induction n with
  | zero =>
    intro τ _ h0 hlast
    exact absurd (h0.symm.trans hlast) hαβ.ne
  | succ m ih =>
    intro τ hmono h0 hlast
    by_cases hdup : ∃ k : Fin (m + 1), τ k.castSucc = τ k.succ
    · rcases hdup with ⟨k, hk⟩
      let τ' : Fin (m + 1) → ℝ := fun j =>
        if j.val ≤ k.val then τ ⟨j.val, by omega⟩ else τ ⟨j.val + 1, by omega⟩
      have hmono' : Monotone τ' := by
        intro i j hij
        have hij_val : i.val ≤ j.val := hij
        dsimp only [τ']
        split_ifs with hik hjk hjk
        · exact hmono (show (⟨i.val, _⟩ : Fin (m + 2)) ≤ ⟨j.val, _⟩ from hij_val)
        · exact hmono (show (⟨i.val, _⟩ : Fin (m + 2)) ≤ ⟨j.val + 1, _⟩ by
            change i.val ≤ j.val + 1; omega)
        · omega
        · exact hmono (show (⟨i.val + 1, _⟩ : Fin (m + 2)) ≤ ⟨j.val + 1, _⟩ by
            change i.val + 1 ≤ j.val + 1; omega)
      have h0' : τ' 0 = α := by
        dsimp only [τ']
        simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte]
        exact h0
      have hlast' : τ' (Fin.last m) = β := by
        dsimp only [τ', Fin.val_last]
        split_ifs with hmk
        · have hkeq : k.val = m := by omega
          have h1 : (⟨m, by omega⟩ : Fin (m + 2)) = k.castSucc := by ext; simp [hkeq]
          have h2 : k.succ = Fin.last (m + 1) := by ext; simp [hkeq]
          rw [h1, hk, h2, hlast]
        · exact hlast
      obtain ⟨P, hP⟩ := ih τ' hmono' h0' hlast'
      refine ⟨P, ?_⟩
      rw [← hP]
      let term : Fin (m + 1) → ℝ≥0∞ := fun i =>
        ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc)))
      change ∑ i : Fin (m + 1), term i =
        ∑ j : Fin m, ENNReal.ofReal (gauge C (γ (τ' j.succ) - γ (τ' j.castSucc)))
      rw [Fin.sum_univ_succAbove term k]
      have hk_zero : term k = 0 := by
        dsimp only [term]
        rw [hk, sub_self, gauge_zero, ENNReal.ofReal_zero]
      rw [hk_zero, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      by_cases hjk : j.val < k.val
      · have h_sa : (k.succAbove j).val = j.val :=
          Fin.succAbove_of_castSucc_lt k j hjk |> congrArg Fin.val
        have hs1 : τ' j.succ = τ (k.succAbove j).succ := by
          dsimp only [τ']
          have hle : j.succ.val ≤ k.val := by simp only [Fin.val_succ]; omega
          rw [if_pos hle]
          congr 1; ext; simp [h_sa]
        have hc1 : τ' j.castSucc = τ (k.succAbove j).castSucc := by
          dsimp only [τ']
          have hle : j.castSucc.val ≤ k.val := by simp only [Fin.val_castSucc]; omega
          rw [if_pos hle]
          congr 1; ext; simp [h_sa]
        rw [hs1, hc1]
      · have hjk_ge : k.val ≤ j.val := Nat.le_of_not_lt hjk
        have h_sa : (k.succAbove j).val = j.val + 1 :=
          Fin.succAbove_of_le_castSucc k j hjk_ge |> congrArg Fin.val
        have hs1 : τ' j.succ = τ (k.succAbove j).succ := by
          dsimp only [τ']
          have hnot : ¬ j.succ.val ≤ k.val := by simp only [Fin.val_succ]; omega
          rw [if_neg hnot]
          congr 1; ext; simp [h_sa]
        have hc1 : τ' j.castSucc = τ (k.succAbove j).castSucc := by
          dsimp only [τ']
          by_cases heq : j.val = k.val
          · have hle : j.castSucc.val ≤ k.val := by simp [heq]
            rw [if_pos hle]
            have hidx1 : (⟨j.castSucc.val, by omega⟩ : Fin (m + 2)) = k.castSucc := by
              ext; simp [heq]
            have hidx2 : (k.succAbove j).castSucc = k.succ := by
              ext; simp [h_sa, heq]
            rw [hidx1, hidx2, hk]
          · have hnot : ¬ j.castSucc.val ≤ k.val := by simp only [Fin.val_castSucc]; omega
            rw [if_neg hnot]
            congr 1; ext; simp [h_sa]
        rw [hs1, hc1]
    · push Not at hdup
      have hstrict : StrictMono τ := Fin.strictMono_iff_lt_succ.mpr fun k =>
        lt_of_le_of_ne (hmono (Fin.castSucc_le_succ k)) (hdup k)
      exact ⟨⟨m + 1, by omega, τ, hstrict, h0, hlast⟩, rfl⟩

/-- Equivalence between strictly increasing endpoint-anchored partitions (`cLength`, Definition 2.10)
and general monotone partitions (`curveVar`) for all `α ≤ β`. -/
theorem cLength_eq_curveVar (C : Set R3) (γ : ℝ → R3) {α β : ℝ} (hαβ : α ≤ β) :
    cLength C γ α β = curveVar C γ α β := by
  rcases eq_or_lt_of_le hαβ with rfl | hlt
  · rw [curveVar_self]
    have hemp : IsEmpty (StrictPartition α α) := ⟨fun P => by
      have hP_pos := P.hN
      have h0last : (0 : Fin (P.N + 1)) < Fin.last P.N := by
        change 0 < P.N; omega
      have := P.strictMono h0last
      rw [P.head_eq, P.last_eq] at this
      exact lt_irrefl α this⟩
    simp [cLength]
  · apply le_antisymm
    · refine iSup_le fun P => ?_
      refine curveVar_sum_le C γ P.strictMono.monotone fun i => ?_
      exact ⟨P.head_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le i)),
        (P.strictMono.monotone (Fin.le_last i)).trans P.last_eq.le⟩
    · rw [curveVar_le_iff]
      intro n t ht htab
      let τ : Fin ((n + 2) + 1) → ℝ := fun i =>
        if hi0 : i.val = 0 then α
        else if hil : i.val ≤ n + 1 then t ⟨i.val - 1, by omega⟩
        else β
      have hτ_mono : Monotone τ := by
        intro i j hij
        have hij_v : i.val ≤ j.val := hij
        dsimp only [τ]
        split_ifs with hi0 hj0 _ hil hj0 _ hil hj0
        · exact le_rfl
        · exact (htab _).1
        · exact hlt.le
        · omega
        · exact ht (show (⟨i.val - 1, _⟩ : Fin (n + 1)) ≤ ⟨j.val - 1, _⟩ by
            change i.val - 1 ≤ j.val - 1; omega)
        · exact (htab _).2
        · omega
        · omega
        · exact le_rfl
      have hτ0 : τ 0 = α := by simp [τ]
      have hτlast : τ (Fin.last (n + 2)) = β := by simp [τ]
      obtain ⟨P, hP⟩ := exists_strictPartition_eq_sum C γ hlt (n + 2) τ hτ_mono hτ0 hτlast
      have hsub : ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤
          ∑ i : Fin (n + 2), ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) := by
        let f : Fin (n + 2) → ℝ≥0∞ := fun i =>
          ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc)))
        change _ ≤ ∑ i : Fin (n + 2), f i
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        have hmid : ∑ r : Fin n, f r.castSucc.succ =
            ∑ r : Fin n, ENNReal.ofReal (gauge C (γ (t r.succ) - γ (t r.castSucc))) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          dsimp only [f, τ]
          have h1 : r.castSucc.succ.succ.val ≠ 0 := by simp
          have h2 : r.castSucc.succ.succ.val ≤ n + 1 := by simp
          have h3 : r.castSucc.succ.castSucc.val ≠ 0 := by simp
          have h4 : r.castSucc.succ.castSucc.val ≤ n + 1 := by simp
          simp only [h1, h2, h3, h4, ↓reduceDIte]
          have hi1 : (⟨r.castSucc.succ.succ.val - 1, by omega⟩ : Fin (n + 1)) = r.succ := by
            ext; simp
          have hi2 : (⟨r.castSucc.succ.castSucc.val - 1, by omega⟩ : Fin (n + 1)) = r.castSucc := by
            ext; simp
          rw [hi1, hi2]
        rw [hmid]
        calc ∑ r : Fin n, ENNReal.ofReal (gauge C (γ (t r.succ) - γ (t r.castSucc)))
            = 0 + (∑ r : Fin n, ENNReal.ofReal (gauge C (γ (t r.succ) - γ (t r.castSucc))) + 0) := by
              simp
          _ ≤ f 0 + (∑ r : Fin n, ENNReal.ofReal (gauge C (γ (t r.succ) - γ (t r.castSucc))) +
              f (Fin.last n).succ) :=
              add_le_add bot_le (add_le_add le_rfl bot_le)
      exact hsub.trans (hP.le.trans (le_iSup (fun Q : StrictPartition α β =>
        ∑ r : Fin Q.N, ENNReal.ofReal (minkowskiNorm C (γ (Q.t r.succ) - γ (Q.t r.castSucc)))) P))

theorem cLength_self (C : Set R3) (γ : ℝ → R3) (a : ℝ) :
    cLength C γ a a = 0 := by
  rw [cLength_eq_curveVar C γ le_rfl, curveVar_self]

theorem cLength_sum_le (C : Set R3) (γ : ℝ → R3) {α β : ℝ} (hαβ : α ≤ β) {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht : Monotone t) (htab : ∀ i, t i ∈ Set.Icc α β) :
    ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤ cLength C γ α β := by
  rw [cLength_eq_curveVar C γ hαβ]
  exact curveVar_sum_le C γ ht htab

private structure VarPartition (a b : ℝ) where
  n : ℕ
  t : Fin (n + 1) → ℝ
  mono : Monotone t
  mem : ∀ i, t i ∈ Set.Icc a b

private noncomputable def VarPartition.sum (C : Set R3) (γ : ℝ → R3) {a b : ℝ}
    (p : VarPartition a b) : ℝ≥0∞ :=
  ∑ i : Fin p.n, ENNReal.ofReal (gauge C (γ (p.t i.succ) - γ (p.t i.castSucc)))

private lemma curveVar_eq_iSup_partition (C : Set R3) (γ : ℝ → R3) (a b : ℝ) :
    curveVar C γ a b = ⨆ p : VarPartition a b, p.sum C γ := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htab
    exact le_iSup (fun p : VarPartition a b => p.sum C γ) ⟨n, t, ht, htab⟩
  · exact iSup_le fun p => curveVar_sum_le C γ p.mono p.mem

theorem curveVar_add {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (γ : ℝ → R3) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    curveVar C γ a c = curveVar C γ a b + curveVar C γ b c := by
  apply le_antisymm
  · rw [curveVar_le_iff]
    intro n t ht htac
    let tL : Fin (n + 1) → ℝ := fun i => min (t i) b
    let tR : Fin (n + 1) → ℝ := fun i => max (t i) b
    have htL_mono : Monotone tL := fun i j hij => min_le_min_right b (ht hij)
    have htR_mono : Monotone tR := fun i j hij => max_le_max_right b (ht hij)
    have htL_mem : ∀ i, tL i ∈ Set.Icc a b := fun i => ⟨le_min (htac i).1 hab, min_le_right _ _⟩
    have htR_mem : ∀ i, tR i ∈ Set.Icc b c := fun i => ⟨le_max_right _ _, max_le (htac i).2 hbc⟩
    have hterm : ∀ i : Fin n,
        ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) ≤
          ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc))) +
          ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc))) := by
      intro i
      rw [← ENNReal.ofReal_add (gauge_nonneg _) (gauge_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      set x : ℝ := t i.castSucc
      set y : ℝ := t i.succ
      have hxy : x ≤ y := ht (Fin.castSucc_le_succ i)
      change gauge C (γ y - γ x) ≤
        gauge C (γ (min y b) - γ (min x b)) + gauge C (γ (max y b) - γ (max x b))
      by_cases hyb : y ≤ b
      · have hxb : x ≤ b := hxy.trans hyb
        rw [min_eq_left hyb, min_eq_left hxb, max_eq_right hyb, max_eq_right hxb,
          sub_self, gauge_zero, add_zero]
      · push Not at hyb
        by_cases hbx : b ≤ x
        · rw [min_eq_right hyb.le, min_eq_right hbx, max_eq_left hyb.le, max_eq_left hbx,
            sub_self, gauge_zero, zero_add]
        · push Not at hbx
          rw [min_eq_right hyb.le, min_eq_left hbx.le, max_eq_left hyb.le, max_eq_right hbx.le]
          have hsplit : γ y - γ x = (γ b - γ x) + (γ y - γ b) := by abel
          rw [hsplit]
          exact convexBody_gauge_add_le hC h0 (γ b - γ x) (γ y - γ b)
    calc ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))
        ≤ ∑ i : Fin n, (ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc))) +
            ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc)))) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (tL i.succ) - γ (tL i.castSucc)))) +
          (∑ i : Fin n, ENNReal.ofReal (gauge C (γ (tR i.succ) - γ (tR i.castSucc)))) :=
          Finset.sum_add_distrib
      _ ≤ curveVar C γ a b + curveVar C γ b c :=
          add_le_add (curveVar_sum_le C γ htL_mono htL_mem) (curveVar_sum_le C γ htR_mono htR_mem)
  · rw [curveVar_eq_iSup_partition C γ a b, curveVar_eq_iSup_partition C γ b c]
    have : Nonempty (VarPartition a b) := ⟨⟨0, fun _ => a, monotone_const, fun _ => ⟨le_rfl, hab⟩⟩⟩
    have : Nonempty (VarPartition b c) := ⟨⟨0, fun _ => b, monotone_const, fun _ => ⟨le_rfl, hbc⟩⟩⟩
    rw [ENNReal.iSup_add]
    refine iSup_le fun p₁ => ?_
    rw [ENNReal.add_iSup]
    refine iSup_le fun p₂ => ?_
    let N : ℕ := (p₁.n + 1) + p₂.n
    let t : Fin (N + 1) → ℝ := fun i =>
      if h : i.val ≤ p₁.n then p₁.t ⟨i.val, by omega⟩
      else p₂.t ⟨i.val - (p₁.n + 1), by omega⟩
    have ht_mono : Monotone t := by
      intro i j hij
      dsimp only [t]
      split_ifs with hi hj hj
      · exact p₁.mono (show (⟨i.val, _⟩ : Fin (p₁.n + 1)) ≤ ⟨j.val, _⟩ from hij)
      · exact (p₁.mem _).2.trans (p₂.mem _).1
      · omega
      · exact p₂.mono (show (⟨i.val - (p₁.n + 1), _⟩ : Fin (p₂.n + 1)) ≤ ⟨j.val - (p₁.n + 1), _⟩ from
          Nat.sub_le_sub_right hij _)
    have ht_mem : ∀ i, t i ∈ Set.Icc a c := by
      intro i
      dsimp only [t]
      split_ifs with hi
      · exact ⟨(p₁.mem _).1, (p₁.mem _).2.trans hbc⟩
      · exact ⟨hab.trans (p₂.mem _).1, (p₂.mem _).2⟩
    have hsum_le : p₁.sum C γ + p₂.sum C γ ≤
        ∑ i : Fin N, ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc))) := by
      let f : Fin ((p₁.n + 1) + p₂.n) → ℝ≥0∞ := fun i =>
        ENNReal.ofReal (gauge C (γ (t i.succ) - γ (t i.castSucc)))
      change p₁.sum C γ + p₂.sum C γ ≤ ∑ i : Fin ((p₁.n + 1) + p₂.n), f i
      rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
      have hleft : ∑ i : Fin p₁.n, f (Fin.castAdd p₂.n i.castSucc) = p₁.sum C γ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (Fin.castAdd p₂.n i.castSucc).succ.val ≤ p₁.n := by
          simp only [Fin.val_succ, Fin.val_castAdd, Fin.val_castSucc]; omega
        have h2 : (Fin.castAdd p₂.n i.castSucc).castSucc.val ≤ p₁.n := by
          simp only [Fin.val_castSucc, Fin.val_castAdd]; omega
        simp only [f, t, h1, h2, ↓reduceDIte]
        rfl
      have hright : ∑ j : Fin p₂.n, f (Fin.natAdd (p₁.n + 1) j) = p₂.sum C γ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : ¬ ((Fin.natAdd (p₁.n + 1) j).succ.val ≤ p₁.n) := by
          simp only [Fin.val_succ, Fin.val_natAdd]; omega
        have h2 : ¬ ((Fin.natAdd (p₁.n + 1) j).castSucc.val ≤ p₁.n) := by
          simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
        simp only [f, t, h1, h2, ↓reduceDIte]
        have hs1 : (⟨(Fin.natAdd (p₁.n + 1) j).succ.val - (p₁.n + 1), by omega⟩ : Fin (p₂.n + 1)) =
            j.succ := by ext; simp only [Fin.val_succ, Fin.val_natAdd]; omega
        have hs2 : (⟨(Fin.natAdd (p₁.n + 1) j).castSucc.val - (p₁.n + 1), by omega⟩ : Fin (p₂.n + 1)) =
            j.castSucc := by ext; simp only [Fin.val_castSucc, Fin.val_natAdd]; omega
        rw [hs1, hs2]
      rw [hleft, hright]
      calc p₁.sum C γ + p₂.sum C γ
          = (p₁.sum C γ + 0) + p₂.sum C γ := by rw [add_zero]
        _ ≤ (p₁.sum C γ + f (Fin.castAdd p₂.n (Fin.last p₁.n))) + p₂.sum C γ :=
          add_le_add (add_le_add le_rfl bot_le) le_rfl
    exact hsum_le.trans (curveVar_sum_le C γ ht_mono ht_mem)

/-- Subcurve additivity of `cLength`: `|γ[a, c]|_C = |γ[a, b]|_C + |γ[b, c]|_C` for `a ≤ b ≤ c`. -/
theorem cLength_add {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    (γ : ℝ → R3) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    cLength C γ a c = cLength C γ a b + cLength C γ b c := by
  rw [cLength_eq_curveVar C γ (hab.trans hbc), cLength_eq_curveVar C γ hab,
    cLength_eq_curveVar C γ hbc]
  exact curveVar_add hC h0 γ hab hbc

private lemma curveVar_right_cont {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : curveVar C γ a b < ⊤) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc a b, t₀ ≤ t → t < t₀ + δ →
      (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal < ε := by
  have hfin_rb : curveVar C γ t₀ b < ⊤ :=
    (curveVar_mono_subinterval C γ ht₀.1 le_rfl).trans_lt hfin
  let L : ℝ := (curveVar C γ t₀ b).toReal
  have hL_eq : ENNReal.ofReal L = curveVar C γ t₀ b := ENNReal.ofReal_toReal hfin_rb.ne
  by_cases hL : L ≤ ε / 2
  · refine ⟨1, zero_lt_one, fun t ht ht₀t _ => ?_⟩
    have hadd1 := curveVar_add hC h0 γ ht₀.1 ht₀t
    have hfin_t₀ : curveVar C γ a t₀ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin).ne
    have hfin_mid : curveVar C γ t₀ t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht₀.1 ht.2).trans_lt hfin).ne
    have hdiff : (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal =
        (curveVar C γ t₀ t).toReal := by
      rw [hadd1, ENNReal.toReal_add hfin_t₀ hfin_mid]; ring
    rw [hdiff]
    have hle : (curveVar C γ t₀ t).toReal ≤ L :=
      ENNReal.toReal_mono hfin_rb.ne (curveVar_mono_subinterval C γ le_rfl ht.2)
    linarith
  · push Not at hL
    have hlt : ENNReal.ofReal (L - ε / 2) < curveVar C γ t₀ b := by
      rw [← hL_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hex : ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (_ : Monotone τ) (_ : ∀ i, τ i ∈ Set.Icc t₀ b),
        ENNReal.ofReal (L - ε / 2) <
          ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) := by
      by_contra hno
      push Not at hno
      exact hlt.not_ge ((curveVar_le_iff C γ t₀ b _).mpr hno)
    obtain ⟨n, τ, hτ_mono, hτ_mem, hτ_gt⟩ := hex
    have hgt_real : L - ε / 2 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at hτ_gt
      have hpos_sum : 0 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_eq_zero.mpr hle] at hτ_gt
        exact not_lt_of_ge bot_le hτ_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mp hτ_gt
    have hex_gt : ∃ i : Fin (n + 1), t₀ < τ i := by
      by_contra hall; push Not at hall
      have hzero : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : τ i.succ = t₀ := le_antisymm (hall i.succ) (hτ_mem i.succ).1
        have h2 : τ i.castSucc = t₀ := le_antisymm (hall i.castSucc) (hτ_mem i.castSucc).1
        rw [h1, h2, sub_self, gauge_zero]
      linarith
    classical
    let S_gt : Finset (Fin (n + 1)) := Finset.univ.filter fun i => t₀ < τ i
    have hS_ne : S_gt.Nonempty := by
      obtain ⟨i, hi⟩ := hex_gt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin (n + 1) := S_gt.min' hS_ne
    have hj_gt : t₀ < τ j := (Finset.mem_filter.mp (Finset.min'_mem S_gt hS_ne)).2
    have hj_min : ∀ i : Fin (n + 1), t₀ < τ i → j ≤ i := fun i hi =>
      Finset.min'_le S_gt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hcont_g : ContinuousOn (fun t => gauge C (γ t - γ t₀)) (Set.Icc a b) :=
      (convexBody_gauge_continuous hC h0).comp_continuousOn (hγ.sub continuousOn_const)
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousOn_iff.mp hcont_g t₀ ht₀ (ε / 2) (half_pos hε)
    let δ : ℝ := min δ₁ (τ j - t₀)
    have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hj_gt)
    refine ⟨δ, hδ_pos, fun t ht ht₀t ht_lt => ?_⟩
    have ht_lt_τj : t < τ j := by
      have : δ ≤ τ j - t₀ := min_le_right _ _
      linarith
    have hg_small : gauge C (γ t - γ t₀) < ε / 2 := by
      have hdist : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht₀t)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hbnd := hδ₁_bound t ht hdist
      rw [sub_self, gauge_zero, Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg _)] at hbnd
      exact hbnd
    let τ' : Fin (n + 1) → ℝ := fun i => max t (τ i)
    have hτ'_mono : Monotone τ' := fun i₁ i₂ h => max_le_max_left t (hτ_mono h)
    have hτ'_mem : ∀ i, τ' i ∈ Set.Icc t b := fun i => ⟨le_max_left _ _, max_le ht.2 (hτ_mem i).2⟩
    have hsum_cmp : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
        (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t - γ t₀) := by
      have hterm_le : ∀ i : Fin n,
          gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
            gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.succ = j then gauge C (γ t - γ t₀) else 0 := by
        intro i
        by_cases h1 : t₀ < τ i.castSucc
        · have hj1 : j ≤ i.castSucc := hj_min i.castSucc h1
          have h1' : t ≤ τ i.castSucc := ht_lt_τj.le.trans (hτ_mono hj1)
          have h2' : t ≤ τ i.succ := h1'.trans (hτ_mono (Fin.castSucc_le_succ i))
          have hne : i.succ ≠ j := by
            intro heq
            have : i.succ.val ≤ i.castSucc.val := heq.symm ▸ hj1
            simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
          simp only [τ', max_eq_right h1', max_eq_right h2', hne, ↓reduceIte, add_zero, le_rfl]
        · push Not at h1
          have hτ_cast : τ i.castSucc = t₀ := le_antisymm h1 (hτ_mem i.castSucc).1
          by_cases h2 : t₀ < τ i.succ
          · have hj2 : j ≤ i.succ := hj_min i.succ h2
            have heq : i.succ = j := by
              by_contra hne
              have hj_lt : j < i.succ := lt_of_le_of_ne hj2 (Ne.symm hne)
              have hj_le_cast : j ≤ i.castSucc := by
                change j.val ≤ i.val; have : j.val < i.val + 1 := hj_lt; omega
              have : t₀ < τ i.castSucc := lt_of_lt_of_le hj_gt (hτ_mono hj_le_cast)
              linarith
            simp only [τ', hτ_cast, max_eq_left ht₀t, heq, max_eq_right ht_lt_τj.le, ↓reduceIte]
            have hsplit : γ (τ j) - γ t₀ = (γ (τ j) - γ t) + (γ t - γ t₀) := by abel
            rw [hsplit]; exact convexBody_gauge_add_le hC h0 _ _
          · push Not at h2
            have hτ_succ : τ i.succ = t₀ := le_antisymm h2 (hτ_mem i.succ).1
            simp only [τ', hτ_cast, hτ_succ, sub_self, gauge_zero, max_eq_left ht₀t, zero_add]
            split_ifs
            · exact gauge_nonneg _
            · exact le_rfl
      calc ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc))
          ≤ ∑ i : Fin n, (gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.succ = j then gauge C (γ t - γ t₀) else 0) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) +
            ∑ i : Fin n, (if i.succ = j then gauge C (γ t - γ t₀) else 0) :=
            Finset.sum_add_distrib
        _ ≤ (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t - γ t₀) := by
            apply add_le_add le_rfl
            by_cases hj0 : j.val = 0
            · have hnone : ∀ i : Fin n, i.succ ≠ j := fun i heq => by
                have := congrArg Fin.val heq; simp [hj0] at this
              simp [hnone, gauge_nonneg]
            · let i₀ : Fin n := ⟨j.val - 1, by omega⟩
              have hi₀ : i₀.succ = j := by ext; simp [i₀]; omega
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀]
              · intro i _ hine
                have hne : i.succ ≠ j := fun heq => hine (Fin.succ_injective n (heq.trans hi₀.symm))
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
    have hfin_tb : curveVar C γ t b ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht.1 le_rfl).trans_lt hfin).ne
    have hτ'_le : ∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) ≤
        (curveVar C γ t b).toReal := by
      have h1 := curveVar_sum_le C γ hτ'_mono hτ'_mem
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin_tb).mp h1
    have hadd_at := curveVar_add hC h0 γ ht₀.1 ht₀t
    have hadd_tb := curveVar_add hC h0 γ ht₀t ht.2
    have hfin_t₀ : curveVar C γ a t₀ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin).ne
    have hfin_mid : curveVar C γ t₀ t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ ht₀.1 ht.2).trans_lt hfin).ne
    have hdiff1 : (curveVar C γ a t).toReal - (curveVar C γ a t₀).toReal =
        (curveVar C γ t₀ t).toReal := by
      rw [hadd_at, ENNReal.toReal_add hfin_t₀ hfin_mid]; ring
    have hdiff2 : L = (curveVar C γ t₀ t).toReal + (curveVar C γ t b).toReal := by
      dsimp only [L]; rw [hadd_tb, ENNReal.toReal_add hfin_mid hfin_tb]
    linarith

private lemma curveVar_left_cont {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : curveVar C γ a b < ⊤) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t ∈ Set.Icc a b, t ≤ t₀ → t₀ - δ < t →
      (curveVar C γ a t₀).toReal - (curveVar C γ a t).toReal < ε := by
  have hfin_lt : curveVar C γ a t₀ < ⊤ :=
    (curveVar_mono_subinterval C γ le_rfl ht₀.2).trans_lt hfin
  let L : ℝ := (curveVar C γ a t₀).toReal
  have hL_eq : ENNReal.ofReal L = curveVar C γ a t₀ := ENNReal.ofReal_toReal hfin_lt.ne
  by_cases hL : L ≤ ε / 2
  · refine ⟨1, zero_lt_one, fun t _ _ _ => ?_⟩
    have hnonneg : 0 ≤ (curveVar C γ a t).toReal := ENNReal.toReal_nonneg
    linarith
  · push Not at hL
    have hlt : ENNReal.ofReal (L - ε / 2) < curveVar C γ a t₀ := by
      rw [← hL_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    have hex : ∃ (n : ℕ) (τ : Fin (n + 1) → ℝ) (_ : Monotone τ) (_ : ∀ i, τ i ∈ Set.Icc a t₀),
        ENNReal.ofReal (L - ε / 2) <
          ∑ i : Fin n, ENNReal.ofReal (gauge C (γ (τ i.succ) - γ (τ i.castSucc))) := by
      by_contra hno; push Not at hno
      exact hlt.not_ge ((curveVar_le_iff C γ a t₀ _).mpr hno)
    obtain ⟨n, τ, hτ_mono, hτ_mem, hτ_gt⟩ := hex
    have hgt_real : L - ε / 2 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at hτ_gt
      have hpos_sum : 0 < ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) := by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_eq_zero.mpr hle] at hτ_gt
        exact not_lt_of_ge bot_le hτ_gt
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_sum).mp hτ_gt
    have hex_lt : ∃ i : Fin (n + 1), τ i < t₀ := by
      by_contra hall; push Not at hall
      have hzero : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have h1 : τ i.succ = t₀ := le_antisymm (hτ_mem i.succ).2 (hall i.succ)
        have h2 : τ i.castSucc = t₀ := le_antisymm (hτ_mem i.castSucc).2 (hall i.castSucc)
        rw [h1, h2, sub_self, gauge_zero]
      linarith
    classical
    let S_lt : Finset (Fin (n + 1)) := Finset.univ.filter fun i => τ i < t₀
    have hS_ne : S_lt.Nonempty := by
      obtain ⟨i, hi⟩ := hex_lt
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let j : Fin (n + 1) := S_lt.max' hS_ne
    have hj_lt : τ j < t₀ := (Finset.mem_filter.mp (Finset.max'_mem S_lt hS_ne)).2
    have hj_max : ∀ i : Fin (n + 1), τ i < t₀ → i ≤ j := fun i hi =>
      Finset.le_max' S_lt i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hcont_g : ContinuousOn (fun t => gauge C (γ t₀ - γ t)) (Set.Icc a b) :=
      (convexBody_gauge_continuous hC h0).comp_continuousOn (continuousOn_const.sub hγ)
    obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := Metric.continuousOn_iff.mp hcont_g t₀ ht₀ (ε / 2) (half_pos hε)
    let δ : ℝ := min δ₁ (t₀ - τ j)
    have hδ_pos : 0 < δ := lt_min hδ₁ (sub_pos.mpr hj_lt)
    refine ⟨δ, hδ_pos, fun t ht htt₀ ht_gt => ?_⟩
    have hτj_lt_t : τ j < t := by
      have : δ ≤ t₀ - τ j := min_le_right _ _
      linarith
    have hg_small : gauge C (γ t₀ - γ t) < ε / 2 := by
      have hdist : dist t t₀ < δ₁ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htt₀)]
        exact lt_of_lt_of_le (by linarith) (min_le_left _ _)
      have hbnd := hδ₁_bound t ht hdist
      rw [sub_self, gauge_zero, Real.dist_eq, sub_zero, abs_of_nonneg (gauge_nonneg _)] at hbnd
      exact hbnd
    let τ' : Fin (n + 1) → ℝ := fun i => min t (τ i)
    have hτ'_mono : Monotone τ' := fun i₁ i₂ h => min_le_min_left t (hτ_mono h)
    have hτ'_mem : ∀ i, τ' i ∈ Set.Icc a t := fun i => ⟨le_min ht.1 (hτ_mem i).1, min_le_left _ _⟩
    have hsum_cmp : ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
        (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t₀ - γ t) := by
      have hterm_le : ∀ i : Fin n,
          gauge C (γ (τ i.succ) - γ (τ i.castSucc)) ≤
            gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.castSucc = j then gauge C (γ t₀ - γ t) else 0 := by
        intro i
        by_cases h2 : τ i.succ < t₀
        · have hj2 : i.succ ≤ j := hj_max i.succ h2
          have h2' : τ i.succ ≤ t := (hτ_mono hj2).trans hτj_lt_t.le
          have h1' : τ i.castSucc ≤ t := (hτ_mono (Fin.castSucc_le_succ i)).trans h2'
          have hne : i.castSucc ≠ j := by
            intro heq
            have : i.succ.val ≤ i.castSucc.val := heq ▸ hj2
            simp only [Fin.val_succ, Fin.val_castSucc] at this; omega
          simp only [τ', min_eq_right h1', min_eq_right h2', hne, ↓reduceIte, add_zero, le_rfl]
        · push Not at h2
          have hτ_succ : τ i.succ = t₀ := le_antisymm (hτ_mem i.succ).2 h2
          by_cases h1 : τ i.castSucc < t₀
          · have hj1 : i.castSucc ≤ j := hj_max i.castSucc h1
            have heq : i.castSucc = j := by
              by_contra hne
              have hcast_lt : i.castSucc < j := lt_of_le_of_ne hj1 hne
              have hsucc_le : i.succ ≤ j := by
                change i.val + 1 ≤ j.val; have : i.val < j.val := hcast_lt; omega
              have : τ i.succ < t₀ := lt_of_le_of_lt (hτ_mono hsucc_le) hj_lt
              linarith
            simp only [τ', hτ_succ, min_eq_left htt₀, heq, min_eq_right hτj_lt_t.le, ↓reduceIte]
            have hsplit : γ t₀ - γ (τ j) = (γ t - γ (τ j)) + (γ t₀ - γ t) := by abel
            rw [hsplit]; exact convexBody_gauge_add_le hC h0 _ _
          · push Not at h1
            have hτ_cast : τ i.castSucc = t₀ := le_antisymm (hτ_mem i.castSucc).2 h1
            simp only [τ', hτ_cast, hτ_succ, sub_self, gauge_zero, min_eq_left htt₀, zero_add]
            split_ifs
            · exact gauge_nonneg _
            · exact le_rfl
      calc ∑ i : Fin n, gauge C (γ (τ i.succ) - γ (τ i.castSucc))
          ≤ ∑ i : Fin n, (gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) +
              if i.castSucc = j then gauge C (γ t₀ - γ t) else 0) :=
            Finset.sum_le_sum fun i _ => hterm_le i
        _ = (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) +
            ∑ i : Fin n, (if i.castSucc = j then gauge C (γ t₀ - γ t) else 0) :=
            Finset.sum_add_distrib
        _ ≤ (∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc))) + gauge C (γ t₀ - γ t) := by
            apply add_le_add le_rfl
            by_cases hjn : j.val < n
            · let i₀ : Fin n := ⟨j.val, hjn⟩
              have hi₀ : i₀.castSucc = j := by ext; rfl
              rw [Finset.sum_eq_single i₀]
              · simp [hi₀]
              · intro i _ hine
                have hne : i.castSucc ≠ j := fun heq =>
                  hine (Fin.castSucc_injective n (heq.trans hi₀.symm))
                simp [hne]
              · intro hmem; exact (hmem (Finset.mem_univ i₀)).elim
            · have hnone : ∀ i : Fin n, i.castSucc ≠ j := fun i heq => by
                have := congrArg Fin.val heq; simp at this; omega
              simp [hnone, gauge_nonneg]
    have hfin_at : curveVar C γ a t ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl ht.2).trans_lt hfin).ne
    have hτ'_le : ∑ i : Fin n, gauge C (γ (τ' i.succ) - γ (τ' i.castSucc)) ≤
        (curveVar C γ a t).toReal := by
      have h1 := curveVar_sum_le C γ hτ'_mono hτ'_mem
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => gauge_nonneg _)] at h1
      exact (ENNReal.ofReal_le_iff_le_toReal hfin_at).mp h1
    linarith

/-- Continuity and monotonicity of cumulative `C`-length `θ ↦ (cLength C γ a θ).toReal`
on `[a, b]` when `γ` is continuous and `cLength C γ a b < ⊤`. -/
theorem cLength_continuousOn {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℝ → R3} {a b : ℝ} (hab : a ≤ b) (hγ : ContinuousOn γ (Set.Icc a b))
    (hfin : cLength C γ a b < ⊤) :
    ContinuousOn (fun θ => (cLength C γ a θ).toReal) (Set.Icc a b) ∧
      MonotoneOn (fun θ => (cLength C γ a θ).toReal) (Set.Icc a b) := by
  have hfin_var : curveVar C γ a b < ⊤ := by rwa [← cLength_eq_curveVar C γ hab]
  have heq : Set.EqOn (fun θ => (curveVar C γ a θ).toReal)
      (fun θ => (cLength C γ a θ).toReal) (Set.Icc a b) := fun θ hθ => by
    dsimp only
    rw [cLength_eq_curveVar C γ hθ.1]
  have hmono : MonotoneOn (fun θ => (curveVar C γ a θ).toReal) (Set.Icc a b) := by
    intro θ₁ _ θ₂ hθ₂ hle
    have hfin2 : curveVar C γ a θ₂ ≠ ⊤ :=
      ((curveVar_mono_subinterval C γ le_rfl hθ₂.2).trans_lt hfin_var).ne
    exact ENNReal.toReal_mono hfin2 (curveVar_mono_subinterval C γ le_rfl hle)
  have hcont : ContinuousOn (fun θ => (curveVar C γ a θ).toReal) (Set.Icc a b) := by
    rw [Metric.continuousOn_iff]
    intro t₀ ht₀ ε hε
    obtain ⟨δR, hδR, hR⟩ := curveVar_right_cont hC h0 hγ hfin_var ht₀ hε
    obtain ⟨δL, hδL, hL⟩ := curveVar_left_cont hC h0 hγ hfin_var ht₀ hε
    refine ⟨min δR δL, lt_min hδR hδL, fun t ht hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    rcases le_total t₀ t with hle | hle
    · have ht_lt : t < t₀ + δR := by
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist
        have : min δR δL ≤ δR := min_le_left _ _
        linarith
      rw [abs_of_nonneg (sub_nonneg.mpr (hmono ht₀ ht hle))]
      exact hR t ht hle ht_lt
    · have ht_gt : t₀ - δL < t := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hdist
        have : min δR δL ≤ δL := min_le_right _ _
        linarith
      rw [abs_of_nonpos (sub_nonpos.mpr (hmono ht ht₀ hle)), neg_sub]
      exact hL t ht hle ht_gt
  refine ⟨hcont.congr heq.symm, ?_⟩
  intro θ₁ hθ₁ θ₂ hθ₂ hle
  rw [← heq hθ₁, ← heq hθ₂]
  exact hmono hθ₁ hθ₂ hle

/-- Lower semicontinuity of `cLength` under pointwise convergence of curves on `[α, β]`. -/
theorem cLength_le_liminf {C : Set R3} (hC : IsConvexBody C) (h0 : (0 : R3) ∈ interior C)
    {γ : ℕ → ℝ → R3} {γ₀ : ℝ → R3} {α β : ℝ}
    (hconv : ∀ θ ∈ Set.Icc α β, Tendsto (fun k => γ k θ) atTop (𝓝 (γ₀ θ))) :
    cLength C γ₀ α β ≤ Filter.liminf (fun k => cLength C (γ k) α β) atTop := by
  refine iSup_le fun P => ?_
  let S : ℕ → ℝ≥0∞ := fun k =>
    ∑ r : Fin P.N, ENNReal.ofReal (gauge C (γ k (P.t r.succ) - γ k (P.t r.castSucc)))
  let S₀ : ℝ≥0∞ :=
    ∑ r : Fin P.N, ENNReal.ofReal (gauge C (γ₀ (P.t r.succ) - γ₀ (P.t r.castSucc)))
  have hmem : ∀ i : Fin (P.N + 1), P.t i ∈ Set.Icc α β := fun i =>
    ⟨P.head_eq.symm.trans_le (P.strictMono.monotone (Fin.zero_le i)),
     (P.strictMono.monotone (Fin.le_last i)).trans P.last_eq.le⟩
  have hS_tendsto : Tendsto S atTop (𝓝 S₀) := by
    refine tendsto_finsetSum _ fun r _ => ?_
    have hdiff : Tendsto (fun k => γ k (P.t r.succ) - γ k (P.t r.castSucc)) atTop
        (𝓝 (γ₀ (P.t r.succ) - γ₀ (P.t r.castSucc))) :=
      (hconv _ (hmem r.succ)).sub (hconv _ (hmem r.castSucc))
    have hgauge : Tendsto (fun k => gauge C (γ k (P.t r.succ) - γ k (P.t r.castSucc))) atTop
        (𝓝 (gauge C (γ₀ (P.t r.succ) - γ₀ (P.t r.castSucc)))) :=
      (convexBody_gauge_continuous hC h0).continuousAt.tendsto.comp hdiff
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hgauge
  calc S₀ = Filter.liminf S atTop := hS_tendsto.liminf_eq.symm
    _ ≤ Filter.liminf (fun k => cLength C (γ k) α β) atTop :=
      Filter.liminf_le_liminf (Eventually.of_forall fun k =>
        le_iSup (fun Q : StrictPartition α β =>
          ∑ r : Fin Q.N, ENNReal.ofReal (minkowskiNorm C (γ k (Q.t r.succ) - γ k (Q.t r.castSucc)))) P)

/-! ### Definition 2.11: Shadow Boundary `sh(K, ξ)` via Tangent Lines -/

/-- Line `x + ℝ ξ = {x + t • ξ | t : ℝ}` through `x` in direction `ξ`. -/
def dirLine (x ξ : R3) : Set R3 :=
  {y : R3 | ∃ t : ℝ, y = x + t • ξ}

/-- **Definition 2.11 (Tangent line)**:
A line `L` parallel to `ξ` is *tangent* to `K` if `(L ∩ K).Nonempty` and `L ∩ int(K) = ∅`. -/
def IsTangentLine (K : Set R3) (ξ : R3) (L : Set R3) : Prop :=
  (∃ x₀ : R3, L = dirLine x₀ ξ) ∧ (L ∩ K).Nonempty ∧ L ∩ interior K = ∅

/-- **Definition 2.11 (Shadow boundary `sh(K, ξ)`)**:
`sh(K, ξ) = {x ∈ ∂K | (x + ℝ ξ) ∩ int(K) = ∅}`. -/
def shadowBoundary (K : Set R3) (ξ : R3) : Set R3 :=
  {x ∈ frontier K | dirLine x ξ ∩ interior K = ∅}

theorem mem_shadowBoundary_iff_tangentLine {K : Set R3} (hK : IsConvexBody K)
    (ξ : R3) {x : R3} :
    x ∈ shadowBoundary K ξ ↔ x ∈ frontier K ∧ IsTangentLine K ξ (dirLine x ξ) := by
  refine ⟨fun ⟨hxfr, hdisj⟩ => ⟨hxfr, ⟨x, rfl⟩, ⟨x, ⟨0, by simp⟩,
    (convexBody_frontier_eq hK ▸ hxfr).1⟩, hdisj⟩,
    fun ⟨hxfr, _, _, hdisj⟩ => ⟨hxfr, hdisj⟩⟩

/-! ### Definition 2.12 & Theorem 2.13: Segment-Free Directions `F(K)` -/

/-- **Definition 2.12 (Segment-free direction)**:
`∂K` contains no nondegenerate line segment `[x, y] ⊆ ∂K` (`x ≠ y`) with `y - x ∈ ℝ ξ`. -/
def IsSegmentFree (K : Set R3) (ξ : R3) : Prop :=
  ∀ x ∈ frontier K, ∀ y ∈ frontier K, x ≠ y →
    segment ℝ x y ⊆ frontier K → ¬ ∃ t : ℝ, y - x = t • ξ

/-- **Definition 2.12 (`F(K)`)**: the set of all segment-free unit directions of `K`. -/
def segmentFreeDirs (K : Set R3) : Set S2 :=
  {ξ : S2 | IsSegmentFree K ξ.1}

/-- **Theorem 2.13 (Ewald–Larman–Rogers `[ELR70]`)**:
For every convex body `K ⊂ ℝ³`, the set `S² \ F(K)` of directions parallel to a boundary
segment of `K` has normalized spherical measure `0` (and `F(K)` is Borel measurable with
`σ(F(K)) = 1`). Proved from scratch in `Solution/Background/ELR/`. -/
theorem theorem_elr_segment_free_measure_zero {K : Set R3} (hK : IsConvexBody K) :
    MeasurableSet (segmentFreeDirs K) ∧
    σSphere (Set.univ \ segmentFreeDirs K) = 0 ∧
    σSphere (segmentFreeDirs K) = 1 := by
  have h := SegmentFreeAux.elr_segFreeSet_measurable_and_measure_one (K := K) hK
  have heq : segmentFreeDirs K = SegmentFreeAux.segFreeSet K := rfl
  have hdiff : Set.univ \ segmentFreeDirs K = (SegmentFreeAux.segFreeSet K)ᶜ := by
    rw [heq, Set.compl_eq_univ_sdiff]
  exact ⟨heq ▸ h.1, hdiff ▸ h.2.1, heq ▸ h.2.2⟩

/-! ### Lemma 2.14 (i)–(ii): Nearest-Point Separation and Supporting Hyperplanes -/

/-- **Lemma 2.14(i) (Closest-point separation in a finite-dimensional inner-product space)**:
For nonempty closed convex `Q ⊆ V` and `y₀ ∈ V \ Q`, there exists `q_* ∈ Q` minimizing
`‖y₀ - q‖` over `q ∈ Q`, and `w = y₀ - q_* ≠ 0` satisfies `⟨w, q⟩ ≤ ⟨w, y₀⟩ - ‖w‖²`
for all `q ∈ Q`. -/
theorem lemma_separation_closest_point {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {Q : Set V} (hQ_ne : Q.Nonempty) (hQ_closed : IsClosed Q)
    (hQ_conv : Convex ℝ Q) {y₀ : V} (hy₀ : y₀ ∉ Q) :
    ∃ q₀ ∈ Q, (∀ q ∈ Q, ‖y₀ - q₀‖ ≤ ‖y₀ - q‖) ∧
      y₀ - q₀ ≠ 0 ∧ ∀ q ∈ Q, inner ℝ (y₀ - q₀) q ≤ inner ℝ (y₀ - q₀) y₀ - ‖y₀ - q₀‖ ^ 2 := by
  obtain ⟨q₁, hq₁⟩ := hQ_ne
  let R : ℝ := ‖y₀ - q₁‖
  let Q₀ : Set V := Q ∩ Metric.closedBall y₀ R
  have hQ₀_compact : IsCompact Q₀ := (isCompact_closedBall y₀ R).inter_left hQ_closed
  have hQ₀_ne : Q₀.Nonempty := ⟨q₁, hq₁, by simp [Metric.mem_closedBall, dist_eq_norm, R, norm_sub_rev]⟩
  obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := hQ₀_compact.exists_isMinOn hQ₀_ne
    (continuous_const.sub continuous_id).norm.continuousOn
  have hq₀ : q₀ ∈ Q := hq₀_mem.1
  have hmin : ∀ q ∈ Q, ‖y₀ - q₀‖ ≤ ‖y₀ - q‖ := by
    intro q hq
    by_cases hqR : ‖y₀ - q‖ ≤ R
    · exact hq₀_min ⟨hq, by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hqR⟩
    · push Not at hqR
      have hq₀R : ‖y₀ - q₀‖ ≤ R := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hq₀_mem.2
      exact hq₀R.trans hqR.le
  set w : V := y₀ - q₀
  have hw_ne : w ≠ 0 := fun h0 => hy₀ (sub_eq_zero.mp h0 ▸ hq₀)
  refine ⟨q₀, hq₀, hmin, hw_ne, fun q hq => ?_⟩
  have hinner_le : inner ℝ w (q - q₀) ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hdiff_sq : ∀ t : ℝ, 0 < t → t < 1 →
        2 * inner ℝ w (q - q₀) ≤ t * ‖q - q₀‖ ^ 2 := by
      intro t ht0 ht1
      have hqt : (1 - t) • q₀ + t • q ∈ Q :=
        hQ_conv hq₀ hq (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
      have hle : ‖w‖ ≤ ‖y₀ - ((1 - t) • q₀ + t • q)‖ := hmin _ hqt
      have hvec : y₀ - ((1 - t) • q₀ + t • q) = w - t • (q - q₀) := by
        simp only [w, sub_smul, one_smul, smul_sub]; abel
      rw [hvec] at hle
      have hsq : ‖w‖ ^ 2 ≤ ‖w - t • (q - q₀)‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg w, norm_nonneg (w - t • (q - q₀))]) hle
      rw [norm_sub_sq_real w (t • (q - q₀)), inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0, mul_pow] at hsq
      have h2 : t * (2 * inner ℝ w (q - q₀)) ≤ t * (t * ‖q - q₀‖ ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left h2 ht0
    set M : ℝ := ‖q - q₀‖ ^ 2 + 1
    have hM_pos : 0 < M := by positivity
    let t : ℝ := min (1 / 2) (inner ℝ w (q - q₀) / M)
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos hM_pos)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have htM : t ≤ inner ℝ w (q - q₀) / M := min_le_right _ _
    have hbound := hdiff_sq t ht0 ht1
    have hmul : t * ‖q - q₀‖ ^ 2 ≤ inner ℝ w (q - q₀) := by
      calc t * ‖q - q₀‖ ^ 2 ≤ (inner ℝ w (q - q₀) / M) * M :=
            mul_le_mul htM (by simp [M]) (sq_nonneg _) (div_nonneg hpos.le hM_pos.le)
        _ = inner ℝ w (q - q₀) := div_mul_cancel₀ _ hM_pos.ne'
    linarith
  have hsub : inner ℝ w q - inner ℝ w q₀ = inner ℝ w (q - q₀) := by rw [inner_sub_right]
  have hwy : inner ℝ w y₀ - inner ℝ w q₀ = ‖w‖ ^ 2 := by
    rw [← inner_sub_right, ← real_inner_self_eq_norm_sq]
  linarith

/-- Corollary of Lemma 2.14(i): two nonempty compact convex subsets with identical support
functions coincide. -/
theorem eq_of_supportFn_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {C₁ C₂ : Set V}
    (hC₁ : IsCompact C₁) (hC₁ne : C₁.Nonempty) (hC₁conv : Convex ℝ C₁)
    (hC₂ : IsCompact C₂) (hC₂ne : C₂.Nonempty) (hC₂conv : Convex ℝ C₂)
    (heq : ∀ u : V, supportFn C₁ u = supportFn C₂ u) :
    C₁ = C₂ := by
  have hsub : ∀ {A B : Set V}, IsCompact A → IsCompact B → B.Nonempty → Convex ℝ B →
      (∀ u : V, supportFn A u ≤ supportFn B u) → A ⊆ B := by
    intro A B hA hB hBne hBconv hle y₀ hy₀
    by_contra hnot
    obtain ⟨_, _, _, hw_ne, hsep⟩ :=
      lemma_separation_closest_point hBne hB.isClosed hBconv hnot
    set w := y₀ - _
    have h2 : supportFn B w ≤ inner ℝ y₀ w - ‖w‖ ^ 2 := by
      rw [supportFn_le_iff hB hBne]
      intro q hq
      rw [real_inner_comm w q, real_inner_comm w y₀]
      exact hsep q hq
    have h1 : inner ℝ y₀ w ≤ supportFn A w := inner_le_supportFn hA hy₀ w
    have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    linarith [hle w]
  exact subset_antisymm
    (hsub hC₁ hC₂ hC₂ne hC₂conv fun u => (heq u).le)
    (hsub hC₂ hC₁ hC₁ne hC₁conv fun u => (heq u).ge)

/-- **Lemma 2.14(ii) (Supporting hyperplane at a boundary point)**:
For a convex body `C` in a finite-dimensional real inner-product space and `x₀ ∈ ∂C`,
there exists `n` with `‖n‖₂ = 1` such that `⟨n, x⟩ ≤ ⟨n, x₀⟩ = h_C(n)` for all `x ∈ C`. -/
theorem lemma_supporting_hyperplane {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {C : Set V} (hC : IsConvexBody C) {x₀ : V}
    (hx₀ : x₀ ∈ frontier C) :
    ∃ n : V, ‖n‖ = 1 ∧ (∀ x ∈ C, inner ℝ n x ≤ inner ℝ n x₀) ∧
      inner ℝ n x₀ = supportFn C n := by
  have hx₀_C : x₀ ∈ C := (convexBody_frontier_eq hC ▸ hx₀).1
  have hx₀_not_int : x₀ ∉ interior C := hx₀.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.convex_interior isOpen_interior hx₀_not_int
  let v : V := (InnerProductSpace.toDual ℝ V).symm f
  have hv_apply : ∀ z : V, inner ℝ v z = f z := fun z => by simp [v]
  obtain ⟨p, hp⟩ := hC.interior_nonempty
  have hv_ne : v ≠ 0 := by
    intro h0
    have hlt := hf p hp
    rw [← hv_apply, ← hv_apply, h0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl 0 hlt
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let n : V := ‖v‖⁻¹ • v
  have hn_norm : ‖n‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos),
      inv_mul_cancel₀ hnorm_pos.ne']
  have hn_le : ∀ x ∈ C, inner ℝ n x ≤ inner ℝ n x₀ := by
    have h_on_int : ∀ x ∈ interior C, inner ℝ n x ≤ inner ℝ n x₀ := by
      intro x hx
      dsimp only [n]
      rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real]
      exact mul_le_mul_of_nonneg_left (by rw [hv_apply, hv_apply]; exact (hf x hx).le)
        (inv_nonneg.mpr hnorm_pos.le)
    intro x hx
    rw [← convexBody_closure_interior hC] at hx
    exact le_on_closure h_on_int (continuous_const.inner (𝕜 := ℝ) continuous_id).continuousOn
      continuousOn_const hx
  refine ⟨n, hn_norm, hn_le, le_antisymm ?_ ?_⟩
  · rw [real_inner_comm]
    exact inner_le_supportFn hC.isCompact hx₀_C n
  · rw [supportFn_le_iff hC.isCompact hC.nonempty]
    intro x hx
    rw [real_inner_comm n x]
    exact hn_le x hx

/-! ### Proposition 2.15 (Statements (i)–(iv); Proved in `Solution/AppendixA1_IlluminationEquiv.lean`) -/

/-- Proposition 2.15(i): `K` is covered by `m` smaller positive homothets with possibly distinct
ratios `λ₁, …, λ_m ∈ (0, 1)`. -/
def Prop215_i (K : Set R3) (m : ℕ) : Prop :=
  ∃ (lam : Fin m → ℝ) (v : Fin m → R3),
    (∀ i : Fin m, 0 < lam i ∧ lam i < 1) ∧
    K ⊆ ⋃ i : Fin m, posHomothet K (lam i) (v i)

/-- Proposition 2.15(ii): `K` is covered by `m` smaller positive homothets with a single uniform
ratio `λ ∈ (0, 1)`. -/
def Prop215_ii (K : Set R3) (m : ℕ) : Prop :=
  ∃ (lam : ℝ), 0 < lam ∧ lam < 1 ∧
    ∃ (v : Fin m → R3), K ⊆ ⋃ i : Fin m, posHomothet K lam (v i)

/-- Proposition 2.15(iii): `K` is covered by `m` translates `int(K) + w_i` of its open interior. -/
def Prop215_iii (K : Set R3) (m : ℕ) : Prop :=
  ∃ (w : Fin m → R3), K ⊆ ⋃ i : Fin m, (fun x => x + w i) '' interior K

/-- Proposition 2.15(iv): `∂K` is illuminated by `m` nonzero vectors `u₁, …, u_m ∈ ℝ³ \ {0}`. -/
def Prop215_iv (K : Set R3) (m : ℕ) : Prop :=
  ∃ (u : Fin m → R3), IlluminatesBoundary K u

/-! ### Fact 2.16 & Observation 2.17: Affine Invariance and Cube Covering Number `c(K) = 8` -/

/-- Non-uniform homothet covering is preserved under any invertible affine map `Φ(x) = M x + b`. -/
theorem coveredByHomothets_affine_image {K : Set R3} (M : R3 ≃L[ℝ] R3) (b : R3) {m : ℕ}
    (hcov : CoveredByHomothets K m) :
    CoveredByHomothets ((fun x => M x + b) '' K) m := by
  rcases hcov with ⟨hm, lam, v, hlam, hsub⟩
  refine ⟨hm, lam, fun i => M (v i) + (1 - lam i) • b, hlam, ?_⟩
  rintro _ ⟨x, hxK, rfl⟩
  have hmem := hsub hxK
  rw [mem_iUnion] at hmem ⊢
  obtain ⟨i, y, hyK, rfl⟩ := hmem
  refine ⟨i, M y + b, mem_image_of_mem _ hyK, ?_⟩
  dsimp only
  rw [smul_add, map_add, map_smul, sub_smul, one_smul]
  abel

theorem coveredByHomothets_affine_iff (K : Set R3) (M : R3 ≃L[ℝ] R3) (b : R3) (m : ℕ) :
    CoveredByHomothets ((fun x => M x + b) '' K) m ↔ CoveredByHomothets K m := by
  refine ⟨fun h => ?_, coveredByHomothets_affine_image M b⟩
  have hback := coveredByHomothets_affine_image M.symm (-M.symm b) h
  have himg : (fun y => M.symm y + -M.symm b) '' ((fun x => M x + b) '' K) = K := by
    ext x
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have : M.symm (M z + b) + -M.symm b = z := by rw [map_add, M.symm_apply_apply]; abel
      rwa [this]
    · intro hx
      refine ⟨M x + b, ⟨x, hx, rfl⟩, ?_⟩
      rw [map_add, M.symm_apply_apply]; abel
  rwa [himg] at hback

/-- Uniform-ratio homothet covering pullback under `Φ(x) = M x + b`. -/
theorem prop215_ii_affine_iff (K : Set R3) (M : R3 ≃L[ℝ] R3) (b : R3) (m : ℕ) :
    Prop215_ii ((fun x => M x + b) '' K) m ↔ Prop215_ii K m := by
  constructor
  · rintro ⟨lam, h0, h1, v, hcov⟩
    refine ⟨lam, h0, h1, fun i => M.symm (v i + (lam - 1) • b), ?_⟩
    intro x hxK
    have hmem := hcov (mem_image_of_mem (fun z => M z + b) hxK)
    rw [mem_iUnion] at hmem ⊢
    obtain ⟨i, _, ⟨y, hyK, rfl⟩, heq⟩ := hmem
    refine ⟨i, y, hyK, ?_⟩
    apply M.injective
    have hmap : M (lam • y + M.symm (v i + (lam - 1) • b)) = lam • M y + v i + (lam - 1) • b := by
      rw [map_add, map_smul, M.apply_symm_apply]; abel
    have h1' : lam • (M y + b) + v i = M x + b := heq
    rw [smul_add] at h1'
    rw [hmap, sub_smul, one_smul]
    calc lam • M y + v i + (lam • b - b)
        = (lam • M y + lam • b + v i) - b := by abel
      _ = (M x + b) - b := by rw [h1']
      _ = M x := by abel
  · rintro ⟨lam, h0, h1, v, hcov⟩
    refine ⟨lam, h0, h1, fun i => M (v i) + (1 - lam) • b, ?_⟩
    rintro _ ⟨x, hxK, rfl⟩
    have hmem := hcov hxK
    rw [mem_iUnion] at hmem ⊢
    obtain ⟨i, y, hyK, rfl⟩ := hmem
    refine ⟨i, M y + b, mem_image_of_mem _ hyK, ?_⟩
    dsimp only
    rw [smul_add, map_add, map_smul, sub_smul, one_smul]; abel

/-- **Fact 2.16 (Affine invariance of the covering number)**:
For every invertible affine map `Φ(x) = M x + b` (`M ∈ GL₃(ℝ)`, `b ∈ ℝ³`) and every subset `K`,
`c(Φ(K)) = c(K)`. -/
theorem fact_coveringNumber_affine_invariant (K : Set R3) (M : R3 ≃L[ℝ] R3) (b : R3) :
    coveringNumber ((fun x => M x + b) '' K) = coveringNumber K := by
  unfold coveringNumber
  congr 1
  ext m
  exact coveredByHomothets_affine_iff K M b m

/-- The unit cube `[0, 1]³ ⊂ ℝ³` used in Observation 2.17. -/
def unitCube01 : Set R3 :=
  {x : R3 | ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1}

private def cubeCorner01 (ε : Fin 3 → Bool) : R3 :=
  WithLp.toLp 2 (fun j : Fin 3 => if ε j then (1 : ℝ) else 0)

private lemma cubeCorner01_mem (ε : Fin 3 → Bool) : cubeCorner01 ε ∈ unitCube01 := by
  intro j
  change 0 ≤ (if ε j then (1 : ℝ) else 0) ∧ (if ε j then (1 : ℝ) else 0) ≤ 1
  cases ε j <;> norm_num

private def scaleHalfEquiv : R3 ≃L[ℝ] R3 :=
  (show R3 ≃ₗ[ℝ] R3 from
    { toFun := fun x => (1 / 2 : ℝ) • x
      map_add' := fun x y => smul_add (1 / 2 : ℝ) x y
      map_smul' := fun c x => by simp [smul_smul, mul_comm]
      invFun := fun y => (2 : ℝ) • y
      left_inv := fun x => by dsimp only; rw [smul_smul]; norm_num
      right_inv := fun y => by dsimp only; rw [smul_smul]; norm_num }).toContinuousLinearEquiv

lemma unitCube01_eq_affine_unitCube :
    unitCube01 =
      (fun x : R3 => scaleHalfEquiv x +
        WithLp.toLp 2 (fun _ : Fin 3 => (1 / 2 : ℝ))) '' unitCube := by
  ext y
  simp only [unitCube01, unitCube, mem_ofPred_eq, mem_image]
  constructor
  · intro hy
    refine ⟨WithLp.toLp 2 (fun i : Fin 3 => 2 * y i - 1), ?_, ?_⟩
    · intro i
      have hyi := hy i
      change |2 * y i - 1| ≤ 1
      rw [abs_le]; constructor <;> linarith
    · ext i
      change (1 / 2 : ℝ) * (2 * y i - 1) + 1 / 2 = y i
      ring
  · rintro ⟨x, hx, rfl⟩ i
    have hxi := abs_le.mp (hx i)
    change 0 ≤ (1 / 2 : ℝ) * x i + 1 / 2 ∧ (1 / 2 : ℝ) * x i + 1 / 2 ≤ 1
    constructor <;> linarith

/-- `[0, 1]³` is covered by eight translates of `(2/3)[0, 1]³` (uniform ratio `2/3`). -/
theorem unitCube01_covered_by_eight_uniform :
    Prop215_ii unitCube01 8 := by
  let e : (Fin 3 → Bool) ≃ Fin 8 := Fintype.equivFinOfCardEq (by simp)
  refine ⟨2 / 3, by norm_num, by norm_num, fun i => (1 / 3 : ℝ) • cubeCorner01 (e.symm i), ?_⟩
  intro x hx
  let b : Fin 3 → Bool := fun j => decide (1 / 2 ≤ x j)
  rw [mem_iUnion]
  refine ⟨e b, WithLp.toLp 2 (fun j : Fin 3 =>
    (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0))), ?_, ?_⟩
  · intro j
    have hxj := hx j
    change 0 ≤ (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0)) ∧
      (3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0)) ≤ 1
    dsimp only [b]
    by_cases h : (1 / 2 : ℝ) ≤ x j
    · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]; constructor <;> linarith
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]; constructor <;> linarith
  · ext j
    simp only [Equiv.symm_apply_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    change (2 / 3 : ℝ) * ((3 / 2 : ℝ) * (x j - (1 / 3 : ℝ) * (if b j then 1 else 0))) +
      (1 / 3 : ℝ) * (if b j then 1 else 0) = x j
    ring

/-- Each of the eight corners `{0, 1}³` of `[0, 1]³` requires its own smaller homothet:
for every `m < 8`, `¬ CoveredByHomothets unitCube01 m`. -/
theorem unitCube01_not_covered_by_lt_eight {m : ℕ} (hm : m < 8) :
    ¬ CoveredByHomothets unitCube01 m := by
  rintro ⟨_, lam, v, hlam, hcov⟩
  have hchoice : ∀ b : Fin 3 → Bool, ∃ i : Fin m, cubeCorner01 b ∈ posHomothet unitCube01 (lam i) (v i) :=
    fun b => mem_iUnion.mp (hcov (cubeCorner01_mem b))
  choose f hf using hchoice
  have hcard : Fintype.card (Fin m) < Fintype.card (Fin 3 → Bool) := by
    simpa using hm
  obtain ⟨b₁, b₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hexj : ∃ j : Fin 3, b₁ j ≠ b₂ j := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j, hj⟩ := hexj
  let i : Fin m := f b₁
  obtain ⟨x₁, hx₁, hxeq₁⟩ := hf b₁
  obtain ⟨x₂, hx₂, hxeq₂⟩ := hfeq ▸ hf b₂
  have hdiff_lhs : |(cubeCorner01 b₁) j - (cubeCorner01 b₂) j| = 1 := by
    change |(if b₁ j then (1 : ℝ) else 0) - (if b₂ j then (1 : ℝ) else 0)| = 1
    cases hb₁ : b₁ j <;> cases hb₂ : b₂ j
    · exact absurd (hb₁.trans hb₂.symm) hj
    · norm_num
    · norm_num
    · exact absurd (hb₁.trans hb₂.symm) hj
  have hcoord₁ : lam i * x₁ j + v i j = (cubeCorner01 b₁) j := by
    simpa using congrArg (fun z : R3 => z j) hxeq₁
  have hcoord₂ : lam i * x₂ j + v i j = (cubeCorner01 b₂) j := by
    simpa using congrArg (fun z : R3 => z j) hxeq₂
  have hdiff_rhs : (cubeCorner01 b₁) j - (cubeCorner01 b₂) j = lam i * (x₁ j - x₂ j) := by linarith
  have hx_bound : |x₁ j - x₂ j| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx₁ j, hx₂ j]
  have hli := hlam i
  have hle : |(cubeCorner01 b₁) j - (cubeCorner01 b₂) j| ≤ lam i := by
    rw [hdiff_rhs, abs_mul, abs_of_pos hli.1]; nlinarith
  linarith

/-- **Observation 2.17 (Covering number of affine cubes)**:
Every affine cube `K ⊂ ℝ³` is a convex body satisfying `c(K) = 8` (and admits a uniform-ratio
covering by `8` homothets of ratio `2/3`). -/
theorem obs_affineCube_coveringNumber_eq_eight {K : Set R3} (hK : IsAffineCube K) :
    IsConvexBody K ∧ coveringNumber K = 8 ∧ Prop215_ii K 8 := by
  obtain ⟨M, b, rfl⟩ := hK
  have hbody : IsConvexBody ((fun x => M x + b) '' unitCube) :=
    isConvexBody_unitCube.affine_image M b
  let c01 : R3 := WithLp.toLp 2 (fun _ : Fin 3 => (1 / 2 : ℝ))
  have h01_eq : unitCube01 = (fun x => scaleHalfEquiv x + c01) '' unitCube :=
    unitCube01_eq_affine_unitCube
  have hbody01 : IsConvexBody unitCube01 := by
    rw [h01_eq]; exact isConvexBody_unitCube.affine_image scaleHalfEquiv c01
  have hc01 : coveringNumber unitCube01 = 8 := by
    rw [coveringNumber_eq_iff hbody01]
    obtain ⟨lam, h0, h1, v, hcov⟩ := unitCube01_covered_by_eight_uniform
    exact ⟨⟨by omega, fun _ => lam, v, fun _ => ⟨h0, h1⟩, hcov⟩,
      fun m hm => unitCube01_not_covered_by_lt_eight hm⟩
  have hc_unit : coveringNumber unitCube = 8 := by
    have hinv := fact_coveringNumber_affine_invariant unitCube scaleHalfEquiv c01
    rw [← h01_eq, hc01] at hinv
    exact hinv.symm
  have hunif_unit : Prop215_ii unitCube 8 := by
    rw [← prop215_ii_affine_iff unitCube scaleHalfEquiv c01 8, ← h01_eq]
    exact unitCube01_covered_by_eight_uniform
  exact ⟨hbody,
    (fact_coveringNumber_affine_invariant unitCube M b).trans hc_unit,
    (prop215_ii_affine_iff unitCube M b 8).mpr hunif_unit⟩

end

end Hadwiger3D
