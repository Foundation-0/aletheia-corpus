import Solution.Section2_Prelims

open Set Metric Finset Filter
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-!
# Appendix A.2: Proof of John's Decomposition (`03/`, Theorem 3.5, pp. 9 & 18–19)

Formalizes John's position (Subsection 3.3, lines 598–608) and the complete proof of
**Theorem 3.5** (`\thmlab{john}`) following **Appendix A.2** (lines 1091–1181) of
Aiger–Har-Peled–Žužić (`03/hadwiger_3d.tex`):
1. `IsInJohnPosition` and existence `exists_john_position` via compactness of
   `{M ∈ ℝ^{3×3} | M(B³) ⊆ Δ}` and maximization of `|det M|`.
2. Nonemptiness of the compact contact set `C = S² ∩ ∂Δ` via Lemma 2.8 (`m₀ = max_{u ∈ S²} ‖u‖_Δ < 1`
   and `m₀⁻¹ B³ ⊆ Δ` with `m₀⁻¹ > 1`).
3. Supporting bound `|⟨v, x⟩| ≤ 1` for `v ∈ C`, `x ∈ Δ` via Lemma 2.14(ii)
   (`lemma_supporting_hyperplane`), `n ∈ B³ ⊆ Δ`, Cauchy–Schwarz equality `n = v`, and `Δ = -Δ`.
4. Frobenius separation on `Sym₃(ℝ)` (`⟨A, B⟩_F = tr(A B)`): if `(1/3) I₃ ∉ conv{v vᵀ : v ∈ C}`,
   Lemma 2.14(i) (`lemma_separation_closest_point`) produces nonzero `W ∈ Sym₃(ℝ)` with
   `tr(W X) ≤ (1/3) tr(W) - ‖W‖_F²`; setting `δ = (1/2) ‖W‖_F² > 0` and
   `H = W - ((1/3) tr(W) - δ) I₃` gives `tr(H) = 3δ > 0`, splits `S²` into
   `U = {u ∈ S² | ⟨u, H u⟩ < -δ/2}` and `F = S² \ U ⊆ int(Δ)`, proves `(I₃ + ε H)(B³) ⊆ Δ`
   and `det(I₃ + ε H) = 1 + 3δε + O(ε²) > 1` for small `ε > 0`, contradiction.
5. Carathéodory's theorem in the `5`-dimensional hyperplane `{X ∈ Sym₃(ℝ) | tr(X) = 1}` (`r ≤ 6`),
   antipodal pair merging via `(-v)(-v)ᵀ = v vᵀ` (`v_s ≠ ± v_t`), and `rank(I₃) = 3` (`r ≥ 3`).
-/

/-! ### John's Position and Existence (`03/`, lines 598–608) -/

/-- A subset `Δ ⊂ ℝ³` is in **John's position** if `B³ ⊆ Δ` and every `M ∈ ℝ^{3×3}` with
`M(B³) ⊆ Δ` satisfies `|det M| ≤ 1` (equivalently, `B³` is a maximum-volume origin-centered
ellipsoid inscribed in `Δ`). -/
def IsInJohnPosition (Δ : Set R3) : Prop :=
  unitBall ⊆ Δ ∧ ∀ M : Mat3, matApply M '' unitBall ⊆ Δ → |matDet M| ≤ 1

/-- Linear images preserve `IsConvexBody`. -/
lemma isConvexBody_image_linearEquiv {K : Set R3} (hK : IsConvexBody K) (A : R3 ≃L[ℝ] R3) :
    IsConvexBody (A '' K) := by
  refine ⟨hK.isCompact.image A.continuous, hK.convex.linear_image A.toLinearMap, ?_⟩
  change (interior (A.toHomeomorph '' K)).Nonempty
  rw [← A.toHomeomorph.image_interior]
  exact hK.interior_nonempty.image A.toHomeomorph

/-- Affine images preserve `IsConvexBody`. -/
lemma isConvexBody_image_affine {K : Set R3} (hK : IsConvexBody K) (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsConvexBody ((fun x => A x + b) '' K) := by
  let e : R3 ≃ₜ R3 := A.toHomeomorph.trans (Homeomorph.addRight b)
  have he : (fun x => A x + b) = e := rfl
  refine ⟨hK.isCompact.image e.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ c d hc hd hcd
    refine ⟨c • x + d • y, hK.convex hx hy hc hd hcd, ?_⟩
    dsimp only
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hb : c • b + d • b = b := by rw [← add_smul, hcd, one_smul]
    calc c • A x + d • A y + b
        = c • A x + d • A y + (c • b + d • b) := by rw [hb]
      _ = c • A x + c • b + (d • A y + d • b) := by abel
  · rw [he, ← e.image_interior]
    exact hK.interior_nonempty.image e

/-- **Existence of John's position** (`03/`, lines 598–608):
For every convex body `Δ ⊂ ℝ³` with `0 ∈ int(Δ)`, `{M ∈ ℝ^{3×3} | M(B³) ⊆ Δ}` is compact and
contains a positive multiple of `I₃`, so `|det M|` attains a positive maximum at `M_* ∈ GL₃(ℝ)`
and `M_*⁻¹(Δ)` is in John's position. -/
theorem exists_john_position {Δ : Set R3} (hΔ : IsConvexBody Δ) (h0 : (0 : R3) ∈ interior Δ) :
    ∃ M : R3 ≃L[ℝ] R3, IsInJohnPosition (M.symm '' Δ) := by
  let ℳ : Set Mat3 := {M : Mat3 | matApply M '' unitBall ⊆ Δ}
  have hℳ_closed : IsClosed ℳ := by
    have hEq : ℳ = ⋂ x ∈ unitBall, (fun M : Mat3 => matApply M x) ⁻¹' Δ := by
      ext M; simp [ℳ, Set.subset_def]
    rw [hEq]
    exact isClosed_biInter fun x _ => hΔ.isClosed.preimage (continuous_matApply_fst x)
  have hℳ_bdd : Bornology.IsBounded ℳ := by
    rcases hΔ.isBounded.subset_closedBall (0 : R3) with ⟨R₀, hR₀⟩
    have hR₀_nonneg : 0 ≤ R₀ := by
      have := hR₀ (interior_subset h0)
      rwa [Metric.mem_closedBall, dist_zero_right, norm_zero] at this
    refine (Metric.isBounded_closedBall (x := (0 : Mat3)) (r := 3 * R₀)).subset fun M hM => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ i j : Fin 3, |M (i, j)| ≤ R₀ := by
      intro i j
      let ej : R3 := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hej_norm : ‖ej‖ = 1 := by
        rw [EuclideanSpace.norm_eq]
        have hsum : ∑ k : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ) k‖ ^ 2 = 1 := by
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        change Real.sqrt (∑ k : Fin 3, ‖(Pi.single j (1 : ℝ) : Fin 3 → ℝ) k‖ ^ 2) = 1
        rw [hsum, Real.sqrt_one]
      have hej_mem : ej ∈ unitBall := by
        rw [unitBall, Metric.mem_closedBall, dist_zero_right, hej_norm]
      have hMej_norm : ‖matApply M ej‖ ≤ R₀ := by
        have := hR₀ (hM ⟨ej, hej_mem, rfl⟩)
        rwa [Metric.mem_closedBall, dist_zero_right] at this
      have hval : (matApply M ej) i = M (i, j) := by
        rw [matApply_apply_coord, Finset.sum_eq_single j]
        · change M (i, j) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) j = M (i, j); simp
        · intro k _ hkj
          change M (i, k) * (Pi.single j (1 : ℝ) : Fin 3 → ℝ) k = 0
          simp [Pi.single_eq_of_ne hkj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      calc |M (i, j)| = |(matApply M ej) i| := by rw [hval]
        _ ≤ ‖matApply M ej‖ := PiLp.norm_apply_le (matApply M ej) i
        _ ≤ R₀ := hMej_norm
    rw [EuclideanSpace.norm_eq]
    have hsq : ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2 ≤ (3 * R₀) ^ 2 := by
      calc ∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2
          ≤ ∑ _p : Fin 3 × Fin 3, R₀ ^ 2 := Finset.sum_le_sum fun p _ => by
              rw [Real.norm_eq_abs]; have := hcoord p.1 p.2; nlinarith [abs_nonneg (M p)]
        _ = (3 * R₀) ^ 2 := by simp; ring
    calc Real.sqrt (∑ p : Fin 3 × Fin 3, ‖M p‖ ^ 2)
        ≤ Real.sqrt ((3 * R₀) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 3 * R₀ := Real.sqrt_sq (by linarith)
  have hℳ_comp : IsCompact ℳ := Metric.isCompact_of_isClosed_isBounded hℳ_closed hℳ_bdd
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let r₁ : ℝ := r₀ / 2
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_mem : r₁ • matOne ∈ ℳ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matApply_smul, matApply_matOne]
    apply hr₀_ball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr₁_pos]
    rw [unitBall, Metric.mem_closedBall, dist_zero_right] at hx
    dsimp only [r₁]
    nlinarith [norm_nonneg x]
  obtain ⟨Mstar, hMstar_mem, hMstar_max⟩ :=
    hℳ_comp.exists_isMaxOn ⟨r₁ • matOne, hr₁_mem⟩ (continuous_abs.comp continuous_matDet).continuousOn
  have hdet_pos : 0 < |matDet Mstar| := by
    have h1 : |matDet (r₁ • matOne)| ≤ |matDet Mstar| := hMstar_max hr₁_mem
    rw [matDet_smul, matDet_matOne, mul_one, abs_of_pos (by positivity : 0 < r₁ ^ 3)] at h1
    exact lt_of_lt_of_le (by positivity) h1
  let M : R3 ≃L[ℝ] R3 := matEquiv Mstar (abs_pos.mp hdet_pos)
  refine ⟨M, ?_, ?_⟩
  · intro x hx
    exact ⟨M x, hMstar_mem ⟨x, hx, rfl⟩, M.symm_apply_apply x⟩
  · intro T hT
    have hMT_mem : ofMat (toMat Mstar * toMat T) ∈ ℳ := by
      rintro _ ⟨x, hx, rfl⟩
      rw [matApply_mul]
      rcases hT ⟨x, hx, rfl⟩ with ⟨y, hy, hyEq⟩
      have : matApply Mstar (matApply T x) = y := by
        change M (matApply T x) = y
        rw [← hyEq, M.apply_symm_apply]
      rwa [this]
    have hle : |matDet (ofMat (toMat Mstar * toMat T))| ≤ |matDet Mstar| := hMstar_max hMT_mem
    rw [matDet_mul, abs_mul] at hle
    nlinarith

/-! ### Step 1 of Appendix A.2: Contact Set Nonemptiness (`03/`, lines 1094–1100) -/

/-- When `B³ ⊆ Δ`, the Minkowski gauge satisfies `‖x‖_Δ ≤ ‖x‖₂` for all `x ∈ ℝ³` (Lemma 2.8). -/
lemma minkowskiNorm_le_norm_of_unitBall_subset {Δ : Set R3}
    (hΔ : IsConvexBody Δ) (hB : unitBall ⊆ Δ) (x : R3) :
    minkowskiNorm Δ x ≤ ‖x‖ := by
  have h0 : (0 : R3) ∈ interior Δ :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans hB,
      isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  by_cases hx0 : x = 0
  · subst hx0
    unfold minkowskiNorm
    rw [gauge_zero, norm_zero]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu_mem : ‖x‖⁻¹ • x ∈ Δ := hB (by
      rw [unitBall, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'])
    have hg_le : minkowskiNorm Δ (‖x‖⁻¹ • x) ≤ 1 := (mem_iff_gauge_le_one hΔ h0 _).mp hu_mem
    unfold minkowskiNorm at hg_le ⊢
    rw [convexBody_gauge_smul_of_nonneg Δ (inv_nonneg.mpr hpos.le)] at hg_le
    have := mul_le_mul_of_nonneg_left hg_le hpos.le
    rwa [ ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] at this

/-- **Appendix A.2, Step 1 (lines 1094–1100)**:
If `Δ` is a convex body in John's position, the contact set `C = S² ∩ ∂Δ` is compact and nonempty:
otherwise `S² ⊆ int(Δ)`, so `m₀ = max_{u ∈ S²} ‖u‖_Δ ∈ (0, 1)` by Lemma 2.8, whence
`m₀⁻¹ B³ ⊆ Δ` with `m₀⁻¹ > 1`, contradicting `|det(m₀⁻¹ I₃)| ≤ 1`. -/
theorem contact_nonempty_of_john_position {Δ : Set R3}
    (hΔ : IsConvexBody Δ) (hJohn : IsInJohnPosition Δ) :
    IsCompact (Metric.sphere (0 : R3) 1 ∩ frontier Δ) ∧
    (Metric.sphere (0 : R3) 1 ∩ frontier Δ).Nonempty := by
  have h0 : (0 : R3) ∈ interior Δ :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans hJohn.1,
      isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  have hcomp : IsCompact (Metric.sphere (0 : R3) 1 ∩ frontier Δ) :=
    (isCompact_sphere (0 : R3) 1).inter_right isClosed_frontier
  refine ⟨hcomp, ?_⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hS2_int : Metric.sphere (0 : R3) 1 ⊆ interior Δ := by
    intro u hu
    have huΔ : u ∈ Δ := hJohn.1 (Metric.sphere_subset_closedBall hu)
    by_contra hnot_int
    have hu_fr : u ∈ frontier Δ := by
      rw [convexBody_frontier_eq hΔ]; exact ⟨huΔ, hnot_int⟩
    have hmem : u ∈ Metric.sphere (0 : R3) 1 ∩ frontier Δ := ⟨hu, hu_fr⟩
    rw [hemp] at hmem
    exact hmem
  have hS2_ne : (Metric.sphere (0 : R3) 1).Nonempty :=
    ⟨WithLp.toLp 2 ![1, 0, 0], by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp⟩
  have hg_cont : Continuous (minkowskiNorm Δ) := convexBody_gauge_continuous hΔ h0
  obtain ⟨u₀, hu₀_sph, hu₀_max⟩ :=
    (isCompact_sphere (0 : R3) 1).exists_isMaxOn hS2_ne hg_cont.continuousOn
  let m₀ : ℝ := minkowskiNorm Δ u₀
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0eq
    have h1 := mem_sphere_zero_iff_norm.mp hu₀_sph
    rw [h0eq, norm_zero] at h1; norm_num at h1
  have hm₀_pos : 0 < m₀ := gauge_pos_of_ne_zero hΔ h0 hu₀_ne
  have hm₀_lt1 : m₀ < 1 := (mem_interior_iff_gauge_lt_one hΔ h0 u₀).mp (hS2_int hu₀_sph)
  have hinv_gt1 : 1 < m₀⁻¹ := one_lt_inv₀ hm₀_pos |>.mpr hm₀_lt1
  have hscale_sub : matApply (m₀⁻¹ • matOne) '' unitBall ⊆ Δ := by
    rintro _ ⟨x, hx, rfl⟩
    rw [matApply_smul, matApply_matOne]
    by_cases hx0 : x = 0
    · rw [hx0, smul_zero]; exact interior_subset h0
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_le1 : ‖x‖ ≤ 1 := by rwa [unitBall, Metric.mem_closedBall, dist_zero_right] at hx
      let u : R3 := ‖x‖⁻¹ • x
      have hu_sph : u ∈ Metric.sphere (0 : R3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hu_le : minkowskiNorm Δ u ≤ m₀ := hu₀_max hu_sph
      have hxeq : m₀⁻¹ • x = (m₀⁻¹ * ‖x‖) • u := by
        dsimp only [u]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hx_pos.ne', mul_one]
      refine (mem_iff_gauge_le_one hΔ h0 _).mpr ?_
      rw [hxeq]
      unfold minkowskiNorm at hu_le
      rw [convexBody_gauge_smul_of_nonneg Δ (mul_nonneg (inv_nonneg.mpr hm₀_pos.le) hx_pos.le)]
      have hgu_nn : 0 ≤ gauge Δ u := gauge_nonneg u
      calc (m₀⁻¹ * ‖x‖) * gauge Δ u
          ≤ (m₀⁻¹ * 1) * m₀ := by gcongr
        _ = 1 := by rw [mul_one, inv_mul_cancel₀ hm₀_pos.ne']
  have hdet_le := hJohn.2 (m₀⁻¹ • matOne) hscale_sub
  rw [matDet_smul, matDet_matOne, mul_one,
    abs_of_pos (pow_pos (inv_pos.mpr hm₀_pos) 3)] at hdet_le
  have hsq : 1 < (m₀⁻¹) ^ 2 := by nlinarith
  have hcube : 1 < (m₀⁻¹) ^ 3 := by nlinarith
  linarith

/-! ### Step 2 of Appendix A.2: Supporting Bound `|⟨v, x⟩| ≤ 1` (`03/`, lines 1102–1110) -/

/-- **Appendix A.2, Step 2 (lines 1102–1110)**:
For every `v ∈ S² ∩ ∂Δ`, Lemma 2.14(ii) (`lemma_supporting_hyperplane`) gives `n ∈ S²` with
`⟨n, x⟩ ≤ ⟨n, v⟩` on `Δ`; testing `n ∈ B³ ⊆ Δ` forces `1 = ⟨n, n⟩ ≤ ⟨n, v⟩ ≤ 1`, hence `n = v`,
and central symmetry `Δ = -Δ` gives `|⟨v, x⟩| ≤ 1` for all `x ∈ Δ`. -/
theorem contact_abs_inner_le_one {Δ : Set R3}
    (hΔ : IsConvexBody Δ) (hΔ_symm : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ) (hB : unitBall ⊆ Δ)
    {v : R3} (hv_norm : ‖v‖ = 1) (hv_fr : v ∈ frontier Δ) :
    ∀ x ∈ Δ, |inner ℝ v x| ≤ 1 := by
  obtain ⟨n, hn_norm, hn_le, _⟩ := lemma_supporting_hyperplane hΔ hv_fr
  have hn_mem : n ∈ Δ := hB (by rw [unitBall, Metric.mem_closedBall, dist_zero_right, hn_norm])
  have h1 : (1 : ℝ) ≤ inner ℝ n v := by
    have h := hn_le n hn_mem
    rwa [real_inner_self_eq_norm_sq, hn_norm, one_pow] at h
  have h2 : inner ℝ n v ≤ 1 := by
    calc inner ℝ n v ≤ ‖n‖ * ‖v‖ := real_inner_le_norm n v
      _ = 1 := by rw [hn_norm, hv_norm, mul_one]
  have hnv_eq : inner ℝ n v = 1 := le_antisymm h2 h1
  have hnv : n = v := by
    have hsq : ‖n - v‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hn_norm, hv_norm, hnv_eq]; ring
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  rw [hnv] at hn_le
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv_norm, one_pow]
  intro x hx
  have hpos : inner ℝ v x ≤ 1 := hvv ▸ hn_le x hx
  have hneg : -inner ℝ v x ≤ 1 := by
    have h := hn_le (-x) ((hΔ_symm x).mp hx)
    rwa [inner_neg_right, hvv] at h
  exact abs_le.mpr ⟨by linarith, hpos⟩

/-! ### Step 3 of Appendix A.2: Frobenius Separation on `Sym₃(ℝ)` (`03/`, lines 1112–1170) -/

/-- **Appendix A.2, Step 3 (lines 1112–1170)**:
If `Δ` is a convex body in John's position, then `(1/3) I₃ ∈ conv{v vᵀ : v ∈ S² ∩ ∂Δ}` inside
`Sym₃(ℝ)`, proved via Lemma 2.14(i) (`lemma_separation_closest_point`) on `Sym₃(ℝ)` and the
explicit open/compact decomposition `U = {u ∈ S² | ⟨u, H u⟩ < -δ/2}` and `F = S² \ U ⊆ int(Δ)`. -/
theorem one_third_symOne_mem_convexHull_contact {Δ : Set R3}
    (hΔ : IsConvexBody Δ) (hJohn : IsInJohnPosition Δ) :
    (1 / 3 : ℝ) • symOne ∈
      convexHull ℝ (symRankOne '' (Metric.sphere (0 : R3) 1 ∩ frontier Δ)) := by
  have h0 : (0 : R3) ∈ interior Δ :=
    mem_interior.mpr ⟨Metric.ball 0 1, Metric.ball_subset_closedBall.trans hJohn.1,
      isOpen_ball, Metric.mem_ball_self zero_lt_one⟩
  let C : Set R3 := Metric.sphere (0 : R3) 1 ∩ frontier Δ
  obtain ⟨hC_comp, hC_ne⟩ := contact_nonempty_of_john_position hΔ hJohn
  let ℋ : Set Sym3 := convexHull ℝ (symRankOne '' C)
  have hℋ_comp : IsCompact ℋ :=
    isCompact_convexHull_sym3 (hC_comp.image continuous_symRankOne)
  have hℋ_ne : ℋ.Nonempty := (hC_ne.image symRankOne).mono (subset_convexHull ℝ _)
  have hℋ_conv : Convex ℝ ℋ := convex_convexHull ℝ _
  by_contra hnotmem
  -- Apply Lemma 2.14(i) (`lemma_separation_closest_point`) on `Sym₃(ℝ)` to `(1/3) I₃ ∉ ℋ`.
  obtain ⟨q₀, _, _, hW_ne, hW_sep⟩ :=
    lemma_separation_closest_point hℋ_ne hℋ_comp.isClosed hℋ_conv hnotmem
  set W : Sym3 := (1 / 3 : ℝ) • symOne - q₀
  have hW_trace_bound : ∀ X ∈ ℋ,
      (toMat W.1 * toMat X.1).trace ≤ (1 / 3 : ℝ) * symTraceLin W - ‖W‖ ^ 2 := by
    intro X hX
    have h := hW_sep X hX
    rw [inner_sym3_eq_trace_mul] at h
    have hrhs : inner ℝ W ((1 / 3 : ℝ) • symOne) = (1 / 3 : ℝ) * symTraceLin W := by
      change inner ℝ W.1 ((1 / 3 : ℝ) • matOne) = (1 / 3 : ℝ) * matTrace W.1
      rw [real_inner_smul_right, inner_mat3_matOne]
    rwa [hrhs] at h
  let δ : ℝ := (1 / 2 : ℝ) * ‖W‖ ^ 2
  have hW_norm_pos : 0 < ‖W‖ := norm_pos_iff.mpr hW_ne
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  let H : Sym3 := W - ((1 / 3 : ℝ) * symTraceLin W - δ) • symOne
  have htr_H : symTraceLin H = 3 * δ := by
    dsimp only [H]
    rw [map_sub, map_smul, symTrace_symOne, smul_eq_mul]
    ring
  have hH_ne : H ≠ 0 := by
    intro h0eq
    rw [h0eq, map_zero] at htr_H
    linarith
  have hH_norm_pos : 0 < ‖H‖ := norm_pos_iff.mpr hH_ne
  -- On `C`, `⟨v, H v⟩ = tr(W v vᵀ) - (1/3) tr(W) + δ ≤ -δ < 0`.
  have hH_on_C : ∀ v ∈ C, inner ℝ v (matApply H.1 v) ≤ -δ := by
    intro v hv
    have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv.1
    have hv_ℋ : symRankOne v ∈ ℋ := subset_convexHull ℝ _ ⟨v, hv, rfl⟩
    have htr_Wv : (toMat W.1 * toMat (symRankOne v).1).trace ≤
        (1 / 3 : ℝ) * symTraceLin W - ‖W‖ ^ 2 := hW_trace_bound _ hv_ℋ
    rw [← inner_sym3_symRankOne]
    have hexp : inner ℝ H (symRankOne v) =
        (toMat W.1 * toMat (symRankOne v).1).trace -
          ((1 / 3 : ℝ) * symTraceLin W - δ) * inner ℝ symOne (symRankOne v) := by
      rw [← inner_sym3_eq_trace_mul]
      change inner ℝ (W.1 - ((1 / 3 : ℝ) * symTraceLin W - δ) • symOne.1) (rankOne v) =
        inner ℝ W.1 (rankOne v) - ((1 / 3 : ℝ) * symTraceLin W - δ) * inner ℝ symOne.1 (rankOne v)
      rw [inner_sub_left, real_inner_smul_left]
    rw [hexp]
    have h1 : inner ℝ symOne (symRankOne v) = 1 := by
      rw [real_inner_comm, inner_sym3_symOne, symTrace_symRankOne, hv_norm, one_pow]
    rw [h1, mul_one]
    dsimp only [δ] at *
    linarith
  -- Split `S²` into `U = {u ∈ S² | ⟨u, H u⟩ < -δ/2}` and `F = S² \ U ⊆ int(Δ)`.
  let U : Set R3 := {u ∈ Metric.sphere (0 : R3) 1 | inner ℝ u (matApply H.1 u) < -δ / 2}
  let F : Set R3 := Metric.sphere (0 : R3) 1 \ U
  have hC_sub_U : C ⊆ U := fun v hv => ⟨hv.1, lt_of_le_of_lt (hH_on_C v hv) (by linarith)⟩
  have hU_pert : ∀ u ∈ U, ∀ ε : ℝ, 0 < ε → ε ≤ δ / ‖H‖ ^ 2 →
      matApply (matOne + ε • H.1) u ∈ Δ := by
    intro u ⟨hu_sph, hu_lt⟩ ε hε_pos hε_le
    have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu_sph
    have hHu_le : ‖matApply H.1 u‖ ≤ ‖H‖ := norm_matApply_sym3_le H hu_norm
    have hHu_sq : ‖matApply H.1 u‖ ^ 2 ≤ ‖H‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (matApply H.1 u), norm_nonneg H]) hHu_le
    have hεH_le : ε * ‖H‖ ^ 2 ≤ δ := by
      have := mul_le_mul_of_nonneg_right hε_le (sq_nonneg ‖H‖)
      rwa [div_mul_cancel₀ _ (pow_pos hH_norm_pos 2).ne'] at this
    have hsq : ‖matApply (matOne + ε • H.1) u‖ ^ 2 < 1 := by
      rw [matApply_add, matApply_matOne, matApply_smul, norm_add_sq_real,
        inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, hu_norm, one_pow, mul_pow]
      calc 1 + 2 * (ε * inner ℝ u (matApply H.1 u)) + ε ^ 2 * ‖matApply H.1 u‖ ^ 2
          < 1 + 2 * (ε * (-δ / 2)) + ε ^ 2 * ‖H‖ ^ 2 := by nlinarith
        _ = 1 - ε * δ + ε * (ε * ‖H‖ ^ 2) := by ring
        _ ≤ 1 - ε * δ + ε * δ := by nlinarith
        _ = 1 := by ring
    have hnorm_le1 : ‖matApply (matOne + ε • H.1) u‖ ≤ 1 := by
      nlinarith [norm_nonneg (matApply (matOne + ε • H.1) u)]
    exact hJohn.1 (by rwa [unitBall, Metric.mem_closedBall, dist_zero_right])
  have hF_eq : F = Metric.sphere (0 : R3) 1 ∩ {u : R3 | -δ / 2 ≤ inner ℝ u (matApply H.1 u)} := by
    ext u
    simp only [F, U, Set.mem_sdiff, Set.mem_inter_iff, mem_ofPred_eq, not_and, not_lt]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2 h1⟩, fun ⟨h1, h2⟩ => ⟨h1, fun _ => h2⟩⟩
  have hF_comp : IsCompact F := by
    rw [hF_eq]
    exact (isCompact_sphere (0 : R3) 1).inter_right
      (isClosed_le continuous_const (continuous_id.inner (𝕜 := ℝ) (matApply H.1).continuous))
  have hF_sub_int : F ⊆ interior Δ := by
    intro u hu
    have hu_sph : u ∈ Metric.sphere (0 : R3) 1 := hu.1
    have hu_Δ : u ∈ Δ := hJohn.1 (Metric.sphere_subset_closedBall hu_sph)
    by_contra hnot_int
    have hu_C : u ∈ C := ⟨hu_sph, by rw [convexBody_frontier_eq hΔ]; exact ⟨hu_Δ, hnot_int⟩⟩
    exact hu.2 (hC_sub_U hu_C)
  have hF_pert : ∃ ε_F : ℝ, 0 < ε_F ∧ ∀ u ∈ F, ∀ ε : ℝ, 0 < ε → ε ≤ ε_F →
      matApply (matOne + ε • H.1) u ∈ Δ := by
    by_cases hF_ne : F.Nonempty
    · obtain ⟨u_m, hu_m_F, hu_m_max⟩ :=
        hF_comp.exists_isMaxOn hF_ne (convexBody_gauge_continuous hΔ h0).continuousOn
      let m : ℝ := minkowskiNorm Δ u_m
      have hm_lt1 : m < 1 :=
        (mem_interior_iff_gauge_lt_one hΔ h0 u_m).mp (hF_sub_int hu_m_F)
      refine ⟨(1 - m) / ‖H‖, div_pos (sub_pos.mpr hm_lt1) hH_norm_pos, ?_⟩
      intro u huF ε hε_pos hε_le
      have hu_norm : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp huF.1
      have hHu_le : ‖matApply H.1 u‖ ≤ ‖H‖ := norm_matApply_sym3_le H hu_norm
      have hg_u : minkowskiNorm Δ u ≤ m := hu_m_max huF
      have hg_Hu : minkowskiNorm Δ (matApply H.1 u) ≤ ‖H‖ :=
        (minkowskiNorm_le_norm_of_unitBall_subset hΔ hJohn.1 _).trans hHu_le
      have hεH_le : ε * ‖H‖ ≤ 1 - m := by
        have := mul_le_mul_of_nonneg_right hε_le hH_norm_pos.le
        rwa [div_mul_cancel₀ _ hH_norm_pos.ne'] at this
      refine (mem_iff_gauge_le_one hΔ h0 _).mpr ?_
      rw [matApply_add, matApply_matOne, matApply_smul]
      unfold minkowskiNorm at hg_u hg_Hu
      calc gauge Δ (u + ε • matApply H.1 u)
          ≤ gauge Δ u + gauge Δ (ε • matApply H.1 u) := convexBody_gauge_add_le hΔ h0 _ _
        _ = gauge Δ u + ε * gauge Δ (matApply H.1 u) := by
            rw [convexBody_gauge_smul_of_nonneg Δ hε_pos.le]
        _ ≤ m + ε * ‖H‖ := by gcongr
        _ ≤ 1 := by linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hF_ne
      exact ⟨1, zero_lt_one, fun u hu => (by rw [hF_ne] at hu; exact hu.elim)⟩
  obtain ⟨ε_F, hε_F_pos, hF_pert_spec⟩ := hF_pert
  let ε₁ : ℝ := min (δ / ‖H‖ ^ 2) ε_F
  have hε₁_pos : 0 < ε₁ := lt_min (div_pos hδ_pos (pow_pos hH_norm_pos 2)) hε_F_pos
  -- Convexity gives `(I₃ + ε H)(B³) ⊆ Δ` for all `0 < ε ≤ ε₁`.
  have hball_pert : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      matApply (matOne + ε • H.1) '' unitBall ⊆ Δ := by
    intro ε hε_pos hε_le
    have hS2_sub : ∀ u ∈ Metric.sphere (0 : R3) 1, matApply (matOne + ε • H.1) u ∈ Δ := by
      intro u hu_sph
      by_cases huU : u ∈ U
      · exact hU_pert u huU ε hε_pos (hε_le.trans (min_le_left _ _))
      · exact hF_pert_spec u ⟨hu_sph, huU⟩ ε hε_pos (hε_le.trans (min_le_right _ _))
    rintro _ ⟨x, hx, rfl⟩
    by_cases hx0 : x = 0
    · rw [hx0, map_zero]; exact interior_subset h0
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hx_le1 : ‖x‖ ≤ 1 := by rwa [unitBall, Metric.mem_closedBall, dist_zero_right] at hx
      let u : R3 := ‖x‖⁻¹ • x
      have hu_sph : u ∈ Metric.sphere (0 : R3) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hcomb : (1 - ‖x‖) • (0 : R3) + ‖x‖ • matApply (matOne + ε • H.1) u ∈ Δ :=
        hΔ.convex (interior_subset h0) (hS2_sub u hu_sph)
          (sub_nonneg.mpr hx_le1) hx_pos.le (sub_add_cancel 1 ‖x‖)
      rw [smul_zero, zero_add, ← map_smul] at hcomb
      have hxu : ‖x‖ • u = x := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hx_pos.ne', one_smul]
      rwa [hxu] at hcomb
  -- Determinant expansion `det(I₃ + ε H) = 1 + 3 δ ε + O(ε²) > 1` for small `ε > 0`.
  obtain ⟨c₂, c₃, hdet_exp⟩ := matDet_one_add_smul_expansion H.1
  let B : ℝ := |c₂| + |c₃| + 1
  have hB_pos : 0 < B := by positivity
  have htr_H_mat : matTrace H.1 = 3 * δ := htr_H
  let ε : ℝ := min ε₁ (min 1 ((3 * δ) / (2 * B)))
  have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min one_pos (by positivity))
  have hε_le₁ : ε ≤ ε₁ := min_le_left _ _
  have hε_le1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_leB : ε ≤ (3 * δ) / (2 * B) := (min_le_right _ _).trans (min_le_right _ _)
  have hdet_gt1 : 1 < matDet (matOne + ε • H.1) := by
    rw [hdet_exp ε, htr_H_mat]
    have hrem : |ε ^ 2 * c₂ + ε ^ 3 * c₃| ≤ ε ^ 2 * B := by
      calc |ε ^ 2 * c₂ + ε ^ 3 * c₃|
          ≤ |ε ^ 2 * c₂| + |ε ^ 3 * c₃| := abs_add_le _ _
        _ = ε ^ 2 * |c₂| + ε ^ 3 * |c₃| := by
            rw [abs_mul, abs_mul, abs_of_pos (pow_pos hε_pos 2), abs_of_pos (pow_pos hε_pos 3)]
        _ ≤ ε ^ 2 * |c₂| + ε ^ 2 * |c₃| := by
            have : ε ^ 3 ≤ ε ^ 2 := by nlinarith
            gcongr
        _ ≤ ε ^ 2 * B := by dsimp only [B]; nlinarith
    have hrem_le : ε ^ 2 * B ≤ ε * (3 * δ / 2) := by
      have h1 : ε * B ≤ 3 * δ / 2 := by
        calc ε * B ≤ ((3 * δ) / (2 * B)) * B := mul_le_mul_of_nonneg_right hε_leB hB_pos.le
          _ = 3 * δ / 2 := by field_simp
      nlinarith
    have hlo : -(ε ^ 2 * B) ≤ ε ^ 2 * c₂ + ε ^ 3 * c₃ := (abs_le.mp hrem).1
    nlinarith
  have hdet_le1 := hJohn.2 (matOne + ε • H.1) (hball_pert ε hε_pos hε_le₁)
  linarith [le_abs_self (matDet (matOne + ε • H.1))]

/-! ### Step 4 of Appendix A.2: Antipodal Merging and Complete Theorem 3.5 (`03/`, lines 1171–1181) -/

/-- Explicit antipodal-merging lemma (`03/`, lines 1178–1180):
Given any `m` unit vectors `u : Fin m → R3` in a contact set `C` and positive weights `w > 0`
summing to `3` with `∑ w_i u_i u_iᵀ = I₃`, merging collinear/antipodal pairs via
`(-v)(-v)ᵀ = v vᵀ` yields `r ≤ m` pairwise noncollinear contacts `v_s ≠ ± v_t` (`s ≠ t`). -/
theorem merge_antipodal_contacts {C : Set R3} (hC_unit : ∀ u ∈ C, ‖u‖ = 1) :
    ∀ (m : ℕ) (u : Fin m → R3) (w : Fin m → ℝ),
      (∀ i, u i ∈ C) →
      (∀ i, 0 < w i) →
      (∑ i, w i = 3) →
      (∑ i, w i • rankOne (u i) = matOne) →
      ∃ (r : ℕ) (v : Fin r → R3) (c : Fin r → ℝ),
        r ≤ m ∧
        (∀ s, v s ∈ C) ∧
        (∀ s t, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t)) ∧
        (∀ s, 0 < c s) ∧
        (∑ s, c s = 3) ∧
        (∑ s, c s • rankOne (v s) = matOne) := by
  classical
  intro m
  induction m with
  | zero =>
    intro u w _ _ hw_sum _
    simp at hw_sum
  | succ m ih =>
    intro u w hu hw_pos hw_sum hw_mat
    by_cases hpair : ∃ i j : Fin (m + 1), i ≠ j ∧ (u i = u j ∨ u i = -(u j))
    · obtain ⟨i₀, j₀, hij_ne, hcol⟩ := hpair
      have hrank_eq : rankOne (u j₀) = rankOne (u i₀) :=
        ((rankOne_eq_iff (hC_unit _ (hu i₀)) (hC_unit _ (hu j₀))).mpr hcol).symm
      obtain ⟨k₀, hk₀⟩ : ∃ k : Fin m, j₀.succAbove k = i₀ :=
        Fin.exists_succAbove_eq hij_ne
      let u' : Fin m → R3 := fun k => u (j₀.succAbove k)
      let w' : Fin m → ℝ := fun k => w (j₀.succAbove k) + if k = k₀ then w j₀ else 0
      have hu' : ∀ k, u' k ∈ C := fun k => hu (j₀.succAbove k)
      have hw'_pos : ∀ k, 0 < w' k := fun k => by
        dsimp only [w']
        split_ifs
        · linarith [hw_pos (j₀.succAbove k), hw_pos j₀]
        · rw [add_zero]; exact hw_pos (j₀.succAbove k)
      have hw'_sum : ∑ k : Fin m, w' k = 3 := by
        dsimp only [w']
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ k₀]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hsplit := Fin.sum_univ_succAbove w j₀
        linarith
      have hw'_mat : ∑ k : Fin m, w' k • rankOne (u' k) = matOne := by
        dsimp only [w', u']
        simp_rw [add_smul, Finset.sum_add_distrib]
        have hite : (∑ k : Fin m, (if k = k₀ then w j₀ else 0) • rankOne (u (j₀.succAbove k))) =
            w j₀ • rankOne (u j₀) := by
          rw [Finset.sum_eq_single k₀]
          · simp [hk₀, hrank_eq]
          · intro k _ hk; simp [hk]
          · intro hk; exact (hk (Finset.mem_univ k₀)).elim
        rw [hite]
        calc (∑ k : Fin m, w (j₀.succAbove k) • rankOne (u (j₀.succAbove k))) +
              w j₀ • rankOne (u j₀)
            = w j₀ • rankOne (u j₀) +
                ∑ k : Fin m, w (j₀.succAbove k) • rankOne (u (j₀.succAbove k)) := add_comm _ _
          _ = ∑ i : Fin (m + 1), w i • rankOne (u i) :=
              (Fin.sum_univ_succAbove (fun i => w i • rankOne (u i)) j₀).symm
          _ = matOne := hw_mat
      obtain ⟨r, v, c, hr_le, hvC, hv_nc, hc_pos, hc_sum, hc_mat⟩ :=
        ih u' w' hu' hw'_pos hw'_sum hw'_mat
      exact ⟨r, v, c, hr_le.trans (Nat.le_succ m), hvC, hv_nc, hc_pos, hc_sum, hc_mat⟩
    · push Not at hpair
      exact ⟨m + 1, u, w, le_rfl, hu, hpair, hw_pos, hw_sum, hw_mat⟩

/-- **Theorem 3.5 (`\thmlab{john}`, proved per Appendix A.2, lines 1091–1181)**:
For every centrally symmetric convex body `Δ ⊂ ℝ³` (`Δ = -Δ`) in John's position, there exist
`3 ≤ r ≤ 6`, pairwise noncollinear contact vectors `v₁, …, v_r ∈ S² ∩ ∂Δ` (`v_s ≠ ± v_t` for
`s ≠ t`), and positive weights `c₁, …, c_r > 0` such that:
- (i) `∑_{s=1}^r c_s v_s v_sᵀ = I₃` (so `x = ∑_{s=1}^r c_s ⟨v_s, x⟩ v_s` and
  `⟨x, y⟩ = ∑_{s=1}^r c_s ⟨v_s, x⟩ ⟨v_s, y⟩`) and `∑_{s=1}^r c_s = 3`, and
- (ii) `|⟨v_s, x⟩| ≤ 1` for all `x ∈ Δ` and all `s ∈ [r]`. -/
theorem appendix_a2_john_decomposition {Δ : Set R3}
    (hΔ : IsConvexBody Δ)
    (hΔ_symm : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ)
    (hJohn : IsInJohnPosition Δ) :
    ∃ (r : ℕ) (v : Fin r → R3) (c : Fin r → ℝ),
      3 ≤ r ∧ r ≤ 6 ∧
      (∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier Δ) ∧
      (∀ s t : Fin r, s ≠ t → v s ≠ v t ∧ v s ≠ -(v t)) ∧
      (∀ s : Fin r, 0 < c s) ∧
      (∑ s : Fin r, c s = 3) ∧
      (∑ s : Fin r, c s • rankOne (v s) = matOne) ∧
      (∀ x : R3, x = ∑ s : Fin r, (c s * inner ℝ (v s) x) • v s) ∧
      (∀ x y : R3, inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y) ∧
      (∀ s : Fin r, ∀ x ∈ Δ, |inner ℝ (v s) x| ≤ 1) := by
  let C : Set R3 := Metric.sphere (0 : R3) 1 ∩ frontier Δ
  have hC_unit : ∀ u ∈ C, ‖u‖ = 1 := fun u hu => mem_sphere_zero_iff_norm.mp hu.1
  have hmem_hull := one_third_symOne_mem_convexHull_contact hΔ hJohn
  have htr_one : ∀ X ∈ symRankOne '' C, symTraceLin X = 1 := by
    rintro _ ⟨u, huC, rfl⟩
    rw [symTrace_symRankOne, hC_unit u huC, one_pow]
  -- Carathéodory in the `5`D trace-`1` affine hyperplane gives `r₀ ≤ 6`.
  obtain ⟨r₀, z, α, hr₀_le, _, hz_mem, hα_pos, hα_sum, hz_comb⟩ :=
    caratheodory_sym3_trace_one htr_one hmem_hull
  have hex_u : ∀ i : Fin r₀, ∃ u ∈ C, symRankOne u = z i := fun i => hz_mem i
  choose u₀ hu₀_C hu₀_eq using hex_u
  let w₀ : Fin r₀ → ℝ := fun i => 3 * α i
  have hw₀_pos : ∀ i : Fin r₀, 0 < w₀ i := fun i => by dsimp only [w₀]; linarith [hα_pos i]
  have hw₀_sum : ∑ i : Fin r₀, w₀ i = 3 := by
    dsimp only [w₀]; rw [← Finset.mul_sum, hα_sum, mul_one]
  have hw₀_mat : ∑ i : Fin r₀, w₀ i • rankOne (u₀ i) = matOne := by
    have hsym_eq : ∑ i : Fin r₀, w₀ i • symRankOne (u₀ i) = symOne := by
      have h1 : ∑ i : Fin r₀, w₀ i • symRankOne (u₀ i) = (3 : ℝ) • ∑ i : Fin r₀, α i • z i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [w₀]
        rw [hu₀_eq i, mul_smul]
      rw [h1, hz_comb, smul_smul]; norm_num
    have hval := congrArg (Subtype.val : Sym3 → Mat3) hsym_eq
    simpa [symOne, symRankOne] using hval
  -- Merge any antipodal pairs via `(-v)(-v)ᵀ = v vᵀ`.
  obtain ⟨r, v, c, hr_le_r₀, hv_C, hv_noncol, hc_pos, hc_sum, hc_mat⟩ :=
    merge_antipodal_contacts hC_unit r₀ u₀ w₀ hu₀_C hw₀_pos hw₀_sum hw₀_mat
  have hr_le6 : r ≤ 6 := hr_le_r₀.trans hr₀_le
  have hv_spec : ∀ s : Fin r, ‖v s‖ = 1 ∧ v s ∈ frontier Δ := fun s =>
    ⟨hC_unit _ (hv_C s), (hv_C s).2⟩
  -- Vector decomposition `x = ∑ c_s ⟨v_s, x⟩ v_s` from `∑ c_s v_s v_sᵀ = I₃`.
  have hvec_decomp : ∀ x : R3, x = ∑ s : Fin r, (c s * inner ℝ (v s) x) • v s := by
    intro x
    calc x = matApply matOne x := (matApply_matOne x).symm
      _ = matApply (∑ s : Fin r, c s • rankOne (v s)) x := by rw [hc_mat]
      _ = ∑ s : Fin r, matApply (c s • rankOne (v s)) x := matApply_sum _ _ x
      _ = ∑ s : Fin r, (c s * inner ℝ (v s) x) • v s := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [matApply_smul, matApply_rankOne, smul_smul]
  have hinner_decomp : ∀ x y : R3,
      inner ℝ x y = ∑ s : Fin r, c s * inner ℝ (v s) x * inner ℝ (v s) y := by
    intro x y
    conv_lhs => rw [hvec_decomp x]
    rw [sum_inner]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [inner_smul_left, RCLike.conj_to_real, mul_assoc]
  -- `rank(I₃) = 3` forces `r ≥ 3` (`ℝ³` is the image of `(Fin r → ℝ)` under `y ↦ ∑ y_s v_s`).
  have hr_ge3 : 3 ≤ r := by
    let L : (Fin r → ℝ) →ₗ[ℝ] R3 :=
      { toFun := fun y => ∑ s : Fin r, y s • v s
        map_add' := fun y₁ y₂ => by
          simp_rw [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun a y => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
    have hsurj : Function.Surjective L := fun x =>
      ⟨fun s => c s * inner ℝ (v s) x, (hvec_decomp x).symm⟩
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    rwa [finrank_euclideanSpace_fin, Module.finrank_fin_fun] at hle
  have hsupport : ∀ s : Fin r, ∀ x ∈ Δ, |inner ℝ (v s) x| ≤ 1 := fun s =>
    contact_abs_inner_le_one hΔ hΔ_symm hJohn.1 (hv_spec s).1 (hv_spec s).2
  exact ⟨r, v, c, hr_ge3, hr_le6, hv_spec, hv_noncol, hc_pos, hc_sum, hc_mat,
    hvec_decomp, hinner_decomp, hsupport⟩

end

end Hadwiger3D
