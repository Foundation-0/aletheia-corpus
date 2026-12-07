import Solution.AppendixA2_John
import Solution.AppendixA3_MeanWidth

open Set Metric Finset MeasureTheory
open scoped Topology

namespace Hadwiger3D

noncomputable section

/-!
# Subsection 3.3: Mean Width in John's Position (`03/`, pp. 9–10)

Formalizes Subsection 3.3 (`\seclab{john-mean-width}`, lines 595–681) of
Aiger–Har-Peled–Žužić (`03/hadwiger_3d.tex`) in exact manuscript order:
- **John's position & existence** (`IsInJohnPosition`, `exists_john_position`, from Appendix A.2).
- **Lemma 3.4** (`lemma_diff_affineCube`, `[Schneider14, Section 3.2]`):
  `centralSymmetral K` is an affine cube if and only if `K` is an affine cube, proved following
  lines 615–617 verbatim (`min_{x ∈ K} x_j = -1`, `x_j - y_j ≤ 2 ⟹ K ⊆ [-1, 1]³`, and corners
  `2ε ∈ K - K = [-2, 2]³ ⟹ ε ∈ K`).
- **Theorem 3.5** (`theorem_john_decomposition`, proved in `Solution/AppendixA2_John.lean`) and
  the **enclosing zonotope inclusion** `Δ ⊆ Z = ∑_{s=1}^r [-c_s, c_s] v_s` with `w̄(Z) = 3`
  (lines 646–655).
- **Theorem 3.6** (`theorem_mean_width_john_rigidity`, proved via `Solution/AppendixA3_MeanWidth.lean`
  and Lemma 3.4): when `Δ = centralSymmetral K` is in John's position, `w̄(Δ) ≤ 3`, and
  `w̄(Δ) = 3 ↔ (∃ Q ∈ O₃(ℝ), Δ = Qᵀ([-1, 1]³)) ↔ IsAffineCube K`.
-/

/-! ### Lemma 3.4: Affine Cubes and the Central Symmetral (`03/`, lines 610–617) -/

/-- Affine invariance of `IsAffineCube`: `Φ(K)` is an affine cube iff `K` is an affine cube. -/
theorem isAffineCube_image_affine_iff (K : Set R3) (A : R3 ≃L[ℝ] R3) (b : R3) :
    IsAffineCube ((fun x => A x + b) '' K) ↔ IsAffineCube K := by
  constructor
  · rintro ⟨B, c, h⟩
    refine ⟨B.trans A.symm, A.symm (c - b), ?_⟩
    ext x
    constructor
    · intro hx
      have hAx : A x + b ∈ (fun y => B y + c) '' unitCube := by rw [← h]; exact ⟨x, hx, rfl⟩
      rcases hAx with ⟨u, hu, huEq⟩
      dsimp only at huEq
      refine ⟨u, hu, ?_⟩
      change A.symm (B u) + A.symm (c - b) = x
      rw [← map_add]
      have h1 : B u + (c - b) = A x := by
        calc B u + (c - b) = (B u + c) - b := by abel
          _ = (A x + b) - b := by rw [huEq]
          _ = A x := by abel
      rw [h1, A.symm_apply_apply]
    · rintro ⟨u, hu, rfl⟩
      have hmem : B u + c ∈ (fun y => A y + b) '' K := by rw [h]; exact ⟨u, hu, rfl⟩
      rcases hmem with ⟨y, hy, hyEq⟩
      dsimp only at hyEq
      have hxy : y = A.symm (B u) + A.symm (c - b) := by
        have h1 : A y = B u + (c - b) := by
          calc A y = (A y + b) - b := by abel
            _ = (B u + c) - b := by rw [hyEq]
            _ = B u + (c - b) := by abel
        calc y = A.symm (A y) := (A.symm_apply_apply y).symm
          _ = A.symm (B u + (c - b)) := by rw [h1]
          _ = A.symm (B u) + A.symm (c - b) := map_add _ _ _
      change A.symm (B u) + A.symm (c - b) ∈ K
      rwa [← hxy]
  · rintro ⟨B, c, rfl⟩
    refine ⟨B.trans A, A c + b, ?_⟩
    ext x
    simp only [Set.mem_image, ContinuousLinearEquiv.trans_apply]
    exact ⟨by rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, by rw [map_add]; abel⟩,
      by rintro ⟨u, hu, rfl⟩; exact ⟨B u + c, ⟨u, hu, rfl⟩, by rw [map_add]; abel⟩⟩

theorem isAffineCube_image_linearEquiv_iff (K : Set R3) (A : R3 ≃L[ℝ] R3) :
    IsAffineCube (A '' K) ↔ IsAffineCube K := by
  simpa using isAffineCube_image_affine_iff K A 0

/-- Every centrally symmetric affine cube `Δ = -Δ` is origin-centered (`Δ = M([-1, 1]³)`). -/
theorem symm_affineCube_center_zero {Δ : Set R3}
    (hΔ_symm : ∀ x : R3, x ∈ Δ ↔ -x ∈ Δ) (hCube : IsAffineCube Δ) :
    ∃ M : R3 ≃L[ℝ] R3, Δ = M '' unitCube := by
  rcases hCube with ⟨A, c₀, hΔ⟩
  have hc₀ : c₀ = 0 := by
    let u : R3 := A.symm c₀
    let y : R3 := WithLp.toLp 2 (fun i : Fin 3 => if 0 ≤ u i then (1 : ℝ) else -1)
    have hy : y ∈ unitCube := fun i => by
      change |if 0 ≤ u i then (1 : ℝ) else -1| ≤ 1
      split_ifs <;> norm_num
    have hmem : A y + c₀ ∈ Δ := by rw [hΔ]; exact ⟨y, hy, rfl⟩
    have hneg : -(A y + c₀) ∈ Δ := (hΔ_symm _).mp hmem
    rw [hΔ] at hneg
    rcases hneg with ⟨y', hy', hy'Eq⟩
    have hy'_eq : y' = -y - (2 : ℝ) • u := by
      apply A.injective
      rw [map_sub, map_neg, map_smul, A.apply_symm_apply c₀]
      ext i
      have hi := congrArg (fun v : R3 => v i) hy'Eq
      change A y' i + c₀ i = -(A y i + c₀ i) at hi
      change A y' i = -A y i - 2 * c₀ i
      linarith
    have hu0 : u = 0 := by
      ext i
      change u i = 0
      have hi : |y' i| ≤ 1 := hy' i
      rw [hy'_eq] at hi
      change |-y i - 2 * u i| ≤ 1 at hi
      have hyi : y i = if 0 ≤ u i then (1 : ℝ) else -1 := rfl
      rw [hyi] at hi
      split_ifs at hi with hge <;> (rw [abs_le] at hi; linarith)
    calc c₀ = A u := (A.apply_symm_apply c₀).symm
      _ = A 0 := by rw [hu0]
      _ = 0 := map_zero A
  refine ⟨A, ?_⟩
  simpa [hc₀] using hΔ

/-- Convex hull of the `8` corners `{-1, 1}³` equals `[-1, 1]³`. -/
private lemma unitCube_subset_of_corners_mem {K₀ : Set R3} (hconv : Convex ℝ K₀)
    (hcorners : ∀ ε : R3, (∀ i : Fin 3, ε i = 1 ∨ ε i = -1) → ε ∈ K₀) :
    unitCube ⊆ K₀ := by
  let mk : ℝ → ℝ → ℝ → R3 := fun a b c => WithLp.toLp 2 ![a, b, c]
  have hmk_signs : ∀ a b c : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → (c = 1 ∨ c = -1) →
      mk a b c ∈ K₀ := fun a b c ha hb hc =>
    hcorners _ fun i => by fin_cases i <;> assumption
  have hcombo : ∀ {u v : R3}, u ∈ K₀ → v ∈ K₀ → ∀ t : ℝ, |t| ≤ 1 →
      ((1 + t) / 2) • u + ((1 - t) / 2) • v ∈ K₀ := by
    intro u v hu hv t ht
    rw [abs_le] at ht
    exact hconv hu hv (by linarith) (by linarith) (by ring)
  have step1 : ∀ a b t : ℝ, (a = 1 ∨ a = -1) → (b = 1 ∨ b = -1) → |t| ≤ 1 →
      mk a b t ∈ K₀ := by
    intro a b t ha hb ht
    convert hcombo (hmk_signs a b 1 ha hb (Or.inl rfl))
      (hmk_signs a b (-1) ha hb (Or.inr rfl)) t ht using 1
    ext i; fin_cases i <;> simp [mk] <;> ring
  have step2 : ∀ a t₁ t₂ : ℝ, (a = 1 ∨ a = -1) → |t₁| ≤ 1 → |t₂| ≤ 1 →
      mk a t₁ t₂ ∈ K₀ := by
    intro a t₁ t₂ ha ht₁ ht₂
    convert hcombo (step1 a 1 t₂ ha (Or.inl rfl) ht₂)
      (step1 a (-1) t₂ ha (Or.inr rfl) ht₂) t₁ ht₁ using 1
    ext i; fin_cases i <;> simp [mk] <;> ring
  intro x hx
  convert hcombo (step2 1 (x 1) (x 2) (Or.inl rfl) (hx 1) (hx 2))
    (step2 (-1) (x 1) (x 2) (Or.inr rfl) (hx 1) (hx 2)) (x 0) (hx 0) using 1
  ext i; fin_cases i <;> simp [mk] <;> ring

/-- **Lemma 3.4 (`\lemlab{diff-parallelepiped}`, `[Schneider14, Section 3.2]`, lines 610–617)**:
The central symmetral `Δ = ½(K - K)` is an affine cube if and only if `K` is an affine cube.
Proved following lines 615–617 of `03/`: after reducing to `Δ = [-1, 1]³` (`K - K = [-2, 2]³`),
translate `K` so that `min_{x ∈ K} x_j = -1` for each coordinate `j ∈ [3]`; then `x_j - y_j ≤ 2`
gives `max_{x ∈ K} x_j ≤ 1` (`K ⊆ [-1, 1]³`), and `2ε ∈ K - K` for each corner `ε ∈ {-1, 1}³`
forces `ε ∈ K`, so `K = [-1, 1]³` by convexity. -/
theorem lemma_diff_affineCube {K : Set R3} (hK : IsConvexBody K) :
    IsAffineCube (centralSymmetral K) ↔ IsAffineCube K := by
  constructor
  · intro hΔ_cube
    obtain ⟨A, hΔ_eq⟩ := symm_affineCube_center_zero (centralSymmetral_symm K) hΔ_cube
    let Khat : Set R3 := A.symm '' K
    have hKhat : IsConvexBody Khat := isConvexBody_image_linearEquiv hK A.symm
    have hKhat_sym : centralSymmetral Khat = unitCube := by
      rw [centralSymmetral_image_linearEquiv, hΔ_eq, ← Set.image_comp]
      have hcomp : (⇑A.symm ∘ ⇑A) = id := funext A.symm_apply_apply
      rw [hcomp, Set.image_id]
    -- Translate `Khat` so that `min_{x ∈ K₀} x_j = -1` for each coordinate `j ∈ [3]`.
    have hex_min : ∀ j : Fin 3, ∃ p ∈ Khat, ∀ x ∈ Khat, p j ≤ x j := fun j =>
      hKhat.isCompact.exists_isMinOn hKhat.nonempty (EuclideanSpace.proj j).continuous.continuousOn
    choose p hp_mem hp_min using hex_min
    let t₀ : R3 := WithLp.toLp 2 (fun j : Fin 3 => p j j + 1)
    let K₀ : Set R3 := (fun x => x - t₀) '' Khat
    have hK₀_conv : Convex ℝ K₀ := by
      have h := (isConvexBody_image_affine hKhat (ContinuousLinearEquiv.refl ℝ R3) (-t₀)).convex
      simpa [K₀, sub_eq_add_neg] using h
    have hK₀_sym : centralSymmetral K₀ = unitCube := by
      rw [centralSymmetral_translate, hKhat_sym]
    -- Bound `x_j - y_j ≤ 2` with `min_{y ∈ K₀} y_j = -1` yields `K₀ ⊆ [-1, 1]³`.
    have hK₀_sub : K₀ ⊆ unitCube := by
      rintro _ ⟨x, hx, rfl⟩ j
      have hlo : -1 ≤ x j - (p j j + 1) := by linarith [hp_min j x hx]
      have hdiff_mem : (1 / 2 : ℝ) • (x - p j) ∈ unitCube := by
        rw [← hKhat_sym]
        exact ⟨x, hx, p j, hp_mem j, rfl⟩
      have hj := hdiff_mem j
      change |(1 / 2 : ℝ) * (x j - p j j)| ≤ 1 at hj
      rw [abs_le] at hj
      have hhi : x j - (p j j + 1) ≤ 1 := by linarith
      change |x j - (p j j + 1)| ≤ 1
      exact abs_le.mpr ⟨hlo, hhi⟩
    -- For every corner `ε ∈ {-1, 1}³`, `ε ∈ Δ = ½(K₀ - K₀)` (`2ε = x - y`, `x, y ∈ K₀ ⊆ [-1, 1]³`)
    -- forces `x = ε ∈ K₀`.
    have hK₀_corners : ∀ ε : R3, (∀ i : Fin 3, ε i = 1 ∨ ε i = -1) → ε ∈ K₀ := by
      intro ε hε
      have hε_cube : ε ∈ unitCube := fun i => by rcases hε i with h | h <;> simp [h]
      rw [← hK₀_sym] at hε_cube
      rcases hε_cube with ⟨x, hx, y, hy, hxy⟩
      have hx_eq : x = ε := by
        ext i
        have hi := congrArg (fun v : R3 => v i) hxy
        change ε i = (1 / 2 : ℝ) * (x i - y i) at hi
        have hxi := abs_le.mp (hK₀_sub hx i)
        have hyi := abs_le.mp (hK₀_sub hy i)
        rcases hε i with h | h <;> linarith
      rwa [← hx_eq]
    have hK₀_eq : K₀ = unitCube :=
      Set.Subset.antisymm hK₀_sub (unitCube_subset_of_corners_mem hK₀_conv hK₀_corners)
    -- Pull back `K₀ = (A⁻¹ K) - t₀ = [-1, 1]³` to `K = A([-1, 1]³) + A t₀`.
    refine ⟨A, A t₀, ?_⟩
    ext x
    constructor
    · intro hx
      have hx' : A.symm x - t₀ ∈ unitCube := by
        rw [← hK₀_eq]
        exact ⟨A.symm x, ⟨x, hx, rfl⟩, rfl⟩
      refine ⟨A.symm x - t₀, hx', ?_⟩
      dsimp only
      rw [map_sub, A.apply_symm_apply]; abel
    · rintro ⟨u, hu, rfl⟩
      rw [← hK₀_eq] at hu
      rcases hu with ⟨_, ⟨z, hz, rfl⟩, hyu⟩
      have hzu : z = A u + A t₀ := by
        have h1 : A.symm z = u + t₀ := by
          have hyu' : A.symm z - t₀ = u := hyu
          calc A.symm z = (A.symm z - t₀) + t₀ := by abel
            _ = u + t₀ := by rw [hyu']
        calc z = A (A.symm z) := (A.apply_symm_apply z).symm
          _ = A (u + t₀) := by rw [h1]
          _ = A u + A t₀ := map_add _ _ _
      dsimp only
      rwa [← hzu]
  · rintro ⟨M, b, rfl⟩
    refine ⟨M, 0, ?_⟩
    rw [centralSymmetral_image_affine, centralSymmetral_unitCube]
    simp

/-! ### Theorem 3.5 & Enclosing Zonotope `Z = ∑_{s=1}^r [-c_s, c_s] v_s` (`03/`, lines 630–658) -/

/-- The enclosing zonotope `Z = ∑_{s=1}^r [-c_s, c_s] v_s` of Theorem 3.5 (`03/`, line 651). -/
def johnZonotope {r : ℕ} (v : Fin r → R3) (c : Fin r → ℝ) : Set R3 :=
  {z : R3 | ∃ t : Fin r → ℝ, (∀ s : Fin r, |t s| ≤ c s) ∧ z = ∑ s : Fin r, t s • v s}

/-- **Theorem 3.5 (`\thmlab{john}`, John's decomposition, `[John48]`, lines 630–643)**:
Re-exported at the Subsection 3.3 level (proved in `Solution/AppendixA2_John.lean`), together with
the enclosing zonotope inclusion `Δ ⊆ Z = ∑_{s=1}^r [-c_s, c_s] v_s` and mean-width identity
`w̄(Z) = 3` (lines 646–655). -/
theorem theorem_john_decomposition {Δ : Set R3}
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
      (∀ s : Fin r, ∀ x ∈ Δ, |inner ℝ (v s) x| ≤ 1) ∧
      (Δ ⊆ johnZonotope v c) ∧
      (meanWidth (johnZonotope v c) = 3) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : R3) 1)
  obtain ⟨r, v, c, hr3, hr6, hv_spec, hv_nc, hc_pos, hc_sum, hc_mat, hvec, hinner, hsupp⟩ :=
    appendix_a2_john_decomposition hΔ hΔ_symm hJohn
  have hZ_sub : Δ ⊆ johnZonotope v c := by
    intro x hx
    refine ⟨fun s => c s * inner ℝ (v s) x, fun s => ?_, hvec x⟩
    rw [abs_mul, abs_of_pos (hc_pos s)]
    calc c s * |inner ℝ (v s) x| ≤ c s * 1 :=
          mul_le_mul_of_nonneg_left (hsupp s x hx) (hc_pos s).le
      _ = c s := mul_one _
  -- Compactness and support function `h_Z(u) = ∑ c_s |⟨v_s, u⟩|` give `w̄(Z) = 3`.
  have hZ_comp : IsCompact (johnZonotope v c) := by
    let Box : Set (Fin r → ℝ) := Set.pi Set.univ fun s => Set.Icc (-(c s)) (c s)
    let Φ : (Fin r → ℝ) → R3 := fun t => ∑ s : Fin r, t s • v s
    have hBox : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
    have hΦ : Continuous Φ :=
      continuous_finsetSum _ fun s _ => (continuous_apply s).smul continuous_const
    have hEq : johnZonotope v c = Φ '' Box := by
      ext z
      simp only [johnZonotope, Box, Φ, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi,
        Set.mem_Icc, ← abs_le]
      exact ⟨fun ⟨t, ht, hz⟩ => ⟨t, ht, hz.symm⟩, fun ⟨t, ht, hz⟩ => ⟨t, ht, hz.symm⟩⟩
    rw [hEq]
    exact hBox.image hΦ
  have hZ_ne : (johnZonotope v c).Nonempty :=
    ⟨0, 0, fun s => by simp [(hc_pos s).le], by simp⟩
  have hZ_supp : ∀ u : R3, supportFn (johnZonotope v c) u =
      ∑ s : Fin r, c s * |inner ℝ (v s) u| := by
    intro u
    apply le_antisymm
    · rw [supportFn_le_iff hZ_comp hZ_ne]
      rintro _ ⟨t, ht, rfl⟩
      rw [sum_inner]
      refine Finset.sum_le_sum fun s _ => ?_
      rw [inner_smul_left, RCLike.conj_to_real]
      calc t s * inner ℝ (v s) u ≤ |t s * inner ℝ (v s) u| := le_abs_self _
        _ = |t s| * |inner ℝ (v s) u| := abs_mul _ _
        _ ≤ c s * |inner ℝ (v s) u| := mul_le_mul_of_nonneg_right (ht s) (abs_nonneg _)
    · let t₀ : Fin r → ℝ := fun s => if 0 ≤ inner ℝ (v s) u then c s else -(c s)
      have ht₀ : ∀ s : Fin r, |t₀ s| ≤ c s := fun s => by
        dsimp only [t₀]
        split_ifs <;> simp [abs_of_pos (hc_pos s)]
      have hz₀ : ∑ s : Fin r, t₀ s • v s ∈ johnZonotope v c := ⟨t₀, ht₀, rfl⟩
      have hval : inner ℝ (∑ s : Fin r, t₀ s • v s) u =
          ∑ s : Fin r, c s * |inner ℝ (v s) u| := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [inner_smul_left, RCLike.conj_to_real]
        dsimp only [t₀]
        split_ifs with hge
        · rw [abs_of_nonneg hge]
        · push Not at hge
          rw [abs_of_neg hge]; ring
      rw [← hval]
      exact inner_le_supportFn hZ_comp hz₀ u
  have hZ_mw : meanWidth (johnZonotope v c) = 3 := by
    rw [meanWidth_eq_two_expect_supportFn hZ_comp hZ_ne]
    simp_rw [hZ_supp]
    have hint_term : ∀ s : Fin r, Integrable (fun u : S2 => c s * |inner ℝ (v s) u.1|) σSphere :=
      fun s =>
        (continuous_const.mul
          (continuous_abs.comp (continuous_const.inner (𝕜 := ℝ)
            continuous_subtype_val))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun s _ => hint_term s]
    have hterm : ∀ s : Fin r, ∫ u : S2, c s * |inner ℝ (v s) u.1| ∂σSphere = c s * (1 / 2) := by
      intro s
      rw [integral_const_mul, integral_abs_inner_σSphere (hv_spec s).1]
    simp_rw [hterm, ← Finset.sum_mul, hc_sum]
    norm_num
  exact ⟨r, v, c, hr3, hr6, hv_spec, hv_nc, hc_pos, hc_sum, hc_mat, hvec, hinner, hsupp,
    hZ_sub, hZ_mw⟩

/-! ### Theorem 3.6: Mean Width in John's Position (`03/`, lines 672–677) -/

/-- **Theorem 3.6 (`\thmlab{mean-width-rigidity}`, `[SS95, Barthe98]`, lines 672–677)**:
Let `K ⊂ ℝ³` be a convex body whose central symmetral `Δ = ½(K - K)` is in John's position. Then:
1. `w̄(Δ) ≤ 3`,
2. `w̄(Δ) = 3 ↔ ∃ Q ∈ O₃(ℝ), Δ = Qᵀ([-1, 1]³)`, and
3. `(∃ Q ∈ O₃(ℝ), Δ = Qᵀ([-1, 1]³)) ↔ IsAffineCube K`
(and hence `w̄(Δ) < 3` whenever `K` is not an affine cube). -/
theorem theorem_mean_width_john_rigidity {K : Set R3} (hK : IsConvexBody K)
    (hJohn : IsInJohnPosition (centralSymmetral K)) :
    let Δ := centralSymmetral K
    meanWidth Δ ≤ 3 ∧
    (meanWidth Δ = 3 ↔ ∃ Q : R3 ≃ₗᵢ[ℝ] R3, Δ = Q.symm '' unitCube) ∧
    ((∃ Q : R3 ≃ₗᵢ[ℝ] R3, Δ = Q.symm '' unitCube) ↔ IsAffineCube K) ∧
    (¬ IsAffineCube K → meanWidth Δ < 3) := by
  dsimp only
  have hΔ : IsConvexBody (centralSymmetral K) := centralSymmetral_isConvexBody hK
  have hΔ_symm := centralSymmetral_symm K
  obtain ⟨hmw_le3, hmw_imp_ortho⟩ :=
    appendix_a3_meanWidth_le_three_and_eq_orthoCube hΔ hΔ_symm hJohn
  have hortho_iff_mw : (meanWidth (centralSymmetral K) = 3) ↔
      (∃ Q : R3 ≃ₗᵢ[ℝ] R3, centralSymmetral K = Q.symm '' unitCube) := by
    refine ⟨hmw_imp_ortho, ?_⟩
    rintro ⟨Q, hEq⟩
    rw [hEq]
    exact meanWidth_ortho_unitCube Q
  have hortho_iff_cube : (∃ Q : R3 ≃ₗᵢ[ℝ] R3, centralSymmetral K = Q.symm '' unitCube) ↔
      IsAffineCube K := by
    constructor
    · rintro ⟨Q, hEq⟩
      refine (lemma_diff_affineCube hK).mp ⟨Q.symm.toContinuousLinearEquiv, 0, ?_⟩
      simpa using hEq
    · intro hK_cube
      have hΔ_cube : IsAffineCube (centralSymmetral K) := (lemma_diff_affineCube hK).mpr hK_cube
      obtain ⟨M, hΔ_M⟩ := symm_affineCube_center_zero hΔ_symm hΔ_cube
      exact (appendix_a3_converse_john_affineCube hJohn M hΔ_M).1
  refine ⟨hmw_le3, hortho_iff_mw, hortho_iff_cube, fun hnot_cube => ?_⟩
  refine lt_of_le_of_ne hmw_le3 fun heq3 => hnot_cube ?_
  exact hortho_iff_cube.mp (hortho_iff_mw.mp heq3)

end

end Hadwiger3D
