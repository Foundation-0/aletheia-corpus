import Ising.Shared.Criticality.WalkBounds.Trail
import Ising.Shared.Criticality.WalkBounds.Isotropic

/-!
# EVAL-HT part A: `β_c(K) ≥ 1 + d/(4S) > 1` on `Ω_NB`

Upstream claim EVALUATED-HT-RADIAL-ANALYTICITY-v1, part A, the buffer (2) = (16): for
`K ∈ Ω_NB = {K ∈ (0, ∞)³ : Σ_i e^{-2K_i} > 2}`, with `d = Σ_i e^{-2K_i} - 2` and `S = Σ_i K_i`,

  `β_c(K) ≥ 1 + d/(4S) > 1`,

where `β_c(K) = inf {β ≥ 0 : m*(βK) ≠ 0}` is defined through the plus spontaneous magnetization
(`quickEvalHt_betaC`, see `QuickEvalHtDefs` for the justification of the definition).

Main statements:

* `quickEvalHt_plusMag_le_walks` (**(11)**): for `K ≥ 0`, every finite `Λ ⊆ ℤ³` and every site
  `x`, `0 ≤ ⟨σ_x⟩⁺_{Λ,K} ≤ Σ_{L_Λ(x) ≤ n ≤ N} W_n(K)` with `L_Λ(x) = dist(x, Λᶜ)` and
  `N = |bonds meeting Λ|`, from the path inequality (trail form) and its lift to nonbacktracking
  walks (`QuickEvalHtTrail`);
* `quickEvalHt_plusMag_le_geom` (**(11) + (13)**): if moreover `a(K) < 1`,
  `⟨σ_x⟩⁺_{Λ,K} ≤ 2 a^{L_Λ(x)}/(1 - a)`;
* `quickEvalHt_plusMag_ray_le` (uniform bound along the ray, with (14), (15)): for `K ∈ Ω_NB`
  and `0 ≤ λ ≤ 1 + d/(4S)`, `0 ≤ ⟨σ_x⟩⁺_{Λ,λK} ≤ 4 (1 - d/2)^{L_Λ(x)}/d`, uniformly in `Λ`;
* `quickEvalHt_tendsto_plusMag_ray`, `quickEvalHt_spontMag_ray_eq_zero`: the plus
  magnetizations at the origin of the cubes `[-n, n]³` tend to `0`, so `m*(λK) = 0` for every
  `λ ∈ [0, 1 + d/(4S)]`;
* `quickEvalHt_betaC_ge` (**(16)**): `β_c(K) ≥ 1 + d/(4S)` and `1 + d/(4S) > 1`;
  `quickEvalHt_one_lt_betaC`: `β_c(K) > 1`; `quickEvalHt_betaC_sup_ge`: the same lower bound
  for the supremum form `sup {β ≥ 0 : m*(βK) = 0}`;
* `quickEvalHt_spontaneousMagnetization_eq_zero` (isotropic case, through `QuickEvalHtIso`):
  the library's `spontaneousMagnetization β` vanishes for `β ≥ 0` with `3 e^{-2β} > 2`.

Not covered (upstream section 5): the holomorphy of `λ ↦ Ψ(λK)` at `λ = 1`, which applies an
external theorem (Ott's analyticity of the pressure below `β_c`, finite-range form).
-/

open Finset Filter Topology

namespace Ising3D

/-! ### The path bound for plus states -/

/-- The plus magnetization is nonnegative for `K ≥ 0` (first Griffiths inequality). -/
theorem quickEvalHt_plusMag_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    (x : Site) : 0 ≤ quickEvalHt_plusMag K Λ x :=
  quickEvalHt_gibbs_spin_nonneg hK Λ _ x

/-- **(11), ball form.** For `K ≥ 0`, if every site at `ℓ¹` distance `< L` from `x` lies in `Λ`,
then `⟨σ_x⟩⁺_{Λ,K} ≤ Σ_{L ≤ n ≤ N} W_n(K)`, `N` the number of bonds meeting `Λ`. -/
theorem quickEvalHt_plusMag_le_walks_of {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    {x : Site} {L : ℕ} (hΛ : ∀ z, quickEvalHt_l1 (z - x) < L → z ∈ Λ) :
    quickEvalHt_plusMag K Λ x ≤
      ∑ n ∈ Finset.Ico L ((quickEvalHt_plusBonds Λ).card + 1), quickEvalHt_W K n :=
  (quickEvalHt_gibbs_le_trail hK Λ _ x).trans (quickEvalHt_trail_le_walks hK Λ hΛ _)

/-- A site closer to `x` than `L_Λ(x) = dist(x, Λᶜ)` lies in `Λ`. -/
theorem quickEvalHt_mem_of_l1_lt_exitDist {Λ : Finset Site} {x z : Site}
    (h : quickEvalHt_l1 (z - x) < quickEvalHt_exitDist Λ x) : z ∈ Λ := by
  by_contra hz
  have hmem : quickEvalHt_l1 (z - x) ∈ {n | ∃ z ∉ Λ, quickEvalHt_l1 (z - x) = n} := ⟨z, hz, rfl⟩
  exact (not_le.2 h) (Nat.sInf_le hmem)

/-- **(11).** For `K ≥ 0`, every finite region `Λ` and every site `x`,
`0 ≤ ⟨σ_x⟩⁺_{Λ,K} ≤ Σ_{L_Λ(x) ≤ n ≤ N} W_n(K)`, where `L_Λ(x) = dist_{ℤ³}(x, Λᶜ)`, `N` is the
number of bonds meeting `Λ`, and `W_n(K)` is the sum of `∏ tanh K` over the nonbacktracking
walks of length `n`. -/
theorem quickEvalHt_plusMag_le_walks {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (Λ : Finset Site)
    (x : Site) :
    0 ≤ quickEvalHt_plusMag K Λ x ∧
      quickEvalHt_plusMag K Λ x ≤
        ∑ n ∈ Finset.Ico (quickEvalHt_exitDist Λ x) ((quickEvalHt_plusBonds Λ).card + 1),
          quickEvalHt_W K n :=
  ⟨quickEvalHt_plusMag_nonneg hK Λ x,
    quickEvalHt_plusMag_le_walks_of hK Λ fun _ h ↦ quickEvalHt_mem_of_l1_lt_exitDist h⟩

/-- **(11) + (13).** For `K ≥ 0` with `a(K) < 1`, `⟨σ_x⟩⁺_{Λ,K} ≤ 2 a^{L_Λ(x)}/(1 - a)` for every
finite `Λ` and every `x`. -/
theorem quickEvalHt_plusMag_le_geom {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i)
    (ha : quickEvalHt_a K < 1) (Λ : Finset Site) (x : Site) :
    quickEvalHt_plusMag K Λ x ≤
      2 * quickEvalHt_a K ^ quickEvalHt_exitDist Λ x / (1 - quickEvalHt_a K) :=
  (quickEvalHt_plusMag_le_walks hK Λ x).2.trans (quickEvalHt_sum_W_le hK ha _ _)

/-! ### Along the ray `λ ↦ λK` -/

/-- **Uniform bound along the ray, ball form.** For `K ∈ Ω_NB`, `0 ≤ λ ≤ 1 + d/(4S)` and `Λ`
containing the sites at `ℓ¹` distance `< L` from `x`:
`0 ≤ ⟨σ_x⟩⁺_{Λ,λK} ≤ 4 (1 - d/2)^L / d`. -/
theorem quickEvalHt_plusMag_ray_le_of {K : Fin 3 → ℝ} (hK : K ∈ quickEvalHt_OmegaNB) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l ≤ 1 + (∑ i, Real.exp (-2 * K i) - 2) / (4 * ∑ i, K i))
    (Λ : Finset Site) {x : Site} {L : ℕ} (hΛ : ∀ z, quickEvalHt_l1 (z - x) < L → z ∈ Λ) :
    0 ≤ quickEvalHt_plusMag (fun i ↦ l * K i) Λ x ∧
      quickEvalHt_plusMag (fun i ↦ l * K i) Λ x ≤
        4 * (1 - (∑ i, Real.exp (-2 * K i) - 2) / 2) ^ L / (∑ i, Real.exp (-2 * K i) - 2) := by
  have hlK : ∀ i, 0 ≤ l * K i := fun i ↦ mul_nonneg hl0 (hK.1 i).le
  exact ⟨quickEvalHt_plusMag_nonneg hlK Λ x, (quickEvalHt_plusMag_le_walks_of hlK Λ hΛ).trans
    ((quickEvalHt_walks_uniform hK.1 hK.2 hl0 hl).2 _ _)⟩

/-- **Uniform bound along the ray.** For `K ∈ Ω_NB` and `0 ≤ λ ≤ 1 + d/(4S)`, for every finite
`Λ` and every `x`: `0 ≤ ⟨σ_x⟩⁺_{Λ,λK} ≤ 4 (1 - d/2)^{L_Λ(x)} / d`. -/
theorem quickEvalHt_plusMag_ray_le {K : Fin 3 → ℝ} (hK : K ∈ quickEvalHt_OmegaNB) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l ≤ 1 + (∑ i, Real.exp (-2 * K i) - 2) / (4 * ∑ i, K i))
    (Λ : Finset Site) (x : Site) :
    0 ≤ quickEvalHt_plusMag (fun i ↦ l * K i) Λ x ∧
      quickEvalHt_plusMag (fun i ↦ l * K i) Λ x ≤
        4 * (1 - (∑ i, Real.exp (-2 * K i) - 2) / 2) ^ quickEvalHt_exitDist Λ x /
          (∑ i, Real.exp (-2 * K i) - 2) :=
  quickEvalHt_plusMag_ray_le_of hK hl0 hl Λ fun _ h ↦ quickEvalHt_mem_of_l1_lt_exitDist h

/-- The sites at `ℓ¹` distance `≤ n` from the origin lie in the cube `[-n, n]³`. -/
theorem quickEvalHt_mem_cube_of_l1_lt {n : ℕ} {z : Site} (h : quickEvalHt_l1 (z - 0) < n + 1) :
    z ∈ cube n := by
  rw [sub_zero] at h
  simp only [cube, Fintype.mem_piFinset, Finset.mem_Icc]
  intro i
  have hi : (z i).natAbs ≤ quickEvalHt_l1 z :=
    Finset.single_le_sum (f := fun j ↦ (z j).natAbs) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- **Vanishing plus magnetization in expanding boxes.** For `K ∈ Ω_NB` and
`0 ≤ λ ≤ 1 + d/(4S)`, `⟨σ_0⟩⁺_{[-n,n]³, λK} → 0` as `n → ∞`. -/
theorem quickEvalHt_tendsto_plusMag_ray {K : Fin 3 → ℝ} (hK : K ∈ quickEvalHt_OmegaNB) {l : ℝ}
    (hl0 : 0 ≤ l) (hl : l ≤ 1 + (∑ i, Real.exp (-2 * K i) - 2) / (4 * ∑ i, K i)) :
    Tendsto (fun n : ℕ ↦ quickEvalHt_plusMag (fun i ↦ l * K i) (cube n) 0) atTop (𝓝 0) := by
  have hb := quickEvalHt_buffer hK.1 hK.2 hl
  have ha0 := quickEvalHt_a_nonneg fun i ↦ mul_nonneg hl0 (hK.1 i).le
  set d := ∑ i, Real.exp (-2 * K i) - 2 with hdd
  have hd0 : 0 < d := by linarith [hK.2]
  have hr0 : 0 ≤ 1 - d / 2 := ha0.trans hb
  have hr1 : 1 - d / 2 < 1 := by linarith
  have hg : Tendsto (fun n : ℕ ↦ 4 * (1 - d / 2) ^ (n + 1) / d) atTop (𝓝 0) := by
    have h := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp
      (tendsto_add_atTop_nat 1)).const_mul 4).div_const d
    simpa using h
  have hbound := fun n : ℕ ↦ quickEvalHt_plusMag_ray_le_of hK hl0 hl (cube n) (x := 0)
    (L := n + 1) fun _ hz ↦ quickEvalHt_mem_cube_of_l1_lt hz
  exact squeeze_zero (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2) hg

/-- **Zero plus spontaneous magnetization on the buffer.** For `K ∈ Ω_NB` and
`0 ≤ λ ≤ 1 + d/(4S)`, `m*(λK) = 0`. -/
theorem quickEvalHt_spontMag_ray_eq_zero {K : Fin 3 → ℝ} (hK : K ∈ quickEvalHt_OmegaNB)
    {l : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ 1 + (∑ i, Real.exp (-2 * K i) - 2) / (4 * ∑ i, K i)) :
    quickEvalHt_spontMag (fun i ↦ l * K i) = 0 :=
  (quickEvalHt_tendsto_plusMag_ray hK hl0 hl).limUnder_eq

/-! ### The critical inverse temperature -/

/-- The buffer `d/(4S)` is positive on `Ω_NB`. -/
theorem quickEvalHt_buffer_pos {K : Fin 3 → ℝ} (hK : K ∈ quickEvalHt_OmegaNB) :
    0 < (∑ i, Real.exp (-2 * K i) - 2) / (4 * ∑ i, K i) := by
  have hS : 0 < ∑ i, K i := Finset.sum_pos (fun i _ ↦ hK.1 i) Finset.univ_nonempty
  exact div_pos (by linarith [hK.2]) (by linarith)

/-- **(16): the strict subcritical buffer.** For `K ∈ Ω_NB`, with `d = Σ_i e^{-2K_i} - 2` and
`S = Σ_i K_i`, the critical inverse temperature along the ray satisfies
`β_c(K) ≥ 1 + d/(4S)`, and `1 + d/(4S) > 1`. -/
theorem quickEvalHt_betaC_ge {K : Fin 3 → ℝ} (hK : K ∈ quickEvalHt_OmegaNB) :
    ((1 + (∑ i, Real.exp (-2 * K i) - 2) / (4 * ∑ i, K i) : ℝ) : EReal) ≤
        quickEvalHt_betaC K ∧
      1 < 1 + (∑ i, Real.exp (-2 * K i) - 2) / (4 * ∑ i, K i) := by
  refine ⟨le_sInf ?_, by linarith [quickEvalHt_buffer_pos hK]⟩
  rintro _ ⟨β, ⟨hβ0, hβ⟩, rfl⟩
  by_contra hlt
  have h := EReal.coe_lt_coe_iff.1 (not_le.1 hlt)
  exact hβ (quickEvalHt_spontMag_ray_eq_zero hK hβ0 h.le)

/-- **Strict subcriticality.** For `K ∈ Ω_NB`, `β_c(K) > 1`: the point `β = 1` lies strictly
below the critical inverse temperature along the ray. -/
theorem quickEvalHt_one_lt_betaC {K : Fin 3 → ℝ} (hK : K ∈ quickEvalHt_OmegaNB) :
    1 < quickEvalHt_betaC K := by
  obtain ⟨h1, h2⟩ := quickEvalHt_betaC_ge hK
  exact lt_of_lt_of_le (by exact_mod_cast h2) h1

/-- **(16), supremum form.** For `K ∈ Ω_NB`, also
`sup {β ≥ 0 : m*(βK) = 0} ≥ 1 + d/(4S)`. -/
theorem quickEvalHt_betaC_sup_ge {K : Fin 3 → ℝ} (hK : K ∈ quickEvalHt_OmegaNB) :
    ((1 + (∑ i, Real.exp (-2 * K i) - 2) / (4 * ∑ i, K i) : ℝ) : EReal) ≤
      sSup ((fun β : ℝ ↦ (β : EReal)) ''
        {β : ℝ | 0 ≤ β ∧ quickEvalHt_spontMag (fun i ↦ β * K i) = 0}) :=
  le_sSup ⟨_, ⟨by linarith [quickEvalHt_buffer_pos hK],
    quickEvalHt_spontMag_ray_eq_zero hK (by linarith [quickEvalHt_buffer_pos hK]) le_rfl⟩, rfl⟩

/-! ### The isotropic case -/

/-- **Isotropic case of part A.** For `β ≥ 0` with `3 e^{-2β} > 2` (the isotropic part of
`Ω_NB`), the library's spontaneous magnetization vanishes: `spontaneousMagnetization β = 0`. -/
theorem quickEvalHt_spontaneousMagnetization_eq_zero {β : ℝ} (hβ : 0 ≤ β)
    (h : 2 < 3 * Real.exp (-2 * β)) : spontaneousMagnetization β = 0 := by
  rcases hβ.lt_or_eq with hβ0 | rfl
  · have hK : (fun _ : Fin 3 ↦ β) ∈ quickEvalHt_OmegaNB := by
      refine ⟨fun _ ↦ hβ0, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact h
    have h1 := quickEvalHt_spontMag_ray_eq_zero hK zero_le_one
      (by linarith [quickEvalHt_buffer_pos hK])
    simp only [one_mul] at h1
    rw [← quickEvalHt_spontMag_iso hβ, h1]
  · have hK : (fun _ : Fin 3 ↦ (1 / 10 : ℝ)) ∈ quickEvalHt_OmegaNB := by
      refine ⟨fun _ ↦ by norm_num, ?_⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have := Real.add_one_le_exp (-2 * (1 / 10 : ℝ))
      push_cast
      linarith
    have h1 := quickEvalHt_spontMag_ray_eq_zero hK le_rfl
      (by linarith [quickEvalHt_buffer_pos hK])
    simp only [zero_mul] at h1
    rw [← quickEvalHt_spontMag_iso le_rfl, h1]

end Ising3D
