import Ising.Shared.Criticality.BubbleDivergence.Phi

/-!
# Infrared bound, stage IR-I0: `φ_β(cube n) < 1` for some `n` below the critical coupling

`infra_exists_bubblePhi_lt_one`: for `0 ≤ β < β_c` there is `n₀` with
`bubblePhi β (cube n₀) < 1`. This is the only place of the infrared stage where `β < β_c` is
used (through the finiteness of the susceptibility).
-/

open Filter Topology

namespace Ising3D

/-- The origin belongs to every centred cube. -/
theorem infra_zero_mem_cube (n : ℕ) : (0 : Site) ∈ cube n := by
  rw [mem_cube_iff_abs_le]
  intro d
  simp

/-- A site has at most six nearest neighbours. -/
theorem infra_card_bubbleNbrs_le (x : Site) : (bubbleNbrs x).card ≤ 6 := by
  unfold bubbleNbrs
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
    (f := fun d : Fin 3 ↦ x + unitVec d)
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
    (f := fun d : Fin 3 ↦ x - unitVec d)
  rw [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

/-- The free two-point function of a cube is at most the infinite-volume one. -/
theorem infra_gibbs_cube_pair_le (β : ℝ) (hβ : 0 ≤ β) (m : ℕ) {u : Site} (hu : u ∈ cube m) :
    gibbs (cube m) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) ≤ twoPoint β u := by
  have h := bubble_liebInf_tendsto_pair β hβ 0 u
  rw [sub_zero] at h
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop m] with K hK
  exact bubble_gibbs_pair_mono β hβ (cube_subset_cube hK) (infra_zero_mem_cube m) hu

/-- `φ_β(Λ_{n+1}) ≤ 6 β Σ_{u ∈ Λ_{n+1} \ Λ_n} G(u)`: only the sites of the outer layer have
neighbours outside the cube. -/
theorem infra_bubblePhi_cube_le (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) :
    bubblePhi β (cube (n + 1)) ≤
      6 * β * (∑ u ∈ cube (n + 1), twoPoint β u - ∑ u ∈ cube n, twoPoint β u) := by
  have hsub : cube n ⊆ cube (n + 1) := cube_subset_cube (Nat.le_succ n)
  have hin : ∀ u ∈ cube n, ∑ _v ∈ bubbleNbrs u \ cube (n + 1),
      gibbs (cube (n + 1)) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) = 0 := by
    intro u hu
    rw [Finset.sdiff_eq_empty_iff_subset.2 (bubbleNbrs_subset_cube hu), Finset.sum_empty]
  have hout : ∀ u ∈ cube (n + 1) \ cube n, ∑ _v ∈ bubbleNbrs u \ cube (n + 1),
      gibbs (cube (n + 1)) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) ≤ 6 * twoPoint β u := by
    intro u hu
    have hu' : u ∈ cube (n + 1) := (Finset.mem_sdiff.1 hu).1
    have h0 := bubble_gibbs_pair_nonneg β hβ (infra_zero_mem_cube (n + 1)) hu'
    have h1 := infra_gibbs_cube_pair_le β hβ (n + 1) hu'
    have hc : ((bubbleNbrs u \ cube (n + 1)).card : ℝ) ≤ 6 := by
      have := (Finset.card_le_card (Finset.sdiff_subset (s := bubbleNbrs u)
        (t := cube (n + 1)))).trans (infra_card_bubbleNbrs_le u)
      exact_mod_cast this
    rw [Finset.sum_const, nsmul_eq_mul]
    calc ((bubbleNbrs u \ cube (n + 1)).card : ℝ) *
          gibbs (cube (n + 1)) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u)
        ≤ 6 * gibbs (cube (n + 1)) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) :=
          mul_le_mul_of_nonneg_right hc h0
      _ ≤ 6 * twoPoint β u := mul_le_mul_of_nonneg_left h1 (by norm_num)
  unfold bubblePhi
  rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero hin, add_zero, ← Finset.sum_sdiff_eq_sub hsub]
  have h := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hout) hβ
  rw [← Finset.mul_sum] at h
  refine h.trans (le_of_eq ?_)
  ring

/-- **`φ_β(Λ_n) < 1` for some `n`** (IR-I0), for `0 ≤ β < β_c`.

Proof: only the sites of `Λ_n \ Λ_{n-1}` have neighbours outside `Λ_n`, at most six each, and
`⟨σ_0 σ_u⟩_{Λ_n} ≤ G(u)`, so `φ_β(Λ_n) ≤ 6 β Σ_{u ∈ Λ_n \ Λ_{n-1}} G(u)`, the difference of
two consecutive partial sums of the convergent series `Σ_u G(u)`
(`summable_twoPoint_of_lt_criticalCoupling`); it tends to zero. -/
theorem infra_exists_bubblePhi_lt_one {β : ℝ} (hβ : 0 ≤ β) (hβc : β < criticalCoupling) :
    ∃ n₀ : ℕ, bubblePhi β (cube n₀) < 1 := by
  have hsum := summable_twoPoint_of_lt_criticalCoupling hβ hβc
  have hcube : Tendsto (fun n : ℕ ↦ cube n) atTop atTop :=
    tendsto_atTop_finset_of_monotone (fun _ _ h ↦ cube_subset_cube h) fun x ↦ by
      obtain ⟨n, hn⟩ := exists_subset_cube {x}
      exact ⟨n, hn (Finset.mem_singleton_self x)⟩
  have hS : Tendsto (fun n : ℕ ↦ ∑ u ∈ cube n, twoPoint β u) atTop
      (𝓝 (∑' u, twoPoint β u)) := hsum.hasSum.comp hcube
  have hD : Tendsto (fun n : ℕ ↦ 6 * β *
      (∑ u ∈ cube (n + 1), twoPoint β u - ∑ u ∈ cube n, twoPoint β u)) atTop (𝓝 0) := by
    have h := ((hS.comp (tendsto_add_atTop_nat 1)).sub hS).const_mul (6 * β)
    simpa using h
  obtain ⟨n, hn⟩ := (hD.eventually (gt_mem_nhds zero_lt_one)).exists
  exact ⟨n + 1, lt_of_le_of_lt (infra_bubblePhi_cube_le β hβ n) hn⟩

end Ising3D
