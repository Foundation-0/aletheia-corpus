import Ising.Shared.Criticality.BubbleDivergence.Lieb
import Ising.Shared.Criticality.BubbleDivergence.LatticeDefs

/-!
# Bubble divergence, stage S4 (L3): `φ_{β_c}(S) ≥ 1` for every finite `S ∋ 0`

* `bubble_lieb_lattice` (proved from `bubble_lieb`): Lieb's inequality in a finite region of the
  lattice.
* `bubble_lieb_infinite` (proved from `bubble_lieb_lattice` along the cubes): Lieb's inequality
  in infinite volume,
  `G(z) ≤ β Σ_{u ∈ S} Σ_{v ∉ S, v ∼ u} ⟨σ_0 σ_u⟩_S G(z - v)` for `z ∉ S ∋ 0`.
* `bubble_summable_twoPoint_of_phi_lt_one` (locked, to be proved): if `φ_β(S) < 1` for some
  finite `S ∋ 0`, the susceptibility is finite.
* `bubble_phi_ge_one` (proved from the previous one and the Peierls input): `1 ≤ φ_{β_c}(S)`
  for every finite `S ∋ 0`.
-/

open Filter Topology

namespace Ising3D

/-- Lieb's inequality in a finite region `Λ` of the lattice: for `0 ∈ S ⊆ Λ` and `z ∈ Λ \ S`,
`⟨σ_0 σ_z⟩_Λ ≤ β Σ_{u ∈ S} Σ_{v ∈ Λ \ S, v ∼ u} ⟨σ_0 σ_u⟩_S ⟨σ_v σ_z⟩_Λ`. -/
theorem bubble_lieb_lattice (β : ℝ) (hβ : 0 ≤ β) (Λ S : Finset Site) (hS : S ⊆ Λ)
    (h0 : (0 : Site) ∈ S) (z : Site) (hz : z ∈ Λ) (hzS : z ∉ S) :
    gibbs Λ (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T z) ≤
      β * ∑ u ∈ S, ∑ v ∈ (bubbleNbrs u ∩ Λ) \ S,
        gibbs S (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) *
          gibbs Λ (fun _ ↦ β) 0 (fun T ↦ spin T v * spin T z) := by
  have key := bubble_lieb Λ (latticeEdges Λ) (latticeEdges_valid Λ) β hβ S hS 0 z h0 hz hzS
  have hfil : ∀ u ∈ S,
      (Λ \ S).filter (fun v ↦ s(u, v) ∈ latticeEdges Λ) = (bubbleNbrs u ∩ Λ) \ S := by
    intro u hu
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter, mk_mem_latticeEdges_iff]
    constructor
    · rintro ⟨⟨hv, hvS⟩, -, -, hn⟩
      exact ⟨⟨hn, hv⟩, hvS⟩
    · rintro ⟨⟨hn, hv⟩, hvS⟩
      exact ⟨⟨hv, hvS⟩, hS hu, hv, hn⟩
  have e1 : ∀ A : Finset Site → ℝ, graphGibbs Λ (latticeEdges Λ) (fun _ ↦ β) A =
      gibbs Λ (fun _ ↦ β) 0 A := fun A ↦ (gibbs_eq_graphGibbs Λ β A).symm
  have e2 : ∀ A : Finset Site → ℝ,
      graphGibbs S (bubbleInduced (latticeEdges Λ) S) (fun _ ↦ β) A =
        gibbs S (fun _ ↦ β) 0 A := fun A ↦ (gibbs_eq_graphGibbs_bubbleInduced hS β A).symm
  simp only [e1, e2] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun u hu ↦ by rw [hfil u hu]

/-- Two-point correlations in the cubes converge to the infinite-volume ones. -/
theorem bubble_liebInf_tendsto_pair (β : ℝ) (hβ : 0 ≤ β) (a b : Site) :
    Tendsto (fun K : ℕ ↦ gibbs (cube K) (fun _ ↦ β) 0 (fun T ↦ spin T a * spin T b)) atTop
      (𝓝 (twoPoint β (b - a))) := by
  obtain ⟨A, hA⟩ := exists_spin_mul_eq_prod a b
  have h := tendsto_gibbs_cube β hβ A
  rw [← hA, bubble_gibbsInf_pair β hβ] at h
  exact h

/-- In a region containing all the neighbours of `u`, the neighbours of `u` in the region
outside `S` are all the neighbours of `u` outside `S`. -/
theorem bubble_liebInf_nbrs_eq (S Λ : Finset Site) (u : Site) (h : bubbleNbrs u ⊆ Λ) :
    (bubbleNbrs u ∩ Λ) \ S = bubbleNbrs u \ S := by
  rw [Finset.inter_eq_left.2 h]

/-- Lieb's inequality in a large cube, with the sum over all the neighbours outside `S`. -/
theorem bubble_liebInf_cube (β : ℝ) (hβ : 0 ≤ β) (S : Finset Site) (h0 : (0 : Site) ∈ S)
    (z : Site) (hz : z ∉ S) (K₀ : ℕ)
    (hK₀ : insert z (S ∪ S.biUnion bubbleNbrs) ⊆ cube K₀) (K : ℕ) (hK : K₀ ≤ K) :
    gibbs (cube K) (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T z) ≤
      β * ∑ u ∈ S, ∑ v ∈ bubbleNbrs u \ S,
        gibbs S (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) *
          gibbs (cube K) (fun _ ↦ β) 0 (fun T ↦ spin T v * spin T z) := by
  have hsub : insert z (S ∪ S.biUnion bubbleNbrs) ⊆ cube K := hK₀.trans (cube_subset_cube hK)
  have hzK : z ∈ cube K := hsub (Finset.mem_insert_self _ _)
  have hSK : S ⊆ cube K := fun u hu ↦
    hsub (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
  have hnK : ∀ u ∈ S, bubbleNbrs u ⊆ cube K := fun u hu v hv ↦
    hsub (Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨u, hu, hv⟩)))
  have key := bubble_lieb_lattice β hβ (cube K) S hSK h0 z hzK hz
  refine key.trans (le_of_eq ?_)
  congr 1
  exact Finset.sum_congr rfl fun u hu ↦ by rw [bubble_liebInf_nbrs_eq S (cube K) u (hnK u hu)]

/-- **Lieb's inequality in infinite volume**: for a finite `S ∋ 0` and `z ∉ S`,
`G(z) ≤ β Σ_{u ∈ S} Σ_{v ∉ S, v ∼ u} ⟨σ_0 σ_u⟩_S G(z - v)`. -/
theorem bubble_lieb_infinite (β : ℝ) (hβ : 0 ≤ β) (S : Finset Site) (h0 : (0 : Site) ∈ S)
    (z : Site) (hz : z ∉ S) :
    twoPoint β z ≤ β * ∑ u ∈ S, ∑ v ∈ bubbleNbrs u \ S,
      gibbs S (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) * twoPoint β (z - v) := by
  obtain ⟨K₀, hK₀⟩ := exists_subset_cube (insert z (S ∪ S.biUnion bubbleNbrs))
  have hpair := bubble_liebInf_tendsto_pair β hβ
  refine le_of_tendsto_of_tendsto ?_ ?_
    (eventually_atTop.2 ⟨K₀, bubble_liebInf_cube β hβ S h0 z hz K₀ hK₀⟩)
  · have h := hpair 0 z
    rwa [sub_zero] at h
  · refine Tendsto.const_mul β (tendsto_finsetSum _ fun u _ ↦ tendsto_finsetSum _ fun v _ ↦ ?_)
    exact Tendsto.const_mul _ (hpair v z)

/-- The `ℓ¹` norm satisfies the triangle inequality `|z|₁ ≤ |z - v|₁ + |v|₁`. -/
theorem bubble_phi_norm_le_sub_add (z v : Site) :
    suscGermNorm z ≤ suscGermNorm (z - v) + suscGermNorm v := by
  unfold suscGermNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ ↦ ?_
  simp only [Pi.sub_apply]
  omega

/-- **Iterated Lieb inequality.** If `0 ≤ ψ`, `φ_β(S) ≤ ψ` and `R` bounds the `ℓ¹` norms of the
points of `S` and of their neighbours, then `G(z) ≤ ψ^j` whenever `|z|₁ ≥ j (R + 1)`. -/
theorem bubble_phi_twoPoint_le_pow (β : ℝ) (hβ : 0 ≤ β) (S : Finset Site)
    (h0 : (0 : Site) ∈ S) (ψ : ℝ) (hψ0 : 0 ≤ ψ) (hφ : bubblePhi β S ≤ ψ) (R : ℕ)
    (hR : ∀ u ∈ S, suscGermNorm u ≤ R)
    (hRn : ∀ u ∈ S, ∀ v ∈ bubbleNbrs u, suscGermNorm v ≤ R) (j : ℕ) (z : Site)
    (hz : j * (R + 1) ≤ suscGermNorm z) : twoPoint β z ≤ ψ ^ j := by
  induction j generalizing z with
  | zero => simpa using twoPoint_le_one β hβ z
  | succ j ih =>
    have hzS : z ∉ S := fun hz' ↦ by
      have := hR z hz'
      nlinarith
    have hle : ∀ u ∈ S, ∀ v ∈ bubbleNbrs u \ S, twoPoint β (z - v) ≤ ψ ^ j := by
      intro u hu v hv
      refine ih (z - v) ?_
      have h1 := hRn u hu v (Finset.mem_sdiff.1 hv).1
      have h2 := bubble_phi_norm_le_sub_add z v
      nlinarith
    calc twoPoint β z ≤ β * ∑ u ∈ S, ∑ v ∈ bubbleNbrs u \ S,
          gibbs S (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) * twoPoint β (z - v) :=
        bubble_lieb_infinite β hβ S h0 z hzS
      _ ≤ β * ∑ u ∈ S, ∑ v ∈ bubbleNbrs u \ S,
          gibbs S (fun _ ↦ β) 0 (fun T ↦ spin T 0 * spin T u) * ψ ^ j := by
        gcongr with u hu v hv
        · exact bubble_gibbs_pair_nonneg β hβ h0 hu
        · exact hle u hu v hv
      _ = bubblePhi β S * ψ ^ j := by
        rw [bubblePhi, mul_assoc, Finset.sum_mul]
        simp only [Finset.sum_mul]
      _ ≤ ψ ^ (j + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right hφ (pow_nonneg hψ0 j)

/-- **Finite susceptibility from `φ_β(S) < 1`**: iterating Lieb's inequality, the two-point
function decays exponentially, so it is summable. -/
theorem bubble_summable_twoPoint_of_phi_lt_one (β : ℝ) (hβ : 0 ≤ β) (S : Finset Site)
    (h0 : (0 : Site) ∈ S) (h : bubblePhi β S < 1) : Summable (twoPoint β) := by
  set ψ : ℝ := max (bubblePhi β S) (1 / 2)
  have hψ0 : 0 < ψ := lt_max_of_lt_right (by norm_num)
  have hψ1 : ψ < 1 := max_lt h (by norm_num)
  set R : ℕ := (S ∪ S.biUnion bubbleNbrs).sup suscGermNorm
  have hRS : ∀ u ∈ S, suscGermNorm u ≤ R := fun u hu ↦
    Finset.le_sup (f := suscGermNorm) (Finset.mem_union_left _ hu)
  have hRn : ∀ u ∈ S, ∀ v ∈ bubbleNbrs u, suscGermNorm v ≤ R := fun u hu v hv ↦
    Finset.le_sup (f := suscGermNorm) (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, hv⟩))
  have hR1 : (0 : ℝ) < (R : ℝ) + 1 := by positivity
  set t : ℝ := (1 - ψ) / ((R : ℝ) + 1) with ht
  have ht0 : 0 < t := div_pos (by linarith) hR1
  have ht1 : t ≤ 1 - ψ :=
    div_le_self (by linarith) (by linarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)])
  have hb0 : 0 ≤ 1 - t := by linarith
  have hb1 : 1 - t < 1 := by linarith
  have hbK : ψ ≤ (1 - t) ^ (R + 1) := by
    have hB := one_add_mul_le_pow (a := -t) (by linarith) (R + 1)
    have e : ((R + 1 : ℕ) : ℝ) * -t = -(1 - ψ) := by
      rw [ht, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [e, ← sub_eq_add_neg, ← sub_eq_add_neg] at hB
    linarith
  have hdecay : ∀ z, twoPoint β z ≤ ψ⁻¹ * (1 - t) ^ suscGermNorm z := by
    intro z
    have hj := bubble_phi_twoPoint_le_pow β hβ S h0 ψ hψ0.le (le_max_left _ _) R hRS
      hRn (suscGermNorm z / (R + 1)) z (Nat.div_mul_le_self _ _)
    have hn := (Nat.lt_mul_div_succ (suscGermNorm z) (Nat.succ_pos R)).le
    calc twoPoint β z ≤ ψ ^ (suscGermNorm z / (R + 1)) := hj
      _ = ψ⁻¹ * ψ ^ (suscGermNorm z / (R + 1) + 1) := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hψ0.ne', one_mul]
      _ ≤ ψ⁻¹ * ((1 - t) ^ (R + 1)) ^ (suscGermNorm z / (R + 1) + 1) := by gcongr
      _ = ψ⁻¹ * (1 - t) ^ ((R + 1) * (suscGermNorm z / (R + 1) + 1)) := by rw [pow_mul]
      _ ≤ ψ⁻¹ * (1 - t) ^ suscGermNorm z := by
        gcongr ?_ * ?_
        exact pow_le_pow_of_le_one hb0 hb1.le hn
  exact Summable.of_nonneg_of_le (twoPoint_nonneg β hβ) hdecay
    ((suscGerm_summable_pow (1 - t) hb0 hb1).mul_left ψ⁻¹)

/-- **`φ_{β_c}(S) ≥ 1`** (referee L3) for every finite set `S` containing the origin. -/
theorem bubble_phi_ge_one (S : Finset Site) (h0 : (0 : Site) ∈ S) :
    1 ≤ bubblePhi criticalCoupling S := by
  by_contra h
  exact peierls_not_summable_twoPoint_criticalCoupling
    (bubble_summable_twoPoint_of_phi_lt_one criticalCoupling criticalCoupling_pos.le S h0
      (not_le.1 h))

end Ising3D
