import Ising.Shared.Criticality.BubbleDivergence.SixBox

/-!
# Bubble divergence, stage S8 (L6'): the six-box inequality in infinite volume

Letting the symmetric boxes `bubbleSymBox k n K = Λ_K ∪ R_k Λ_K` grow (`K → ∞`) in the finite
six-box inequality `bubble_sixbox_finite` gives, for `n ≥ 1` and under the hypothesis on `φ_β`,

`1 - Σ_k G(R_k 0) ≤ β Σ_k Σ_{x ∈ Λ_{n-1}} Σ_{y ∼ x} (G(x) - G(R_k x)) G(R_k y - y)`

(`bubble_sixbox_limit`; the right side is `β Σ_k bubbleDirTerm β k n`). Proved here from
`bubble_sixbox_finite`: the boxes are sandwiched between cubes (`tendsto_gibbs_of_sandwich`), and
`⟨σ_a σ_b⟩_β = G(b - a)` by translation invariance (`bubble_gibbsInf_pair`).
-/

open Filter Topology

namespace Ising3D

/-- Two-point correlations in the symmetric boxes converge to the infinite-volume ones. -/
theorem bubble_tendsto_gibbs_symBox (β : ℝ) (hβ : 0 ≤ β) (k : Fin 3 × Bool) (n : ℕ)
    (a b : Site) :
    Tendsto (fun K : ℕ ↦ gibbs (bubbleSymBox k n K) (fun _ ↦ β) 0
      (fun S ↦ spin S a * spin S b)) atTop (𝓝 (twoPoint β (b - a))) := by
  obtain ⟨A, hA⟩ := exists_spin_mul_eq_prod a b
  have h := tendsto_gibbs_of_sandwich β hβ A (fun K ↦ bubbleSymBox k n K) (2 * n)
    (fun K ↦ cube_subset_bubbleSymBox k n K) (fun K ↦ bubbleSymBox_subset_cube k n K)
  rw [← hA, bubble_gibbsInf_pair β hβ] at h
  exact h

/-- **The six-box inequality in infinite volume** (referee L6'). -/
theorem bubble_sixbox_limit (β : ℝ) (hβ : 0 ≤ β) (n : ℕ) (hn : 1 ≤ n)
    (hφ : ∀ S : Finset Site, S ⊆ cube (n - 1) → (0 : Site) ∈ S → 1 ≤ bubblePhi β S) :
    1 - ∑ k, twoPoint β (bubbleRefl k n 0) ≤ β * ∑ k, bubbleDirTerm β k n := by
  have hfin : ∀ K : ℕ, n ≤ K →
      1 - ∑ k, gibbs (bubbleSymBox k n K) (fun _ ↦ β) 0
          (fun S ↦ spin S 0 * spin S (bubbleRefl k n 0)) ≤
        β * ∑ k, ∑ x ∈ cube (n - 1), ∑ y ∈ bubbleNbrs x,
          (gibbs (bubbleSymBox k n K) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x) -
              gibbs (bubbleSymBox k n K) (fun _ ↦ β) 0
                (fun S ↦ spin S 0 * spin S (bubbleRefl k n x))) *
            gibbs (bubbleSymBox k n K) (fun _ ↦ β) 0
              (fun S ↦ spin S y * spin S (bubbleRefl k n y)) := fun K hK ↦
    bubble_sixbox_finite β hβ n hn hφ (fun k ↦ bubbleSymBox k n K)
      (fun k ↦ (cube_subset_cube hK).trans (cube_subset_bubbleSymBox k n K))
      (fun k x hx ↦ bubbleRefl_mem_bubbleSymBox k n K hx)
  have hpair := bubble_tendsto_gibbs_symBox β hβ
  refine le_of_tendsto_of_tendsto ?_ ?_ (eventually_atTop.2 ⟨n, hfin⟩)
  · refine tendsto_const_nhds.sub (tendsto_finsetSum _ fun k _ ↦ ?_)
    have h := hpair k n 0 (bubbleRefl k n 0)
    rwa [sub_zero] at h
  · refine Tendsto.const_mul β (tendsto_finsetSum _ fun k _ ↦ ?_)
    unfold bubbleDirTerm
    refine tendsto_finsetSum _ fun x _ ↦ tendsto_finsetSum _ fun y _ ↦ ?_
    refine Tendsto.mul (Tendsto.sub ?_ ?_) (hpair k n y (bubbleRefl k n y))
    · have h := hpair k n 0 x
      rwa [sub_zero] at h
    · have h := hpair k n 0 (bubbleRefl k n x)
      rwa [sub_zero] at h
end Ising3D
