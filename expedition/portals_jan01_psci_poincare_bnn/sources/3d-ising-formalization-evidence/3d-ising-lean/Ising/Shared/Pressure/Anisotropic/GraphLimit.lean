import Ising.Shared.Pressure.Anisotropic.Graph

/-!
# The boundary series under coefficient convergence (stage A6)

Let `F_i` be real numbers indexed along a nontrivial filter and `c_{i,n}` coefficients such that
`|F_i - Σ_{n=1}^{N} c_{i,n}| ≤ B_N` for all `i` and `N ≥ 1`, with `B_N → 0`. If
`c_{i,n} → a_n` for every fixed `n`, then `F_i` converges, and its limit `L` satisfies
`|L - Σ_{n=1}^{N} a_n| ≤ B_N` (`anisoBS_limit_core`). Only finitely many coefficients enter each
estimate, so no infinite sum is exchanged with the limit.

Applied to the finite-graph boundary series this is the thermodynamic passage (§6) of the
upstream result BS (`anisoBS_limit_of_coeff_tendsto`).
-/

open Filter Topology

namespace Ising3D

/-- **Uniform approximation and termwise convergence give convergence.** If
`|F_i - Σ_{n=1}^{N} c_{i,n}| ≤ B_N` for all `i` and `N ≥ 1`, `B_N → 0`, and `c_{i,n} → a_n`
along a nontrivial filter for every `n`, then `F_i → L` for some `L` with
`|L - Σ_{n=1}^{N} a_n| ≤ B_N` for all `N ≥ 1`. -/
theorem anisoBS_limit_core {ι : Type*} (l : Filter ι) [l.NeBot] (F : ι → ℝ) (c : ι → ℕ → ℝ)
    (a : ℕ → ℝ) (B : ℕ → ℝ) (hB : Tendsto B atTop (𝓝 0))
    (hF : ∀ i N, 1 ≤ N → |F i - ∑ n ∈ Finset.Icc 1 N, c i n| ≤ B N)
    (ha : ∀ n, Tendsto (fun i ↦ c i n) l (𝓝 (a n))) :
    ∃ L : ℝ, Tendsto F l (𝓝 L) ∧
      ∀ N : ℕ, 1 ≤ N → |L - ∑ n ∈ Finset.Icc 1 N, a n| ≤ B N := by
  set s : ℕ → ℝ := fun N ↦ ∑ n ∈ Finset.Icc 1 N, a n with hs
  have hS : ∀ N, Tendsto (fun i ↦ ∑ n ∈ Finset.Icc 1 N, c i n) l (𝓝 (s N)) := fun N ↦
    tendsto_finsetSum _ fun n _ ↦ ha n
  -- the partial sums of the limits differ by at most `B N + B M`
  have h1 : ∀ N M, 1 ≤ N → 1 ≤ M → |s N - s M| ≤ B N + B M := by
    intro N M hN hM
    refine le_of_tendsto' ((hS N).sub (hS M)).abs fun i ↦ ?_
    have e : ∑ n ∈ Finset.Icc 1 N, c i n - ∑ n ∈ Finset.Icc 1 M, c i n =
        (F i - ∑ n ∈ Finset.Icc 1 M, c i n) - (F i - ∑ n ∈ Finset.Icc 1 N, c i n) := by ring
    rw [e]
    exact (abs_sub _ _).trans (by linarith [hF i N hN, hF i M hM])
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, 1 ≤ N0 ∧ ∀ n, N0 ≤ n → B n < ε := by
    intro ε hε
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hB.eventually (gt_mem_nhds hε))
    exact ⟨max N0 1, le_max_right _ _, fun n hn ↦ hN0 n ((le_max_left _ _).trans hn)⟩
  have hcs : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N0, hN01, hN0⟩ := hsmall (ε / 2) (half_pos hε)
    refine ⟨N0, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    linarith [h1 m n (hN01.trans hm) (hN01.trans hn), hN0 m hm, hN0 n hn]
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  have h2 : ∀ N, 1 ≤ N → |L - s N| ≤ B N := by
    intro N hN
    have hlim : Tendsto (fun M ↦ B M + B N) atTop (𝓝 (B N)) := by
      simpa using hB.add_const (B N)
    refine le_of_tendsto_of_tendsto (hL.sub_const (s N)).abs hlim ?_
    filter_upwards [eventually_ge_atTop 1] with M hM
    exact h1 M N hM hN
  refine ⟨L, ?_, h2⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N, hN1, hN⟩ := hsmall (ε / 3) (by positivity)
  have hBN := hN N le_rfl
  have hev := (hS N).eventually (Metric.ball_mem_nhds (s N) (show (0 : ℝ) < ε / 3 by positivity))
  filter_upwards [hev] with i hi
  rw [Real.dist_eq] at hi
  rw [Real.dist_eq]
  have e : F i - L = (F i - ∑ n ∈ Finset.Icc 1 N, c i n) +
      (∑ n ∈ Finset.Icc 1 N, c i n - s N) - (L - s N) := by ring
  rw [e]
  have h3 := abs_sub (F i - ∑ n ∈ Finset.Icc 1 N, c i n +
    (∑ n ∈ Finset.Icc 1 N, c i n - s N)) (L - s N)
  have h4 := abs_add_le (F i - ∑ n ∈ Finset.Icc 1 N, c i n)
    (∑ n ∈ Finset.Icc 1 N, c i n - s N)
  linarith [hF i N hN1, h2 N hN1]

/-- **Stage A6 (BS §6, thermodynamic passage under coefficient convergence).** For any family
of nonempty finite graphs with nonnegative couplings, indexed along a nontrivial filter, whose
normalised log-coefficients converge for every fixed `n`, the normalised boundary values converge
and the limit `L` satisfies `|L - Σ_{n=1}^{N} a_n| ≤ (H_N + log 2)/N` for all `N ≥ 1`.  (The
graphs are given as edge sets on `Fin (v i)`.) -/
theorem anisoBS_limit_of_coeff_tendsto {ι : Type*} (l : Filter ι) [l.NeBot] (v : ι → ℕ)
    (hv : ∀ i, 1 ≤ v i) (E : ∀ i, Finset (Sym2 (Fin (v i)))) (J : ∀ i, Sym2 (Fin (v i)) → ℝ)
    (hJ : ∀ i, ∀ e ∈ E i, 0 ≤ J i e) (a : ℕ → ℝ)
    (ha : ∀ n, Tendsto (fun i ↦ anisoBS_graphLogCoeff (E i) (J i) n / (v i : ℝ)) l (𝓝 (a n))) :
    ∃ L : ℝ, Tendsto (fun i ↦ Real.log ((anisoBS_graphPoly (E i) (J i)).eval 1) / (v i : ℝ)) l
        (𝓝 L) ∧
      ∀ N : ℕ, 1 ≤ N →
        |L - ∑ n ∈ Finset.Icc 1 N, a n| ≤
          ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N := by
  refine anisoBS_limit_core l _ (fun i n ↦ anisoBS_graphLogCoeff (E i) (J i) n / (v i : ℝ)) a
    _ boundarySeries_tendsto_bound (fun i N hN ↦ ?_) ha
  have : Nonempty (Fin (v i)) := ⟨⟨0, hv i⟩⟩
  have h := anisoBS_graph_boundary_error (E i) (J i) (hJ i) N hN
  rwa [Fintype.card_fin] at h

end Ising3D
