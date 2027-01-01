import Ising.Shared.Analyticity.Pressure.LimitVitali

/-!
# Montel on a disc with convergence of the Taylor coefficients, and limits of integers

A variant of `ottLimit_exists_subseq_tendsto` that also exposes the convergence of the Taylor
coefficients along the subsequence, and the remark that a convergent sequence of integers (in
`ℂ`) has an integer limit. Together: if the Taylor coefficients at `0` of a uniformly bounded
sequence of holomorphic functions on a disc are integers, some subsequence converges pointwise
on the disc to the sum of a power series with integer coefficients.
-/

open Filter Topology

namespace Ising3D

/-- **Montel on a disc, with coefficients.** A sequence of functions holomorphic on the open disc
`|z| < ε` and bounded there by one constant `M` has a subsequence whose Taylor coefficients at
`0` converge, `c_k(g_{φ n}) → a k`, and which converges at every point of the disc to the sum of
the power series `Σ a_k z^k`; moreover `|a_k| · ε^k ≤ M`. -/
theorem suscGerm_exists_subseq_tendsto {ε M : ℝ} (hε : 0 < ε) (g : ℕ → ℂ → ℂ)
    (hdiff : ∀ n, DifferentiableOn ℂ (g n) (Metric.ball 0 ε))
    (hbound : ∀ n, ∀ z ∈ Metric.ball (0 : ℂ) ε, ‖g n z‖ ≤ M) :
    ∃ (a : ℕ → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ k, ‖a k‖ * ε ^ k ≤ M) ∧
      (∀ k, Tendsto (fun n ↦ ottLimitTaylorCoeff (g (φ n)) k) atTop (𝓝 (a k))) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) ε, Summable (fun k ↦ a k * z ^ k) ∧
        Tendsto (fun n ↦ g (φ n) z) atTop (𝓝 (∑' k, a k * z ^ k)) := by
  set c : ℕ → ℕ → ℂ := fun n k ↦ ottLimitTaylorCoeff (g n) k with hcdef
  have hc : ∀ n k, ‖c n k‖ * ε ^ k ≤ M := fun n k ↦
    ottLimit_norm_taylorCoeff_mul_pow_le hε (hdiff n) (hbound n) k
  -- Tychonoff: the coefficient sequences live in a compact product of discs
  set S : Set (ℕ → ℂ) := Set.pi Set.univ fun k ↦ Metric.closedBall (0 : ℂ) (M / ε ^ k) with hS
  have hScomp : IsCompact S := isCompact_univ_pi fun k ↦ isCompact_closedBall 0 _
  have hmemS : ∀ b : ℕ → ℂ, b ∈ S ↔ ∀ k, ‖b k‖ * ε ^ k ≤ M := by
    intro b
    simp only [hS, Set.mem_univ_pi, mem_closedBall_zero_iff]
    exact forall_congr' fun k ↦ (le_div_iff₀ (pow_pos hε k))
  obtain ⟨a, haS, φ, hφ, hlim⟩ := hScomp.tendsto_subseq fun n ↦ (hmemS (c n)).2 (hc n)
  have ha : ∀ k, ‖a k‖ * ε ^ k ≤ M := (hmemS a).1 haS
  have hlimk : ∀ k, Tendsto (fun n ↦ c (φ n) k) atTop (𝓝 (a k)) := fun k ↦
    tendsto_pi_nhds.1 hlim k
  refine ⟨a, φ, hφ, ha, hlimk, fun z hz ↦ ?_⟩
  have hz' : ‖z‖ < ε := by simpa using hz
  set θ : ℝ := ‖z‖ / ε with hθ
  have hθ0 : 0 ≤ θ := div_nonneg (norm_nonneg z) hε.le
  have hθ1 : θ < 1 := (div_lt_one hε).2 hz'
  have hsumb : Summable fun k : ℕ ↦ M * θ ^ k :=
    (summable_geometric_of_lt_one hθ0 hθ1).mul_left M
  -- the domination shared by all coefficient sequences in `S`
  have key : ∀ b : ℕ → ℂ, (∀ k, ‖b k‖ * ε ^ k ≤ M) → ∀ k, ‖b k * z ^ k‖ ≤ M * θ ^ k := by
    intro b hb k
    have hεk : (0 : ℝ) < ε ^ k := pow_pos hε k
    rw [norm_mul, norm_pow, hθ, div_pow]
    calc ‖b k‖ * ‖z‖ ^ k = ‖b k‖ * ε ^ k * (‖z‖ ^ k / ε ^ k) := by field_simp
      _ ≤ M * (‖z‖ ^ k / ε ^ k) :=
        mul_le_mul_of_nonneg_right (hb k) (div_nonneg (pow_nonneg (norm_nonneg z) k) hεk.le)
  refine ⟨Summable.of_norm_bounded hsumb (key a ha), ?_⟩
  -- Tannery
  have hT := tendsto_tsum_of_dominated_convergence (f := fun n k ↦ c (φ n) k * z ^ k)
    (g := fun k ↦ a k * z ^ k) hsumb (fun k ↦ (hlimk k).mul_const (z ^ k))
    (Eventually.of_forall fun n ↦ key (c (φ n)) (hc (φ n)))
  refine hT.congr fun n ↦ ?_
  exact (ottLimit_hasSum_taylorCoeff (hdiff (φ n)) hz).tsum_eq

/-- A convergent sequence of integers (in `ℂ`) has an integer limit. -/
theorem suscGerm_int_of_tendsto {u : ℕ → ℂ} {a : ℂ} (hu : ∀ n, ∃ m : ℤ, u n = m)
    (h : Tendsto u atTop (𝓝 a)) : ∃ m : ℤ, a = m := by
  choose m hm using hu
  have hcau := h.cauchySeq
  rw [Metric.cauchySeq_iff] at hcau
  obtain ⟨N, hN⟩ := hcau 1 one_pos
  have hconst : ∀ n ≥ N, u n = m N := by
    intro n hn
    have h1 := hN n hn N le_rfl
    rw [hm n, hm N, dist_eq_norm, ← Int.cast_sub, Complex.norm_intCast] at h1
    have h2 : |m n - m N| < 1 := by exact_mod_cast h1
    have h3 : m n = m N := by
      have := Int.abs_lt_one_iff.1 h2
      omega
    rw [hm n, h3]
  refine ⟨m N, tendsto_nhds_unique h ?_⟩
  exact tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop N] with n hn using (hconst n hn).symm)

end Ising3D
