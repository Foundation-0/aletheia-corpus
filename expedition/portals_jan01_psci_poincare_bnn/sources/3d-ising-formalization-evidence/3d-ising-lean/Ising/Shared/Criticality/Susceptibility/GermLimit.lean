import Ising.Shared.Criticality.Susceptibility.Definitions
import Ising.Shared.Criticality.Susceptibility.GermSource
import Ising.Shared.Criticality.Susceptibility.GermDecay
import Ising.Shared.Lattice.Graphs.TwoPointMonotone
import Ising.Shared.Lattice.Graphs.CodeSums

/-!
# The fixed-origin cube sums and their thermodynamic limit at small coupling

`suscGermCubeFn n v = Σ_{x ∈ cube n} W^{0x}_{bonds (cube n)}(v) / W^∅_{bonds (cube n)}(v)` is the
finite-volume susceptibility seen from the origin, as a function of the complex variable
`v = tanh β`. This file proves:

* it is holomorphic on `|v| < 1/10` and bounded by `27` on `|v| ≤ 1/20`, uniformly in `n`
  (`suscGerm_cubeFn_differentiableOn`, `suscGerm_norm_cubeFn_le`);
* for real `β ≥ 0` with `tanh β < 1/10`, the two-point function decays like
  `(10 tanh β)^{|x|₁}`, is summable (`suscGerm_summable_twoPoint`), and the cube sums at
  `v = tanh β` converge to the susceptibility (`suscGerm_tendsto_cubeFn`): dominated convergence
  in `x`, the convergence of each term being the existence of the thermodynamic limit of
  ferromagnetic correlations (`tendsto_twoPoint_of_sandwich`, i.e. GKS monotonicity).
-/

open Filter Topology

namespace Ising3D

/-- The fixed-origin cube sum `Σ_{x ∈ cube n} W^{0x}(v) / W^∅(v)` on the bonds of `cube n`. -/
noncomputable def suscGermCubeFn (n : ℕ) (v : ℂ) : ℂ :=
  ∑ x ∈ cube n, sourceSum (bonds (cube n)) (symmDiff {0} {x}) v / sourceSum (bonds (cube n)) ∅ v

/-- `tanh` is non-negative on `[0, ∞)`. -/
theorem suscGerm_tanh_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.2 hβ) (Real.cosh_pos β).le

/-- The origin lies in every centred cube. -/
theorem suscGerm_zero_mem_cube (n : ℕ) : (0 : Site) ∈ cube n :=
  mem_cube_iff_abs_le.2 fun d ↦ by simp

/-- The pair product `σ_0 σ_x` is the spin product over `symmDiff {0} {x}`. -/
theorem suscGerm_spin_pair_eq (S : Finset Site) (x : Site) :
    spin S 0 * spin S x = ∏ y ∈ symmDiff ({0} : Finset Site) {x}, spin S y := by
  rw [← prod_spin_mul_prod_spin, Finset.prod_singleton, Finset.prod_singleton]

/-- For `x` in the cube, the source set of the pair `(0, x)` lies in the cube. -/
theorem suscGerm_symmDiff_subset_cube {n : ℕ} {x : Site} (hx : x ∈ cube n) :
    symmDiff ({0} : Finset Site) {x} ⊆ cube n := by
  intro y hy
  rw [Finset.mem_symmDiff] at hy
  rcases hy with ⟨h, -⟩ | ⟨h, -⟩
  · rw [Finset.mem_singleton.1 h]
    exact suscGerm_zero_mem_cube n
  · rw [Finset.mem_singleton.1 h]
    exact hx

/-- The finite-volume two-point function on a cube as a ratio of source sums. -/
theorem suscGerm_gibbs_pair_eq (n : ℕ) (x : Site) (hx : x ∈ cube n) (β : ℝ) :
    ((gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x) : ℝ) : ℂ) =
      sourceSum (bonds (cube n)) (symmDiff {0} {x}) (Real.tanh β : ℂ) /
        sourceSum (bonds (cube n)) ∅ (Real.tanh β : ℂ) := by
  have h : (fun S : Finset Site ↦ spin S 0 * spin S x) =
      fun S ↦ ∏ y ∈ symmDiff ({0} : Finset Site) {x}, spin S y :=
    funext fun S ↦ suscGerm_spin_pair_eq S x
  rw [h]
  exact suscGerm_gibbs_eq_sourceSum _ _ (suscGerm_symmDiff_subset_cube hx) β

/-- At a real point `v = tanh β`, the cube sum is the sum of the finite-volume two-point
functions `⟨σ_0 σ_x⟩_{cube n, β}` over `x ∈ cube n`. -/
theorem suscGerm_cubeFn_ofReal (n : ℕ) (β : ℝ) :
    suscGermCubeFn n (Real.tanh β : ℂ) =
      ((∑ x ∈ cube n, gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x) : ℝ) : ℂ) := by
  rw [suscGermCubeFn, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun x hx ↦ (suscGerm_gibbs_pair_eq n x hx β).symm

/-- Finite-volume decay: for `β ≥ 0` with `tanh β ≤ 1/10` and `x` in the cube,
`|⟨σ_0 σ_x⟩_{cube n, β}| ≤ (10 tanh β)^{|x|₁}`. -/
theorem suscGerm_abs_gibbs_pair_le {β : ℝ} (hβ : 0 ≤ β) (hv : Real.tanh β ≤ 1 / 10) (n : ℕ)
    (x : Site) (hx : x ∈ cube n) :
    |gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x)| ≤
      (10 * Real.tanh β) ^ suscGermNorm x := by
  have hnorm : ‖(Real.tanh β : ℂ)‖ = Real.tanh β := by
    rw [Complex.norm_real, Real.norm_of_nonneg (suscGerm_tanh_nonneg hβ)]
  have h := suscGerm_norm_ratio_le (bonds (cube n)) x (Real.tanh β : ℂ) (by rw [hnorm]; exact hv)
  rw [← suscGerm_gibbs_pair_eq n x hx β, Complex.norm_real, Real.norm_eq_abs, hnorm] at h
  exact h

/-- The finite-volume two-point functions on the cubes converge to the two-point function. -/
theorem suscGerm_tendsto_gibbs_pair (β : ℝ) (hβ : 0 ≤ β) (x : Site) :
    Tendsto (fun n : ℕ ↦ gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x)) atTop
      (𝓝 (twoPoint β x)) :=
  tendsto_twoPoint_of_sandwich β hβ x cube 0 (fun _ ↦ subset_rfl) (fun _ ↦ subset_rfl)

/-- Every site lies in all large cubes. -/
theorem suscGerm_eventually_mem_cube (x : Site) : ∀ᶠ n : ℕ in atTop, x ∈ cube n := by
  obtain ⟨n₀, hn₀⟩ := exists_subset_cube {x}
  filter_upwards [eventually_ge_atTop n₀] with n hn
  exact cube_subset_cube hn (hn₀ (Finset.mem_singleton_self x))

/-- Decay of the two-point function at small coupling: for `β ≥ 0` with `tanh β ≤ 1/10`,
`⟨σ_0 σ_x⟩_β ≤ (10 tanh β)^{|x|₁}`. -/
theorem suscGerm_twoPoint_le {β : ℝ} (hβ : 0 ≤ β) (hv : Real.tanh β ≤ 1 / 10) (x : Site) :
    twoPoint β x ≤ (10 * Real.tanh β) ^ suscGermNorm x := by
  refine le_of_tendsto (suscGerm_tendsto_gibbs_pair β hβ x) ?_
  filter_upwards [suscGerm_eventually_mem_cube x] with n hn
  exact (le_abs_self _).trans (suscGerm_abs_gibbs_pair_le hβ hv n x hn)

/-- Geometric sums over a cube: `Σ_{x ∈ cube n} θ^{|x|₁} ≤ ((1 + θ) / (1 - θ))³`. -/
theorem suscGerm_sum_cube_pow_le (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) (n : ℕ) :
    ∑ x ∈ cube n, θ ^ suscGermNorm x ≤ ((1 + θ) / (1 - θ)) ^ 3 := by
  have hprod : ∀ x : Site, θ ^ suscGermNorm x = ∏ d : Fin 3, θ ^ (x d).natAbs := fun x ↦ by
    rw [suscGermNorm, Finset.prod_pow_eq_pow_sum]
  simp_rw [hprod]
  rw [cube, ← Finset.prod_univ_sum (fun _ : Fin 3 ↦ Finset.Icc (-(n : ℤ)) n)
    (fun _ j ↦ θ ^ j.natAbs), Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ pow_nonneg h0 _)
    (sum_pow_natAbs_le θ h0 h1 _) 3

/-- `x ↦ θ^{|x|₁}` is summable over `ℤ³` for `0 ≤ θ < 1`. -/
theorem suscGerm_summable_pow (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) :
    Summable fun x : Site ↦ θ ^ suscGermNorm x := by
  refine summable_of_sum_le (c := ((1 + θ) / (1 - θ)) ^ 3) (fun x ↦ pow_nonneg h0 _) fun u ↦ ?_
  obtain ⟨n, hn⟩ := exists_subset_cube u
  exact (Finset.sum_le_sum_of_subset_of_nonneg hn fun _ _ _ ↦ pow_nonneg h0 _).trans
    (suscGerm_sum_cube_pow_le θ h0 h1 n)

/-- **Finite susceptibility at small coupling.** For `β ≥ 0` with `tanh β < 1/10` the two-point
function is summable. -/
theorem suscGerm_summable_twoPoint {β : ℝ} (hβ : 0 ≤ β) (hv : Real.tanh β < 1 / 10) :
    Summable (twoPoint β) := by
  have ht0 := suscGerm_tanh_nonneg hβ
  exact Summable.of_nonneg_of_le (fun x ↦ twoPoint_nonneg β hβ x)
    (fun x ↦ suscGerm_twoPoint_le hβ hv.le x)
    (suscGerm_summable_pow (10 * Real.tanh β) (by positivity) (by linarith))

/-- For `β ≥ 0` with `tanh β < 1/10`, the sums over the cube of the finite-volume two-point
functions converge to the susceptibility. -/
theorem suscGerm_tendsto_cubeSum {β : ℝ} (hβ : 0 ≤ β) (hv : Real.tanh β < 1 / 10) :
    Tendsto (fun n : ℕ ↦
      ∑ x ∈ cube n, gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x)) atTop
      (𝓝 (susceptibility β)) := by
  have ht0 := suscGerm_tanh_nonneg hβ
  have hθ0 : 0 ≤ 10 * Real.tanh β := by positivity
  have hab : ∀ x : Site, Tendsto (fun n : ℕ ↦ if x ∈ cube n then
      gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x) else 0) atTop
      (𝓝 (twoPoint β x)) := by
    intro x
    refine (suscGerm_tendsto_gibbs_pair β hβ x).congr' ?_
    filter_upwards [suscGerm_eventually_mem_cube x] with n hn
    simp only [hn, ↓reduceIte]
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ x : Site, ‖(if x ∈ cube n then
      gibbs (cube n) (fun _ ↦ β) 0 (fun S ↦ spin S 0 * spin S x) else 0 : ℝ)‖ ≤
      (10 * Real.tanh β) ^ suscGermNorm x := by
    refine Eventually.of_forall fun n x ↦ ?_
    split_ifs with hx
    · rw [Real.norm_eq_abs]
      exact suscGerm_abs_gibbs_pair_le hβ hv.le n x hx
    · rw [norm_zero]
      exact pow_nonneg hθ0 _
  have hT := tendsto_tsum_of_dominated_convergence
    (suscGerm_summable_pow (10 * Real.tanh β) hθ0 (by linarith)) hab hbound
  rw [susceptibility]
  refine hT.congr fun n ↦ ?_
  rw [tsum_eq_sum (s := cube n) fun x hx ↦ by simp only [hx, ↓reduceIte]]
  exact Finset.sum_congr rfl fun x hx ↦ by simp only [hx, ↓reduceIte]

/-- For `β ≥ 0` with `tanh β < 1/10`, the cube sums at `v = tanh β` converge to the
susceptibility. -/
theorem suscGerm_tendsto_cubeFn {β : ℝ} (hβ : 0 ≤ β) (hv : Real.tanh β < 1 / 10) :
    Tendsto (fun n ↦ suscGermCubeFn n (Real.tanh β : ℂ)) atTop
      (𝓝 ((susceptibility β : ℝ) : ℂ)) := by
  simp_rw [suscGerm_cubeFn_ofReal]
  exact (Complex.continuous_ofReal.tendsto _).comp (suscGerm_tendsto_cubeSum hβ hv)

/-- The source sums are polynomial functions, hence entire. -/
theorem suscGerm_differentiable_sourceSum (G : Finset Bond) (A : Finset Site) :
    Differentiable ℂ (sourceSum G A) := by
  unfold sourceSum
  fun_prop

/-- The cube sums are holomorphic on the disc `|v| < 1/10`. -/
theorem suscGerm_cubeFn_differentiableOn (n : ℕ) :
    DifferentiableOn ℂ (suscGermCubeFn n) (Metric.ball 0 (1 / 10)) := by
  unfold suscGermCubeFn
  refine DifferentiableOn.fun_sum fun x _ ↦ ?_
  exact (suscGerm_differentiable_sourceSum _ _).differentiableOn.div
    (suscGerm_differentiable_sourceSum _ _).differentiableOn
    fun v hv ↦ sourceSum_empty_ne_zero _ v (by
      rw [mem_ball_zero_iff] at hv
      exact hv.le)

/-- The cube sums are bounded by `27` on the disc `|v| ≤ 1/20`, uniformly in the cube. -/
theorem suscGerm_norm_cubeFn_le (n : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1 / 20) :
    ‖suscGermCubeFn n z‖ ≤ 27 := by
  have h10 : ‖z‖ ≤ 1 / 10 := by linarith
  calc ‖suscGermCubeFn n z‖
      ≤ ∑ x ∈ cube n, ‖sourceSum (bonds (cube n)) (symmDiff {0} {x}) z /
          sourceSum (bonds (cube n)) ∅ z‖ := norm_sum_le _ _
    _ ≤ ∑ x ∈ cube n, (1 / 2 : ℝ) ^ suscGermNorm x :=
        Finset.sum_le_sum fun x _ ↦ (suscGerm_norm_ratio_le _ x z h10).trans
          (pow_le_pow_left₀ (by positivity) (by linarith) _)
    _ ≤ ((1 + 1 / 2) / (1 - 1 / 2)) ^ 3 :=
        suscGerm_sum_cube_pow_le _ (by norm_num) (by norm_num) n
    _ = 27 := by norm_num

end Ising3D
