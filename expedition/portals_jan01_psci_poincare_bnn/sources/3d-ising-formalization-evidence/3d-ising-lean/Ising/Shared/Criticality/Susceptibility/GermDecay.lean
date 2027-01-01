import Ising.Shared.Lattice.Series.ZeroFreeDisc
import Ising.Shared.Criticality.Susceptibility.GermDegree

/-!
# Decay of the source ratios on the disc `|v| ≤ 1/10`

For every finite bond set `G` of `ℤ³`, every site `x` and every complex `v` with `|v| ≤ 1/10`,

`|W_G^{0x}(v) / W_G^∅(v)| ≤ (10 |v|)^{|x|₁}`.

Proof: `W_G^{0x}(v) = v^{|x|₁} R(v)` with a polynomial `R` (minimal degree,
`suscGerm_norm_le_card`); the quotient `R / W_G^∅` is holomorphic on the disc and continuous on
its closure (`sourceSum_empty_ne_zero`), and on the circle `|v| = 1/10` its modulus is
`10^{|x|₁} |W^{0x}/W^∅| ≤ 10^{|x|₁}` by `sourceSum_two_point_bound`; the maximum modulus
principle gives the bound inside. The source set of the pair `(0, x)` is written
`symmDiff {0} {x}`, which is `{0, x}` for `x ≠ 0` and `∅` for `x = 0` (so that the ratio is `1`
at `x = 0`).
-/

namespace Ising3D

/-- For `x ≠ 0` the symmetric difference of `{0}` and `{x}` is the pair `{0, x}`. -/
theorem suscGerm_symmDiff_of_ne {x : Site} (hx : x ≠ 0) :
    symmDiff ({0} : Finset Site) {x} = {0, x} := by
  ext y
  simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp [h]
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, Ne.symm hx⟩
    · exact Or.inr ⟨rfl, hx⟩

/-- For `|v| ≤ 1/10` the two-point source sum is dominated by the even-subgraph sum, on every
finite bond set. -/
theorem suscGerm_norm_sourceSum_pair_le (G : Finset Bond) (x y : Site) (hxy : x ≠ y) (v : ℂ)
    (hv : ‖v‖ ≤ 1 / 10) : ‖sourceSum G {x, y} v‖ ≤ ‖sourceSum G ∅ v‖ := by
  have ha : 0 ≤ ‖v‖ := norm_nonneg v
  have h1a : 0 < 1 - ‖v‖ := by linarith
  have hq : (1 - ‖v‖) * (1 - ‖v‖)⁻¹ = 1 := mul_inv_cancel₀ h1a.ne'
  have hq1 : 1 ≤ (1 - ‖v‖)⁻¹ := (one_le_inv₀ h1a).mpr (by linarith)
  have hq6 : (1 - ‖v‖)⁻¹ ^ 6 ≤ 2 := by
    rw [inv_pow]
    have h9 : (9 / 10 : ℝ) ^ 6 ≤ (1 - ‖v‖) ^ 6 := pow_le_pow_left₀ (by norm_num) (by linarith) 6
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num at h9 ⊢; linarith)
  have h := (sourceSum_two_point_bound v _ hq hq1 hq6 G.card G rfl).2 x y hxy
  have hd : (1 - ‖v‖)⁻¹ ^ bondDegree G x ≤ (1 - ‖v‖)⁻¹ ^ 6 :=
    pow_le_pow_right₀ hq1 (bondDegree_le_six G x)
  have hw := norm_nonneg (sourceSum G ∅ v)
  nlinarith

/-- The two-point source sum vanishes to order `|x|₁` at `v = 0`: it is `v^{|x|₁}` times a
polynomial. -/
theorem suscGerm_sourceSum_eq_pow_mul (G : Finset Bond) (x : Site) (hx : x ≠ 0) (v : ℂ) :
    sourceSum G {0, x} v = v ^ suscGermNorm x *
      ∑ E ∈ G.powerset.filter (fun E ↦ oddSites E = {0, x}),
        v ^ (E.card - suscGermNorm x) := by
  rw [sourceSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  rw [← pow_add, Nat.add_sub_cancel' (suscGerm_norm_le_card E x hx (Finset.mem_filter.mp hE).2)]

/-- **Decay of the source ratios.** For `|v| ≤ 1/10`,
`|W_G^{0x}(v) / W_G^∅(v)| ≤ (10 |v|)^{|x|₁}`. -/
theorem suscGerm_norm_ratio_le (G : Finset Bond) (x : Site) (v : ℂ) (hv : ‖v‖ ≤ 1 / 10) :
    ‖sourceSum G (symmDiff {0} {x}) v / sourceSum G ∅ v‖ ≤ (10 * ‖v‖) ^ suscGermNorm x := by
  by_cases hx : x = 0
  · subst hx
    rw [symmDiff_self, Finset.bot_eq_empty, div_self (sourceSum_empty_ne_zero G v hv),
      suscGerm_norm_zero]
    simp
  rw [suscGerm_symmDiff_of_ne hx]
  set m := suscGermNorm x
  set R : ℂ → ℂ := fun z ↦ ∑ E ∈ G.powerset.filter (fun E ↦ oddSites E = {0, x}),
    z ^ (E.card - m) with hR
  have hsplit : ∀ z : ℂ, sourceSum G {0, x} z = z ^ m * R z := fun z ↦
    suscGerm_sourceSum_eq_pow_mul G x hx z
  have hRdiff : Differentiable ℂ R := by
    rw [hR]
    fun_prop
  have hWdiff : Differentiable ℂ (sourceSum G ∅) := by
    unfold sourceSum
    fun_prop
  have hne : ∀ z ∈ Metric.closedBall (0 : ℂ) (1 / 10), sourceSum G ∅ z ≠ 0 := fun z hz ↦
    sourceSum_empty_ne_zero G z (by simpa using hz)
  have hr : (1 / 10 : ℝ) ≠ 0 := by norm_num
  have hmax : ‖R v / sourceSum G ∅ v‖ ≤ 10 ^ m := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (f := fun z ↦ R z / sourceSum G ∅ z) (U := Metric.ball (0 : ℂ) (1 / 10)) (z := v)
      Metric.isBounded_ball ⟨?_, ?_⟩ ?_ ?_
    · exact hRdiff.differentiableOn.div hWdiff.differentiableOn
        fun z hz ↦ hne z (Metric.ball_subset_closedBall hz)
    · rw [closure_ball (0 : ℂ) hr]
      exact hRdiff.continuous.continuousOn.div hWdiff.continuous.continuousOn hne
    · intro z hz
      rw [frontier_ball (0 : ℂ) hr, mem_sphere_zero_iff_norm] at hz
      have h1 := suscGerm_norm_sourceSum_pair_le G 0 x (Ne.symm hx) z hz.le
      rw [hsplit z, norm_mul, norm_pow, hz] at h1
      have hW := norm_pos_iff.mpr (hne z (by simp [hz]))
      rw [norm_div, div_le_iff₀ hW]
      have h10 : (10 : ℝ) ^ m * (1 / 10) ^ m = 1 := by
        rw [← mul_pow]
        norm_num
      calc ‖R z‖ = 10 ^ m * ((1 / 10) ^ m * ‖R z‖) := by rw [← mul_assoc, h10, one_mul]
        _ ≤ 10 ^ m * ‖sourceSum G ∅ z‖ := by gcongr
    · rw [closure_ball (0 : ℂ) hr]
      simpa using hv
  rw [hsplit v, mul_div_assoc, norm_mul, norm_pow, mul_comm (10 : ℝ), mul_pow]
  exact mul_le_mul_of_nonneg_left hmax (pow_nonneg (norm_nonneg v) m)

end Ising3D
