import Ising.Shared.HighField.Virial.Definitions

/-!
# The scalar block equation: the analytic inverse of the density (stage K5)

For `K ≥ 0` the physical density `ρ(z) = z F_K'(z) = Σ_n n b_n zⁿ` (`blockEq_density`) has
`b₁ = a` and `|n b_n| ≤ 1`.  On the closed disc `|z| ≤ r = a/16` the remainder
`φ(z) = ρ(z) - a z = Σ_{n ≥ 2} n b_n zⁿ` is Lipschitz with constant
`Σ_{n ≥ 2} n r^{n-1} ≤ 2r/(1 - 2r) ≤ a/7` (`blockEq_inv_lipschitz`).  Hence

* `ρ` is injective on the closed disc (`blockEq_density_injOn`), `|ρ(z) - a z| ≤ (a/7)|z|`
  and `|F_K'(z) - a| ≤ a/7` there;
* for `|s| < R_K = a²/32` the map `z ↦ (s - φ(z))/a` is a `1/7`-contraction of the closed disc
  into the open disc, so `ρ(z) = s` has a solution `ζ(s)` with `|ζ(s)| < a/16`
  (`blockEq_inv_exists`, `blockEq_zeta`, `blockEq_zeta_spec`) — a contraction argument, no
  Rouché theorem is needed;
* `ζ` is Lipschitz, `ρ'` does not vanish on the open disc, so `ζ` is holomorphic on
  `|s| < R_K` by the inverse function rule (`blockEq_zeta_differentiableOn`).

Stage 5 of the catalog skeleton is `blockRed_density_inverse`.
-/

open Filter Topology Metric
open scoped NNReal

namespace Ising3D

noncomputable section

open Classical

/-- The physical density `ρ(z) = z F_K'(z)`. -/
def blockEq_density (K : ℝ) (z : ℂ) : ℂ := z * deriv (hfScalar K) z

/-- `ρ(0) = 0`. -/
theorem blockEq_density_zero (K : ℝ) : blockEq_density K 0 = 0 := by
  simp [blockEq_density]

/-- `|z^{n+1} - w^{n+1}| ≤ (n+1) r^n |z - w|` for `|z|, |w| ≤ r`. -/
theorem blockEq_inv_norm_pow_sub_pow_le {z w : ℂ} {r : ℝ} (hz : ‖z‖ ≤ r) (hw : ‖w‖ ≤ r)
    (n : ℕ) : ‖z ^ (n + 1) - w ^ (n + 1)‖ ≤ ((n : ℝ) + 1) * r ^ n * ‖z - w‖ := by
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  induction n with
  | zero => simp
  | succ n ih =>
    have e : z ^ (n + 1 + 1) - w ^ (n + 1 + 1) =
        z * (z ^ (n + 1) - w ^ (n + 1)) + (z - w) * w ^ (n + 1) := by ring
    rw [e]
    calc ‖z * (z ^ (n + 1) - w ^ (n + 1)) + (z - w) * w ^ (n + 1)‖
        ≤ ‖z‖ * ‖z ^ (n + 1) - w ^ (n + 1)‖ + ‖z - w‖ * ‖w‖ ^ (n + 1) := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_pow]
      _ ≤ r * (((n : ℝ) + 1) * r ^ n * ‖z - w‖) + ‖z - w‖ * r ^ (n + 1) := by
          gcongr
      _ = (((n + 1 : ℕ) : ℝ) + 1) * r ^ (n + 1) * ‖z - w‖ := by
          push_cast
          ring

/-- `|n b_n(K)| ≤ 1` in complex form. -/
theorem blockEq_inv_norm_coeff_le {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    ‖(n : ℂ) * (mayerCoeff n K : ℂ)‖ ≤ 1 := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  exact hfScalar_abs_natCast_mul_mayerCoeff_le hK n

/-- The remainder of the density beyond its linear term: for `|z| < 1`,
`ρ(z) - a z = Σ_{n ≥ 2} n b_n zⁿ`. -/
theorem blockEq_inv_hasSum_tail {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (((n + 2 : ℕ) : ℂ) * (mayerCoeff (n + 2) K : ℂ)) * z ^ (n + 2))
      (blockEq_density K z - (blockRed_act K : ℂ) * z) := by
  have hsum : Summable fun n : ℕ ↦ ((n : ℂ) * (mayerCoeff n K : ℂ)) * z ^ n := by
    refine Summable.of_norm_bounded (g := fun n ↦ ‖z‖ ^ n)
      (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (by positivity) (blockEq_inv_norm_coeff_le hK n)
  have h := hsum.hasSum
  rw [← hfScalar_mul_deriv hK hz] at h
  have h2 := (hasSum_nat_add_iff' 2).2 h
  convert h2 using 1
  simp [Finset.sum_range_succ, blockEq_density, blockEq_mayerCoeff_one]

/-- **The Lipschitz estimate.** On the closed disc `|z| ≤ a/16` the remainder `ρ(z) - a z` is
Lipschitz with constant `a/7`. -/
theorem blockEq_inv_lipschitz {K : ℝ} (hK : 0 ≤ K) {z w : ℂ}
    (hz : ‖z‖ ≤ blockRed_act K / 16) (hw : ‖w‖ ≤ blockRed_act K / 16) :
    ‖(blockEq_density K z - (blockRed_act K : ℂ) * z) -
        (blockEq_density K w - (blockRed_act K : ℂ) * w)‖ ≤ blockRed_act K / 7 * ‖z - w‖ := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have ha1 : blockRed_act K ≤ 1 := blockEq_act_le_one hK
  set r : ℝ := blockRed_act K / 16 with hr
  have hr0 : 0 < r := by positivity
  have hz1 : ‖z‖ < 1 := by linarith
  have hw1 : ‖w‖ < 1 := by linarith
  have h := (blockEq_inv_hasSum_tail hK hz1).sub (blockEq_inv_hasSum_tail hK hw1)
  have hq0 : 0 ≤ 2 * r := by positivity
  have hq1 : 2 * r < 1 := by linarith
  have hgeo : HasSum (fun n : ℕ ↦ ‖z - w‖ * (2 * r) ^ (n + 1))
      (‖z - w‖ * (2 * r * (1 - 2 * r)⁻¹)) := by
    have h1 := (hasSum_geometric_of_lt_one hq0 hq1).mul_left (‖z - w‖ * (2 * r))
    convert h1 using 1
    · funext n
      ring
    · ring
  have hle : ∀ n : ℕ,
      ‖(((n + 2 : ℕ) : ℂ) * (mayerCoeff (n + 2) K : ℂ)) * z ^ (n + 2) -
        (((n + 2 : ℕ) : ℂ) * (mayerCoeff (n + 2) K : ℂ)) * w ^ (n + 2)‖ ≤
        ‖z - w‖ * (2 * r) ^ (n + 1) := by
    intro n
    rw [← mul_sub, norm_mul]
    have h1 := blockEq_inv_norm_coeff_le hK (n + 2)
    have h2 := blockEq_inv_norm_pow_sub_pow_le hz hw (n + 1)
    have h3 : ((n + 1 : ℕ) : ℝ) + 1 ≤ 2 ^ (n + 1) := by
      have h4 : n + 1 < 2 ^ (n + 1) := Nat.lt_two_pow_self
      have h5 : n + 1 + 1 ≤ 2 ^ (n + 1) := h4
      exact_mod_cast h5
    calc ‖((n + 2 : ℕ) : ℂ) * (mayerCoeff (n + 2) K : ℂ)‖ * ‖z ^ (n + 2) - w ^ (n + 2)‖
        ≤ 1 * ((((n + 1 : ℕ) : ℝ) + 1) * r ^ (n + 1) * ‖z - w‖) :=
          mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ ≤ 1 * (2 ^ (n + 1) * r ^ (n + 1) * ‖z - w‖) := by
          gcongr
      _ = ‖z - w‖ * (2 * r) ^ (n + 1) := by
          rw [mul_pow]
          ring
  refine (h.norm_le_of_bounded hgeo hle).trans ?_
  have h7 : 2 * r * (1 - 2 * r)⁻¹ ≤ blockRed_act K / 7 := by
    rw [mul_inv_le_iff₀ (by linarith)]
    rw [hr]
    nlinarith
  calc ‖z - w‖ * (2 * r * (1 - 2 * r)⁻¹) ≤ ‖z - w‖ * (blockRed_act K / 7) :=
        mul_le_mul_of_nonneg_left h7 (norm_nonneg _)
    _ = blockRed_act K / 7 * ‖z - w‖ := mul_comm _ _

/-- `|ρ(z) - a z| ≤ (a/7) |z|` on the closed disc `|z| ≤ a/16`. -/
theorem blockEq_inv_norm_sub_le {K : ℝ} (hK : 0 ≤ K) {z : ℂ}
    (hz : ‖z‖ ≤ blockRed_act K / 16) :
    ‖blockEq_density K z - (blockRed_act K : ℂ) * z‖ ≤ blockRed_act K / 7 * ‖z‖ := by
  have h0 : ‖(0 : ℂ)‖ ≤ blockRed_act K / 16 := by
    rw [norm_zero]
    have := blockEq_act_pos K
    positivity
  have h := blockEq_inv_lipschitz hK hz h0
  simpa [blockEq_density_zero] using h

/-- The density is injective on the closed disc `|z| ≤ a/16`. -/
theorem blockEq_density_injOn {K : ℝ} (hK : 0 ≤ K) :
    Set.InjOn (blockEq_density K) (closedBall 0 (blockRed_act K / 16)) := by
  intro z hz w hw hzw
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have h := blockEq_inv_lipschitz hK (mem_closedBall_zero_iff.1 hz) (mem_closedBall_zero_iff.1 hw)
  have e : (blockEq_density K z - (blockRed_act K : ℂ) * z) -
      (blockEq_density K w - (blockRed_act K : ℂ) * w) = -((blockRed_act K : ℂ) * (z - w)) := by
    rw [hzw]
    ring
  rw [e, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le] at h
  have h0 : ‖z - w‖ ≤ 0 := by nlinarith [norm_nonneg (z - w)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- **Existence of the inverse.** For `|s| < R_K = a²/32` the equation `ρ(z) = s` has a solution
in the open disc `|z| < a/16`: the map `z ↦ (s - (ρ(z) - a z))/a` is a `1/7`-contraction of the
closed disc into the open disc. -/
theorem blockEq_inv_exists {K : ℝ} (hK : 0 ≤ K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    ∃ z : ℂ, ‖z‖ < blockRed_act K / 16 ∧ blockEq_density K z = s := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have hane : (blockRed_act K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
  have hT : ∀ z : ℂ, ‖z‖ ≤ blockRed_act K / 16 →
      ‖(s - (blockEq_density K z - (blockRed_act K : ℂ) * z)) / (blockRed_act K : ℂ)‖ <
        blockRed_act K / 16 := by
    intro z hz
    have h1 := blockEq_inv_norm_sub_le hK hz
    have h2 : ‖s - (blockEq_density K z - (blockRed_act K : ℂ) * z)‖ ≤
        ‖s‖ + blockRed_act K / 7 * ‖z‖ := (norm_sub_le _ _).trans (by linarith)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le, div_lt_iff₀ ha0]
    unfold blockRed_radius at hs
    nlinarith
  set B : Set ℂ := closedBall 0 (blockRed_act K / 16) with hB
  let T : B → B := fun z ↦
    ⟨(s - (blockEq_density K z - (blockRed_act K : ℂ) * z)) / (blockRed_act K : ℂ),
      mem_closedBall_zero_iff.2 (hT z (mem_closedBall_zero_iff.1 z.2)).le⟩
  have hc : ContractingWith (1 / 7 : ℝ≥0) T := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h1 := blockEq_inv_lipschitz hK (mem_closedBall_zero_iff.1 y.2)
      (mem_closedBall_zero_iff.1 x.2)
    have e : (T x : ℂ) - (T y : ℂ) =
        ((blockEq_density K y - (blockRed_act K : ℂ) * y) -
          (blockEq_density K x - (blockRed_act K : ℂ) * x)) / (blockRed_act K : ℂ) := by
      simp only [T]
      field_simp
      ring
    rw [e, norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le, div_le_iff₀ ha0,
      norm_sub_rev (x : ℂ) (y : ℂ)]
    have e2 : ((1 / 7 : ℝ≥0) : ℝ) = 1 / 7 := by norm_num
    rw [e2]
    linarith
  have : CompleteSpace B := isClosed_closedBall.completeSpace_coe
  have : Nonempty B := ⟨⟨0, mem_closedBall_self (by positivity)⟩⟩
  have hfix : T (ContractingWith.fixedPoint T hc) = ContractingWith.fixedPoint T hc :=
    hc.fixedPoint_isFixedPt
  set z₀ : B := ContractingWith.fixedPoint T hc with hz₀
  have hval : (s - (blockEq_density K z₀ - (blockRed_act K : ℂ) * z₀)) / (blockRed_act K : ℂ) =
      (z₀ : ℂ) := congrArg Subtype.val hfix
  refine ⟨z₀, ?_, ?_⟩
  · have h := hT z₀ (mem_closedBall_zero_iff.1 z₀.2)
    rwa [hval] at h
  · rw [div_eq_iff hane] at hval
    linear_combination -hval

/-- The inverse `ζ` of the density: `ζ(s)` is the solution of `ρ(z) = s` in the disc
`|z| < a/16` (and `0` if there is none). -/
def blockEq_zeta (K : ℝ) (s : ℂ) : ℂ :=
  if h : ∃ z : ℂ, ‖z‖ < blockRed_act K / 16 ∧ blockEq_density K z = s then h.choose else 0

/-- For `|s| < R_K`: `|ζ(s)| < a/16` and `ρ(ζ(s)) = s`. -/
theorem blockEq_zeta_spec {K : ℝ} (hK : 0 ≤ K) {s : ℂ} (hs : ‖s‖ < blockRed_radius K) :
    ‖blockEq_zeta K s‖ < blockRed_act K / 16 ∧ blockEq_density K (blockEq_zeta K s) = s := by
  have h := blockEq_inv_exists hK hs
  unfold blockEq_zeta
  simp only [h, ↓reduceDIte]
  exact h.choose_spec

/-- `ζ(ρ(z)) = z` for `|z| ≤ a/16` with `|ρ(z)| < R_K`. -/
theorem blockEq_zeta_density {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : ‖z‖ ≤ blockRed_act K / 16)
    (hρ : ‖blockEq_density K z‖ < blockRed_radius K) :
    blockEq_zeta K (blockEq_density K z) = z := by
  have h := blockEq_zeta_spec hK hρ
  exact blockEq_density_injOn hK (mem_closedBall_zero_iff.2 h.1.le)
    (mem_closedBall_zero_iff.2 hz) h.2

/-- `ζ(0) = 0`. -/
theorem blockEq_zeta_zero {K : ℝ} (hK : 0 ≤ K) : blockEq_zeta K 0 = 0 := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have h := blockEq_zeta_density hK (z := 0) (by rw [norm_zero]; positivity)
    (by rw [blockEq_density_zero, norm_zero]; exact blockEq_radius_pos K)
  rwa [blockEq_density_zero] at h

/-- `ζ` is Lipschitz on `|s| < R_K`: `|ζ(s) - ζ(t)| ≤ (7/(6a)) |s - t|`. -/
theorem blockEq_zeta_lipschitz {K : ℝ} (hK : 0 ≤ K) {s t : ℂ} (hs : ‖s‖ < blockRed_radius K)
    (ht : ‖t‖ < blockRed_radius K) :
    ‖blockEq_zeta K s - blockEq_zeta K t‖ ≤ 7 / (6 * blockRed_act K) * ‖s - t‖ := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  obtain ⟨hs1, hs2⟩ := blockEq_zeta_spec hK hs
  obtain ⟨ht1, ht2⟩ := blockEq_zeta_spec hK ht
  have h := blockEq_inv_lipschitz hK hs1.le ht1.le
  rw [hs2, ht2] at h
  have e : (blockRed_act K : ℂ) * (blockEq_zeta K s - blockEq_zeta K t) =
      (s - t) - ((s - (blockRed_act K : ℂ) * blockEq_zeta K s) -
        (t - (blockRed_act K : ℂ) * blockEq_zeta K t)) := by ring
  have h1 : blockRed_act K * ‖blockEq_zeta K s - blockEq_zeta K t‖ ≤
      ‖s - t‖ + blockRed_act K / 7 * ‖blockEq_zeta K s - blockEq_zeta K t‖ := by
    have h2 := congrArg norm e
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le] at h2
    rw [h2]
    exact (norm_sub_le _ _).trans (by linarith)
  have h3 : 6 * blockRed_act K * ‖blockEq_zeta K s - blockEq_zeta K t‖ ≤ 7 * ‖s - t‖ := by
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- The density is differentiable on the open unit disc. -/
theorem blockEq_density_differentiableAt {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    DifferentiableAt ℂ (blockEq_density K) z :=
  differentiableAt_id.mul
    (hfScalar_analyticOnNhd hK z (mem_ball_zero_iff.2 hz)).deriv.differentiableAt

/-- The derivative of the density does not vanish on the open disc `|z| < a/16` (it stays
within `a/7` of `a`). -/
theorem blockEq_density_deriv_ne_zero {K : ℝ} (hK : 0 ≤ K) {z : ℂ}
    (hz : ‖z‖ < blockRed_act K / 16) : deriv (blockEq_density K) z ≠ 0 := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have ha1 : blockRed_act K ≤ 1 := blockEq_act_le_one hK
  set C : ℝ≥0 := ⟨blockRed_act K / 7, by positivity⟩ with hC
  have hlip : LipschitzOnWith C
      (fun y : ℂ ↦ blockEq_density K y - (blockRed_act K : ℂ) * y)
      (ball 0 (blockRed_act K / 16)) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    exact blockEq_inv_lipschitz hK (mem_ball_zero_iff.1 hx).le (mem_ball_zero_iff.1 hy).le
  have hnhds : ball (0 : ℂ) (blockRed_act K / 16) ∈ 𝓝 z :=
    isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)
  have h := norm_deriv_le_of_lipschitzOn hnhds hlip
  have hd := blockEq_density_differentiableAt hK (z := z) (by linarith)
  have e : deriv (fun y : ℂ ↦ blockEq_density K y - (blockRed_act K : ℂ) * y) z =
      deriv (blockEq_density K) z - (blockRed_act K : ℂ) := by
    have h1 : HasDerivAt (fun y : ℂ ↦ blockEq_density K y - (blockRed_act K : ℂ) * y)
        (deriv (blockEq_density K) z - (blockRed_act K : ℂ) * 1) z :=
      hd.hasDerivAt.sub ((hasDerivAt_id z).const_mul _)
    rw [h1.deriv, mul_one]
  rw [e] at h
  intro h0
  rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0.le] at h
  have : ((C : ℝ≥0) : ℝ) = blockRed_act K / 7 := rfl
  linarith

/-- `ζ` is holomorphic on the disc `|s| < R_K`. -/
theorem blockEq_zeta_differentiableOn {K : ℝ} (hK : 0 ≤ K) :
    DifferentiableOn ℂ (blockEq_zeta K) (ball 0 (blockRed_radius K)) := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  have ha1 : blockRed_act K ≤ 1 := blockEq_act_le_one hK
  intro s hs
  have hs' := mem_ball_zero_iff.1 hs
  obtain ⟨hs1, -⟩ := blockEq_zeta_spec hK hs'
  have hnhds : ball (0 : ℂ) (blockRed_radius K) ∈ 𝓝 s := isOpen_ball.mem_nhds hs
  have hcont : ContinuousAt (blockEq_zeta K) s := by
    have hlip : LipschitzOnWith ⟨7 / (6 * blockRed_act K), by positivity⟩ (blockEq_zeta K)
        (ball 0 (blockRed_radius K)) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      exact blockEq_zeta_lipschitz hK (mem_ball_zero_iff.1 hx) (mem_ball_zero_iff.1 hy)
    exact hlip.continuousOn.continuousAt hnhds
  have hd := (blockEq_density_differentiableAt hK (z := blockEq_zeta K s)
    (by linarith)).hasDerivAt
  have hev : ∀ᶠ y in 𝓝 s, blockEq_density K (blockEq_zeta K y) = y := by
    filter_upwards [hnhds] with y hy
    exact (blockEq_zeta_spec hK (mem_ball_zero_iff.1 hy)).2
  exact (HasDerivAt.of_local_left_inverse hcont hd (blockEq_density_deriv_ne_zero hK hs1)
    hev).differentiableAt.differentiableWithinAt

/-- **Stage 5 (analytic inverse with explicit radius).** The physical density `ρ(z) = z F_K'(z)`
has a holomorphic inverse on `|s| < a²/32` whose values lie in `|z| < a/16`. -/
theorem blockRed_density_inverse {K : ℝ} (hK : 0 ≤ K) :
    ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ (ball 0 (blockRed_radius K)) ∧ ζ 0 = 0 ∧
      ∀ s ∈ ball (0 : ℂ) (blockRed_radius K), ‖ζ s‖ < blockRed_act K / 16 ∧
        ζ s * deriv (hfScalar K) (ζ s) = s :=
  ⟨blockEq_zeta K, blockEq_zeta_differentiableOn hK, blockEq_zeta_zero hK, fun _ hs ↦
    blockEq_zeta_spec hK (mem_ball_zero_iff.1 hs)⟩

/-- `F_K'(0) = b₁ = a`. -/
theorem blockEq_deriv_hfScalar_zero {K : ℝ} (hK : 0 ≤ K) :
    deriv (hfScalar K) 0 = (blockRed_act K : ℂ) := by
  rw [(hfScalar_hasDerivAt hK (z := 0) (by simp)).deriv, tsum_eq_single 1]
  · simp [blockEq_mayerCoeff_one]
  · intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp
    · have : n - 1 ≠ 0 := by omega
      simp [this]

/-- `|F_K'(z) - a| ≤ a/7` on the closed disc `|z| ≤ a/16`. -/
theorem blockEq_deriv_hfScalar_sub_le {K : ℝ} (hK : 0 ≤ K) {z : ℂ}
    (hz : ‖z‖ ≤ blockRed_act K / 16) :
    ‖deriv (hfScalar K) z - (blockRed_act K : ℂ)‖ ≤ blockRed_act K / 7 := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [blockEq_deriv_hfScalar_zero hK, sub_self, norm_zero]
    positivity
  · have h := blockEq_inv_norm_sub_le hK hz
    have e : blockEq_density K z - (blockRed_act K : ℂ) * z =
        z * (deriv (hfScalar K) z - (blockRed_act K : ℂ)) := by
      unfold blockEq_density
      ring
    rw [e, norm_mul, mul_comm (blockRed_act K / 7)] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.2 hz0)

/-- `F_K'(z) ≠ 0` on the closed disc `|z| ≤ a/16`. -/
theorem blockEq_deriv_hfScalar_ne_zero {K : ℝ} (hK : 0 ≤ K) {z : ℂ}
    (hz : ‖z‖ ≤ blockRed_act K / 16) : deriv (hfScalar K) z ≠ 0 := by
  have ha0 : 0 < blockRed_act K := blockEq_act_pos K
  intro h0
  have h := blockEq_deriv_hfScalar_sub_le hK hz
  rw [h0, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg ha0.le] at h
  linarith

end

end Ising3D
