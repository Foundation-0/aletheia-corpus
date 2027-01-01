import Ising.Shared.Arithmetic.Algebraization.Chains
import Ising.Shared.Arithmetic.Algebraization.Harnack
import Ising.Shared.Arithmetic.Algebraization.SchwarzAux

/-!
# Proposition 9.3, Stage J (part 1): the plane form of Lemma 9.2 (Lemma 9.2′)

Locked statements. `artAlg_schwarz`: for a monic minimal relation `n, a` of a germ `F`
analytic at `0`, `artAlgSchwarzBound a F` holds, i.e. there are `c > 0`, `C`, `R₀` with
`log ‖α‖ ≤ log M - τ (c log R - C)` whenever `R ≥ R₀`, `H(z, Y) = Σ_{j ≤ m} β_j(z) Yʲ`
(`β_j` entire) is bounded by `M` at all roots over the good points of `closedBall 0 (R + 1)`,
and `H(z, F(z)) = z^τ g(z)` near `0` with `α = g(0) ≠ 0`. The constants do not depend on
`R, m, β, M, τ`; this independence is what Stage J (part 2) needs.

Intermediate locked statements:
* `artAlg_norm_analyticAt`: the norm `N_H(z) = Π_{roots y} H(z, y)` is analytic at every good
  point (locally a product over the root functions of `artAlg_local_roots`).
* `artAlg_chain_harnack`: along a chain of moves `s₀ →* s` the averages of `-log (‖H‖/M)` on
  the reference circles `(c, r/8)` compare with a constant `K` independent of `H` and `M`.
  Proof: induction on `Relation.ReflTransGen`; for a move `s → s'` apply `artAlg_mean_harnack`
  on the disc of `s'` (from `(c', r'/8)` to the shared circle `(c', min r r' / 8)`), use
  `y = y'` on that circle, then `artAlg_mean_harnack` on the disc of `s` (`artAlgJ_move_harnack`).
* `artAlg_chain_vanish`: if `H(·, y)` vanishes identically near the centre of `s`, then so does
  `H(·, y₀)` near the centre of `s₀` (identity theorem on each disc and overlap,
  `artAlgJ_move_vanish`).

Proof of `artAlg_schwarz` (Route P, Step 4). The bad set is discrete (`artAlg_bad_discrete`);
pick `ε > 0` such that on `ball 0 (3ε) \ {0}` every point is good, `F` is analytic and `F(z)` is a
root of `P_z`. Base point `z₁ = ε/2`, base disc `(z₁, ε/4, F)`, local roots `y_i` on
`ball z₁ δ` (`artAlg_local_roots`). By `artAlg_reach_all` every `y_i(z₁)` is reached by a chain
ending at a root disc `(z₁, r_i, ys_i)` with `ys_i = y_i` near `z₁` (`artAlg_root_eventuallyEq`);
the chains give constants `K_i` (`artAlg_chain_harnack`). With `f = N_H / Mⁿ`:
* `artAlgJ_norm_jensen`: `f` is meromorphic with nonnegative divisor on `closedBall 0 R`
  (removable at the bad points), of order `≥ τ` at `0` (`N_H = H(·, F) · Π_{other roots}`) and
  not identically `0` (no sheet vanishes identically, `artAlg_chain_vanish`); Jensen at radii
  `ε` and `R` gives `τ log (R/ε) ≤ -avg_ε log ‖f‖`;
* `artAlgJ_norm_base`: `artAlg_mean_harnack` on `closedBall 0 (2ε)` for the extension of `f`
  across `0`, from the circle `(0, ε)` to a small circle `(z₁, r₁)`;
* `artAlgJ_norm_split`: on `(z₁, r₁)`, `-avg log ‖f‖ ≤ Σ_i -avg log ‖H(·, y_i)/M‖`;
* each summand is bounded by `artAlg_mean_harnack` on `(z₁, r_i)`, the chain constant and
  `artAlg_mean_harnack` on `closedBall 0 (2ε)` for `H(·, F)`, by a constant times
  `μ = -avg_ε log ‖H(·, F)/M‖`; Jensen for `H(·, F) = z^τ g` gives
  `τ log ε + log ‖α/M‖ ≤ -μ`. With `K` the total constant, `c = 1/K` and
  `C = -(1 - c) log ε`, this is `log ‖α‖ ≤ log M - τ (c log R - C)`.
-/

noncomputable section

open Filter Topology Metric
open scoped Polynomial

namespace Ising3D

/-! ## Analyticity and bounds of `H(z, y(z))` and of the norm -/

/-- For entire `β_j`, `z ↦ H(z, y(z)) = Σ_{j ≤ m} β_j(z) y(z)ʲ` is analytic wherever `y` is. -/
theorem artAlgJ_eval_analyticAt (m : ℕ) {β : ℕ → ℂ → ℂ} (hβ : ∀ j, Differentiable ℂ (β j))
    {y : ℂ → ℂ} {z : ℂ} (hy : AnalyticAt ℂ y z) :
    AnalyticAt ℂ (fun w ↦ artAlgEval m β w (y w)) z := by
  unfold artAlgEval
  exact Finset.analyticAt_fun_sum _ fun j _ ↦ ((hβ j).analyticAt z).fun_mul (hy.fun_pow j)

/-- Where the roots of `P_z` are the values `y_i(z)`, the norm is `N_H(z) = Π_i H(z, y_i(z))`. -/
theorem artAlgJ_norm_eq_prod {n : ℕ} (a : Fin n → ℂ → ℂ) (m : ℕ) (β : ℕ → ℂ → ℂ) {z : ℂ}
    (y : Fin n → ℂ → ℂ)
    (h : (artAlgPoly a z).roots = Multiset.map (fun i ↦ y i z) Finset.univ.val) :
    artAlgNorm a m β z = ∏ i, artAlgEval m β z (y i z) := by
  rw [artAlgNorm, h, Multiset.map_map]
  rfl

/-- **The norm over all roots is analytic at good points.** For entire `β_j`, the norm
`N_H(z) = Π_y H(z, y)` over the roots `y` of `P_z` is analytic at every good point. -/
theorem artAlg_norm_analyticAt {n : ℕ} (a : Fin n → ℂ → ℂ) (m : ℕ) {β : ℕ → ℂ → ℂ}
    (hβ : ∀ j, Differentiable ℂ (β j)) {z₀ : ℂ} (hz₀ : z₀ ∉ artAlgBad a) :
    AnalyticAt ℂ (artAlgNorm a m β) z₀ := by
  obtain ⟨δ, hδ, y, hy, hroots⟩ := artAlg_local_roots a hz₀
  have heq : (fun z ↦ ∏ i, artAlgEval m β z (y i z)) =ᶠ[𝓝 z₀] artAlgNorm a m β := by
    filter_upwards [ball_mem_nhds z₀ hδ] with z hz
    rw [artAlgJ_norm_eq_prod a m β y (hroots z hz).2]
  exact (Finset.analyticAt_fun_prod _ fun i _ ↦
    artAlgJ_eval_analyticAt m hβ (hy i z₀ (mem_ball_self hδ))).congr heq

/-- If `‖H(z, y)‖ ≤ M` at every root `y` of `P_z`, then `‖N_H(z)‖ ≤ Mⁿ`. -/
theorem artAlgJ_norm_le {n : ℕ} (a : Fin n → ℂ → ℂ) (m : ℕ) (β : ℕ → ℂ → ℂ) {M : ℝ}
    (hM : 0 ≤ M) {z : ℂ} (hz : ∀ y, (artAlgPoly a z).IsRoot y → ‖artAlgEval m β z y‖ ≤ M) :
    ‖artAlgNorm a m β z‖ ≤ M ^ n := by
  have h := artAlgJ_norm_multiset_prod_le (artAlgPoly a z).roots (artAlgEval m β z) hM
    fun y hy ↦ hz y ((Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero).1 hy)
  rwa [artAlgPoly_card_roots] at h

/-- If `w` is a root of `P_z` and `‖H(z, y)‖ ≤ M` at every root `y`, then
`‖N_H(z)‖ ≤ ‖H(z, w)‖ M^(n-1)`: split off the factor of `w`. -/
theorem artAlgJ_norm_le_mul {n : ℕ} (a : Fin n → ℂ → ℂ) (m : ℕ) (β : ℕ → ℂ → ℂ) {M : ℝ}
    (hM : 0 ≤ M) {z w : ℂ} (hw : (artAlgPoly a z).IsRoot w)
    (hz : ∀ y, (artAlgPoly a z).IsRoot y → ‖artAlgEval m β z y‖ ≤ M) :
    ‖artAlgNorm a m β z‖ ≤ ‖artAlgEval m β z w‖ * M ^ (n - 1) := by
  classical
  have hp := (artAlgPoly_monic a z).ne_zero
  have hmem : w ∈ (artAlgPoly a z).roots := (Polynomial.mem_roots hp).2 hw
  rw [artAlgNorm, ← Multiset.prod_map_erase hmem, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hcard : Multiset.card ((artAlgPoly a z).roots.erase w) = n - 1 := by
    rw [Multiset.card_erase_of_mem hmem, artAlgPoly_card_roots, Nat.pred_eq_sub_one]
  rw [← hcard]
  exact artAlgJ_norm_multiset_prod_le _ _ hM fun y hy ↦
    hz y ((Polynomial.mem_roots hp).1 (Multiset.mem_of_mem_erase hy))

/-- A point of `closedBall c r` lies in `closedBall 0 R` when `‖c‖ + r ≤ R`. -/
theorem artAlgJ_mem_closedBall_zero {c z : ℂ} {r R : ℝ} (hz : z ∈ closedBall c r)
    (h : ‖c‖ + r ≤ R) : z ∈ closedBall (0 : ℂ) R := by
  rw [mem_closedBall, dist_zero_right]
  exact (norm_le_of_mem_closedBall hz).trans h

/-- On a root disc `(c, r, y)` contained in `closedBall 0 R`, the function `H(·, y)/M` is
analytic on the closed disc and bounded by `1` there, if `‖H(z, y)‖ ≤ M` at all roots over the
good points of `closedBall 0 R`. -/
theorem artAlgJ_sheet_eval {n : ℕ} (a : Fin n → ℂ → ℂ) {c : ℂ} {r : ℝ} {y : ℂ → ℂ}
    (hs : artAlgSheet a c r y) (m : ℕ) {β : ℕ → ℂ → ℂ} (hβ : ∀ j, Differentiable ℂ (β j))
    {M R : ℝ} (hM : 0 < M) (hR : ‖c‖ + r ≤ R)
    (hb : ∀ z ∈ closedBall (0 : ℂ) R, z ∉ artAlgBad a →
      ∀ y, (artAlgPoly a z).IsRoot y → ‖artAlgEval m β z y‖ ≤ M) :
    AnalyticOnNhd ℂ (fun z ↦ artAlgEval m β z (y z) / (M : ℂ)) (closedBall c r) ∧
      ∀ z ∈ closedBall c r, ‖artAlgEval m β z (y z) / (M : ℂ)‖ ≤ 1 := by
  obtain ⟨-, hgood, hyan, hroot⟩ := hs
  refine ⟨fun z hz ↦ (artAlgJ_eval_analyticAt m hβ (hyan z hz)).div_const, fun z hz ↦ ?_⟩
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]
  exact hb z (artAlgJ_mem_closedBall_zero hz hR) (hgood z hz) (y z) (hroot z hz)

/-! ## Harnack chains -/

/-- **One move of a Harnack chain.** For a move `s → s'` and `‖H‖ ≤ M` at the roots over the
good points of a disc containing both root discs, the average of `-log (‖H(·, y')‖/M)` on
`(c', r'/8)` is at most `K₁ K₂` times the average of `-log (‖H(·, y)‖/M)` on `(c, r/8)`, with the
constants `K₁, K₂` of `artAlg_mean_harnack`. -/
theorem artAlgJ_move_harnack {n : ℕ} (a : Fin n → ℂ → ℂ) {s s' : ℂ × ℝ × (ℂ → ℂ)}
    (hmv : artAlgMove a s s') (m : ℕ) {β : ℕ → ℂ → ℂ} (hβ : ∀ j, Differentiable ℂ (β j))
    {M : ℝ} (hM : 0 < M)
    (hb : ∀ z ∈ closedBall (0 : ℂ) (max (‖s.1‖ + s.2.1) (‖s'.1‖ + s'.2.1)), z ∉ artAlgBad a →
      ∀ y, (artAlgPoly a z).IsRoot y → ‖artAlgEval m β z y‖ ≤ M) :
    -Real.circleAverage (fun z ↦ Real.log (‖artAlgEval m β z (s'.2.2 z)‖ / M)) s'.1
        (s'.2.1 / 8) ≤
      max 64 (128 / 7 * Real.log (2 * s'.2.1 / (s'.2.1 / 8))) *
        max 64 (128 / 7 * Real.log (2 * s.2.1 / (min s.2.1 s'.2.1 / 8))) *
        -Real.circleAverage (fun z ↦ Real.log (‖artAlgEval m β z (s.2.2 z)‖ / M)) s.1
          (s.2.1 / 8) := by
  obtain ⟨c, r, y⟩ := s
  obtain ⟨c', r', y'⟩ := s'
  obtain ⟨hs, hs', hdist, heq⟩ := hmv
  simp only at hb hdist heq ⊢
  have hr : 0 < r := hs.1
  have hr' : 0 < r' := hs'.1
  have hmin : 0 < min r r' := lt_min hr hr'
  have hminr : min r r' ≤ r := min_le_left r r'
  have hminr' : min r r' ≤ r' := min_le_right r r'
  obtain ⟨hGan, hGle⟩ := artAlgJ_sheet_eval a hs m hβ hM (le_max_left _ _) hb
  obtain ⟨hG'an, hG'le⟩ := artAlgJ_sheet_eval a hs' m hβ hM (le_max_right _ _) hb
  have hlog : ∀ w : ℂ → ℂ, (fun z ↦ Real.log (‖artAlgEval m β z (w z)‖ / M)) =
      fun z ↦ Real.log ‖artAlgEval m β z (w z) / (M : ℂ)‖ :=
    fun w ↦ funext fun z ↦ (artAlgJ_log_norm_div hM _).symm
  rw [hlog y, hlog y']
  have hnorm : ‖c' - c‖ ≤ min r r' / 4 := by rwa [norm_sub_rev]
  have h₁ := artAlg_mean_harnack hG'an hG'le (c₁ := c') (c₂ := c') (r₁ := r' / 8)
    (r₂ := min r r' / 8) (by positivity) (by positivity) (by simp; linarith)
    (by simp; linarith)
  have h₂ := artAlg_mean_harnack hGan hGle (c₁ := c') (c₂ := c) (r₁ := min r r' / 8)
    (r₂ := r / 8) (by positivity) (by positivity) (by linarith) (by simp; linarith)
  have hcongr : Real.circleAverage (fun z ↦ Real.log ‖artAlgEval m β z (y' z) / (M : ℂ)‖) c'
      (min r r' / 8) =
      Real.circleAverage (fun z ↦ Real.log ‖artAlgEval m β z (y z) / (M : ℂ)‖) c'
        (min r r' / 8) := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    rw [mem_sphere, abs_of_pos (by positivity)] at hz
    have hz₁ : z ∈ ball c r := by
      rw [mem_ball]
      have := dist_triangle z c' c
      rw [dist_eq_norm c' c] at this
      linarith
    have hz₂ : z ∈ ball c' r' := by
      rw [mem_ball]
      linarith
    simp only [heq ⟨hz₁, hz₂⟩]
  rw [hcongr] at h₁
  have hK₁ : (0 : ℝ) ≤ max 64 (128 / 7 * Real.log (2 * r' / (r' / 8))) :=
    (by norm_num : (0 : ℝ) ≤ 64).trans (le_max_left _ _)
  calc _ ≤ _ := h₁
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hK₁
    _ = _ := by ring

/-- **Harnack chains.** Along a chain of moves `s₀ →* s` there are `K ≥ 0` and `R'` such that
for every `H = artAlgEval m β` with entire `β_j` and every `M > 0` bounding `‖H(z, y)‖` at all
roots `y` over the good points of `closedBall 0 R'`, the average of `-log (‖H(·, y_s)‖ / M)` on
the circle `(c_s, r_s / 8)` is at most `K` times the same average for `s₀`. -/
theorem artAlg_chain_harnack {n : ℕ} (a : Fin n → ℂ → ℂ) {s₀ s : ℂ × ℝ × (ℂ → ℂ)}
    (hs : Relation.ReflTransGen (artAlgMove a) s₀ s) :
    ∃ K R' : ℝ, 0 ≤ K ∧ ∀ (m : ℕ) (β : ℕ → ℂ → ℂ), (∀ j, Differentiable ℂ (β j)) →
      ∀ M : ℝ, 0 < M → (∀ z ∈ Metric.closedBall (0 : ℂ) R', z ∉ artAlgBad a →
        ∀ y, (artAlgPoly a z).IsRoot y → ‖artAlgEval m β z y‖ ≤ M) →
      -Real.circleAverage (fun z ↦ Real.log (‖artAlgEval m β z (s.2.2 z)‖ / M)) s.1
          (s.2.1 / 8) ≤
        K * -Real.circleAverage (fun z ↦ Real.log (‖artAlgEval m β z (s₀.2.2 z)‖ / M)) s₀.1
          (s₀.2.1 / 8) := by
  induction hs with
  | refl => exact ⟨1, 0, zero_le_one, fun m β hβ M hM _ ↦ by rw [one_mul]⟩
  | @tail b c _ hbc ih =>
    obtain ⟨K, R', hK, h⟩ := ih
    refine ⟨max 64 (128 / 7 * Real.log (2 * c.2.1 / (c.2.1 / 8))) *
      max 64 (128 / 7 * Real.log (2 * b.2.1 / (min b.2.1 c.2.1 / 8))) * K,
      max R' (max (‖b.1‖ + b.2.1) (‖c.1‖ + c.2.1)), ?_, fun m β hβ M hM hb ↦ ?_⟩
    · have h64 : (0 : ℝ) ≤ 64 := by norm_num
      exact mul_nonneg (mul_nonneg (h64.trans (le_max_left _ _))
        (h64.trans (le_max_left _ _))) hK
    have h₁ := artAlgJ_move_harnack a hbc m hβ hM fun z hz ↦
      hb z (closedBall_subset_closedBall (le_max_right _ _) hz)
    have h₂ := h m β hβ M hM fun z hz ↦
      hb z (closedBall_subset_closedBall (le_max_left _ _) hz)
    have h64 : (0 : ℝ) ≤ 64 := by norm_num
    have hK₁₂ : 0 ≤ max 64 (128 / 7 * Real.log (2 * c.2.1 / (c.2.1 / 8))) *
        max 64 (128 / 7 * Real.log (2 * b.2.1 / (min b.2.1 c.2.1 / 8))) :=
      mul_nonneg (h64.trans (le_max_left _ _)) (h64.trans (le_max_left _ _))
    calc _ ≤ _ := h₁
      _ ≤ _ := mul_le_mul_of_nonneg_left h₂ hK₁₂
      _ = _ := by ring

/-- **One move of vanishing.** For a move `s → s'` and entire `β_j`, if `H(·, y')` vanishes near
the centre of `s'`, then `H(·, y)` vanishes near the centre of `s` (identity theorem on the
disc of `s'`, on the overlap, and on the disc of `s`). -/
theorem artAlgJ_move_vanish {n : ℕ} (a : Fin n → ℂ → ℂ) {s s' : ℂ × ℝ × (ℂ → ℂ)}
    (hmv : artAlgMove a s s') (m : ℕ) {β : ℕ → ℂ → ℂ} (hβ : ∀ j, Differentiable ℂ (β j))
    (h₀ : ∀ᶠ z in 𝓝 s'.1, artAlgEval m β z (s'.2.2 z) = 0) :
    ∀ᶠ z in 𝓝 s.1, artAlgEval m β z (s.2.2 z) = 0 := by
  obtain ⟨c, r, y⟩ := s
  obtain ⟨c', r', y'⟩ := s'
  obtain ⟨⟨hr, -, hyan, -⟩, ⟨hr', -, hyan', -⟩, hdist, heq⟩ := hmv
  simp only at h₀ hdist heq ⊢
  have hG' : AnalyticOnNhd ℂ (fun z ↦ artAlgEval m β z (y' z)) (ball c' r') := fun z hz ↦
    artAlgJ_eval_analyticAt m hβ (hyan' z (ball_subset_closedBall hz))
  have hG : AnalyticOnNhd ℂ (fun z ↦ artAlgEval m β z (y z)) (ball c r) := fun z hz ↦
    artAlgJ_eval_analyticAt m hβ (hyan z (ball_subset_closedBall hz))
  have h₁ := hG'.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball c' r').isPreconnected
    (mem_ball_self hr') h₀
  have hc' : c' ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    have := min_le_left r r'
    linarith
  have h₂ : (fun z ↦ artAlgEval m β z (y z)) =ᶠ[𝓝 c'] 0 := by
    filter_upwards [(isOpen_ball.inter isOpen_ball).mem_nhds ⟨hc', mem_ball_self hr'⟩]
      with z hz
    have := h₁ hz.2
    simp only [Pi.zero_apply] at this ⊢
    rw [heq hz]
    exact this
  have h₃ := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball c r).isPreconnected
    hc' h₂
  filter_upwards [ball_mem_nhds c hr] with z hz
  simpa using h₃ hz

/-- **Vanishing propagates along chains.** For a chain of moves `s₀ →* s` and entire `β_j`, if
`H(·, y_s)` vanishes on a neighbourhood of the centre of `s`, then `H(·, y_{s₀})` vanishes on a
neighbourhood of the centre of `s₀`. -/
theorem artAlg_chain_vanish {n : ℕ} (a : Fin n → ℂ → ℂ) {s₀ s : ℂ × ℝ × (ℂ → ℂ)}
    (hs : Relation.ReflTransGen (artAlgMove a) s₀ s) (m : ℕ) {β : ℕ → ℂ → ℂ}
    (hβ : ∀ j, Differentiable ℂ (β j))
    (h₀ : ∀ᶠ z in 𝓝 s.1, artAlgEval m β z (s.2.2 z) = 0) :
    ∀ᶠ z in 𝓝 s₀.1, artAlgEval m β z (s₀.2.2 z) = 0 := by
  revert h₀
  induction hs with
  | refl => exact id
  | @tail b c _ hbc ih => exact fun h ↦ ih (artAlgJ_move_vanish a hbc m hβ h)

/-! ## The norm `f = N_H / Mⁿ`: Jensen, the base Harnack step and the splitting -/

/-- **Jensen for the norm.** Let the bad set be discrete, `0 < ε ≤ R`, let `F(z)` be a root of
`P_z` at the (good) points of a punctured neighbourhood of `0`, `‖H‖ ≤ M` at the roots over the
good points of `closedBall 0 (R + 1)`, `H(z, F(z)) = z^τ g(z)` near `0` with `g` analytic at
`0`, and let `f = N_H / Mⁿ` have finite order at some point of `closedBall 0 R`. Then
`τ log (R/ε) ≤ -avg_ε log ‖f‖`. -/
theorem artAlgJ_norm_jensen {n : ℕ} (a : Fin n → ℂ → ℂ) {F : ℂ → ℂ}
    (hbad : ∀ z, ∀ᶠ w in 𝓝[≠] z, w ∉ artAlgBad a) {ε R : ℝ} (hε : 0 < ε) (hεR : ε ≤ R)
    (hF0 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∉ artAlgBad a ∧ (artAlgPoly a z).IsRoot (F z))
    (m : ℕ) {β : ℕ → ℂ → ℂ} (hβ : ∀ j, Differentiable ℂ (β j)) {M : ℝ} (hM : 0 < M)
    (hb : ∀ z ∈ closedBall (0 : ℂ) (R + 1), z ∉ artAlgBad a →
      ∀ y, (artAlgPoly a z).IsRoot y → ‖artAlgEval m β z y‖ ≤ M)
    {τ : ℕ} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0)
    (hHg : ∀ᶠ z in 𝓝 (0 : ℂ), artAlgEval m β z (F z) = z ^ τ * g z)
    {z₁ : ℂ} (hz₁ : z₁ ∈ closedBall (0 : ℂ) R)
    (hnd : meromorphicOrderAt (fun z ↦ artAlgNorm a m β z / (M : ℂ) ^ n) z₁ ≠ ⊤) :
    (τ : ℝ) * Real.log (R / ε) ≤
      -Real.circleAverage (fun z ↦ Real.log ‖artAlgNorm a m β z / (M : ℂ) ^ n‖) 0 ε := by
  set f : ℂ → ℂ := fun z ↦ artAlgNorm a m β z / (M : ℂ) ^ n with hf
  have hR : 0 < R := hε.trans_le hεR
  have hMn : (0 : ℝ) < M ^ n := pow_pos hM n
  have hfan : ∀ z, z ∉ artAlgBad a → AnalyticAt ℂ f z := fun z hz ↦
    (artAlg_norm_analyticAt a m hβ hz).div_const
  have hnf : ∀ z, ‖f z‖ = ‖artAlgNorm a m β z‖ / M ^ n := fun z ↦ by
    rw [hf, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM.le]
  have hfle : ∀ z ∈ closedBall (0 : ℂ) (R + 1), z ∉ artAlgBad a → ‖f z‖ ≤ 1 := by
    intro z hz hzb
    rw [hnf, div_le_one hMn]
    exact artAlgJ_norm_le a m β hM.le (hb z hz hzb)
  have hloc : ∀ u ∈ closedBall (0 : ℂ) R, MeromorphicAt f u ∧ 0 ≤ meromorphicOrderAt f u := by
    intro u hu
    have hev : ∀ᶠ z in 𝓝[≠] u, z ∉ artAlgBad a ∧ z ∈ closedBall (0 : ℂ) (R + 1) := by
      refine (hbad u).and (nhdsWithin_le_nhds ?_)
      filter_upwards [ball_mem_nhds u one_pos] with z hz
      exact artAlgJ_mem_closedBall_zero (ball_subset_closedBall hz)
        (by linarith [norm_le_of_mem_closedBall hu, norm_zero (E := ℂ)])
    exact artAlgJ_removable_order (B := 1) (hev.mono fun z hz ↦ (hfan z hz.1).differentiableAt)
      (hev.mono fun z hz ↦ hfle z hz.2 hz.1)
  have hmer : MeromorphicOn f (closedBall 0 R) := fun u hu ↦ (hloc u hu).1
  have hord : ∀ u ∈ closedBall (0 : ℂ) R, 0 ≤ meromorphicOrderAt f u := fun u hu ↦
    (hloc u hu).2
  have hgb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖g z‖ ≤ ‖g 0‖ + 1 :=
    hg.continuousAt.norm.eventually (eventually_le_nhds (by linarith))
  have hτ : (τ : WithTop ℤ) ≤ meromorphicOrderAt f 0 := by
    refine (artAlgJ_order_ge (B := (‖g 0‖ + 1) * M ^ (n - 1) / M ^ n) ?_ ?_).2
    · filter_upwards [hF0] with z hz
      exact (hfan z hz.1).differentiableAt
    · filter_upwards [hF0, nhdsWithin_le_nhds hHg, nhdsWithin_le_nhds hgb,
        nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) one_pos)] with z h₁ h₂ h₃ h₄
      have hzR : z ∈ closedBall (0 : ℂ) (R + 1) :=
        closedBall_subset_closedBall (by linarith) (ball_subset_closedBall h₄)
      have hN := artAlgJ_norm_le_mul a m β hM.le h₁.2 (hb z hzR h₁.1)
      rw [h₂, norm_mul, norm_pow] at hN
      rw [hnf, div_le_iff₀ hMn]
      calc ‖artAlgNorm a m β z‖ ≤ ‖z‖ ^ τ * ‖g z‖ * M ^ (n - 1) := hN
        _ ≤ ‖z‖ ^ τ * (‖g 0‖ + 1) * M ^ (n - 1) := by gcongr
        _ = (‖g 0‖ + 1) * M ^ (n - 1) / M ^ n * ‖z‖ ^ τ * M ^ n := by
          field_simp
  have h0mem : (0 : ℂ) ∈ closedBall (0 : ℂ) R := mem_closedBall_self hR.le
  have h0ne : meromorphicOrderAt f 0 ≠ ⊤ :=
    hmer.meromorphicOrderAt_ne_top_of_isPreconnected (convex_closedBall 0 R).isPreconnected hz₁
      h0mem hnd
  have hD : (τ : ℝ) ≤ (MeromorphicOn.divisor f (closedBall 0 R) 0 : ℝ) := by
    rw [MeromorphicOn.divisor_apply hmer h0mem]
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h0ne
    rw [← hk] at hτ ⊢
    have : (τ : ℤ) ≤ k := by exact_mod_cast hτ
    simpa using (Int.cast_le (R := ℝ)).2 this
  have hJ := artAlgJ_jensen_mono hε hεR hmer hord
  have hRavg : Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 R ≤ 0 := by
    refine artAlgJ_circleAverage_log_nonpos hR.ne' ?_
    filter_upwards [artAlgJ_compl_mem_codiscreteWithin (U := sphere (0 : ℂ) |R|) hbad,
      self_mem_codiscreteWithin (sphere (0 : ℂ) |R|)] with z hz hzs
    refine hfle z ?_ hz
    rw [mem_sphere, dist_zero_right, abs_of_pos hR] at hzs
    rw [mem_closedBall, dist_zero_right]
    linarith
  have hlog : 0 ≤ Real.log (R / ε) := Real.log_nonneg ((one_le_div hε).2 hεR)
  have := mul_le_mul_of_nonneg_right hD hlog
  linarith

/-- **The base Harnack step.** With the good punctured disc `ball 0 (3ε) \ {0}`, `3ε ≤ R + 1`,
`‖H‖ ≤ M` at the roots over the good points of `closedBall 0 (R + 1)`, `z₁ = ε/2` and
`0 < r₁ ≤ ε/4`: `-avg_{0,ε} log ‖f‖ ≤ K₀ · (-avg_{z₁,r₁} log ‖f‖)` for `f = N_H / Mⁿ`
(`artAlg_mean_harnack` on `closedBall 0 (2ε)` for the extension of `f` across `0`). -/
theorem artAlgJ_norm_base {n : ℕ} (a : Fin n → ℂ → ℂ) {ε R : ℝ} (hε : 0 < ε)
    (h3ε : 3 * ε ≤ R + 1) (hgood : ∀ z ∈ ball (0 : ℂ) (3 * ε), z ≠ 0 → z ∉ artAlgBad a)
    (m : ℕ) {β : ℕ → ℂ → ℂ} (hβ : ∀ j, Differentiable ℂ (β j)) {M : ℝ} (hM : 0 < M)
    (hb : ∀ z ∈ closedBall (0 : ℂ) (R + 1), z ∉ artAlgBad a →
      ∀ y, (artAlgPoly a z).IsRoot y → ‖artAlgEval m β z y‖ ≤ M)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁ε : r₁ ≤ ε / 4) :
    -Real.circleAverage (fun z ↦ Real.log ‖artAlgNorm a m β z / (M : ℂ) ^ n‖) 0 ε ≤
      max 64 (128 / 7 * Real.log (2 * (2 * ε) / ε)) *
        -Real.circleAverage (fun z ↦ Real.log ‖artAlgNorm a m β z / (M : ℂ) ^ n‖)
          ((ε / 2 : ℝ) : ℂ) r₁ := by
  set f : ℂ → ℂ := fun z ↦ artAlgNorm a m β z / (M : ℂ) ^ n with hf
  have hMn : (0 : ℝ) < M ^ n := pow_pos hM n
  have hmem : ∀ z ∈ ball (0 : ℂ) (3 * ε), z ∈ closedBall (0 : ℂ) (R + 1) := fun z hz ↦
    closedBall_subset_closedBall h3ε (ball_subset_closedBall hz)
  obtain ⟨f', hf'an, hf'eq, hf'le⟩ := artAlgJ_extend (f := f) (c := 0) (B := 1)
    (by positivity : 0 < 3 * ε)
    (fun z hz hz0 ↦ (artAlg_norm_analyticAt a m hβ (hgood z hz hz0)).div_const)
    (fun z hz hz0 ↦ by
      rw [hf, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hMn]
      exact artAlgJ_norm_le a m β hM.le (hb z (hmem z hz) (hgood z hz hz0)))
  have hsub : closedBall (0 : ℂ) (2 * ε) ⊆ ball 0 (3 * ε) :=
    closedBall_subset_ball (by linarith)
  have hz₁ : ‖((ε / 2 : ℝ) : ℂ) - 0‖ = ε / 2 := by
    rw [sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hMH := artAlg_mean_harnack (hf'an.mono hsub) (fun z hz ↦ hf'le z (hsub hz))
    (c₁ := 0) (c₂ := ((ε / 2 : ℝ) : ℂ)) (r₁ := ε) (r₂ := r₁) hε hr₁
    (by rw [sub_self, norm_zero]; linarith) (by rw [hz₁]; linarith)
  have h₁ : Real.circleAverage (fun z ↦ Real.log ‖f' z‖) 0 ε =
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) 0 ε := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp [abs_of_pos hε] at hz
      linarith
    simp only [hf'eq z hz0]
  have h₂ : Real.circleAverage (fun z ↦ Real.log ‖f' z‖) ((ε / 2 : ℝ) : ℂ) r₁ =
      Real.circleAverage (fun z ↦ Real.log ‖f z‖) ((ε / 2 : ℝ) : ℂ) r₁ := by
    refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [mem_sphere, dist_comm, dist_zero_right, abs_of_pos hr₁, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)] at hz
      linarith
    simp only [hf'eq z hz0]
  rw [h₁, h₂] at hMH
  exact hMH

/-- **Splitting the norm on a small circle.** If the roots of `P_z` are the values of the
analytic functions `y_i` on `ball z₁ δ`, `0 < r₁ < δ`, and `‖H(z, y)‖ ≤ M` at the roots over the
circle `(z₁, r₁)`, then `-avg log ‖N_H / Mⁿ‖ ≤ Σ_i -avg log ‖H(·, y_i)/M‖` on that circle. -/
theorem artAlgJ_norm_split {n : ℕ} (a : Fin n → ℂ → ℂ) (m : ℕ) {β : ℕ → ℂ → ℂ}
    (hβ : ∀ j, Differentiable ℂ (β j)) {M : ℝ} (hM : 0 < M) {z₁ : ℂ} {δ r₁ : ℝ}
    (hr₁ : 0 < r₁) (hr₁δ : r₁ < δ) (y : Fin n → ℂ → ℂ)
    (hy : ∀ i, AnalyticOnNhd ℂ (y i) (ball z₁ δ))
    (hroots : ∀ z ∈ ball z₁ δ, z ∉ artAlgBad a ∧
      (artAlgPoly a z).roots = Multiset.map (fun i ↦ y i z) Finset.univ.val)
    (hb : ∀ z ∈ sphere z₁ r₁, ∀ w, (artAlgPoly a z).IsRoot w → ‖artAlgEval m β z w‖ ≤ M) :
    -Real.circleAverage (fun z ↦ Real.log ‖artAlgNorm a m β z / (M : ℂ) ^ n‖) z₁ r₁ ≤
      ∑ i, -Real.circleAverage (fun z ↦ Real.log ‖artAlgEval m β z (y i z) / (M : ℂ)‖) z₁
        r₁ := by
  have hsph : ∀ z ∈ sphere z₁ |r₁|, z ∈ ball z₁ δ := by
    intro z hz
    rw [abs_of_pos hr₁] at hz
    rw [mem_sphere] at hz
    rw [mem_ball]
    linarith
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)), CircleIntegrable
      (fun z ↦ Real.log ‖artAlgEval m β z (y i z) / (M : ℂ)‖) z₁ r₁ := fun i _ ↦
    MeromorphicOn.circleIntegrable_log_norm fun z hz ↦
      (artAlgJ_eval_analyticAt m hβ (hy i z (hsph z hz))).div_const.meromorphicAt
  have hintf : CircleIntegrable (fun z ↦ Real.log ‖artAlgNorm a m β z / (M : ℂ) ^ n‖) z₁ r₁ :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz ↦
      (artAlg_norm_analyticAt a m hβ (hroots z (hsph z hz)).1).div_const.meromorphicAt
  have hmono := Real.circleAverage_mono (CircleIntegrable.fun_sum _ hint) hintf fun z hz ↦ by
    have hz' := hsph z hz
    rw [abs_of_pos hr₁] at hz
    have hprod : (∏ i, artAlgEval m β z (y i z)) / (M : ℂ) ^ n =
        ∏ i, artAlgEval m β z (y i z) / (M : ℂ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [artAlgJ_norm_eq_prod a m β y (hroots z hz').2, hprod]
    refine artAlgJ_sum_log_le _ (fun i ↦ artAlgEval m β z (y i z) / (M : ℂ)) fun i _ ↦ ?_
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]
    refine hb z hz _ ?_
    have hmem : y i z ∈ (artAlgPoly a z).roots := by
      rw [(hroots z hz').2]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    exact (Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero).1 hmem
  rw [Real.circleAverage_fun_sum hint] at hmono
  rw [Finset.sum_neg_distrib]
  linarith

/-- **The norm is not identically zero.** If the roots of `P_z` are the values of the analytic
functions `y_i` on `ball z₁ δ` and no `H(·, y_i)` vanishes identically near `z₁`, then
`N_H / Mⁿ` has finite order at `z₁`. -/
theorem artAlgJ_norm_order_ne_top {n : ℕ} (a : Fin n → ℂ → ℂ) (m : ℕ) {β : ℕ → ℂ → ℂ}
    (hβ : ∀ j, Differentiable ℂ (β j)) {M : ℝ} (hM : 0 < M) {z₁ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (y : Fin n → ℂ → ℂ) (hy : ∀ i, AnalyticOnNhd ℂ (y i) (ball z₁ δ))
    (hroots : ∀ z ∈ ball z₁ δ, z ∉ artAlgBad a ∧
      (artAlgPoly a z).roots = Multiset.map (fun i ↦ y i z) Finset.univ.val)
    (hnz : ∀ i, ¬ ∀ᶠ z in 𝓝 z₁, artAlgEval m β z (y i z) = 0) :
    meromorphicOrderAt (fun z ↦ artAlgNorm a m β z / (M : ℂ) ^ n) z₁ ≠ ⊤ := by
  have hM' : (M : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  have hGan : ∀ i, AnalyticAt ℂ (fun z ↦ artAlgEval m β z (y i z) / (M : ℂ)) z₁ := fun i ↦
    (artAlgJ_eval_analyticAt m hβ (hy i z₁ (mem_ball_self hδ))).div_const
  have heq : (fun z ↦ artAlgNorm a m β z / (M : ℂ) ^ n) =ᶠ[𝓝[≠] z₁]
      fun z ↦ ∏ i, artAlgEval m β z (y i z) / (M : ℂ) := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [ball_mem_nhds z₁ hδ] with z hz
    rw [artAlgJ_norm_eq_prod a m β y (hroots z hz).2, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [meromorphicOrderAt_congr heq,
    meromorphicOrderAt_fun_prod fun i _ ↦ (hGan i).meromorphicAt]
  intro htop
  obtain ⟨i, -, hi⟩ := WithTop.sum_eq_top.1 htop
  rw [meromorphicOrderAt_eq_top_iff] at hi
  have hi' := ((hGan i).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    continuousAt_const).1 hi
  refine hnz i ?_
  filter_upwards [hi'] with z hz
  simpa [hM'] using hz

/-! ## The plane form of Lemma 9.2 -/

/-- **The plane form of Lemma 9.2 of the article (Lemma 9.2′).** For a monic minimal relation
`n, a` of a germ `F` analytic at `0`, the bound `log ‖α‖ ≤ log M - τ (c log R - C)` of
`artAlgSchwarzBound` holds with constants `c > 0`, `C`, `R₀` independent of `H`, `M` and `R`.
-/
theorem artAlg_schwarz {n : ℕ} (a : Fin n → ℂ → ℂ) {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0)
    (hrel : artAlgMinRel F n a) : artAlgSchwarzBound a F := by
  have hbad := artAlg_bad_discrete hF hrel
  -- the radius `ε`: on `ball 0 (3ε) \ {0}` all points are good, `F` is analytic and a root
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), AnalyticAt ℂ F z ∧
      (z ≠ 0 → z ∉ artAlgBad a ∧ (artAlgPoly a z).IsRoot (F z)) :=
    hF.eventually_analyticAt.and (eventually_nhdsWithin_iff.1 ((hbad 0).and hrel.2.1))
  obtain ⟨ρ, hρ, hρP⟩ := Metric.eventually_nhds_iff.1 hev
  set ε : ℝ := ρ / 3 with hεdef
  have hε : 0 < ε := by positivity
  have hball : ∀ z ∈ ball (0 : ℂ) (3 * ε), AnalyticAt ℂ F z ∧
      (z ≠ 0 → z ∉ artAlgBad a ∧ (artAlgPoly a z).IsRoot (F z)) := fun z hz ↦
    hρP (by rw [mem_ball] at hz; linarith)
  have hFan : AnalyticOnNhd ℂ F (ball 0 (3 * ε)) := fun z hz ↦ (hball z hz).1
  have hgood : ∀ z ∈ ball (0 : ℂ) (3 * ε), z ≠ 0 → z ∉ artAlgBad a := fun z hz hz0 ↦
    ((hball z hz).2 hz0).1
  have hroot : ∀ z ∈ ball (0 : ℂ) (3 * ε), z ≠ 0 → (artAlgPoly a z).IsRoot (F z) :=
    fun z hz hz0 ↦ ((hball z hz).2 hz0).2
  -- the base point `z₁ = ε/2` and the base disc `(z₁, ε/4, F)`
  set z₁ : ℂ := ((ε / 2 : ℝ) : ℂ) with hz₁def
  have hz₁n : ‖z₁‖ = ε / 2 := by
    rw [hz₁def, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hz₁b : z₁ ∈ ball (0 : ℂ) (3 * ε) := by
    rw [mem_ball, dist_zero_right, hz₁n]
    linarith
  have hz₁0 : z₁ ≠ 0 := by
    intro h
    rw [h, norm_zero] at hz₁n
    linarith
  have hz₁g : z₁ ∉ artAlgBad a := hgood z₁ hz₁b hz₁0
  have hs₀ : artAlgSheet a z₁ (ε / 4) F := by
    have hmem : ∀ z ∈ closedBall z₁ (ε / 4), z ∈ ball (0 : ℂ) (3 * ε) ∧ z ≠ 0 := by
      intro z hz
      have h₁ := norm_le_of_mem_closedBall hz
      rw [mem_closedBall, dist_eq_norm] at hz
      refine ⟨by rw [mem_ball, dist_zero_right]; linarith, fun h₀ ↦ ?_⟩
      rw [h₀, zero_sub, norm_neg] at hz
      linarith
    exact ⟨by positivity, fun z hz ↦ hgood z (hmem z hz).1 (hmem z hz).2,
      fun z hz ↦ hFan z (hmem z hz).1, fun z hz ↦ hroot z (hmem z hz).1 (hmem z hz).2⟩
  -- local roots at `z₁`, chains to them and their Harnack constants
  obtain ⟨δ, hδ, yl, hyl, hroots⟩ := artAlg_local_roots a hz₁g
  have hylroot : ∀ i, ∀ z ∈ ball z₁ δ, (artAlgPoly a z).IsRoot (yl i z) := by
    intro i z hz
    have hmem : yl i z ∈ (artAlgPoly a z).roots := by
      rw [(hroots z hz).2]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    exact (Polynomial.mem_roots (artAlgPoly_monic a z).ne_zero).1 hmem
  have hreach : ∀ i, ∃ (r : ℝ) (y : ℂ → ℂ), artAlgSheet a z₁ r y ∧ y z₁ = yl i z₁ ∧
      Relation.ReflTransGen (artAlgMove a) (z₁, ε / 4, F) (z₁, r, y) := fun i ↦
    artAlg_reach_all a hrel hbad hFan hz₁b hs₀ z₁ hz₁g (yl i z₁)
      (hylroot i z₁ (mem_ball_self hδ))
  choose r ys hsh hval hch using hreach
  have hchK := fun i ↦ artAlg_chain_harnack a (hch i)
  choose K R' hK hKb using hchK
  have hyseq : ∀ i, ys i =ᶠ[𝓝 z₁] yl i := by
    intro i
    refine artAlg_root_eventuallyEq a hz₁g
      ((hsh i).2.2.1 z₁ (mem_closedBall_self (hsh i).1.le)).continuousAt
      (hyl i z₁ (mem_ball_self hδ)).continuousAt ?_ ?_ (hval i)
    · filter_upwards [closedBall_mem_nhds z₁ (hsh i).1] with z hz
      exact (hsh i).2.2.2 z hz
    · filter_upwards [ball_mem_nhds z₁ hδ] with z hz
      exact hylroot i z hz
  obtain ⟨η, hη, hηP⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hyseq)
  -- the small radius `r₁`
  have hr₁ev : ∀ᶠ t in 𝓝 (0 : ℝ), t < ε / 4 ∧ t < δ ∧ t < η ∧ ∀ i, t < r i / 2 :=
    (eventually_lt_nhds (by positivity)).and ((eventually_lt_nhds hδ).and
      ((eventually_lt_nhds hη).and (eventually_all.2 fun i ↦
        eventually_lt_nhds (by have := (hsh i).1; positivity))))
  have hr₁ev' : ∀ᶠ t in 𝓝[>] (0 : ℝ), (t < ε / 4 ∧ t < δ ∧ t < η ∧ ∀ i, t < r i / 2) ∧
      0 < t := (hr₁ev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨r₁, ⟨hr₁ε, hr₁δ, hr₁η, hr₁r⟩, hr₁⟩ := hr₁ev'.exists
  -- the constants
  set K₀ : ℝ := max 64 (128 / 7 * Real.log (2 * (2 * ε) / ε)) with hK₀
  set Kp : Fin n → ℝ := fun i ↦ max 64 (128 / 7 * Real.log (2 * r i / r₁)) with hKp
  set K₂ : ℝ := max 64 (128 / 7 * Real.log (2 * (2 * ε) / (ε / 4 / 8))) with hK₂
  set S : ℝ := ∑ i, Kp i * K i with hS
  set Kt : ℝ := K₀ * S * K₂ + 1 with hKt
  have h64 : (0 : ℝ) ≤ 64 := by norm_num
  have hK₀0 : 0 ≤ K₀ := h64.trans (le_max_left _ _)
  have hKp0 : ∀ i, 0 ≤ Kp i := fun i ↦ h64.trans (le_max_left _ _)
  have hK₂0 : 0 ≤ K₂ := h64.trans (le_max_left _ _)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hKp0 i) (hK i)
  have hKt0 : 0 < Kt := by positivity
  set R₀ : ℝ := 3 * ε + ∑ i, (|R' i| + r i) with hR₀
  refine ⟨Kt⁻¹, inv_pos.2 hKt0, -(1 - Kt⁻¹) * Real.log ε, R₀, ?_⟩
  intro R hR m β hβ M hM hb τ g hg hg0 hHg
  -- the radii
  have hsum : ∀ i, |R' i| + r i ≤ ∑ j, (|R' j| + r j) := fun i ↦
    Finset.single_le_sum (f := fun j ↦ |R' j| + r j)
      (fun j _ ↦ add_nonneg (abs_nonneg _) (hsh j).1.le) (Finset.mem_univ i)
  have hsum0 : 0 ≤ ∑ j, (|R' j| + r j) :=
    Finset.sum_nonneg fun j _ ↦ add_nonneg (abs_nonneg _) (hsh j).1.le
  have h3εR : 3 * ε ≤ R := by linarith
  have hεR : ε ≤ R := by linarith
  have hRi : ∀ i, ‖z₁‖ + r i ≤ R + 1 := fun i ↦ by
    rw [hz₁n]
    linarith [hsum i, abs_nonneg (R' i)]
  have hR'i : ∀ i, R' i ≤ R + 1 := fun i ↦ by
    linarith [hsum i, le_abs_self (R' i), (hsh i).1]
  -- the function `H(·, F)/M` on `ball 0 (3ε)`
  set HF : ℂ → ℂ := fun z ↦ artAlgEval m β z (F z) / (M : ℂ) with hHF
  have hHFan : AnalyticOnNhd ℂ HF (ball 0 (3 * ε)) := fun z hz ↦
    (artAlgJ_eval_analyticAt m hβ (hFan z hz)).div_const
  have hHFpt : ∀ z ∈ ball (0 : ℂ) (3 * ε), z ≠ 0 → ‖HF z‖ ≤ 1 := by
    intro z hz hz0
    rw [hHF, norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_le_one hM]
    exact hb z (closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hz))
      (hgood z hz hz0) (F z) (hroot z hz hz0)
  have hHFle : ∀ z ∈ closedBall (0 : ℂ) (2 * ε), ‖HF z‖ ≤ 1 := by
    intro z hz
    have hz3 : z ∈ ball (0 : ℂ) (3 * ε) := closedBall_subset_ball (by linarith) hz
    by_cases hz0 : z = 0
    · subst hz0
      refine artAlgJ_norm_le_of_nhdsNE (hHFan 0 hz3).continuousAt ?_
      filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by positivity : 0 < 3 * ε)),
        self_mem_nhdsWithin] with w hw hw0
      exact hHFpt w hw hw0
    · exact hHFpt z hz3 hz0
  set μ : ℝ := -Real.circleAverage (fun z ↦ Real.log ‖HF z‖) 0 ε with hμ
  have hμ0 : 0 ≤ μ := by
    have : Real.circleAverage (fun z ↦ Real.log ‖HF z‖) 0 ε ≤ 0 := by
      refine artAlgJ_circleAverage_nonpos fun z hz ↦ Real.log_nonpos (norm_nonneg _) ?_
      refine hHFle z ?_
      rw [mem_sphere, abs_of_pos hε] at hz
      rw [mem_closedBall]
      linarith
    linarith
  -- Jensen for `H(·, F) = z^τ g`
  have hJF : (τ : ℝ) * Real.log ε + Real.log ‖g 0 / (M : ℂ)‖ ≤ -μ := by
    have hgM' : AnalyticAt ℂ (fun z ↦ g z / (M : ℂ)) 0 := hg.div_const
    have hHFg : ∀ᶠ z in 𝓝 (0 : ℂ), HF z = z ^ τ * (fun z ↦ g z / (M : ℂ)) z := by
      filter_upwards [hHg] with z hz
      simp only [hHF]
      rw [hz, mul_div_assoc]
    have := artAlgJ_jensen_lower (f := HF) (g := fun z ↦ g z / (M : ℂ)) (τ := τ) hε
      (fun z hz ↦ hHFan z (closedBall_subset_ball (by linarith) hz)) hgM'
      (div_ne_zero hg0 (Complex.ofReal_ne_zero.2 hM.ne')) hHFg
    rw [hμ, neg_neg]
    exact this
  have hgM : Real.log ‖g 0 / (M : ℂ)‖ = Real.log ‖g 0‖ - Real.log M := by
    rw [artAlgJ_log_norm_div hM, Real.log_div (norm_ne_zero_iff.2 hg0) hM.ne']
  -- Harnack on `closedBall 0 (2ε)` for `H(·, F)`, from `(z₁, ε/32)` to `(0, ε)`
  have hMHF := artAlg_mean_harnack (g := HF) (c := 0) (ρ := 2 * ε)
    (fun z hz ↦ hHFan z (closedBall_subset_ball (by linarith) hz)) hHFle
    (c₁ := z₁) (c₂ := 0) (r₁ := ε / 4 / 8) (r₂ := ε) (by positivity) hε
    (by rw [sub_zero, hz₁n]; linarith) (by rw [sub_self, norm_zero]; linarith)
  rw [← hK₂, ← hμ] at hMHF
  -- no sheet vanishes identically near `z₁`
  have hnz : ∀ i, ¬ ∀ᶠ z in 𝓝 z₁, artAlgEval m β z (yl i z) = 0 := by
    have hF1 : ¬ ∀ᶠ z in 𝓝 z₁, artAlgEval m β z (F z) = 0 := by
      intro h
      have hEan : AnalyticOnNhd ℂ (fun z ↦ artAlgEval m β z (F z)) (ball 0 (3 * ε)) :=
        fun z hz ↦ artAlgJ_eval_analyticAt m hβ (hFan z hz)
      have hzero := hEan.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball 0 (3 * ε)).isPreconnected hz₁b h
      have hg' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
        filter_upwards [nhdsWithin_le_nhds hHg,
          nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) (by positivity : 0 < 3 * ε)),
          self_mem_nhdsWithin] with z h₁ h₂ h₃
        have h₄ := hzero h₂
        simp only [Pi.zero_apply] at h₄
        rw [h₁] at h₄
        exact (mul_eq_zero.1 h₄).resolve_left (pow_ne_zero _ h₃)
      exact hg0 (tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hg'.mono fun z hz ↦ hz.symm)))
    intro i h
    refine hF1 (artAlg_chain_vanish a (hch i) m hβ ?_)
    filter_upwards [h, hyseq i] with z h₁ h₂
    show artAlgEval m β z (ys i z) = 0
    rw [h₂]
    exact h₁
  -- Jensen for the norm, the base Harnack step and the splitting
  have hJ := artAlgJ_norm_jensen a hbad hε hεR ((hbad 0).and hrel.2.1) m hβ hM hb hg hHg
    (z₁ := z₁) (by rw [mem_closedBall, dist_zero_right, hz₁n]; linarith)
    (artAlgJ_norm_order_ne_top a m hβ hM hδ yl hyl hroots hnz)
  have hB := artAlgJ_norm_base a hε (by linarith) hgood m hβ hM hb hr₁ hr₁ε.le
  rw [← hz₁def, ← hK₀] at hB
  have hSp := artAlgJ_norm_split a m hβ hM hr₁ hr₁δ yl hyl hroots fun z hz w hw ↦ by
    have hzs : dist z z₁ = r₁ := hz
    refine hb z (artAlgJ_mem_closedBall_zero (sphere_subset_closedBall hz) ?_)
      (hroots z (by rw [mem_ball]; linarith)).1 w hw
    rw [hz₁n]
    linarith
  -- the summands, through the chains
  have hI : ∀ i, -Real.circleAverage
      (fun z ↦ Real.log ‖artAlgEval m β z (yl i z) / (M : ℂ)‖) z₁ r₁ ≤ Kp i * K i * K₂ * μ := by
    intro i
    have hcongr : Real.circleAverage
        (fun z ↦ Real.log ‖artAlgEval m β z (yl i z) / (M : ℂ)‖) z₁ r₁ =
        Real.circleAverage (fun z ↦ Real.log ‖artAlgEval m β z (ys i z) / (M : ℂ)‖) z₁ r₁ := by
      refine Real.circleAverage_congr_sphere fun z hz ↦ ?_
      rw [mem_sphere, abs_of_pos hr₁] at hz
      have hzη : dist z z₁ < η := by linarith
      simp only [hηP hzη i]
    have hri := (hsh i).1
    obtain ⟨hGan, hGle⟩ := artAlgJ_sheet_eval a (hsh i) m hβ hM (hRi i) hb
    have hMH := artAlg_mean_harnack hGan hGle (c₁ := z₁) (c₂ := z₁) (r₁ := r₁) (r₂ := r i / 8)
      hr₁ (by positivity) (by rw [sub_self, norm_zero]; linarith [hr₁r i])
      (by rw [sub_self, norm_zero]; linarith)
    have hchi := hKb i m β hβ M hM fun z hz ↦ hb z (closedBall_subset_closedBall (hR'i i) hz)
    simp only at hchi
    simp_rw [← artAlgJ_log_norm_div hM] at hchi
    rw [hcongr]
    calc _ ≤ Kp i * -Real.circleAverage
          (fun z ↦ Real.log ‖artAlgEval m β z (ys i z) / (M : ℂ)‖) z₁ (r i / 8) := hMH
      _ ≤ Kp i * (K i * -Real.circleAverage (fun z ↦ Real.log ‖HF z‖) z₁ (ε / 4 / 8)) :=
          mul_le_mul_of_nonneg_left hchi (hKp0 i)
      _ ≤ Kp i * (K i * (K₂ * μ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMHF (hK i)) (hKp0 i)
      _ = Kp i * K i * K₂ * μ := by ring
  have hsumI : ∑ i, -Real.circleAverage
      (fun z ↦ Real.log ‖artAlgEval m β z (yl i z) / (M : ℂ)‖) z₁ r₁ ≤ S * K₂ * μ := by
    calc _ ≤ ∑ i, Kp i * K i * K₂ * μ := Finset.sum_le_sum fun i _ ↦ hI i
      _ = S * K₂ * μ := by rw [hS, Finset.sum_mul, Finset.sum_mul]
  have hkey : (τ : ℝ) * Real.log (R / ε) ≤ Kt * μ := by
    have h₁ := hB.trans (mul_le_mul_of_nonneg_left (hSp.trans hsumI) hK₀0)
    have h₂ : Kt * μ = K₀ * (S * K₂ * μ) + μ := by
      rw [hKt]
      ring
    linarith
  -- the final algebra
  have hlogR : Real.log (R / ε) = Real.log R - Real.log ε := Real.log_div (by linarith) hε.ne'
  have hinv : Kt⁻¹ * ((τ : ℝ) * Real.log (R / ε)) ≤ μ := by
    have := mul_le_mul_of_nonneg_left hkey (inv_nonneg.2 hKt0.le)
    rwa [← mul_assoc Kt⁻¹ Kt μ, inv_mul_cancel₀ hKt0.ne', one_mul] at this
  have hexp : Real.log M - (τ : ℝ) * (Kt⁻¹ * Real.log R - -(1 - Kt⁻¹) * Real.log ε) =
      Real.log M - τ * Real.log ε - Kt⁻¹ * ((τ : ℝ) * Real.log (R / ε)) := by
    rw [hlogR]
    ring
  rw [hexp]
  linarith

end Ising3D
