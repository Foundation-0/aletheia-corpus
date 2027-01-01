import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A regular interval followed by free evolution

Self-contained Lean 4.34.1 port of the comparison argument from
FreeContinuation.lean and the ball contraction from GlobalBounds.lean.
The specialization to actual L⁴ flows is in WallPaths and WallTransfer.
-/

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace WallComparison

section Ball
variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]

theorem ball_contraction (F : E → E) (r : ℝ) (hr : 0 ≤ r) (h0 : ‖F 0‖ ≤ r/2)
    (lip : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x - F y‖ ≤ ‖x-y‖/2) :
    ∃! x, ‖x‖ ≤ r ∧ F x = x := by
  let s := Metric.closedBall (0:E) r
  have mem (x : E) : x ∈ s ↔ ‖x‖ ≤ r := by
    simp [s, Metric.mem_closedBall, dist_zero_right]
  have hmem : (0:E) ∈ s := (mem 0).mpr (by simpa only [norm_zero] using hr)
  have hs : MapsTo F s s := by
    intro x hx
    have hw := (mem x).mp hx
    have h := lip x 0 hw ((mem 0).mp hmem)
    rw [sub_zero] at h
    apply (mem _).mpr
    have ht := norm_add_le (F x-F 0) (F 0)
    rw [sub_add_cancel] at ht
    linarith
  have hc : ContractingWith (1/2 : ℝ≥0) (hs.restrict F s s) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (F x.val) (F y.val) ≤ ((1/2 : ℝ≥0) : ℝ) * dist x.val y.val
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    linarith [lip x.val y.val ((mem _).mp x.property) ((mem _).mp y.property)]
  have complete : IsComplete s := Metric.isClosed_closedBall.isComplete
  obtain ⟨x,hx,hfix,_⟩ := ContractingWith.exists_fixedPoint' complete hs hc hmem
    (edist_ne_top _ _)
  refine ⟨x,⟨(mem x).mp hx,hfix⟩,?_⟩
  rintro y ⟨hy, hfy⟩
  have h := lip y x hy ((mem _).mp hx)
  change F x = x at hfix
  rw [hfy, hfix] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)]))

end Ball

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {ι : Type*}

/-- Vanishing after every fixed observation, with no supremum over tests. -/
def LocallyZero (q : ι → X →ₗ[ℝ] F) (v : ℕ → X) : Prop :=
  ∀ i, Tendsto (fun n => q i (v n)) atTop (𝓝 0)

/-- The ordinary bilinear estimate implies a Lipschitz bound on a ball. -/
theorem quadratic_difference (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (C : ℝ)
    (bd : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖) (x y : X) :
    ‖B x x - B y y‖ ≤ C * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  have eq : B x x - B y y = B (x-y) x + B y (x-y) := by
    rw [map_sub, LinearMap.sub_apply, map_sub]
    abel
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add (bd (x-y) x) (bd y (x-y))).trans_eq (by ring))

/-- The exponential weight may be put on either input slot.
These two linear estimates give the weighted hypothesis of transfer. -/
theorem weighted_difference (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (D : X ≃L[ℝ] X)
    (c M : ℝ) (hc : 0 ≤ c) (small : 4*c*M ≤ 1)
    (hl : ∀ x y, ‖D (B x y)‖ ≤ c * ‖D x‖ * ‖y‖)
    (hr : ∀ x y, ‖D (B x y)‖ ≤ c * ‖x‖ * ‖D y‖)
    (x y : X) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ‖D (B x x - B y y)‖ ≤ ‖D (x-y)‖/2 := by
  have eq : B x x - B y y = B (x-y) x + B y (x-y) := by
    rw [map_sub, LinearMap.sub_apply, map_sub]
    abel
  rw [eq, map_add]
  have h : c*(‖x‖+‖y‖) ≤ 1/2 := by
    linarith only [small, mul_le_mul_of_nonneg_left (add_le_add hx hy) hc]
  apply le_trans (norm_add_le _ _)
  linarith only [hl (x-y) x, hr y (x-y),
    mul_le_mul_of_nonneg_right h (norm_nonneg (D (x-y)))]

/-- Picard iterates, starting from zero independently in each domain. -/
def iterate (T : ℕ → X → X) : ℕ → ℕ → X
  | 0 => fun _ => 0
  | k+1 => fun n => T n (iterate T k n)

/-- Closure under uniform approximation in the full path norm. -/
theorem local_limit (q : ι → X →ₗ[ℝ] F) (hq : ∀ i x, ‖q i x‖ ≤ ‖x‖)
    (v : ℕ → X) (V : ℕ → ℕ → X) (A : ℝ)
    (approx : ∀ k n, ‖v n - V k n‖ ≤ (1/2 : ℝ)^k * A)
    (vanish : ∀ k, LocallyZero q (V k)) :
    LocallyZero q v := by
  intro i
  rw [Metric.tendsto_nhds]
  intro ε hε
  have dec : Tendsto (fun k : ℕ => (1/2 : ℝ)^k * A) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).mul_const A
  obtain ⟨k,hk⟩ := (dec.eventually (gt_mem_nhds (half_pos hε))).exists
  filter_upwards [Metric.tendsto_nhds.mp (vanish k i) (ε/2) (half_pos hε)] with n hn
  have diff : dist (q i (v n)) (q i (V k n)) < ε/2 := by
    rw [dist_eq_norm, ← map_sub]
    exact ((hq i _).trans (approx k n)).trans_lt hk
  exact (dist_triangle (q i (v n)) (q i (V k n)) 0).trans_lt
    ((add_lt_add diff hn).trans_eq (add_halves ε))

variable [CompleteSpace X]

/-- A small full-path error need only tend to zero locally. Preserve
that local convergence through the nonlinear small-solution step. -/
theorem small_remainder (q : ι → X →ₗ[ℝ] F) (hq : ∀ i x, ‖q i x‖ ≤ ‖x‖)
    (B : ℕ → X →ₗ[ℝ] X →ₗ[ℝ] X) (r : ℕ → X)
    (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 < δ) (small : 12*C*δ ≤ 1/2)
    (bd : ∀ n x y, ‖B n x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hr : ∀ n, ‖r n‖ ≤ 3*δ) (lr : LocallyZero q r)
    (localB : ∀ v, (∀ n, ‖v n‖ ≤ 6*δ) → LocallyZero q v →
      LocallyZero q (fun n => B n (v n) (v n))) :
    ∃ w : ℕ → X, LocallyZero q w ∧
      ∀ n, ‖w n‖ ≤ 6*δ ∧ r n + B n (w n) (w n) = w n := by
  let T : ℕ → X → X := fun n x => r n + B n x x
  have z (n) : ‖T n 0‖ ≤ 6*δ/2 := by
    simpa [T, show 6*δ/2 = 3*δ by ring] using hr n
  have lip (n : ℕ) (x y : X) (hx : ‖x‖ ≤ 6*δ) (hy : ‖y‖ ≤ 6*δ) :
      ‖T n x - T n y‖ ≤ ‖x-y‖/2 := by
    have h : C * (‖x‖ + ‖y‖) ≤ 1/2 := by
      linarith only [small, mul_le_mul_of_nonneg_left (add_le_add hx hy) hc]
    dsimp only [T]
    rw [add_sub_add_left_eq_sub]
    exact (quadratic_difference (B n) C (bd n) x y).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring))
  have ex (n : ℕ) := (ball_contraction (T n) (6*δ)
    (by positivity) (z n) (lip n)).exists
  choose w hw using ex
  have stage (k : ℕ) : (∀ n, ‖iterate T k n‖ ≤ 6*δ) ∧ LocallyZero q (iterate T k) := by
    induction k with
    | zero =>
      refine ⟨fun n => by simp only [iterate,norm_zero]; positivity, fun i => ?_⟩
      simp only [iterate,map_zero]
      exact tendsto_const_nhds
    | succ k ih =>
      refine ⟨?_,fun i => ?_⟩
      · intro n
        have h := lip n (iterate T k n) 0 (ih.1 n) (by rw [norm_zero]; positivity)
        rw [sub_zero] at h
        have h' := norm_add_le (T n (iterate T k n) - T n 0) (T n 0)
        rw [sub_add_cancel] at h'
        rw [iterate]
        linarith only [h', h, ih.1 n, z n]
      · simpa only [iterate,T,map_add,add_zero] using
          (lr i).add (localB (iterate T k) ih.1 ih.2 i)
  have appr (k : ℕ) (n : ℕ) :
      ‖w n - iterate T k n‖ ≤ (1/2 : ℝ)^k * (6*δ) := by
    induction k with
    | zero => simpa only [iterate,sub_zero,pow_zero,one_mul] using (hw n).1
    | succ k ih =>
      have h := lip n (w n) (iterate T k n) (hw n).1 ((stage k).1 n)
      rw [(hw n).2] at h
      rw [iterate,pow_succ]
      linarith only [h, ih]
  exact ⟨w, local_limit q hq w _ _ appr (fun k => (stage k).2), hw⟩

/-- Correct an approximate fixed point using a change of norm. The
weight only has to make the map contractive near this bounded path. -/
theorem weighted_correction (G : X → X) (a : X) (D : X ≃L[ℝ] X) (η δ : ℝ)
    (hη : 0 < η) (inv : ∀ x, ‖x‖ ≤ η → ‖D.symm x‖ ≤ δ)
    (residual : ‖D (G a - a)‖ ≤ η/2)
    (lip : ∀ x y, ‖x-a‖ ≤ δ → ‖y-a‖ ≤ δ →
       ‖D (G x - G y)‖ ≤ ‖D (x-y)‖/2) :
    ∃ u, G u = u ∧ ‖u-a‖ ≤ δ := by
  let H := fun x => D (G (a + D.symm x) - a)
  have at_zero : ‖H 0‖ ≤ η/2 := by simpa [H] using residual
  have hc (x y : X) (hx : ‖x‖ ≤ η) (hy : ‖y‖ ≤ η) :
      ‖H x - H y‖ ≤ ‖x-y‖/2 := by
    have h := lip (a + D.symm x) (a + D.symm y)
      (by simpa using inv x hx) (by simpa using inv y hy)
    dsimp only [H]
    rw [← map_sub, sub_sub_sub_cancel_right]
    rw [add_sub_add_left_eq_sub, map_sub D (D.symm x), D.apply_symm_apply,
      D.apply_symm_apply] at h
    exact h
  obtain ⟨x,⟨hx,ex⟩,_⟩ := ball_contraction H η hη.le at_zero hc
  refine ⟨a+D.symm x, ?_, by simpa using inv x hx⟩
  have e : G (a+D.symm x) - a = D.symm x := by
    apply D.injective
    rw [D.apply_symm_apply]
    exact ex
  exact (sub_eq_iff_eq_add.mp e).trans (add_comm _ _)

omit [CompleteSpace X] in
/-- The cancellation producing the small residual. No global limit of
the free remainders or of their squares is required. -/
theorem residual_limit
    (B : ℕ → X →ₗ[ℝ] X →ₗ[ℝ] X) (a U : X) (p r w : ℕ → X)
    (hw : ∀ n, r n + B n (w n) (w n) = w n)
    (hp : Tendsto p atTop (𝓝 0))
    (pure : Tendsto (fun n => B n U U) atTop (𝓝 (U-a)))
    (left : Tendsto (fun n => B n U (w n)) atTop (𝓝 0))
    (right : Tendsto (fun n => B n (w n) U) atTop (𝓝 0)) :
    Tendsto (fun n => a + r n + p n + B n (U+w n) (U+w n) - (U+w n)) atTop (𝓝 0) := by
  have aux : Tendsto (fun _ : ℕ => U-a) atTop (𝓝 (U-a)) := tendsto_const_nhds
  have h := ((hp.add (pure.sub aux)).add left).add right
  simp only [sub_self,add_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  have he : B n (w n) (w n) = w n - r n := by
    rw [eq_sub_iff_add_eq, add_comm]
    exact hw n
  simp only [map_add,LinearMap.add_apply, he]
  abel

set_option maxHeartbeats 900000 in
/-- The nonlinear comparison at receding walls. The full interval path
extends each solution linearly after θ. The bound on the weighted
differences follows from the integrable time kernel on a bounded ball,
with the weight chosen after the limiting regular path is fixed. -/
theorem transfer (q : ι → X →ₗ[ℝ] F) (hq : ∀ i x, ‖q i x‖ ≤ ‖x‖)
    (B : ℕ → X →ₗ[ℝ] X →ₗ[ℝ] X) (a U : X) (p r : ℕ → X)
    (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 < δ) (small : 12*C*δ ≤ 1/2)
    (bd : ∀ n x y, ‖B n x y‖ ≤ C * ‖x‖ * ‖y‖)
    (hr : ∀ n, ‖r n‖ ≤ 3*δ) (lr : LocallyZero q r)
    (localB : ∀ v, (∀ n, ‖v n‖ ≤ 6*δ) → LocallyZero q v →
      LocallyZero q (fun n => B n (v n) (v n)))
    (hp : Tendsto p atTop (𝓝 0))
    (pure : Tendsto (fun n => B n U U) atTop (𝓝 (U-a)))
    (mixed : ∀ v, (∀ n, ‖v n‖ ≤ 6*δ) → LocallyZero q v →
      Tendsto (fun n => B n U (v n)) atTop (𝓝 0) ∧
      Tendsto (fun n => B n (v n) U) atTop (𝓝 0))
    (D : X ≃L[ℝ] X)
    (weighted : ∀ n x y, ‖x‖ ≤ ‖U‖ + 7*δ → ‖y‖ ≤ ‖U‖ + 7*δ →
      ‖D (B n x x - B n y y)‖ ≤ ‖D (x-y)‖/2) :
    ∀ᶠ n in atTop, ∃ u, a + r n + p n + B n u u = u ∧ ‖u-U‖ ≤ 7*δ := by
  obtain ⟨w,hw,sol⟩ := small_remainder q hq B r C δ hc hd small bd hr lr localB
  obtain ⟨left,right⟩ := mixed w (fun n => (sol n).1) hw
  have hr0 := residual_limit B a U p r w (fun n => (sol n).2) hp pure left right
  let G := fun n x => a + r n + p n + B n x x
  have hlim : Tendsto (fun n => D (G n (U+w n) - (U+w n))) atTop (𝓝 0) := by
    simpa only [map_zero,Function.comp_def,G] using
      (show Tendsto D (𝓝 0) (𝓝 (D 0)) from D.continuous.continuousAt).comp hr0
  have hsymm : ContinuousAt D.symm (0:X) := D.symm.continuous.continuousAt
  obtain ⟨ε,hε,near⟩ := Metric.continuousAt_iff.mp hsymm δ hd
  have inv (x : X) (hx : ‖x‖ ≤ ε/2) : ‖D.symm x‖ ≤ δ := by
    have h := near (show dist x (0:X) < ε by rw [dist_zero_right]; linarith)
    simpa only [map_zero,dist_zero_right] using h.le
  filter_upwards [Metric.tendsto_nhds.mp hlim (ε/2/2) (half_pos (half_pos hε))] with n hn
  rw [dist_zero_right] at hn
  have triangle (x : X) (h : ‖x-(U+w n)‖ ≤ δ) : ‖x-U‖ ≤ 7*δ := by
    have k := norm_add_le (x-(U+w n)) (w n)
    rw [show x-(U+w n)+w n = x-U by abel] at k
    linarith only [k, h, (sol n).1]
  have bound (x : X) (h : ‖x-(U+w n)‖ ≤ δ) : ‖x‖ ≤ ‖U‖ + 7*δ := by
    have k := norm_add_le (x-U) U
    rw [sub_add_cancel] at k
    linarith only [k, triangle x h]
  have lip (x y : X) (hx : ‖x-(U+w n)‖ ≤ δ) (hy : ‖y-(U+w n)‖ ≤ δ) :
      ‖D (G n x - G n y)‖ ≤ ‖D (x-y)‖/2 := by
    dsimp only [G]
    rw [add_sub_add_left_eq_sub]
    exact weighted n x y (bound x hx) (bound y hy)
  obtain ⟨u,hu,b⟩ := weighted_correction (G n) (U+w n) D (ε/2) δ
    (half_pos hε) inv hn.le lip
  exact ⟨u,hu,triangle u b⟩

omit [NormedSpace ℝ X] [CompleteSpace X] in
/-- The rescaled output consists of the *whole next free path*. The
application uses Z v (t) = zoom (v (θ + λ² t)), with λ^(1/4) ≤ 1/20.
The target is the heat path of a pose. -/
theorem rescaled_return {Y : Type*} [NormedAddCommGroup Y]
    (U : X) (G : ℕ → X → X) (Z : X → Y) (target : Y)
    (δ : ℝ) (hd : 0 < δ)
    (fixed : ∀ᶠ n in atTop, ∃ u, G n u = u ∧ ‖u-U‖ ≤ 7*δ)
    (zoom : ∀ v, ‖Z v - Z U‖ ≤ ‖v-U‖/20)
    (pose : ‖Z U - target‖ ≤ δ/8) :
    ∀ᶠ n in atTop, ∃ u, G n u = u ∧ ‖u‖ ≤ ‖U‖ + 7*δ ∧ ‖Z u - target‖ < δ/2 := by
  filter_upwards [fixed] with n hn
  obtain ⟨u,hu,b⟩ := hn
  refine ⟨u,hu,?_,?_⟩
  · have k := norm_add_le (u-U) U
    rw [sub_add_cancel] at k
    linarith only [b, k]
  · have k := norm_add_le (Z u - Z U) (Z U - target)
    rw [sub_add_sub_cancel] at k
    linarith only [hd, b, zoom u, pose, k]

#print axioms ball_contraction
#print axioms quadratic_difference
#print axioms weighted_difference
#print axioms local_limit
#print axioms small_remainder
#print axioms weighted_correction
#print axioms residual_limit
#print axioms transfer
#print axioms rescaled_return
end WallComparison
end
