import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
Reduced thin-front model of a detached divertor leg.

`seed K q n l b L` is the impurity fraction that holds a thin radiation front at a place where the
field is `b` times its X-point value: `(q b)^2 = K f n^2 T^2 L` with `T^(7/2)` proportional to `q l`.
`r` is the leg length over the main-chamber length and `R` the total flux expansion.
These theorems are about this reduced model. The full model is handled by interval arithmetic elsewhere.
-/

open Set Filter Topology

noncomputable section

/-- Impurity fraction needed to hold the front. -/
def seed (K q n l b L : ℝ) : ℝ := (q * b) ^ 2 / (K * n ^ 2 * (q * l) ^ (4 / 7 : ℝ) * L)

/-- Ratio of the X-point limit to the detachment threshold in the reduced model. -/
def ratio (r R : ℝ) : ℝ := R ^ 2 * (1 + r * (1 + 1 / R)) ^ (4 / 7 : ℝ)

theorem rpow_four_sevenths (x : ℝ) (hx : 0 ≤ x) : (x ^ (4 / 7 : ℝ)) ^ 7 = x ^ 4 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast]
  norm_num

/-- More upstream density or more radiating capacity lowers the impurity fraction needed. -/
theorem seed_antitone {K q n n' l b L L' : ℝ} (hK : 0 < K) (hq : 0 < q) (hn : 0 < n) (hl : 0 < l)
    (hL : 0 < L) (hnn : n ≤ n') (hLL : L ≤ L') : seed K q n' l b L' ≤ seed K q n l b L := by
  unfold seed
  have h1 : 0 < (q * l) ^ (4 / 7 : ℝ) := Real.rpow_pos_of_pos (mul_pos hq hl) _
  have h2 : n ^ 2 ≤ n' ^ 2 := pow_le_pow_left₀ hn.le hnn 2
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  gcongr

/-- A power factor `m` multiplies the requirement by `m^(10/7)`. -/
theorem seed_power_step {K q n l b L m : ℝ} (hK : 0 < K) (hq : 0 < q) (hn : 0 < n) (hl : 0 < l)
    (hL : 0 < L) (hm : 0 < m) :
    seed K (m * q) n l b L = m ^ (10 / 7 : ℝ) * seed K q n l b L := by
  unfold seed
  have h1 : 0 < (q * l) ^ (4 / 7 : ℝ) := Real.rpow_pos_of_pos (mul_pos hq hl) _
  have h2 : 0 < m ^ (4 / 7 : ℝ) := Real.rpow_pos_of_pos hm _
  have h3 : (m * q * l) ^ (4 / 7 : ℝ) = m ^ (4 / 7 : ℝ) * (q * l) ^ (4 / 7 : ℝ) := by
    rw [mul_assoc, Real.mul_rpow hm.le (mul_pos hq hl).le]
  have h4 : m ^ (10 / 7 : ℝ) * m ^ (4 / 7 : ℝ) = m ^ 2 := by
    rw [← Real.rpow_add hm, ← Real.rpow_natCast]
    norm_num
  rw [h3, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]
  calc (m * q * b) ^ 2 * (K * n ^ 2 * (q * l) ^ (4 / 7 : ℝ) * L)
      = m ^ 2 * ((q * b) ^ 2 * (K * n ^ 2 * (q * l) ^ (4 / 7 : ℝ) * L)) := by ring
    _ = m ^ (10 / 7 : ℝ) * (q * b) ^ 2 * (K * n ^ 2 * (m ^ (4 / 7 : ℝ) * (q * l) ^ (4 / 7 : ℝ)) * L) := by
        rw [← h4]; ring

/-- The window law: front at the X-point against front at the target. -/
theorem window_law {K q n Lm Ld R L : ℝ} (hK : 0 < K) (hq : 0 < q) (hn : 0 < n) (hLm : 0 < Lm)
    (hLd : 0 ≤ Ld) (hR : 0 < R) (hL : 0 < L) :
    seed K q n (Lm / 2) 1 L / seed K q n (Lm / 2 + Ld * (1 + 1 / R) / 2) (1 / R) L
      = ratio (Ld / Lm) R := by
  unfold seed ratio
  have hx : 0 < 1 + Ld / Lm * (1 + 1 / R) := by positivity
  have h1 : 0 < (q * (Lm / 2)) ^ (4 / 7 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have h2 : (q * (Lm / 2 + Ld * (1 + 1 / R) / 2)) ^ (4 / 7 : ℝ)
      = (q * (Lm / 2)) ^ (4 / 7 : ℝ) * (1 + Ld / Lm * (1 + 1 / R)) ^ (4 / 7 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hx.le]
    congr 1
    field_simp
  have h3 : 0 < (1 + Ld / Lm * (1 + 1 / R)) ^ (4 / 7 : ℝ) := Real.rpow_pos_of_pos hx _
  rw [h2]
  field_simp

theorem ratio_pos {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) : 0 < ratio r R := by
  unfold ratio
  have : 0 < 1 + r * (1 + 1 / R) := by positivity
  exact mul_pos (by positivity) (Real.rpow_pos_of_pos this _)

/-- The seventh power is a polynomial, so rational cases can be decided exactly. -/
theorem ratio_pow_seven {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) :
    ratio r R ^ 7 = R ^ 10 * ((1 + r) * R + r) ^ 4 := by
  unfold ratio
  rw [mul_pow, rpow_four_sevenths _ (by positivity)]
  field_simp
  ring

/-- Total flux expansion strictly widens the window. -/
theorem ratio_strictMono {r R R' : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (h : R < R') :
    ratio r R < ratio r R' := by
  have hR' := hR.trans h
  refine lt_of_pow_lt_pow_left₀ 7 (ratio_pos hr hR').le ?_
  rw [ratio_pow_seven hr hR, ratio_pow_seven hr hR']
  have h1 : R ^ 10 < R' ^ 10 := pow_lt_pow_left₀ h hR.le (by norm_num)
  have h2 : (1 + r) * R + r ≤ (1 + r) * R' + r := by nlinarith
  have h3 : 0 < (1 + r) * R + r := by nlinarith
  have h4 := pow_le_pow_left₀ h3.le h2 4
  calc R ^ 10 * ((1 + r) * R + r) ^ 4 < R' ^ 10 * ((1 + r) * R + r) ^ 4 :=
        mul_lt_mul_of_pos_right h1 (by positivity)
    _ ≤ R' ^ 10 * ((1 + r) * R' + r) ^ 4 := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The gain from flux expansion lies between `R^(10/7)` and `R^2`, stated for seventh powers. -/
theorem ratio_gain_bounds {r R : ℝ} (hr : 0 ≤ r) (hR : 1 ≤ R) :
    ratio r 1 ^ 7 * R ^ 10 ≤ ratio r R ^ 7 ∧ ratio r R ^ 7 ≤ ratio r 1 ^ 7 * R ^ 14 := by
  have h0 : (0 : ℝ) < R := by linarith
  rw [ratio_pow_seven hr h0, ratio_pow_seven hr one_pos]
  have a : (1 + r) * 1 + r ≤ (1 + r) * R + r := by nlinarith
  have b : (1 + r) * R + r ≤ ((1 + r) * 1 + r) * R := by nlinarith
  have a4 := pow_le_pow_left₀ (by positivity) a 4
  have b4 := pow_le_pow_left₀ (by positivity) b 4
  constructor
  · calc 1 ^ 10 * ((1 + r) * 1 + r) ^ 4 * R ^ 10 = R ^ 10 * ((1 + r) * 1 + r) ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left a4 (by positivity)
  · calc R ^ 10 * ((1 + r) * R + r) ^ 4 ≤ R ^ 10 * (((1 + r) * 1 + r) * R) ^ 4 :=
        mul_le_mul_of_nonneg_left b4 (by positivity)
      _ = _ := by ring

/-- With the seeding fixed at the X-point limit, a power step by `m` keeps the front in the leg
exactly when `m^10` does not exceed the seventh power of the ratio. -/
theorem step_threshold {r R m : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hm : 0 < m) :
    m ^ (10 / 7 : ℝ) ≤ ratio r R ↔ m ^ 10 ≤ R ^ 10 * ((1 + r) * R + r) ^ 4 := by
  have h : (m ^ (10 / 7 : ℝ)) ^ 7 = m ^ 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le, ← Real.rpow_natCast]
    norm_num
  rw [← ratio_pow_seven hr hR, ← h]
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg hm.le _) (ratio_pos hr hR).le (by norm_num)).symm

/-- For a leg one quarter of the main length, a doubling needs `R` between 1.45 and 1.5. -/
theorem double_step_bracket :
    ¬ (2 : ℝ) ^ (10 / 7 : ℝ) ≤ ratio (1 / 4) (29 / 20) ∧ (2 : ℝ) ^ (10 / 7 : ℝ) ≤ ratio (1 / 4) (3 / 2) := by
  constructor
  · rw [step_threshold (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [step_threshold (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- For the same leg a tripling needs `R` between 2 and 2.01. -/
theorem triple_step_bracket :
    ¬ (3 : ℝ) ^ (10 / 7 : ℝ) ≤ ratio (1 / 4) 2 ∧ (3 : ℝ) ^ (10 / 7 : ℝ) ≤ ratio (1 / 4) (201 / 100) := by
  constructor
  · rw [step_threshold (by norm_num) (by norm_num) (by norm_num)]; norm_num
  · rw [step_threshold (by norm_num) (by norm_num) (by norm_num)]; norm_num

/-- In the leg the requirement rises as the front moves from the target (`z=0`) to the X-point (`z=1`). -/
theorem leg_requirement_increasing {r c z z' : ℝ} (hr : 0 ≤ r) (hc : 0 < c) (hc1 : c ≤ 1) (h0 : 0 ≤ z)
    (h : z < z') (h1 : z' ≤ 1) :
    (c + (1 - c) * z) ^ 2 / (1 + r * ((1 - z) * (1 + (c + (1 - c) * z)))) ^ (4 / 7 : ℝ)
      < (c + (1 - c) * z') ^ 2 / (1 + r * ((1 - z') * (1 + (c + (1 - c) * z')))) ^ (4 / 7 : ℝ) ∨
    (c = 1 ∧ r = 0) := by
  by_cases hdeg : c = 1 ∧ r = 0
  · exact Or.inr hdeg
  left
  have hb : 0 < c + (1 - c) * z := by nlinarith [mul_nonneg (sub_nonneg.2 hc1) h0]
  have hbb : c + (1 - c) * z ≤ c + (1 - c) * z' := by nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_pos.2 h).le]
  have hb' : 0 < c + (1 - c) * z' := lt_of_lt_of_le hb hbb
  have hm : (1 - z') * (1 + (c + (1 - c) * z')) < (1 - z) * (1 + (c + (1 - c) * z)) := by
    have : (1 - z) * (1 + (c + (1 - c) * z)) - (1 - z') * (1 + (c + (1 - c) * z'))
        = (z' - z) * (2 * c + (1 - c) * (z + z')) := by ring
    have h2 : 0 < 2 * c + (1 - c) * (z + z') := by
      nlinarith [mul_nonneg (sub_nonneg.2 hc1) (by linarith : 0 ≤ z + z')]
    nlinarith [mul_pos (sub_pos.2 h) h2]
  have hp' : 0 ≤ (1 - z') * (1 + (c + (1 - c) * z')) := mul_nonneg (by linarith) (by linarith)
  have hB' : 0 < 1 + r * ((1 - z') * (1 + (c + (1 - c) * z'))) := by positivity
  have hBB : 1 + r * ((1 - z') * (1 + (c + (1 - c) * z'))) ≤ 1 + r * ((1 - z) * (1 + (c + (1 - c) * z))) := by
    nlinarith [mul_le_mul_of_nonneg_left hm.le hr]
  have hE' := Real.rpow_pos_of_pos hB' (4 / 7 : ℝ)
  have hE := Real.rpow_le_rpow hB'.le hBB (by norm_num : (0 : ℝ) ≤ 4 / 7)
  have hsq : (c + (1 - c) * z) ^ 2 ≤ (c + (1 - c) * z') ^ 2 := pow_le_pow_left₀ hb.le hbb 2
  rcases lt_or_eq_of_le hc1 with hlt | heq
  · have hs : (c + (1 - c) * z) ^ 2 < (c + (1 - c) * z') ^ 2 :=
      pow_lt_pow_left₀ (by nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 h)]) hb.le (by norm_num)
    exact div_lt_div₀ hs hE (by positivity) hE'
  · have hr0 : 0 < r := lt_of_le_of_ne hr fun e => hdeg ⟨heq, e.symm⟩
    have hBs : 1 + r * ((1 - z') * (1 + (c + (1 - c) * z'))) < 1 + r * ((1 - z) * (1 + (c + (1 - c) * z))) := by
      nlinarith [mul_lt_mul_of_pos_left hm hr0]
    exact div_lt_div₀' hsq (Real.rpow_lt_rpow hB'.le hBs (by norm_num)) (by positivity) hE'

/-- Above the X-point the requirement `(1-y)^(6/7)` falls with height. -/
theorem requirement_decreasing_above_X : StrictAntiOn (fun y : ℝ => (1 - y) ^ (6 / 7 : ℝ)) (Icc 0 1) := by
  intro a ha b hb hab
  exact Real.rpow_lt_rpow (by linarith [hb.2]) (by linarith) (by norm_num)

/-- Fold criterion for a front with velocity of the sign of `f - F s`. If the requirement `F` rises
through the equilibrium the front returns; if it falls the front runs away. -/
theorem front_fold_criterion {F : ℝ → ℝ} {s f d : ℝ} (hF : HasDerivAt F d s) (he : F s = f) :
    (0 < d → (∀ᶠ x in 𝓝[>] s, f - F x < 0) ∧ ∀ᶠ x in 𝓝[<] s, 0 < f - F x) ∧
    (d < 0 → (∀ᶠ x in 𝓝[>] s, 0 < f - F x) ∧ ∀ᶠ x in 𝓝[<] s, f - F x < 0) := by
  have hs := hasDerivAt_iff_tendsto_slope.1 hF
  have hr : 𝓝[>] s ≤ 𝓝[≠] s := nhdsWithin_mono _ fun x hx => ne_of_gt hx
  have hl : 𝓝[<] s ≤ 𝓝[≠] s := nhdsWithin_mono _ fun x hx => ne_of_lt hx
  have key : ∀ x, x ≠ s → F x - f = slope F s x * (x - s) := by
    intro x hx
    rw [slope_def_field, he, div_mul_cancel₀ _ (sub_ne_zero.2 hx)]
  constructor
  · intro hd
    have hp := hs.eventually (lt_mem_nhds hd)
    constructor
    · filter_upwards [hr hp, self_mem_nhdsWithin] with x h1 h2
      have h3 : s < x := h2
      nlinarith [key x h3.ne', mul_pos h1 (sub_pos.2 h3)]
    · filter_upwards [hl hp, self_mem_nhdsWithin] with x h1 h2
      have h3 : x < s := h2
      nlinarith [key x h3.ne, mul_pos h1 (sub_pos.2 h3)]
  · intro hd
    have hp := hs.eventually (gt_mem_nhds hd)
    constructor
    · filter_upwards [hr hp, self_mem_nhdsWithin] with x h1 h2
      have h3 : s < x := h2
      nlinarith [key x h3.ne', mul_pos (neg_pos.2 h1) (sub_pos.2 h3)]
    · filter_upwards [hl hp, self_mem_nhdsWithin] with x h1 h2
      have h3 : x < s := h2
      nlinarith [key x h3.ne, mul_pos (neg_pos.2 h1) (sub_pos.2 h3)]

/-- If the attached branch `phi` is continuous and climbs past the X-point limit, every impurity
fraction in the detached window also has an attached steady state. -/
theorem window_is_bistable {phi : ℝ → ℝ} {a b fX : ℝ} (hab : a ≤ b) (hc : ContinuousOn phi (Icc a b))
    (hb : fX < phi b) : ∀ f ∈ Icc (phi a) fX, ∃ T ∈ Icc a b, phi T = f := fun _ hf =>
  intermediate_value_Icc hab hc ⟨hf.1, hf.2.trans hb.le⟩

/-- A two-species blend of fixed composition has a window ratio between those of the pure species.
`A`, `B` are capacities at the target threshold and `A'`, `B'` at the X-point limit. -/
theorem blend_window_between {w A B A' B' : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1)
    (hA' : 0 < A') (hB' : 0 < B') :
    min (A / A') (B / B') ≤ (w * A + (1 - w) * B) / (w * A' + (1 - w) * B') ∧
    (w * A + (1 - w) * B) / (w * A' + (1 - w) * B') ≤ max (A / A') (B / B') := by
  have hw : 0 ≤ 1 - w := by linarith
  have hD : 0 < w * A' + (1 - w) * B' := by
    rcases h0.eq_or_lt with h | h
    · rw [← h]; linarith
    · have := mul_pos h hA'
      have := mul_nonneg hw hB'.le
      linarith
  have a1 := (le_div_iff₀ hA').1 (min_le_left (A / A') (B / B'))
  have b1 := (le_div_iff₀ hB').1 (min_le_right (A / A') (B / B'))
  have a2 := (div_le_iff₀ hA').1 (le_max_left (A / A') (B / B'))
  have b2 := (div_le_iff₀ hB').1 (le_max_right (A / A') (B / B'))
  constructor
  · rw [le_div_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left a1 h0, mul_le_mul_of_nonneg_left b1 hw]
  · rw [div_le_iff₀ hD]
    nlinarith [mul_le_mul_of_nonneg_left a2 h0, mul_le_mul_of_nonneg_left b2 hw]

/-- A blend supplying capacity `C` costs at least as much `Z_eff` as the cheaper pure species. -/
theorem blend_cost_ge_best {x y A B a b C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hA : 0 < A) (hB : 0 < B)
    (hC : x * A + y * B = C) : C * min (a / A) (b / B) ≤ x * a + y * b := by
  have h1 := (le_div_iff₀ hA).1 (min_le_left (a / A) (b / B))
  have h2 := (le_div_iff₀ hB).1 (min_le_right (a / A) (b / B))
  rw [← hC]
  nlinarith [mul_le_mul_of_nonneg_left h1 hx, mul_le_mul_of_nonneg_left h2 hy]

/-- Core ceiling: a rise of `Z_eff` by `f Z (Z-1) / e` stays within `D` exactly when the divertor
enrichment `e` reaches `f Z (Z-1) / D`. -/
theorem enrichment_needed {f Z e D : ℝ} (he : 0 < e) (hD : 0 < D) :
    f * Z * (Z - 1) / e ≤ D ↔ f * Z * (Z - 1) / D ≤ e := by
  rw [div_le_iff₀ he, div_le_iff₀ hD, mul_comm D e]

/-- An energy store filled at a net rate of at most `P` cannot reach `E1` before `E1 / P`. -/
theorem buffer_time {E : ℝ → ℝ} {P E1 t : ℝ} (hP : 0 < P) (ht : 0 ≤ t) (hE : Differentiable ℝ E)
    (hd : ∀ x, deriv E x ≤ P) (h0 : E 0 = 0) (h1 : E t = E1) : E1 / P ≤ t := by
  have h := image_sub_le_mul_sub_of_deriv_le hE hd ht
  rw [h0, h1] at h
  rw [div_le_iff₀ hP]
  linarith

end

#print axioms rpow_four_sevenths
#print axioms seed_antitone
#print axioms seed_power_step
#print axioms window_law
#print axioms ratio_pos
#print axioms ratio_pow_seven
#print axioms ratio_strictMono
#print axioms ratio_gain_bounds
#print axioms step_threshold
#print axioms double_step_bracket
#print axioms triple_step_bracket
#print axioms leg_requirement_increasing
#print axioms requirement_decreasing_above_X
#print axioms front_fold_criterion
#print axioms window_is_bistable
#print axioms blend_window_between
#print axioms blend_cost_ge_best
#print axioms enrichment_needed
#print axioms buffer_time
