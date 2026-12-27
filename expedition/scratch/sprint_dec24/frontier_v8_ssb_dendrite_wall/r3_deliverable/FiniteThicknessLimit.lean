/-
Mathematical core of the finite-thickness study.  Checked with Lean 4.34.1 and Mathlib.
The theorems are about abstract weights, envelopes and kinetic laws.  That the numerical tables satisfy
the hypotheses is checked separately in exact rational arithmetic.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Set

/-! ### Finite thickness -/

/-- A weight that grows with the thickness ratio gives an intensity that grows with it, for any nonnegative
traction.  The intensity is a quadrature sum with nonnegative node weights `q`. -/
theorem thickness_monotone {ι : Type*} (X : Finset ι) (q w₁ w₂ s : ι → ℝ) (hq : ∀ x ∈ X, 0 ≤ q x)
    (hw : ∀ x ∈ X, w₁ x ≤ w₂ x) (hs : ∀ x ∈ X, 0 ≤ s x) :
    ∑ x ∈ X, q x * (w₁ x * s x) ≤ ∑ x ∈ X, q x * (w₂ x * s x) :=
  Finset.sum_le_sum fun x hx =>
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hw x hx) (hs x hx)) (hq x hx)

/-- Interpolating linearly in the thickness ratio keeps the ordering of the tabulated weights. -/
theorem table_monotone {p q r s t : ℝ} (hpq : p ≤ q) (hst : s ≤ t) (hr : r = q - p) :
    p + s * r ≤ p + t * r := by
  have : 0 ≤ r := by linarith
  nlinarith [mul_le_mul_of_nonneg_right hst this]

/-- A relative kernel error `e` costs at most `e` times the load plus `e` times the shielding. -/
theorem kernel_allowance {K L S L' S' e lim : ℝ} (hK : K = L - S)
    (hL : L ≤ (1 + e) * L') (hS : (1 - e) * S' ≤ S) (h : (1 + e) * L' - (1 - e) * S' ≤ lim) : K ≤ lim := by
  linarith

/-! ### Every depth, not just sampled depths -/

/-- Mean-value enclosure: the midpoint value plus slope bound times half-width covers the interval. -/
theorem lipschitz_envelope {f f' : ℝ → ℝ} {u v m r C B : ℝ}
    (hd : ∀ x ∈ Icc u v, HasDerivWithinAt f (f' x) (Icc u v) x) (hC : ∀ x ∈ Icc u v, |f' x| ≤ C)
    (hm : m ∈ Icc u v) (hr : ∀ x ∈ Icc u v, |x - m| ≤ r) (hB : f m + C * r ≤ B) :
    ∀ x ∈ Icc u v, f x ≤ B := by
  intro x hx
  have h := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun y hy => by simpa [Real.norm_eq_abs] using hC y hy) hm hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h
  have hC0 : 0 ≤ C := le_trans (abs_nonneg _) (hC m hm)
  have h2 := mul_le_mul_of_nonneg_left (hr x hx) hC0
  have h3 := le_abs_self (f x - f m)
  linarith

/-- Finitely many covered intervals give a bound at every depth of their union. -/
theorem cover_envelope {ι : Type*} (s : Finset ι) (u v : ι → ℝ) {f : ℝ → ℝ} {a b B : ℝ}
    (hcov : Icc a b ⊆ ⋃ i ∈ s, Icc (u i) (v i)) (h : ∀ i ∈ s, ∀ x ∈ Icc (u i) (v i), f x ≤ B) :
    ∀ x ∈ Icc a b, f x ≤ B := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
  exact h i hi x hxi

/-! ### No profile can beat the bound -/

/-- Weak duality for a plate in force balance.  `μ` weights crack depths, `c` is the compression relative
to the most tensile point (so `c ≥ 0`) and its total is the core tension times the half thickness, `T * H`.
If the weighted shielding per unit compression is at most `S`, the weighted load cannot exceed
the weighted limit plus `S * T * H`. -/
theorem shielding_budget {ι κ : Type*} (A : Finset κ) (X : Finset ι) (μ L : κ → ℝ) (c : ι → ℝ)
    (h : κ → ι → ℝ) (lim S T H : ℝ) (hμ : ∀ a ∈ A, 0 ≤ μ a) (hc : ∀ x ∈ X, 0 ≤ c x)
    (hS : ∀ x ∈ X, ∑ a ∈ A, μ a * h a x ≤ S) (hbal : ∑ x ∈ X, c x = T * H)
    (hK : ∀ a ∈ A, L a - ∑ x ∈ X, h a x * c x ≤ lim) :
    ∑ a ∈ A, μ a * L a ≤ lim * ∑ a ∈ A, μ a + S * (T * H) := by
  have h1 : ∑ a ∈ A, μ a * L a ≤ ∑ a ∈ A, (μ a * lim + μ a * ∑ x ∈ X, h a x * c x) :=
    Finset.sum_le_sum fun a ha => by
      have := mul_le_mul_of_nonneg_left (hK a ha) (hμ a ha)
      nlinarith
  have h2 : ∑ a ∈ A, μ a * ∑ x ∈ X, h a x * c x = ∑ x ∈ X, (∑ a ∈ A, μ a * h a x) * c x := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ x ∈ X, (∑ a ∈ A, μ a * h a x) * c x ≤ ∑ x ∈ X, S * c x :=
    Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hS x hx) (hc x hx)
  rw [← Finset.mul_sum, hbal] at h3
  rw [Finset.sum_add_distrib, h2, ← Finset.sum_mul] at h1
  linarith

/-- Contrapositive used for the current ceiling: too much weighted load means some depth fails. -/
theorem some_depth_fails {ι κ : Type*} (A : Finset κ) (X : Finset ι) (μ L : κ → ℝ) (c : ι → ℝ)
    (h : κ → ι → ℝ) (lim S T H : ℝ) (hμ : ∀ a ∈ A, 0 ≤ μ a) (hc : ∀ x ∈ X, 0 ≤ c x)
    (hS : ∀ x ∈ X, ∑ a ∈ A, μ a * h a x ≤ S) (hbal : ∑ x ∈ X, c x = T * H)
    (hbig : lim * ∑ a ∈ A, μ a + S * (T * H) < ∑ a ∈ A, μ a * L a) :
    ∃ a ∈ A, lim < L a - ∑ x ∈ X, h a x * c x := by
  by_contra hno
  push Not at hno
  exact absurd (shielding_budget A X μ L c h lim S T H hμ hc hS hbal hno) (not_le.2 hbig)

/-! ### Pulses against direct current -/

/-- Periodic balance with kinetics affine in the current.  `φ` falls strictly with pressure (influx minus
drain at the mean current).  A cycle that stays below the DC level would gain lithium, so the peak reaches it. -/
theorem affine_pulse_peak {ι : Type*} (s : Finset ι) (w x y : ι → ℝ) (φ : ℝ → ℝ) (b xb Y : ℝ)
    (hφ : StrictAnti φ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1) (hx : ∑ i ∈ s, w i * x i = xb)
    (hY : φ Y = 0) (hbal : ∑ i ∈ s, w i * (b * (x i - xb) + φ (y i)) = 0) : ∃ i ∈ s, Y ≤ y i := by
  by_contra h
  push Not at h
  have h0 : ∑ i ∈ s, w i * φ (y i) = 0 := by
    have e : ∑ i ∈ s, w i * (b * (x i - xb) + φ (y i)) =
        b * (∑ i ∈ s, w i * x i - xb * ∑ i ∈ s, w i) + ∑ i ∈ s, w i * φ (y i) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e, hx, hs] at hbal
    linarith
  obtain ⟨k, hk, hwk⟩ : ∃ i ∈ s, 0 < w i := by
    by_contra hc
    push Not at hc
    linarith [Finset.sum_nonpos hc]
  have hpos : ∀ i ∈ s, 0 < φ (y i) := fun i hi => hY ▸ hφ (h i hi)
  have : 0 < ∑ i ∈ s, w i * φ (y i) :=
    Finset.sum_pos' (fun i hi => mul_nonneg (hw i hi) (hpos i hi).le) ⟨k, hk, mul_pos hwk (hpos k hk)⟩
  linarith

/-- Kinetics convex in the current at fixed pressure: rapid pulsing never lowers the balance level. -/
theorem convex_pulse_floor {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (g : ℝ → ℝ → ℝ) (drain : ℝ → ℝ)
    (Y y : ℝ) (hg : ConvexOn ℝ univ fun u => g u Y) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i = 1)
    (hY : g (∑ i ∈ s, w i * x i) Y = drain Y)
    (hanti : StrictAnti fun z => ∑ i ∈ s, w i * g (x i) z - drain z)
    (hy : ∑ i ∈ s, w i * g (x i) y - drain y = 0) : Y ≤ y := by
  by_contra h
  push Not at h
  have j := hg.map_sum_le hw hs (fun i _ => mem_univ (x i))
  simp only [smul_eq_mul] at j
  have := hanti h
  simp only at this
  linarith

/-- The exact split in the fast limit: the balance level falls below DC if and only if the averaged influx at
the DC level is less than the influx at the averaged current.  The drain law does not enter the sign. -/
theorem fast_pulse_iff {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (g : ℝ → ℝ → ℝ) (drain : ℝ → ℝ)
    (xb Y y : ℝ) (hY : g xb Y = drain Y)
    (hanti : StrictAnti fun z => ∑ i ∈ s, w i * g (x i) z - drain z)
    (hy : ∑ i ∈ s, w i * g (x i) y - drain y = 0) :
    y < Y ↔ ∑ i ∈ s, w i * g (x i) Y < g xb Y := by
  have h : (∑ i ∈ s, w i * g (x i) Y - drain Y < ∑ i ∈ s, w i * g (x i) y - drain y) ↔ y < Y :=
    hanti.lt_iff_gt
  rw [hy] at h
  rw [hY, ← h, sub_neg]

/-- Two-level wave of unit mean with duty `D` and off ratio `r`: its third moment over its variance. -/
theorem two_level_moments {D r : ℝ} (hD : D ≠ 0) :
    D * ((1 - D) * (1 - r) / D) + (1 - D) * (r - 1) = 0 ∧
    D * ((1 - D) * (1 - r) / D) ^ 3 + (1 - D) * (r - 1) ^ 3 =
      (D * ((1 - D) * (1 - r) / D) ^ 2 + (1 - D) * (r - 1) ^ 2) * ((1 - r) * (1 - 2 * D) / D) := by
  constructor <;> field_simp <;> ring

/-- Small-signal boundary.  With ohmic ratio `z`, the third-order influx gap is negative exactly when
`((1+z)^3-1)(1-r)(1-2D)/D < 3`. -/
theorem small_signal_boundary {D r z var : ℝ} (hv : 0 < var) :
    ((1 + z) ^ 3 - 1) * (var * ((1 - r) * (1 - 2 * D) / D)) - 3 * var < 0 ↔
      ((1 + z) ^ 3 - 1) * ((1 - r) * (1 - 2 * D) / D) < 3 := by
  constructor <;> intro h <;> nlinarith

/-- At half duty or more the boundary is never crossed: a fast wave gains at every ohmic ratio. -/
theorem long_duty_always_gains {D r z : ℝ} (hD : 1 / 2 ≤ D) (hr : r ≤ 1) (hz : 0 ≤ z) :
    ((1 + z) ^ 3 - 1) * ((1 - r) * (1 - 2 * D) / D) < 3 := by
  have hD0 : 0 < D := by linarith
  have h1 : (1 - r) * (1 - 2 * D) / D ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hD0.le
  have h2 : 0 ≤ (1 + z) ^ 3 - 1 := by
    have : (1 + z) ^ 3 - 1 = z * (3 + 3 * z + z ^ 2) := by ring
    rw [this]; positivity
  linarith [mul_nonpos_of_nonneg_of_nonpos h2 h1]

/-- Cap on any waveform at a blocked wall: the averaged `sqrt(1+x²)` is at most one plus the charge moved. -/
theorem charge_moved_cap {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hs : ∑ i ∈ s, w i = 1) : ∑ i ∈ s, w i * Real.sqrt (1 + x i ^ 2) ≤ 1 + ∑ i ∈ s, w i * |x i| := by
  have e : 1 + ∑ i ∈ s, w i * |x i| = ∑ i ∈ s, (w i + w i * |x i|) := by
    rw [Finset.sum_add_distrib, hs]
  rw [e]
  refine Finset.sum_le_sum fun i hi => ?_
  have : Real.sqrt (1 + x i ^ 2) ≤ 1 + |x i| := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  nlinarith [mul_le_mul_of_nonneg_left this (hw i hi)]

#print axioms thickness_monotone
#print axioms table_monotone
#print axioms kernel_allowance
#print axioms lipschitz_envelope
#print axioms cover_envelope
#print axioms shielding_budget
#print axioms some_depth_fails
#print axioms affine_pulse_peak
#print axioms convex_pulse_floor
#print axioms fast_pulse_iff
#print axioms two_level_moments
#print axioms small_signal_boundary
#print axioms long_duty_always_gains
#print axioms charge_moved_cap
