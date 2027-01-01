import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-
  Stable returns and finite-mode ensembles, Lean 4.19.0 / mathlib v4.19.0.
  This file formalizes the abstract iteration and probability arguments.
  The PDE return, compactness and approximation estimates remain inputs.
-/

open Filter Topology MeasureTheory

noncomputable section
namespace StableReturns

/-- The safe region retains room both for the next unit of diffusion time
    and for a ball of twice the current length. Time is in viscosity units. -/
def Safe {X : Type*} [MetricSpace X] (o : X) (T R : ℝ)
    (t : ℝ) (x : X) (r : ℝ) : Prop :=
  0 ≤ t ∧ 0 < r ∧ t + r^2 ≤ T ∧ dist o x + 2*r ≤ R

/-- Safe region at the next visit. -/
theorem safe_step {X : Type*} [MetricSpace X] {o x y : X}
    {T R t r s q : ℝ} (h : Safe o T R t x r)
    (hq : 0 < q) (hq' : q ≤ 1/4)
    (ht : t + r^2/4 ≤ s) (ht' : s ≤ t + 3*r^2/4) (hy : dist x y ≤ r) :
    Safe o T R s y (q*r) := by
  rcases h with ⟨ht0, hr, hT, hR⟩
  have hqr : q*r ≤ r/4 := by nlinarith
  have hp := mul_pos hq hr
  have hs : (q*r)^2 ≤ (r/4)^2 := by nlinarith
  refine ⟨?_, hp, ?_, ?_⟩
  · nlinarith [sq_nonneg r]
  · nlinarith [sq_nonneg r]
  · linarith [dist_triangle o x y]

/-- A local return is existential. No continuous or measurable choice of next
    time, site, or pose is assumed. Good records the analytic admissibility. -/
structure Returns {X : Type*} [MetricSpace X] (o : X) (T R q m : ℝ)
    (Good : ℝ → X → ℝ → Prop) (mass : ℝ → ℝ) : Prop where
  positive : 0 < q
  small : q ≤ 1/4
  lower : 0 < m
  observed : ∀ t x r, Safe o T R t x r → Good t x r → m ≤ r * mass t
  step : ∀ t x r, Safe o T R t x r → Good t x r →
    ∃ s y, t + r^2/4 ≤ s ∧ s ≤ t + 3*r^2/4 ∧ dist x y ≤ r ∧ Good s y (q*r)

variable {X : Type*} [MetricSpace X] {o : X} {T R q m : ℝ}
    {Good : ℝ → X → ℝ → Prop} {mass : ℝ → ℝ}

theorem visits (P : Returns o T R q m Good mass) {t₀ r₀ : ℝ} {x₀ : X}
    (h₀ : Safe o T R t₀ x₀ r₀) (g₀ : Good t₀ x₀ r₀) (n : ℕ) :
    ∃ t x, Safe o T R t x (q^n*r₀) ∧ Good t x (q^n*r₀) := by
  induction n with
  | zero => simpa using (show ∃ t x, Safe o T R t x r₀ ∧ Good t x r₀ from ⟨_, _, h₀, g₀⟩)
  | succ n ih =>
    obtain ⟨t, x, hs, hg⟩ := ih
    obtain ⟨s, y, hl, hu, hd, gy⟩ := P.step t x _ hs hg
    rw [pow_succ', mul_assoc]
    exact ⟨s, y, safe_step hs P.positive P.small hl hu hd, gy⟩

/-- With mass equal to the fourth power of the normalized L4 norm this
    excludes every bounded continuation before the deadline. -/
theorem unbounded_before (P : Returns o T R q m Good mass) {t₀ r₀ : ℝ} {x₀ : X}
    (h₀ : Safe o T R t₀ x₀ r₀) (g₀ : Good t₀ x₀ r₀) (B : ℝ) :
    ∃ t, 0 ≤ t ∧ t < T ∧ B < mass t := by
  have qlim := tendsto_pow_atTop_nhds_zero_of_lt_one P.positive.le
    (show q < 1 by linarith [P.small])
  have hlim : Tendsto (fun n : ℕ => q^n * r₀ * B) atTop (𝓝 0) := by
    simpa using (qlim.mul_const r₀).mul_const B
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds P.lower)).exists
  obtain ⟨t, x, hs, hg⟩ := visits P h₀ g₀ n
  have hlow := P.observed t x _ hs hg
  rcases hs with ⟨ht, hr, hT, _⟩
  refine ⟨t, ht, by nlinarith, ?_⟩
  change q^n * r₀ * B < m at hn
  exact lt_of_mul_lt_mul_left (hn.trans_le hlow) hr.le

/-- A contradiction proof of uniformity. If arbitrarily large indices
    admitted counterexamples, choose one at each level, contradicting
    the stated sequential estimate. -/
theorem uniform_by_sequences {A : Type*} (Allowed : ℕ → A → Prop) (Works : ℕ → A → Prop)
    (sequential : ∀ u : ℕ → A, (∀ n, Allowed n (u n)) → ∃ n, Works n (u n)) :
    ∃ n, ∀ a, Allowed n a → Works n a := by
  classical
  by_contra h
  push_neg at h
  choose u hu using h
  obtain ⟨n, hw⟩ := sequential u (fun n => (hu n).1)
  exact (hu n).2 hw

/-- If the post-rescaling free path discrepancy is bounded by a small
    multiple of the possible noncompact remainder, plus a vanishing error,
    the next data enter the smaller tube. -/
theorem absorb_defect {δ α C : ℝ} (hδ : 0 < δ)
    (budget : α * (3*δ + C*(6*δ)^2) < δ/4)
    {d e : ℕ → ℝ} (small : Tendsto e atTop (𝓝 0))
    (estimate : ∀ᶠ n in atTop, d n ≤ δ/8 + α * (3*δ + C*(6*δ)^2 + e n)) :
    ∀ᶠ n in atTop, d n ≤ δ/2 := by
  have hlim : Tendsto (fun n => α * e n) atTop (𝓝 0) := by
    simpa using small.const_mul α
  filter_upwards [estimate, hlim.eventually (gt_mem_nhds (show 0 < δ/8 by linarith))] with n hn he
  change α * e n < δ/8 at he
  linarith

/-- Projection and full support. The finite-dimensional coefficient spaces
    may have different dimensions at each N. No measurability of an
    intersection indexed by all viscosities is required. -/
theorem open_counterevent
    {Z : Type*} [TopologicalSpace Z] {I : Type*} (K : Set I) (regular : Z → I → Prop)
    (C : ℕ → Type*) [∀ n, TopologicalSpace (C n)] [∀ n, MeasurableSpace (C n)]
    (μ : ∀ n, Measure (C n)) [∀ n, (μ n).IsOpenPosMeasure]
    (realize : ∀ n, C n → Z) (hc : ∀ n, Continuous (realize n))
    (p : ∀ n, C n) {z : Z} (approx : Tendsto (fun n => realize n (p n)) atTop (𝓝 z))
    {U : Set Z} (hU : IsOpen U) (hz : z ∈ U)
    (breaks : ∀ w ∈ U, ∀ i ∈ K, ¬ regular w i)
    (hK : K.Nonempty) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∃ V : Set (C n), IsOpen V ∧ p n ∈ V ∧ 0 < μ n V ∧
        ∀ x ∈ V, ∀ i ∈ K, ¬ regular (realize n x) i) ∧
      ¬ (∀ᵐ x ∂μ n, ∀ i ∈ K, regular (realize n x) i) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (approx.eventually (hU.mem_nhds hz))
  refine ⟨N, fun n hn => ?_⟩
  let V := realize n ⁻¹' U
  have ho : IsOpen V := hU.preimage (hc n)
  have hp : p n ∈ V := hN n hn
  have hpos := ho.measure_pos (μ n) ⟨p n, hp⟩
  refine ⟨⟨V,ho,hp,hpos,fun x hx => breaks _ hx⟩, ?_⟩
  intro hae
  have null := ae_iff.1 hae
  have inc : V ⊆ {x | ¬ ∀ i ∈ K, regular (realize n x) i} := by
    obtain ⟨i, hi⟩ := hK
    intro x hx h
    exact breaks _ hx _ hi (h i hi)
  exact (not_le_of_gt hpos) ((measure_mono inc).trans null.le)

#print axioms safe_step
#print axioms visits
#print axioms unbounded_before
#print axioms uniform_by_sequences
#print axioms absorb_defect
#print axioms open_counterevent
end StableReturns
