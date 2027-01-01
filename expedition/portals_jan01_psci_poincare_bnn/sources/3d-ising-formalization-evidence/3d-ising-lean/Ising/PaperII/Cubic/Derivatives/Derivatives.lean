import Ising.PaperII.Cubic.Derivatives.Enclosure
import Ising.PaperII.Cubic.Derivatives.Convex

/-!
# One-sided derivative enclosures (stage AH)

`manuscript/cubic_ising_ams.tex`, Theorem 9.1 (`bulk:derivative-enclosure`, tex 1817-1923),
inventory entry I50. Fix a direction `i`, a coupling vector `K ∈ ℝ³` and write
`q(s) = p₃(K + s e_i)`.

* `cubAH_convexOn_line`: `q` is convex on `ℝ` (restriction of the convex `p₃`).
* `cubAH_tendsto_leftSecant`, `cubAH_tendsto_rightSecant`: the one-sided partial derivatives
  `∂_i^∓ p₃(K)` exist; they are the one-sided derivatives of `q` at `0` (Mathlib's
  `ConvexOn.hasDerivWithinAt_leftDeriv_of_mem_interior` and its right analogue, i.e. the
  monotonicity of secant slopes of a convex function).
* `cubAH_secant_chain`: `(q(0) - q(-h))/h ≤ q'_-(0) ≤ q'_+(0) ≤ (q(h) - q(0))/h` for `h > 0`
  (tex 1893-1898).
* `cubAH_derivative_enclosure`: eq. `bulk:derivative-enclosure-eq`,
  `d^-_{L,h}(K) ≤ ∂_i^- p₃(K) ≤ ∂_i^+ p₃(K) ≤ d^+_{L,h}(K)` for `L ≥ 1`, `h > 0`.
* `cubAH_leftSecant_sub_dminus`, `cubAH_dplus_sub_rightSecant`: the computed secants differ from
  the exact ones by at most `(2ε_L(K) + 2ε_L(K ∓ h e_i))/h ≤ 4 C_*/(L h)` (tex 1906-1916).
* `cubAH_tendsto_dminus`, `cubAH_tendsto_dplus`: if `h_L > 0`, `h_L → 0` and `L h_L → ∞`, then
  `d^-_{L,h_L}(K) → ∂_i^- p₃(K)` and `d^+_{L,h_L}(K) → ∂_i^+ p₃(K)` (tex 1834-1836, 1917-1922).
-/

set_option autoImplicit false

namespace Ising3D

noncomputable section

open Finset Filter Topology

/-- The restriction `s ↦ p₃(K + s e_i)` of the real pressure to a coordinate line is convex
on `ℝ`. -/
theorem cubAH_convexOn_line (K : Fin 3 → ℝ) (i : Fin 3) :
    ConvexOn ℝ Set.univ fun s : ℝ ↦ cubAH_p3 (K + s • Pi.single i 1) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have e : K + (a • x + b • y) • (Pi.single i 1 : Fin 3 → ℝ) =
      a • (K + x • (Pi.single i 1 : Fin 3 → ℝ)) + b • (K + y • (Pi.single i 1 : Fin 3 → ℝ)) := by
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (-(K j)) * hab
  show cubAH_p3 (K + (a • x + b • y) • (Pi.single i 1 : Fin 3 → ℝ)) ≤
    a • cubAH_p3 (K + x • (Pi.single i 1 : Fin 3 → ℝ)) +
      b • cubAH_p3 (K + y • (Pi.single i 1 : Fin 3 → ℝ))
  rw [e]
  exact cubAH_convexOn_p3.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- The right secant at `K` is the slope of `q(s) = p₃(K + s e_i)` on `[0, h]`. -/
theorem cubAH_rightSecant_eq (K : Fin 3 → ℝ) (i : Fin 3) (h : ℝ) :
    (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h =
      slope (fun s : ℝ ↦ cubAH_p3 (K + s • Pi.single i 1)) 0 h := by
  simp only [slope_def_field, sub_zero, zero_smul, add_zero]

/-- The left secant at `K` is the slope of `q(s) = p₃(K + s e_i)` on `[-h, 0]`. -/
theorem cubAH_leftSecant_eq (K : Fin 3 → ℝ) (i : Fin 3) (h : ℝ) :
    (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h =
      slope (fun s : ℝ ↦ cubAH_p3 (K + s • Pi.single i 1)) (-h) 0 := by
  simp only [slope_def_field, zero_smul, add_zero, zero_sub, neg_neg, neg_smul,
    ← sub_eq_add_neg]

/-- **Existence of the right partial derivative**: the right secants of `p₃` converge, as
`h ↓ 0`, to the right derivative of `q(s) = p₃(K + s e_i)` at `0`. -/
theorem cubAH_tendsto_rightSecant (K : Fin 3 → ℝ) (i : Fin 3) :
    Tendsto (fun h : ℝ ↦ (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h) (𝓝[>] 0)
      (𝓝 (derivWithin (fun s : ℝ ↦ cubAH_p3 (K + s • Pi.single i 1)) (Set.Ioi 0) 0)) := by
  have hd := (cubAH_convexOn_line K i).hasDerivWithinAt_rightDeriv_of_mem_interior
    (x := 0) (by simp)
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi] at hd
  exact hd.congr fun h ↦ (cubAH_rightSecant_eq K i h).symm

/-- **Existence of the left partial derivative**: the left secants of `p₃` converge, as
`h ↓ 0`, to the left derivative of `q(s) = p₃(K + s e_i)` at `0`. -/
theorem cubAH_tendsto_leftSecant (K : Fin 3 → ℝ) (i : Fin 3) :
    Tendsto (fun h : ℝ ↦ (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h) (𝓝[>] 0)
      (𝓝 (derivWithin (fun s : ℝ ↦ cubAH_p3 (K + s • Pi.single i 1)) (Set.Iio 0) 0)) := by
  have hd := (cubAH_convexOn_line K i).hasDerivWithinAt_leftDeriv_of_mem_interior
    (x := 0) (by simp)
  rw [hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Iio] at hd
  have hneg : Tendsto (fun h : ℝ ↦ -h) (𝓝[>] 0) (𝓝[<] 0) := by
    simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
  refine (hd.comp hneg).congr fun h ↦ ?_
  rw [cubAH_leftSecant_eq, Function.comp_apply, slope_comm]

/-- The left partial derivative `∂_i^- p₃(K)` is the left derivative of `q` at `0`. -/
theorem cubAH_leftPartial_eq (K : Fin 3 → ℝ) (i : Fin 3) :
    cubAH_leftPartial cubAH_p3 i K =
      derivWithin (fun s : ℝ ↦ cubAH_p3 (K + s • Pi.single i 1)) (Set.Iio 0) 0 :=
  (cubAH_tendsto_leftSecant K i).limUnder_eq

/-- The right partial derivative `∂_i^+ p₃(K)` is the right derivative of `q` at `0`. -/
theorem cubAH_rightPartial_eq (K : Fin 3 → ℝ) (i : Fin 3) :
    cubAH_rightPartial cubAH_p3 i K =
      derivWithin (fun s : ℝ ↦ cubAH_p3 (K + s • Pi.single i 1)) (Set.Ioi 0) 0 :=
  (cubAH_tendsto_rightSecant K i).limUnder_eq

/-- The one-sided partial derivatives of `p₃` exist: the left and right secants converge to
`∂_i^- p₃(K)` and `∂_i^+ p₃(K)` as `h ↓ 0`. -/
theorem cubAH_partials_exist (K : Fin 3 → ℝ) (i : Fin 3) :
    Tendsto (fun h : ℝ ↦ (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h) (𝓝[>] 0)
        (𝓝 (cubAH_leftPartial cubAH_p3 i K)) ∧
      Tendsto (fun h : ℝ ↦ (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h) (𝓝[>] 0)
        (𝓝 (cubAH_rightPartial cubAH_p3 i K)) := by
  rw [cubAH_leftPartial_eq, cubAH_rightPartial_eq]
  exact ⟨cubAH_tendsto_leftSecant K i, cubAH_tendsto_rightSecant K i⟩

/-- The secant chain of a convex function (tex 1893-1898): for `h > 0`,
`(p₃(K) - p₃(K - h e_i))/h ≤ ∂_i^- p₃(K) ≤ ∂_i^+ p₃(K) ≤ (p₃(K + h e_i) - p₃(K))/h`. -/
theorem cubAH_secant_chain (K : Fin 3 → ℝ) (i : Fin 3) {h : ℝ} (hh : 0 < h) :
    (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h ≤ cubAH_leftPartial cubAH_p3 i K ∧
      cubAH_leftPartial cubAH_p3 i K ≤ cubAH_rightPartial cubAH_p3 i K ∧
      cubAH_rightPartial cubAH_p3 i K ≤ (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h := by
  have hq := cubAH_convexOn_line K i
  have h0 : (0 : ℝ) ∈ interior Set.univ := by simp
  rw [cubAH_leftPartial_eq, cubAH_rightPartial_eq, cubAH_leftSecant_eq, cubAH_rightSecant_eq]
  exact ⟨hq.slope_le_leftDeriv_of_mem_interior (Set.mem_univ _) h0 (by linarith),
    hq.leftDeriv_le_rightDeriv_of_mem_interior h0,
    hq.rightDeriv_le_slope_of_mem_interior h0 (Set.mem_univ _) hh⟩

/-- `d^-_{L,h}(K)` is at most the exact left secant (substitute the endpoint estimates
`p_L^-(K) ≤ p₃(K)` and `p₃(K - h e_i) ≤ p_L^+(K - h e_i)`). -/
theorem cubAH_dminus_le_secant (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) (i : Fin 3) {h : ℝ}
    (hh : 0 < h) :
    cubAH_dminus L i h K ≤ (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h := by
  have h1 := (cubAH_enclosure L hL K).1
  have h2 := (cubAH_enclosure L hL (K - h • Pi.single i 1)).2
  exact div_le_div_of_nonneg_right (by linarith) hh.le

/-- `d^+_{L,h}(K)` is at least the exact right secant. -/
theorem cubAH_secant_le_dplus (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) (i : Fin 3) {h : ℝ}
    (hh : 0 < h) :
    (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h ≤ cubAH_dplus L i h K := by
  have h1 := (cubAH_enclosure L hL K).1
  have h2 := (cubAH_enclosure L hL (K + h • Pi.single i 1)).2
  exact div_le_div_of_nonneg_right (by linarith) hh.le

/-- **One-sided derivative enclosure** (eq. `bulk:derivative-enclosure-eq`): for `L ≥ 1` and
`h > 0`, `d^-_{L,h}(K) ≤ ∂_i^- p₃(K) ≤ ∂_i^+ p₃(K) ≤ d^+_{L,h}(K)`. -/
theorem cubAH_derivative_enclosure (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) (i : Fin 3) {h : ℝ}
    (hh : 0 < h) :
    cubAH_dminus L i h K ≤ cubAH_leftPartial cubAH_p3 i K ∧
      cubAH_leftPartial cubAH_p3 i K ≤ cubAH_rightPartial cubAH_p3 i K ∧
      cubAH_rightPartial cubAH_p3 i K ≤ cubAH_dplus L i h K := by
  obtain ⟨c1, c2, c3⟩ := cubAH_secant_chain K i hh
  exact ⟨(cubAH_dminus_le_secant L hL K i hh).trans c1, c2,
    c3.trans (cubAH_secant_le_dplus L hL K i hh)⟩

/-- The computed lower secant differs from the exact one by at most
`(2ε_L(K) + 2ε_L(K - h e_i))/h ≤ 4 C_*/(L h)` (tex 1906-1913); the difference is
nonnegative. -/
theorem cubAH_leftSecant_sub_dminus (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) (i : Fin 3) {h : ℝ}
    (hh : 0 < h) :
    0 ≤ (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h - cubAH_dminus L i h K ∧
      (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h - cubAH_dminus L i h K ≤
        (2 * cubAH_eps L K + 2 * cubAH_eps L (K - h • Pi.single i 1)) / h ∧
      (2 * cubAH_eps L K + 2 * cubAH_eps L (K - h • Pi.single i 1)) / h ≤
        4 * cubAH_Cstar / (L * h) := by
  obtain ⟨a1, a2, -, -⟩ := cubAH_gap_bounds L hL K
  obtain ⟨-, -, b1, b2⟩ := cubAH_gap_bounds L hL (K - h • Pi.single i 1)
  have e : (cubAH_p3 K - cubAH_p3 (K - h • Pi.single i 1)) / h - cubAH_dminus L i h K =
      ((cubAH_p3 K - cubAH_pminus L K) +
        (cubAH_pplus L (K - h • Pi.single i 1) - cubAH_p3 (K - h • Pi.single i 1))) / h := by
    rw [cubAH_dminus, div_sub_div_same]
    congr 1
    ring
  have hc1 := cubAH_eps_le L K
  have hc2 := cubAH_eps_le L (K - h • Pi.single i 1)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [e]
  refine ⟨div_nonneg (by linarith) hh.le, div_le_div_of_nonneg_right (by linarith) hh.le, ?_⟩
  rw [div_le_div_iff₀ hh (mul_pos hL0 hh)]
  have hC : 2 * cubAH_eps L K + 2 * cubAH_eps L (K - h • Pi.single i 1) ≤
      4 * cubAH_Cstar / L := by
    have : 4 * cubAH_Cstar / L = 2 * (cubAH_Cstar / L) + 2 * (cubAH_Cstar / L) := by ring
    rw [this]
    linarith
  calc (2 * cubAH_eps L K + 2 * cubAH_eps L (K - h • Pi.single i 1)) * (L * h)
      ≤ 4 * cubAH_Cstar / L * (L * h) :=
        mul_le_mul_of_nonneg_right hC (mul_pos hL0 hh).le
    _ = 4 * cubAH_Cstar * h := by field_simp

/-- The computed upper secant differs from the exact one by at most
`(2ε_L(K + h e_i) + 2ε_L(K))/h ≤ 4 C_*/(L h)` (tex 1914-1915); the difference is
nonnegative. -/
theorem cubAH_dplus_sub_rightSecant (L : ℕ) (hL : 1 ≤ L) (K : Fin 3 → ℝ) (i : Fin 3) {h : ℝ}
    (hh : 0 < h) :
    0 ≤ cubAH_dplus L i h K - (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h ∧
      cubAH_dplus L i h K - (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h ≤
        (2 * cubAH_eps L (K + h • Pi.single i 1) + 2 * cubAH_eps L K) / h ∧
      (2 * cubAH_eps L (K + h • Pi.single i 1) + 2 * cubAH_eps L K) / h ≤
        4 * cubAH_Cstar / (L * h) := by
  obtain ⟨a1, a2, -, -⟩ := cubAH_gap_bounds L hL K
  obtain ⟨-, -, b1, b2⟩ := cubAH_gap_bounds L hL (K + h • Pi.single i 1)
  have e : cubAH_dplus L i h K - (cubAH_p3 (K + h • Pi.single i 1) - cubAH_p3 K) / h =
      ((cubAH_pplus L (K + h • Pi.single i 1) - cubAH_p3 (K + h • Pi.single i 1)) +
        (cubAH_p3 K - cubAH_pminus L K)) / h := by
    rw [cubAH_dplus, div_sub_div_same]
    congr 1
    ring
  have hc1 := cubAH_eps_le L K
  have hc2 := cubAH_eps_le L (K + h • Pi.single i 1)
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  rw [e]
  refine ⟨div_nonneg (by linarith) hh.le, div_le_div_of_nonneg_right (by linarith) hh.le, ?_⟩
  rw [div_le_div_iff₀ hh (mul_pos hL0 hh)]
  have hC : 2 * cubAH_eps L (K + h • Pi.single i 1) + 2 * cubAH_eps L K ≤
      4 * cubAH_Cstar / L := by
    have : 4 * cubAH_Cstar / L = 2 * (cubAH_Cstar / L) + 2 * (cubAH_Cstar / L) := by ring
    rw [this]
    linarith
  calc (2 * cubAH_eps L (K + h • Pi.single i 1) + 2 * cubAH_eps L K) * (L * h)
      ≤ 4 * cubAH_Cstar / L * (L * h) :=
        mul_le_mul_of_nonneg_right hC (mul_pos hL0 hh).le
    _ = 4 * cubAH_Cstar * h := by field_simp

/-- If `h_L > 0`, `h_L → 0` and `L h_L → ∞`, then `4 C_*/(L h_L) → 0`. -/
theorem cubAH_tendsto_err (hL : ℕ → ℝ) (hinf : Tendsto (fun L : ℕ ↦ (L : ℝ) * hL L) atTop atTop) :
    Tendsto (fun L : ℕ ↦ 4 * cubAH_Cstar / ((L : ℝ) * hL L)) atTop (𝓝 0) := by
  have h := hinf.inv_tendsto_atTop.const_mul (4 * cubAH_Cstar)
  rw [mul_zero] at h
  exact h.congr fun L ↦ by simp [div_eq_mul_inv]

/-- **Convergence of the lower bound** (tex 1834-1836): if `h_L > 0`, `h_L → 0` and
`L h_L → ∞`, then `d^-_{L,h_L}(K) → ∂_i^- p₃(K)`. -/
theorem cubAH_tendsto_dminus (K : Fin 3 → ℝ) (i : Fin 3) (hL : ℕ → ℝ) (hpos : ∀ L, 0 < hL L)
    (h0 : Tendsto hL atTop (𝓝 0)) (hinf : Tendsto (fun L : ℕ ↦ (L : ℝ) * hL L) atTop atTop) :
    Tendsto (fun L : ℕ ↦ cubAH_dminus L i (hL L) K) atTop
      (𝓝 (cubAH_leftPartial cubAH_p3 i K)) := by
  have hgt : Tendsto hL atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hpos⟩
  have hsec := ((cubAH_partials_exist K i).1).comp hgt
  have hdiff : Tendsto (fun L : ℕ ↦
      (cubAH_p3 K - cubAH_p3 (K - hL L • Pi.single i 1)) / hL L - cubAH_dminus L i (hL L) K)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (cubAH_tendsto_err hL hinf)
    · filter_upwards [eventually_ge_atTop 1] with L hL1
      exact (cubAH_leftSecant_sub_dminus L hL1 K i (hpos L)).1
    · filter_upwards [eventually_ge_atTop 1] with L hL1
      obtain ⟨-, b, c⟩ := cubAH_leftSecant_sub_dminus L hL1 K i (hpos L)
      exact b.trans c
  have h := hsec.sub hdiff
  rw [sub_zero] at h
  exact h.congr fun L ↦ by simp

/-- **Convergence of the upper bound** (tex 1834-1836): if `h_L > 0`, `h_L → 0` and
`L h_L → ∞`, then `d^+_{L,h_L}(K) → ∂_i^+ p₃(K)`. -/
theorem cubAH_tendsto_dplus (K : Fin 3 → ℝ) (i : Fin 3) (hL : ℕ → ℝ) (hpos : ∀ L, 0 < hL L)
    (h0 : Tendsto hL atTop (𝓝 0)) (hinf : Tendsto (fun L : ℕ ↦ (L : ℝ) * hL L) atTop atTop) :
    Tendsto (fun L : ℕ ↦ cubAH_dplus L i (hL L) K) atTop
      (𝓝 (cubAH_rightPartial cubAH_p3 i K)) := by
  have hgt : Tendsto hL atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h0, Eventually.of_forall hpos⟩
  have hsec := ((cubAH_partials_exist K i).2).comp hgt
  have hdiff : Tendsto (fun L : ℕ ↦
      cubAH_dplus L i (hL L) K - (cubAH_p3 (K + hL L • Pi.single i 1) - cubAH_p3 K) / hL L)
      atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (cubAH_tendsto_err hL hinf)
    · filter_upwards [eventually_ge_atTop 1] with L hL1
      exact (cubAH_dplus_sub_rightSecant L hL1 K i (hpos L)).1
    · filter_upwards [eventually_ge_atTop 1] with L hL1
      obtain ⟨-, b, c⟩ := cubAH_dplus_sub_rightSecant L hL1 K i (hpos L)
      exact b.trans c
  have h := hsec.add hdiff
  rw [add_zero] at h
  exact h.congr fun L ↦ by simp

end

end Ising3D
