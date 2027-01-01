import Ising.Shared.Pressure.Selection.Geometry
import Ising.Shared.HighField.Operator.Pressure

/-!
# The finite structural selector, stage F1: thermodynamics of the pressure

* `fss_abs_cube_sub_le` (claim (A)): the explicit boundary error `|p_n - ψ| ≤ 3K/n` of the free
  cubes, a special case of the library's `aooPressure_abs_log_partitionFn_box_sub_le`.
* `fss_isoPressure_convex_lip` (claim (A)): the pressure is convex and `3`-Lipschitz on `[0, ∞)`,
  from the library's `(b - a) U(a) ≤ ψ(b) - ψ(a) ≤ (b - a) U(b)` and `0 ≤ U ≤ 3`.
* `fss_thermo_sub_nonneg`, `fss_thermo_sub_le`: the ordered forms `0 ≤ ψ(b) - ψ(a) ≤ 3 (b - a)`
  for `0 ≤ a ≤ b`.
-/

open Filter Topology MeasureTheory

namespace Ising3D

/-- **(A) Explicit boundary error.** For `K ≥ 0` and `n ≥ 1`,
`|n⁻³ log Z_{[0,n)³}(K) - ψ(K)| ≤ 3K/n`. -/
theorem fss_abs_cube_sub_le {K : ℝ} (hK : 0 ≤ K) (n : ℕ) (hn : 1 ≤ n) :
    |Real.log (partitionFn (box fun _ ↦ n) (fun _ ↦ K) 0) / (n : ℝ) ^ 3 - isoPressure K| ≤
      3 * K / n := by
  have hbox : (box fun _ ↦ n) = box ![n, n, n] := by
    congr 1
    funext i
    fin_cases i <;> rfl
  have h := aooPressure_abs_log_partitionFn_box_sub_le (fun _ ↦ K) 0 (a := n) (b := n) (c := n)
    hn hn hn
  simp only [abs_of_nonneg hK] at h
  rw [← hbox] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : Real.log (partitionFn (box fun _ ↦ n) (fun _ ↦ K) 0) / (n : ℝ) ^ 3 - isoPressure K =
      (Real.log (partitionFn (box fun _ ↦ n) (fun _ ↦ K) 0) -
        n * n * n * pressure (fun _ ↦ K) 0) / (n : ℝ) ^ 3 := by
    unfold isoPressure
    field_simp
  rw [e, abs_div, abs_of_pos (pow_pos hn' 3), div_le_div_iff₀ (pow_pos hn' 3) hn']
  calc _ ≤ (K * (n * n) + K * (n * n) + K * (n * n)) * (n : ℝ) :=
        mul_le_mul_of_nonneg_right h hn'.le
    _ = 3 * K * (n : ℝ) ^ 3 := by ring

/-- The pressure is nondecreasing on `[0, ∞)`. -/
theorem fss_thermo_sub_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ isoPressure b - isoPressure a :=
  (mul_nonneg (sub_nonneg.2 hab) (zeroField_U_bounds_mono.1 a ha).1).trans
    (zeroField_isoPressure_sub_bounds ha hab).1

/-- The increments of the pressure on `[0, ∞)` are at most `3` times the increment of the
coupling. -/
theorem fss_thermo_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    isoPressure b - isoPressure a ≤ 3 * (b - a) := by
  have h := (zeroField_isoPressure_sub_bounds ha hab).2
  have hU := (zeroField_U_bounds_mono.1 b (ha.trans hab)).2
  nlinarith [mul_nonneg (sub_nonneg.2 hab) (sub_nonneg.2 hU)]

/-- **(A) Convexity and Lipschitz bound.** `ψ` is convex and `3`-Lipschitz on `[0, ∞)`. -/
theorem fss_isoPressure_convex_lip :
    ConvexOn ℝ (Set.Ici 0) isoPressure ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |isoPressure a - isoPressure b| ≤ 3 * |a - b| := by
  constructor
  · refine convexOn_of_slope_mono_adjacent (convex_Ici 0) ?_
    intro x y z hx _ hxy hyz
    have hx0 : (0 : ℝ) ≤ x := hx
    have h1 := (zeroField_isoPressure_sub_bounds hx0 hxy.le).2
    have h2 := (zeroField_isoPressure_sub_bounds (hx0.trans hxy.le) hyz.le).1
    calc (isoPressure y - isoPressure x) / (y - x) ≤ zeroField_U y := by
          rw [div_le_iff₀ (by linarith)]
          linarith
      _ ≤ (isoPressure z - isoPressure y) / (z - y) := by
          rw [le_div_iff₀ (by linarith)]
          linarith
  · have key : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
        |isoPressure a - isoPressure b| ≤ 3 * |a - b| := by
      intro a b ha hab
      rw [abs_sub_comm, abs_sub_comm a b, abs_of_nonneg (fss_thermo_sub_nonneg ha hab),
        abs_of_nonneg (sub_nonneg.2 hab)]
      exact fss_thermo_sub_le ha hab
    intro a b ha hb
    rcases le_total a b with h | h
    · exact key a b ha h
    · rw [abs_sub_comm, abs_sub_comm a b]
      exact key b a hb h

end Ising3D
