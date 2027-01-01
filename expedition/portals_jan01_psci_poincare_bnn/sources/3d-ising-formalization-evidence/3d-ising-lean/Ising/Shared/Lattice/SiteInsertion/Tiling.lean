import Ising.Shared.HighField.Operator.Pressure
import Ising.Shared.Lattice.SiteInsertion.Definitions

/-!
# Site insertion, stage S5: the cube tiling bound

Tiling the box of side `mL` by `m³` translates of the cube `[0, L)³` and letting `m → ∞`
compares the finite-volume pressure of the cube with the thermodynamic pressure:

`|L⁻³ log Z_{[0,L)³}(K, h) - Ψ(K, h)| ≤ (|K₀| + |K₁| + |K₂|) / L`

(`siteIns_abs_cube_pressure_sub_le`), in particular `|L⁻³ log Z_{[0,L)³}(K) - ψ(K)| ≤ 3K/L` at
zero field and isotropic coupling `K ≥ 0` (`siteIns_abs_cube_isoPressure_sub_le`, the reusable
form) and `ψ(K) ≤ L⁻³ log Z_{[0,L)³}(K) + 3K/L` (`siteIns_isoPressure_le_cube`). The tiling
itself is `aooPressure_abs_log_partitionFn_box_sub_le` of `AooPressure.lean`.
-/

open Filter Topology

namespace Ising3D

/-- The cube `[0, L)³` as a box with three equal sides. -/
theorem siteIns_box_cons_eq (L : ℕ) : box ![L, L, L] = box fun _ ↦ L := by
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **Cube tiling bound, general couplings and field.** For a side `L ≥ 1`,
`|L⁻³ log Z_{[0,L)³}(K, h) - Ψ(K, h)| ≤ (|K₀| + |K₁| + |K₂|) / L`. -/
theorem siteIns_abs_cube_pressure_sub_le (K : Fin 3 → ℝ) (h : ℝ) {L : ℕ} (hL : 1 ≤ L) :
    |Real.log (partitionFn (box fun _ ↦ L) K h) / (L : ℝ) ^ 3 - pressure K h| ≤
      (|K 0| + |K 1| + |K 2|) / L := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hL3 : (0 : ℝ) < (L : ℝ) ^ 3 := by positivity
  have H := aooPressure_abs_log_partitionFn_box_sub_le K h hL hL hL
  rw [siteIns_box_cons_eq] at H
  have e : Real.log (partitionFn (box fun _ ↦ L) K h) / (L : ℝ) ^ 3 - pressure K h =
      (Real.log (partitionFn (box fun _ ↦ L) K h) - L * L * L * pressure K h) / (L : ℝ) ^ 3 := by
    field_simp
  rw [e, abs_div, abs_of_pos hL3, div_le_div_iff₀ hL3 hL0]
  calc |Real.log (partitionFn (box fun _ ↦ L) K h) - L * L * L * pressure K h| * L
      ≤ (|K 0| * (L * L) + |K 1| * (L * L) + |K 2| * (L * L)) * L :=
        mul_le_mul_of_nonneg_right H hL0.le
    _ = (|K 0| + |K 1| + |K 2|) * (L : ℝ) ^ 3 := by ring

/-- **Cube tiling bound, two-sided (reusable form).** For `K ≥ 0` and every side `L ≥ 1`,
`|L⁻³ log Z_{[0,L)³}(K) - ψ(K)| ≤ 3K/L`. -/
theorem siteIns_abs_cube_isoPressure_sub_le {K : ℝ} (hK : 0 ≤ K) (L : ℕ) (hL : 1 ≤ L) :
    |Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3 - isoPressure K| ≤
      3 * K / L := by
  have H := siteIns_abs_cube_pressure_sub_le (fun _ ↦ K) 0 hL
  simp only [abs_of_nonneg hK] at H
  have e : K + K + K = 3 * K := by ring
  rw [e] at H
  exact H

/-- **Cube tiling bound.** For `K ≥ 0` and every side `L ≥ 1`,
`ψ(K) ≤ L⁻³ log Z_{[0,L)³}(K) + 3K/L`. -/
theorem siteIns_isoPressure_le_cube {K : ℝ} (hK : 0 ≤ K) (L : ℕ) (hL : 1 ≤ L) :
    isoPressure K ≤
      Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3 + 3 * K / L := by
  have H := (abs_le.1 (siteIns_abs_cube_isoPressure_sub_le hK L hL)).1
  linarith

/-- The companion lower bound: for `K ≥ 0` and `L ≥ 1`,
`L⁻³ log Z_{[0,L)³}(K) - 3K/L ≤ ψ(K)`. -/
theorem siteIns_cube_sub_le_isoPressure {K : ℝ} (hK : 0 ≤ K) (L : ℕ) (hL : 1 ≤ L) :
    Real.log (partitionFn (box fun _ ↦ L) (fun _ ↦ K) 0) / (L : ℝ) ^ 3 - 3 * K / L ≤
      isoPressure K := by
  have H := (abs_le.1 (siteIns_abs_cube_isoPressure_sub_le hK L hL)).2
  linarith

/-- The finite-volume pressures of the cubes `[0, L)³` converge to the pressure. -/
theorem siteIns_tendsto_cube_pressure (K : Fin 3 → ℝ) (h : ℝ) :
    Tendsto (fun L : ℕ ↦ Real.log (partitionFn (box fun _ ↦ L) K h) / (L : ℝ) ^ 3) atTop
      (𝓝 (pressure K h)) := by
  have hdiag : Tendsto (fun L : ℕ ↦ (fun _ ↦ L : Fin 3 → ℕ)) atTop atTop :=
    tendsto_atTop_atTop.2 fun M ↦ ⟨M 0 + M 1 + M 2, fun n hn i ↦ by
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega⟩
  refine ((tendsto_pressure K h).comp hdiag).congr fun L ↦ ?_
  simp only [Function.comp_apply]
  congr 1
  push_cast
  ring

end Ising3D
