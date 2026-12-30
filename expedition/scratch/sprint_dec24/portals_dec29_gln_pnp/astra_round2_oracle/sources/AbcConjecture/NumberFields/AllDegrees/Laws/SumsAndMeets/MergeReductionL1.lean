import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeStatement

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.Box
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace RedBoxL1

theorem mesh_reduction (A : Host) (P : A.FieldPair) {y : A.M.F} {δ R : ℝ} (hy : Mesh y δ R) : Mesh (A.reduceFiltration₂ P y) δ R :=
  hy.mapVal _ _ _

theorem integral_eq (A : Host) (P : A.FieldPair) {y z : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) (hz : HarderNarasimhan.IsIntegerLabel z R) :
    ∫ p, |p.1 - p.2| ∂Fil.law2 (A.reduceFiltration₂ P (y ⊞₂ z)) (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P z) =
      2 * ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R),
        ValLat.rel ((A.reduceFiltration₂ P (y ⊞₂ z)).step (i : ℝ)) ((A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P z).step (i : ℝ)) := by
  have my : Mesh y 1 R := mesh_iff_intLab.2 hy
  have mz : Mesh z 1 R := mesh_iff_intLab.2 hz
  have hw := mesh_reduction A P (my.box one_pos mz)
  have hw' := (mesh_reduction A P my).box one_pos (mesh_reduction A P mz)
  have two : ((2 * R : ℕ) : ℝ) * 1 = (R : ℝ) + R := by push_cast; ring
  rw [Fil.integral_abs_sub_of_mean_eq (by simp only [Host.reduceFiltration_mean, Fil.mean_box]),
    integral_of_mesh one_pos (r := 2 * R) (fun a => by rw [← hw.1, ← hw'.1])
      (fun a ha => ValLat.rel_of_le (by rw [hw'.within.low a (two ▸ ha)]; exact le_top))
      (fun a ha => ValLat.rel_of_le (by rw [hw.2.2 a (two ▸ ha)]; exact bot_le)), one_mul]
  push_cast
  simp only [mul_one]

end RedBoxL1

open RedBoxL1 in
theorem redBoxL1_of (step : RedBoxStep) (eq : ColEqSum) : RedBoxL1 := by
  intro A y z R P s fy fz hy hz
  have bound := Finset.sum_le_sum fun i (_ : i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R)) => step A y z R P s i fy fz hy hz
  rw [← Finset.mul_sum] at bound
  simp only [integral_eq A _ hy hz]
  rw [← Finset.mul_sum, Finset.sum_comm, eq A P y z R hy hz, mul_left_comm]
  exact mul_le_mul_of_nonneg_left bound zero_le_two

end AbcNumberFields.DegreeFree.Laws.Box
