import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeStatement

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.Box
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace BoxLawSum

theorem col_nonneg (A : Host) (ℓ : Nat.Primes) (y z : A.M.F) : 0 ≤ A.B.col ℓ y z :=
  integral_nonneg fun _ => ENNReal.toReal_nonneg

theorem summable_col (eq : ColEqSum) (fin : ColIndexFinite) {A : Host} {y z : A.M.F} {R : ℕ} (fy : A.Fin' y)
    (fz : A.Fin' z) (hy : HarderNarasimhan.IsIntegerLabel y R) (hz : HarderNarasimhan.IsIntegerLabel z R) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.col ℓ y z := by
  simp only [eq A _ y z R hy hz, Finset.mul_sum]
  exact summable_sum fun i _ => (fin A y z R i fy fz hy hz).2

theorem integral_deg {A : Host} {y : A.M.F} {R : ℝ} (hy : Mesh y 1 R) {r : ℕ} (hr : R ≤ r) :
    ∫ a, A.deg (y.step a) = 1 * ∑ i ∈ Finset.Ioc (-(r : ℤ)) r, A.deg (y.step (i * 1)) :=
  Mesh.integral_step one_pos hy A.deg A.deg_bot A.deg_top (by rwa [mul_one])

theorem tsum_le (merge : TwistB.MergeInequality) (sup : TwistA.DegreeSupLe) {A : Host} {y z : A.M.F} {R : ℕ}
    (hR : 1 ≤ R) (fy : A.Fin' y) (fz : A.Fin' z) (hy : HarderNarasimhan.IsIntegerLabel y R) (hz : HarderNarasimhan.IsIntegerLabel z R) :
    ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.col ℓ y z ≤
      A.D y + A.D z - A.D (y ⊞₂ z) + 96 * R * Real.log (2 * R) := by
  have my : Mesh y 1 R := mesh_iff_intLab.2 hy
  have mz : Mesh z 1 R := mesh_iff_intLab.2 hz
  have h := merge A one_pos (by exact_mod_cast hR) fy fz my mz A.deg A.deg_bot (fun ℓ => Real.log ℓ) 1
    (fun ℓ => by rw [one_mul, abs_of_nonneg (Real.log_natCast_nonneg _)]) 4 (by norm_num)
    fun S S' hS hS' => sup A S S' hS hS'
  have hfl : ⌊(R : ℝ) / 1⌋₊ = R := by rw [div_one, Nat.floor_natCast]
  rw [hfl, Finset.sum_add_distrib, div_one] at h
  have iy := integral_deg my (r := R) le_rfl
  have iz := integral_deg mz (r := R) le_rfl
  have iyz := integral_deg (my.box one_pos mz) (r := 2 * R) (by push_cast; linarith)
  push_cast at iyz
  simp only [Host.D, iy, iz, iyz]
  linarith

end BoxLawSum

open BoxLawSum in
theorem boxLawSum_of (merge : TwistB.MergeInequality) (sup : TwistA.DegreeSupLe) (eq : ColEqSum)
    (fin : ColIndexFinite) : BoxLawSum := by
  intro A y z R hR fy fz hy hz
  refine ⟨fun ℓ => col_nonneg A ℓ y z, fun s => ?_⟩
  have hs := (summable_col eq fin fy fz hy hz).sum_le_tsum s fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (col_nonneg A ℓ y z)
  have ht := tsum_le merge sup hR fy fz hy hz
  have hlog : 0 ≤ (R : ℝ) * Real.log (2 * R) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by have : (1 : ℝ) ≤ R := (by exact_mod_cast hR); linarith))
  simp only [mul_comm (A.B.col _ y z)]
  nlinarith

end AbcNumberFields.DegreeFree.Laws.Box
