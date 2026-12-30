import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeStatement

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.Box
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace RedBoxLaw

def lOne (A : Host) (P : A.FieldPair) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂Fil.law2 (A.reduceFiltration₂ P (y ⊞₂ z)) (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P z)

theorem at_pair (A : Host) (P : A.FieldPair) {y z : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) (hz : HarderNarasimhan.IsIntegerLabel z R) :
    dist (A.reduceFiltration₂ P (y ⊞₂ z)) (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P z) ^ 2 ≤ 4 * R * lOne A P y z ∧
      ip (A.reduceFiltration₂ P y) (A.reduceFiltration₂ P z) - ip y z ≤ 2 * R * lOne A P y z := by
  have my : Mesh y 1 R := mesh_iff_intLab.2 hy
  have mz : Mesh z 1 R := mesh_iff_intLab.2 hz
  have myz : Mesh (y ⊞₂ z) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos mz
  have m₁ : Mesh (A.reduceFiltration₂ P (y ⊞₂ z)) 1 ((R + R : ℕ) : ℝ) :=
    mesh_iff_intLab.2 (A.isIntegerLabel_reduceFiltration P (mesh_iff_intLab.1 myz))
  have m₂ : Mesh (A.reduceFiltration₂ P y ⊞₂ A.reduceFiltration₂ P z) 1 ((R : ℝ) + R) :=
    (mesh_iff_intLab.2 (A.isIntegerLabel_reduceFiltration P hy)).box one_pos (mesh_iff_intLab.2 (A.isIntegerLabel_reduceFiltration P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := Fil.dist_sq_le_of_within m₁.within m₂.within
  rw [nrm_box_sq, A.norm_reduceFiltration P, A.norm_reduceFiltration P, A.norm_reduceFiltration P, nrm_box_sq] at h₂
  unfold lOne
  constructor <;> linarith

end RedBoxLaw

open RedBoxLaw in
theorem redBoxLaw_of (l1 : RedBoxL1) : RedBoxLaw := by
  intro A y z R _ fy fz hy hz
  have sumL1 := fun (P : Nat.Primes) (s : Finset (A.O →+* Witt P)) => l1 A y z R P s fy fz hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.inner_le_inner_reduceFiltration P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.reduceFiltration₂ ⟨P, τ⟩ (y ⊞₂ z)) (A.reduceFiltration₂ ⟨P, τ⟩ y ⊞₂ A.reduceFiltration₂ ⟨P, τ⟩ z) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * lOne A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (at_pair A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, lOne A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.col P y z)) := mul_le_mul_of_nonneg_left (sumL1 P s) (by positivity)
      _ = A.dim * (8 * R * A.B.col P y z) := by ring
  · calc ∑ τ ∈ s, (ip (A.reduceFiltration₂ ⟨P, τ⟩ y) (A.reduceFiltration₂ ⟨P, τ⟩ z) - ip y z)
        ≤ ∑ τ ∈ s, 2 * R * lOne A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (at_pair A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, lOne A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.col P y z)) := mul_le_mul_of_nonneg_left (sumL1 P s) (by positivity)
      _ = A.dim * (4 * R * A.B.col P y z) := by ring

end AbcNumberFields.DegreeFree.Laws.Box
