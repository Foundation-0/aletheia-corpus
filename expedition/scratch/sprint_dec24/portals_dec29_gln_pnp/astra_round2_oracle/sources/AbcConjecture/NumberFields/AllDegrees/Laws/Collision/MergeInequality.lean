import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Statement
import AbcConjecture.Foundations.Places.MergeDefects
import AbcConjecture.Foundations.Places.MergeDefects.Steps

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.TwistB
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace MergeInequality
variable {A : Host}

theorem good_mergedSubobjectWire (good : GoodComparator) {r : ℕ} {Y Z : ℤ → A.M.Sub Unit}
    (h : ∀ j, A.Word (Y j) ∧ A.Word (Z j)) (i : ℤ) : SubobjectWithReductionsWire.Good (mergedSubobjectWire r Y Z i) := by
  have hne : (Finset.Icc (-(r : ℤ)) r).Nonempty := Finset.nonempty_Icc.2 (by omega)
  unfold mergedSubobjectWire Merge.conv
  rw [← Finset.sup'_eq_sup hne]
  exact Finset.sup'_induction hne _ (fun a ha b hb => ((good A).2 a b ha hb).1)
    fun j _ => ((good A).2 _ _ ((good A).1 _ (h j).1) ((good A).1 _ (h (i - j)).2)).2.1

theorem hasSum_col (good : GoodComparator) (mesh : ColOnMesh) {y z : A.M.F} {δ R : ℝ} (hδ : 0 < δ)
    (fy : A.Fin' y) (fz : A.Fin' z) (hy : Mesh y δ R) (hz : Mesh z δ R) {w : Nat.Primes → ℝ} {c : ℝ}
    (hw : ∀ ℓ, |w ℓ| ≤ c * Real.log ℓ) :
    HasSum (fun ℓ => w ℓ * A.B.col ℓ y z) (δ * ∑ i ∈ Finset.Ioc (-(2 * ⌊R / δ⌋₊ : ℤ)) (2 * ⌊R / δ⌋₊), ∑' ℓ, w ℓ *
      ((mergedSubobjectWire ⌊R / δ⌋₊ (fun j => y.step (j * δ)) (fun j => z.step (j * δ)) i).index ℓ).toReal) := by
  refine ((hasSum_sum fun i _ => ((good_mergedSubobjectWire good (fun _ => ⟨fy.2 _, fz.2 _⟩) i).fin.summable_mul
    hw).hasSum).mul_left δ).congr_fun fun ℓ => ?_
  rw [mesh A ℓ hδ hy hz, mul_left_comm, Finset.mul_sum _ _ (w ℓ)]

end MergeInequality

open MergeInequality in
theorem mergeInequality_of (good : GoodComparator) (network : NetworkSum) (mesh : ColOnMesh) : MergeInequality := by
  intro A y z δ R hδ hR fy fz hy hz χ h₀ w c hw e he hχ
  obtain ⟨hY, hy'⟩ := hy.ranged hδ le_rfl
  obtain ⟨hZ, hz'⟩ := hz.ranged hδ le_rfl
  obtain ⟨q, hq, hcount⟩ := exists_comparator_bound ((one_le_div hδ).2 hR)
  have hnet := network A hY hZ hq (hy'.trans hz'.symm) (fun _ => ⟨fy.2 _, fz.2 _⟩) χ h₀ hw hχ
  have hcomp : δ * (2 ^ q * (q + 1) * e) ≤ 24 * R * Real.log (2 * R / δ) * e := by
    calc δ * (2 ^ q * (q + 1) * e) ≤ δ * (24 * (R / δ) * Real.log (2 * (R / δ)) * e) := by gcongr
      _ = _ := by rw [mul_div_assoc 2]; field_simp
  have hscaled := mul_le_mul_of_nonneg_left hnet hδ.le
  simp only [(hasSum_col good mesh hδ fy fz hy hz hw).tsum_eq, hy.box_step hδ hz]
  simp only [Merge.conv, mul_sub, mul_add] at hscaled
  linarith

end AbcNumberFields.DegreeFree.Laws.TwistB
