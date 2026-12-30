import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.CollisionOnMesh
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.MergeInequality

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.Box
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer AbcNumberFields.DegreeFree.Laws.TwistB

namespace ColIndexFinite
variable {A : Host}

theorem colIndex_eq_index (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : HarderNarasimhan.IsIntegerLabel y R) (hz : HarderNarasimhan.IsIntegerLabel z R)
    (i : ℤ) : colIndex A ℓ y z R i =
      (mergedSubobjectWire R (fun j : ℤ => y.step (j : ℝ)) (fun j : ℤ => z.step (j : ℝ)) i).index ℓ := by
  have h := (mesh_iff_intLab.2 hy).box_step one_pos (mesh_iff_intLab.2 hz) i
  simp only [mul_one, div_one, Nat.floor_natCast] at h
  rw [colIndex, SubobjectWithReductionsWire.index, ColOnMesh.mergedSubobjectWire_fst, ColOnMesh.mergedSubobjectWire_snd, h, Merge.conv]

end ColIndexFinite

open ColIndexFinite in
theorem colIndexFinite_of (good : TwistB.GoodComparator) : ColIndexFinite := by
  intro A y z R i fy fz hy hz
  have hg := MergeInequality.good_mergedSubobjectWire good (r := R) (Y := fun j : ℤ => y.step (j : ℝ))
    (Z := fun j : ℤ => z.step (j : ℝ)) (fun _ => ⟨fy.2 _, fz.2 _⟩) i
  simp only [colIndex_eq_index _ hy hz]
  exact ⟨hg.fin.ne_top, hg.fin.summable⟩

end AbcNumberFields.DegreeFree.Laws.Box
