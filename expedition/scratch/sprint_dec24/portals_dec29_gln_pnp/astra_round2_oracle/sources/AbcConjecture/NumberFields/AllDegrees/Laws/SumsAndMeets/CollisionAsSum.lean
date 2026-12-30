import AbcConjecture.NumberFields.AllDegrees.Laws.SumsAndMeets.MergeStatement
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.CollisionOnMesh

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws.Box
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace ColEqSum
variable {A : Host}

theorem wire_index_mergeOutput_eq_collisionIndex (ℓ : Nat.Primes) {y z : A.M.F} {R : ℕ} (hy : Mesh y 1 R) (hz : Mesh z 1 R) (i : ℤ) :
    (TwistB.mergedSubobjectWire R (fun j => y.step ((j : ℝ) * 1)) (fun j => z.step ((j : ℝ) * 1)) i).index ℓ =
      colIndex A ℓ y z R i := by
  have h := hy.box_step one_pos hz i
  simp only [div_one, Nat.floor_natCast, mul_one] at h
  simp only [mul_one]
  rw [TwistB.SubobjectWithReductionsWire.index, TwistB.ColOnMesh.mergedSubobjectWire_fst, TwistB.ColOnMesh.mergedSubobjectWire_snd, colIndex, h, Merge.conv]

end ColEqSum

theorem colEqSum_of (mesh : TwistB.ColOnMesh) : ColEqSum := by
  intro A ℓ y z R hy hz
  have hy' : Mesh y 1 R := mesh_iff_intLab.2 hy
  have hz' : Mesh z 1 R := mesh_iff_intLab.2 hz
  rw [mesh A ℓ one_pos hy' hz', one_mul]
  simp only [div_one, Nat.floor_natCast]
  exact Finset.sum_congr rfl fun i _ => by rw [ColEqSum.wire_index_mergeOutput_eq_collisionIndex ℓ hy' hz' i]

end AbcNumberFields.DegreeFree.Laws.Box
