import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Statement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

theorem twistBoxLaw_of (box : BoxLaw) (collision : TwistB.CollisionAt) : TwistBoxLaw := by
  intro A q n y z R hn hR fy fz hy hz
  have hlog : 0 ≤ Real.log q := Real.log_natCast_nonneg _
  have hy' : Mesh y 1 R := mesh_iff_intLab.2 hy
  have hz' : Mesh z 1 R := mesh_iff_intLab.2 hz
  have col := mul_le_mul_of_nonneg_left (collision A one_pos fy fz hy' hz' q n hn) hlog
  have part := (box A y z R hR fy fz hy hz).1.2 {q}
  rw [Finset.sum_singleton] at part
  simp only [mul_add, mul_sub] at col
  simp only [Host.TwistedHeight]
  nlinarith [part, col]

end AbcNumberFields.DegreeFree.Laws
