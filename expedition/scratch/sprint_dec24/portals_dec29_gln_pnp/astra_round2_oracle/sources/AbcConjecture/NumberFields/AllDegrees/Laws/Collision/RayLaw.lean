import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Statement
import AbcConjecture.NumberFields.Effective.Exact.BusemannRayLemma

noncomputable section
namespace AbcNumberFields.DegreeFree.Laws

theorem twistRay : TwistRay := fun A q x Θ T => AbcNumberFields.E.Exact.b_nu_box_ge (A.pl q) x Θ T

end AbcNumberFields.DegreeFree.Laws
