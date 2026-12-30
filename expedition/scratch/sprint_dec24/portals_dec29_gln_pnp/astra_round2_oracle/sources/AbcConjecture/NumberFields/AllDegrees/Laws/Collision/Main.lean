import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.Comparator
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.MergeNetworkSum
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.CollisionOnMesh
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.MergeInequality
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.CollisionInequality
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.TwistedMergeLaw
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.RayLaw
import AbcConjecture.NumberFields.AllDegrees.Laws.Collision.CrossDefect
import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.BusemannSupermodular

namespace AbcNumberFields.DegreeFree.Laws.TwistB
open AbcNumberFields.DegreeFree.Laws

theorem collisionAt : CollisionAt :=
  collisionAt_of (mergeInequality_of goodComparator (networkSum_of goodComparator) colOnMesh) TwistA.busemannSupLe

theorem twistBoxLaw_of_boxLaw (box : BoxLaw) : TwistBoxLaw := twistBoxLaw_of box collisionAt

theorem twistCrossDefect : TwistCrossDefect := twistCrossDefect_of collisionAt

end AbcNumberFields.DegreeFree.Laws.TwistB
