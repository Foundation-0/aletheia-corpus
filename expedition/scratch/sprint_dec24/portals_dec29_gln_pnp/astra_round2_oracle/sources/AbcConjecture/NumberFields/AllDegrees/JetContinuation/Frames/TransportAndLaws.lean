import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TransportStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcNumberFields.DegreeFree

theorem transportOf_of (mul : MovesMulOf) (congr : MovesCongrOf) (tv : MovesTransvectionOf) (sc : MovesScalingOf)
    (fin : TransportOfMoves) : TransportOf := by
  intro words frame p _ _ W n ζ ξ κ hn hp ex rule
  refine fin frame p W n ζ ξ κ hn hp ex rule ?_
  intro B _ _ g hg
  have hm := mul p W n ζ ξ κ hn hp ex rule (B := B)
  exact (words p n B (fun g => Moves ξ g) (fun a b c hab => tv p W n ζ ξ κ hn hp ex rule a b c hab)
    (fun a t => sc p W n ζ ξ κ hn hp ex rule a t) hm.1 hm.2
    (fun g h hgh hg => congr p W n ζ ξ κ hn hp ex rule g h hgh hg)).2 g hg

theorem frameLawsOf_of (addSmul : AddSmulOf) (gram : GramOf) (sub : SubOf) (normal : NormalOf) (rowMove : RowMoveOf)
    (teich : TeichUnitBaseOf) (one : OneUnitBaseOf) (unit : UnitOf) (shearBase : ShearBaseOf) (shear : ShearOf) :
    FrameLawsOf := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule tr
  have u : UnitLaw ξ := unit lim rowMove teich one p W n ζ ξ κ hn hp ex rule tr
  have as : AddLaw ξ ∧ SmulLaw ξ := addSmul lim p W n ζ ξ κ hn hp ex rule tr
  exact ⟨rule.base, rule.pull, rule.torusRuleEquivariant, as.1, as.2, gram lim p W n ζ ξ κ hn hp ex rule tr,
    sub lim p W n ζ ξ κ hn hp ex rule tr, normal lim p W n ζ ξ κ hn hp ex rule tr, u,
    shear lim rowMove shearBase p W n ζ ξ κ hn hp ex rule tr u⟩

end AbcNumberFields.DegreeFree.Continued.Frames
