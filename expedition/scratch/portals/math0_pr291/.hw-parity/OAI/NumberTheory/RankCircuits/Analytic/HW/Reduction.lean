/- Modified by the bsd-further project from OpenAI Math, result 386. -/
module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Variable
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW.VC

open WeierstrassCurve
variable {K : Type*} [Field K]

open WeierstrassCurve.Affine

theorem point_card_congr {L : Type*} [Field L] (e : K ≃+* L) (W : WeierstrassCurve K) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point := by
  rw [Nat.card_congr (nonsingularPointEquiv _), Nat.card_congr (nonsingularPointEquiv _)]
  exact Nat.card_congr (Equiv.optionCongr ((Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv
    (fun _ => (map_nonsingular _ (f := e.toRingHom) e.injective _ _).symm)))

end OAI.NumberTheory.RankCircuits.HW.VC
