import AbcConjecture.NumberFields.AllDegrees.Laws.TwistedDegree.Statement

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Laws
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Layer

namespace TwistSupermodularOf

theorem iotaOff_nonneg (A : Host) (q : Nat.Primes) {S T : A.M.Sub Unit}
    (h : Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.supDef ℓ S T) : 0 ≤ A.B.iotaOff q S T := by
  have h' : Real.log q * A.B.supDef q S T ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.B.supDef ℓ S T := by
    have h'' := h.sum_le_tsum {q} fun ℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
    rwa [Finset.sum_singleton] at h''
  unfold ArithOver.iotaOff ArithOver.iota
  linarith

end TwistSupermodularOf

theorem twistSupermodular_of (deg : TwistA.DegreeSupLe) (summable : TwistA.SupDefSummable)
    (busemann : TwistA.BusemannSupLe) : TwistSupermodular := by
  intro A q n S T hS hT
  refine ⟨TwistSupermodularOf.iotaOff_nonneg A q (summable A S T hS hT), ?_⟩
  have hdeg := deg A S T hS hT
  have hb := mul_le_mul_of_nonneg_left (busemann A q S T n hS hT) (Real.log_natCast_nonneg (q : ℕ))
  unfold Host.Phi ArithOver.iotaOff
  linarith [hb, hdeg]

end AbcNumberFields.DegreeFree.Laws
