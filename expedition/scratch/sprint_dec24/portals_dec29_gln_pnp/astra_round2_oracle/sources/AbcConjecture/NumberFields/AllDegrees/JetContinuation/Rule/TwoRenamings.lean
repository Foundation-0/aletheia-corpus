import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Rule.Statement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.CauchyLimit

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcNumberFields.DegreeFree AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace RuleMoveOf

theorem moveVariables_mul_eq_comp {Γ : Type} (a b : GG) (Z : NameSampleSpace → Γ) : variableMap₂ (a * b) Z = variableMap₂ a (variableMap₂ b Z) := by
  rfl

theorem moveVariables_inv_moveVariables {Γ : Type} (a : GG) (Z : NameSampleSpace → Γ) : variableMap₂ a⁻¹ (variableMap₂ a Z) = Z := by
  rw [← moveVariables_mul_eq_comp, inv_mul_cancel]
  rfl

end RuleMoveOf

open RuleMoveOf in
theorem ruleMoveOf : RuleMoveOf := by
  intro hLR p _ _ W _ D S U lam m hU hUI hok R h h' g v j hv0 hvu hj hg0 hgh hren
  have key := hLR nearLimit p W D S U lam m hU hUI hok (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val hv0 hvu hj hg0 hgh (fun l hl => by rw [moveVariables_mul_eq_comp, hren l hl, moveVariables_inv_moveVariables])
  rw [← key, smul_smul, mul_inv_cancel_left]

end AbcNumberFields.DegreeFree.Continued
