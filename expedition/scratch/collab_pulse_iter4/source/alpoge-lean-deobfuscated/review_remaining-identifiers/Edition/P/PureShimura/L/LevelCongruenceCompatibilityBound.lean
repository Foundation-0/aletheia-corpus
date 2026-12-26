/- Reading edition
States, with an explicit exponent shape, that lattices of irreducible data admit a
polynomially bounded index q relating congruence subgroups, and shows this implies the
general compatibility statement.
-/

import P.PureShimura.L.LevelCongruenceCompatibility
import P.SpecialPoints.B.BoundedWitnessBlocksForData
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds2.WeightedTensor.Sc]
set_option autoImplicit false
namespace PureShimura2.ModularFunctionBounds
open W (isIrreducibleDatum AdmissibleExtension)
def LevelCongruenceExplicitStatement : Prop := ∀ n, PureShimuraBounds2.WeightedTensor.ExponentVector (PureShimuraBounds2.WeightedTensor.Condition n) (PureShimuraBounds2.WeightedTensor.affineLineGrading 16) PureShimuraBounds2.WeightedTensor.Condition fun (c : ℕ) => ∀ (D D' : Datum2) p (N : ℕ), D.n ≤ n → isIrreducibleDatum D → isIrreducibleDatum D' → AdmissibleExtension D' D p N N → |(killingMatrix2 D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.level2 (M * q), ∃ γ ∈ D.level2 (3 * M), SubdataAndModularForms.queryKey γ * p = p * SubdataAndModularForms.queryKey γ'
theorem LevelCongruenceExplicitStatement.to_combined_input : LevelCongruenceExplicitStatement  → LevelCongruenceCompatibility  := by
  repeat' first | exact id | refine forall_imp fun _ => ?_ | refine PureShimuraBounds2.WeightedTensor.ExponentVector.exists_of_imp fun _ => ?_ | refine Exists.imp fun _ => ?_ | refine And.imp ?_ ?_
instance LevelCongruenceExplicitStatement.coe : Coe (LevelCongruenceExplicitStatement ) (LevelCongruenceCompatibility ) := ⟨LevelCongruenceExplicitStatement.to_combined_input⟩
end PureShimura2.ModularFunctionBounds
