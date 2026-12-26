/- Reading edition
Defines descent criteria for reducing free coordinates or parameters using polynomial
relations and formulates their dependence on quantitative matrix descent.
-/

module
public import P.Vojta.Q.QuantitativeDescentImplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Core
open StatementData NumberField Height MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta

def NonzeroSpecializationOrParamRelation : Prop := ∀ (U T F : Type) [Field F] (c : U → F) (H : MvPolynomial (U ⊕ T) ℤ), H ≠ 0 →
  aeval (Sum.elim (fun j => C (c j)) X) H ≠ (0 : MvPolynomial T F) ∨
    ∃ h : MvPolynomial U ℤ, h ≠ 0 ∧ (∀ g, Bounded2 g H → Bounded2 g h) ∧ aeval c h = 0

def SpecializedRelationDescent (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : SumProductState σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.Size2 g → S.FieldInequalityAt c t →
  ∀ H : MvPolynomial (S.U ⊕ S.T) ℤ, Bounded2 g H → aeval (S.restrictedCoordinates c t) H = 0 →
    aeval (Sum.elim (fun j : S.U => C (c j)) X) H ≠ (0 : MvPolynomial S.T F) →
    ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G g) ∧ S'.FieldInequalityAt c' t ∧ (∀ j', ∃ j, c' j' =
        c j) ∧ S'.T.card < S.T.card

def ParameterRelationDescent (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : SumProductState σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.Size2 g → S.FieldInequalityAt c t →
  ∀ h : MvPolynomial S.U ℤ, h ≠ 0 → Bounded2 g h → aeval (fun j : S.U => c j) h = 0 →
    ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G g) ∧ S'.FieldInequalityAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧ S'.T = S.T ∧
      S'.U.card < S.U.card

def HeightRelationDescent (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : SumProductState σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.Size2 g → S.FieldInequalityAt c t →
  ∀ r : ℝ, (HasBoundedRelation g r fun i : S.T => t i) → ∃ (S' : SumProductState σ) (c' : S'.γ → F), S'.Size2 (G g) ∧
      S'.FieldInequalityAt c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def SpecializedRelationDescentOfCut : Prop := QuantitativeMatrixDescent.CutOutInWeight2 → ∀ G G', Lift G G' →
    SpecializedRelationDescent G'
def ParameterRelationDescentOfCut : Prop := QuantitativeMatrixDescent.CutOutInWeight2 → ∀ G G', Lift G G' → ParameterRelationDescent G'
def HeightRelationDescentOfCut : Prop := QuantitativeMatrixDescent.CutOutInWeight2 → ∀ G G', Lift G G' → HeightRelationDescent G'

end ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.Core
