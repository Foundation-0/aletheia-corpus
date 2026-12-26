/- Reading edition
States two target propositions, one asserting existence of height-bounded frame matrices
for given data and one bounding heights of eigenvalues and scaled eigenvectors for
admissible toral subalgebras.
-/

import P.SpecialPoints.S.SupplementaryBoundStatements
import P.PureShimura.G.GaloisEquivariantMatrixDescent

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.LatticeExpressionJoinBound
open PureShimura2 Matrix
open PureShimura2.Top (TriBits)
open PureShimura2.LT.M (GaloisTraceDual)
def BoundedFrameMatrixExists : Prop := ∀ R (E : TriBits) (K : GaloisTraceDual E) (ι : Type) [Fintype ι] [DecidableEq ι], ScaleAtLeast65536 R → IsIrreducibleClosed R K.a → IsIrreducibleClosed R K.b →
  ∃ (β : Matrix ι (Fin (Fintype.card (ι × Fin K.d))) ℂ) (γ : _), LT.M.Frame2 β γ K ∧ Condition R β ∧ Condition R γ
def EigenvectorHeightBound (F : Sc) : Prop := ∀ (D : Datum2) R 𝔱 y (l : Vec2 D.n ℚ → ℂ) x (E : TriBits), BoxRow R D.L → D.IsAdmissibleExtension 𝔱 y → D.lieCenter 𝔱 = 𝔱 → hasBoundedSpanningSet R 𝔱 → x ∉ degreeBlock 𝔱 →
  (∀ a ∈ 𝔱, ad D.L ℂ (permutationTags (countable_algebraicClosure_rat a)) *ᵥ x = l a • x ∧ l a ∈ E) → (∀ a ∈ 𝔱, IsIrreducibleClosed R a → flagWeightsSatisfy (F R) (l a)) ∧
    ∃ s : ℂ, s ≠ 0 ∧ IsIrreducibleClosed (F R) (s • x) ∧ ∀ k, (s • x) k ∈ E
end PureShimuraBounds2.LatticeExpressionJoinBound
