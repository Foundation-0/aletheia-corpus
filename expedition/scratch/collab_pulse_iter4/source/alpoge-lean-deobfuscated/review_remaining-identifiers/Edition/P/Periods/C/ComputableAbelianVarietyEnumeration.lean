/- Reading edition
Encodes abelian varieties by lists of algebraic coordinates and polynomial equations, and
formulates the statement that varieties of bounded dimension with good reduction outside
small primes are computably enumerable.
-/

import P.Periods.B.BoundedProjectiveModelsOfAbelianVarieties

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField IntermediateField

abbrev VarietyEncoding : Type := List AlgNumbers × List (List (AlgNumbers × List ℕ))

def QuotientRepresentation {K : ComplexSubfield} (x : VarietyEncoding) (A : AbelianVariety3 K) : Prop := (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : importedCharts A.X (Fin x.1.length), c.IsChartCoordinates (0 : GeometricPoint2 A).schemeHom x.1.get ∧
    ∀ y : Fin x.1.length → AlgNumbers, (∃ P : GeometricPoint2 A, c.IsChartCoordinates P.schemeHom y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def HasGoodReductionAbove (b n : ℕ) {K : ComplexSubfield} (A : AbelianVariety3 K) : Prop := dim A ≤ b ∧ ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w), n < E.p → GoodReduction3 A w

def abelianVarietyEnumeration [Primcodable AlgNumbers] (β : ℕ → ℕ) : Prop := ∃ R : AlgNumbers × ℕ → List VarietyEncoding, Computable R ∧
  ∀ (α : AlgNumbers) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n → (discr ℚ⟮α⟯).natAbs ≤ n →
    (∀ x ∈ R (α, n), ∃ A : AbelianVariety3 ℚ⟮α⟯, HasGoodReductionAbove (β n) n A ∧ QuotientRepresentation x A) ∧
      ∀ A : AbelianVariety3 ℚ⟮α⟯, HasGoodReductionAbove (β n) n A → ∃ x ∈ R (α, n), QuotientRepresentation x A

def fieldOpsComputable [Primcodable AlgNumbers] : Prop := (Computable₂ fun a b : AlgNumbers => a + b) ∧ Computable₂ fun a b : AlgNumbers => a * b

def enumerationStatement : Prop := (∃ _ : Primcodable AlgNumbers, fieldOpsComputable) ∧ ∀ [Primcodable AlgNumbers], fieldOpsComputable →
  (HeightFunctions.CenteredGaussianCombinations → ∀ b, abelianVarietyEnumeration fun _ => b) ∧ (HeightFunctions.IsEffective → abelianVarietyEnumeration id)

end PeriodLatticeRealization
