/- Reading edition
Defines small Lie correspondences, special subvarieties and maximal theta valuations at
places, then states height bounds and place counting alternatives that combine into an
assembly toward special subvariety conclusions.
-/

import P.MixedShimura.T.ThetaCoordinateSpecialSets
import P.MixedShimura.T.ThetaZilberPinkStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev weights5 (r : ℕ) := {p : Fin r × Fin r // p.1 ≤ p.2}
def coordinateRatio {κ : Type} (x : κ → ℂ) (k : κ × κ) : ℂ := x k.1 / x k.2
def pairIndicatorQuadraticValue (S : Matrix (Fin r) (Fin r) ℚ) (m : weights5 r) : ℚ :=
  (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : ℚ) else 0) ⬝ᵥ S *ᵥ fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0
def depth4 (𝔲 : Sub r) : Prop := ∀ S ∈ 𝔲, S.IsSymm
def smallAdmissibleCorrespondence (𝔲 : Sub r) (X : ℝ) (T T' : CoordinateFamily (g + r)) : Prop := ∃ (𝔮 : Lie ((g + g) + (r + r))) (N : ℕ), (N : ℝ) ≤ X ∧
  MixedShimura2.IsAdmissibleExtension 𝔮 (reindexedBlockDiagonal T T') ∧ SizeAtMost2 𝔮 N ∧
    ∀ T₀ ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T, ∀ T'' ∈ siegelBlockMatrices g r, MixedShimura2.IsAdmissibleExtension 𝔮 (reindexedBlockDiagonal T₀ T'') → T'' ∈ MixedShimura2.lieLocus (specialHull 𝔲 T') T'
def hasSmallSubSpecial (𝔲 : Sub r) (B : ℕ) (T : CoordinateFamily (g + r)) : Prop := ∃ 𝔫, MixedShimura2.TorsionMatrixCompatibility 𝔫 T ∧ MixedShimura2.lieLocus 𝔫 T ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T) T ∧
  ¬ MixedShimura2.lieLocus 𝔫 T ⊆ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T ∧ SizeAtMost2 𝔫 B
def DiagonalTorsion (M : ℕ) (𝔲 : Sub r) (T : CoordinateFamily (g + r)) (O : ValuationSubring ℂ) : Prop :=
  ∃ (χ : weights5 r → ℤ) (c : Option (weights5 r) → LayeredIndex g M), (∀ S ∈ 𝔲, ∑ m, (χ m : ℚ) * pairIndicatorQuadraticValue S m = 0) ∧
    (∀ o c', O.valuation (MixedShimura2.co M T (o, c')) ≤ O.valuation (MixedShimura2.co M T (o, c o))) ∧
    O.valuation (∏ m, (MixedShimura2.co M T (some m, c (some m)) / MixedShimura2.co M T (none, c none)) ^ χ m) ≠ 1
def IsPlaneNorm (M : ℕ) (𝔲 : Sub r) (T : CoordinateFamily (g + r)) : Prop := ∃ (s : Finset (weights5 r)) (c : Option (weights5 r) → LayeredIndex g M),
  Function.Bijective (fun (S : 𝔲) (m : s) => pairIndicatorQuadraticValue S.1 m.1) ∧ MixedShimura2.co M T (none, c none) ≠ 0 ∧
    ∀ m ∈ s, MixedShimura2.co M T (some m, c (some m)) = MixedShimura2.co M T (none, c none)
def analyticCurvesStayInSpecial (𝔲 : Sub r) (V : Set (CoordinateFamily (g + r))) (p : CoordinateFamily (g + r)) : Prop := ∀ T : ℂ → CoordinateFamily (g + r), IsAdmissibleDisc2 T → T 0 = p →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → HasTranscendenceDegreeAtMost 1 (partitionEntropy T) → ∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p
def specializationData4 (M : ℕ) (T : CoordinateFamily (g + r)) (k : ComplexSubfield) (y : PreservesUpper g r M × PreservesUpper g r M → k) : Prop :=
  T ∈ siegelBlockMatrices g r ∧ seq2 M ∈ k ∧ ∀ i, (y i : ℂ) = coordinateRatio (MixedShimura2.co M T) i

def AnalyticLiftStatement : Prop := consistentBlockSum fun g r M 𝔲 D => ∃ c : ℕ, ∀ p ∈ siegelBlockMatrices g r, ∃ T ∈ MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) p, IsPlaneNorm M 𝔲 T ∧
  ∀ k : ComplexSubfield, seq2 M ∈ k → (∀ i, coordinateRatio (D.θ p) i ∈ k) → F.BoundedAlgebraicDegree k.toSubfield c (MixedShimura2.co M T)
def HeightBoundStatement5 : Prop := consistentBlockSum fun g r M 𝔲 D => ∀ (E : ComplexSubfield) [NumberField E] V, F.Closed2 (siegelBlockMatrices g r) (F.formsOver D.θ E) V →
  ∃ C : ℝ, ∀ T ∈ V, ∀ (k k₁ : ComplexSubfield) [NumberField k] [NumberField k₁] y (t : ℝ), E ≤ k → seq2 M ∈ k →
    (∀ i, coordinateRatio (D.θ T) i ∈ k) → specializationData4 M T k₁ y → IsPlaneNorm M 𝔲 T → analyticCurvesStayInSpecial 𝔲 V T → LaurentPoly k (DiagonalTorsion M 𝔲 T) t →
      ht y ≤ C * (logRootDiscriminant2 k + t + Module.finrank ℚ k)
def placeCountOrCorrespondence (g r M : ℕ) (P : CoordinateFamily (g + r) → CoordinateFamily (g + r) → ValuationSubring ℂ → Prop) : Prop :=
  ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∃ B : ℕ, ∀ (𝔲 : Sub r) (T T' : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y y', depth4 𝔲 →
    specializationData4 M T k y → specializationData4 M T' k y' →
    (LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧ P T T' O) (ht y / A + A ^ c) ∨ smallAdmissibleCorrespondence 𝔲 (A ^ c) T T') ∧
    (LaurentPoly k (fun O => isInertConjugate (coordinateRatio (MixedShimura2.co M T)) (coordinateRatio (MixedShimura2.co M T')) O ∧ P T T' O ∧
      (T' ∉ orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus (modular_uniform_below_budget g 𝔲) T) ∨ DiagonalTorsion M 𝔲 T' O)) (ht y / A + A ^ c) ∨ hasSmallSubSpecial 𝔲 B T')
def UniformLevelExistenceCondition : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r, placeCountOrCorrespondence g r M fun _ _ _ => True
def BoundedLieHullStatement : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r, ∃ c : ℕ, ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, specializationData4 M T k y →
  ∃ (𝔥 : Lie (g + r)) (N : ℕ), MixedShimura2.IsAdmissibleExtension 𝔥 T ∧ (∀ A ∈ 𝔥, ∀ B ∈ 𝔥, A * B - B * A ∈ MixedShimura2.partner T) ∧ SizeAtMost2 𝔥 N ∧
    (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def GaloisConjugateSpecialStatement : Prop := consistentBlockSum fun g r M _ D => ∀ (E : Subfield ℂ) V σ p p', ex (1 / (2 * M ^ 2)) ∈ E →
  F.Closed2 (siegelBlockMatrices g r) (F.formsOver D.θ E) V → (∀ y ∈ E, σ y = y) → F.GaloisRelated (siegelBlockMatrices g r) D.θ σ p p' →
    D.IsOptimalAt V p' → D.IsOptimalAt V p
def GaloisHeightAssembly : Prop :=
  NormalizedThetaGaloisExistence → GaloisTransportExistence → TransportPreservesDimension → ThetaModelSpecStatement → CurveInvarianceStatement → PointCountingStatement → GaloisConjugateSpecialStatement → AnalyticLiftStatement → OrderDiscriminantBound → HeightBoundStatement5 → UniformLevelExistenceCondition → BoundedLieHullStatement → MixedShimura2.LargeGaloisOrbitStatement everyAtom

def maximalThetaAtPlace (M : ℕ) (T : CoordinateFamily (g + r)) (O : ValuationSubring ℂ) : Prop := ∀ a : SymplecticIndex g → ℤ, ∃ c : LayeredIndex g M,
  (∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i) ∧
    ∀ c', O.valuation (MixedShimura2.co M T (none, c')) ≤ O.valuation (MixedShimura2.co M T (none, c))
def NonsplitPlaceCountStatement : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r, placeCountOrCorrespondence g r M fun _ T' O => maximalThetaAtPlace M T' O ∧ ¬ DiagonalTorsion M ⊥ T' O
def MaximalThetaPlaceCountStatement : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∀ r, placeCountOrCorrespondence g r M fun _ T' O => maximalThetaAtPlace M T' O

end MixedShimura2.Special2
