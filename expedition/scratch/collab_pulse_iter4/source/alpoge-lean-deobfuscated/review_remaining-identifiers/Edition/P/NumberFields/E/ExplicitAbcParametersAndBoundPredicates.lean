/- Reading edition
Defines explicit constants for rule approximation, binary form radicals and abc height
bounds, and establishes positivity and monotonicity properties of the projective
threshold.
-/

import P.NumberFields.S.SpecializedRadicalBoundParameter
import P.NumberFields.S.ScaledLatticeRealizationAndFrobeniusData
import P.Arithmetic.S.SquaredLiftedTowerBound
import P.PolynomialCriteria.P.PrimeSelectionGrowthAndGapParameters
import P.Arithmetic.L.LevelInductionApproximationFrameworkPart2

namespace ArithmeticCore.NumberFields.ExplicitAbc
open E Poly3 Poly3.params5
def projectiveExponent (n : ℕ) : ℕ := 12000 * n * (E.Lifting6.levelParameter2 n * 530) ^ 2
def stageCoefficient (n m : ℕ) : ℕ := (200 * m ^ 3) ^ projectiveExponent n
def comparisonCoefficient (n a k : ℕ) : ℕ := stageCoefficient n (2 * k * UniformDimensionBounds.importedComparisonConstant (a ^ 2) a (20 * k ^ 4))
def amplifiedCoefficient (n : ℕ) (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ :=
  (F (5 * a ^ 2) (AbcCriteria.amplificationFactor a a n k) + 1) * AbcCriteria.amplificationFactor a a n k
def nonzeroVanishingCoefficient (n a : ℕ) : ℕ → ℕ := rescaledRuleBound
    (TowerConstants2.squareEnvelope (amplifiedCoefficient n (comparisonCoefficient n)) (3 * a))
def certificateLevel2 (q t : ℕ) : ℕ := certificateDepth q (auxiliaryLength (rootAuxiliaryOffset q) q t) + 1
def constraintSizeBound (q t : ℕ) : ℕ := max (exponentR2 q t ^ 2 + 11) (certificateLevel2 q t)
def binaryFormCoefficient (q t : ℕ) : ℕ := CoordDual.explicitRadicalBoundParameter
    (nonzeroVanishingCoefficient (certificateLevel2 q t) (constraintSizeBound q t)) q t
def abcCoefficient (t : ℕ) : ℕ := binaryFormCoefficient 3 (t + 1)
def abcExponent (t : ℕ) : ℕ := projectiveExponent (certificateLevel2 3 (t + 1))
def abcDiscriminantCoefficient (t : ℕ) : ℕ := 9 * abcCoefficient t * (abcExponent t).factorial
end ArithmeticCore.NumberFields.ExplicitAbc

noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open NumberField Module
def fieldErrorTerm (E C : ℕ) (F : Type) [Field F] [NumberField F] : ℝ :=
  C * ((1 + Real.log (finrank ℚ F)) ^ E + logRootDiscriminant F)
def heightRadicalBound (ε : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  StatementData.ht x ≤ (1 + ε) * StatementData.logarithmicRadical2 x + fieldErrorTerm E C F
def binaryFormRadicalBound (q : ℕ) (δ : ℝ) (E C : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : MvPolynomial (Fin 2) (𝓞 F)) (H : ℝ),
      G.IsHomogeneous q →
    Squarefree (MvPolynomial.map (algebraMap (𝓞 F) F) G) → 0 ≤ H →
    (∀ i, house ((G.coeff i : 𝓞 F) : F) ≤ Real.exp H) →
    ∀ a b : 𝓞 F, b ≠ 0 → MvPolynomial.eval ![a, b] G ≠ 0 → C * H + fieldErrorTerm E C F ≤
        StatementData.ht ((a : F) / b) →
      ((q : ℝ) - 2 - δ) * StatementData.ht ((a : F) / b) ≤ binaryFormRadical q G a b
def projectiveBoundHolds (P : ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ], ℕ →
    ℕ → ℕ → ℕ → ℝ → Prop)
    (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι] [Fintype κ] (s k : ℕ) (J : ℝ),
      Fintype.card ι ≤ a →
    Fintype.card κ ≤ a → s ≤ a → a ≤ k → fieldErrorTerm E (B k) F ≤ J → P F ι κ n s k (B k) J
def lengthBoundHolds (E n a : ℕ) (B : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : RuleSystem) (J : ℝ), T.WellFormed → hasAtMostOnePlacement T →
      (∀ l, T.τ l ≤ 1) → T.n = n →
    Fintype.card T.ι ≤ a → fieldErrorTerm E (B T.k) F ≤ J → ruleApproximationStatement F T (B T.k) J

theorem imported_projective_level_bound_properties (E : ℕ) (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F ∧
    (∀ C C' : ℕ, C ≤ C' → fieldErrorTerm E C F ≤ fieldErrorTerm E C' F) ∧ (∀ C : ℕ, (C : ℝ) ≤ fieldErrorTerm E C F) ∧
    (∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscriminant F) ≤ fieldErrorTerm E C F) ∧
    ∀ C : ℕ, 0 ≤ fieldErrorTerm E C F := by
  have hD : 0 ≤ logRootDiscriminant F := div_nonneg (Real.log_nonneg (by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F))) (Nat.cast_nonneg _)
  have hL : 1 ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  have low : ∀ C c : ℕ, c ≤ E → C * ((1 + Real.log (finrank ℚ F)) ^ c + logRootDiscriminant F) ≤
      fieldErrorTerm E C F := fun C c h => by
    rw [fieldErrorTerm]
    gcongr
  refine ⟨hD, fun C C' h => ?_, fun C => le_trans ?_ (low C 0 E.zero_le), low, fun C => ?_⟩
  · unfold fieldErrorTerm
    gcongr
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (by linarith [pow_zero (1 + Real.log (finrank ℚ F))])
  · unfold fieldErrorTerm
    positivity

end ArithmeticCore.NumberFields.ExplicitAbc
