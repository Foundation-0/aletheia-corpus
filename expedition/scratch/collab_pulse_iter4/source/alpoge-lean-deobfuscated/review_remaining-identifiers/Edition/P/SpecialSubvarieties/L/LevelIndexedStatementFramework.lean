/- Reading edition
Defines level-indexed quantifiers over data and their monotonicity lemmas, then states the
main hypotheses as propositions. These include growth functions, data existence, dimension
formulas, pair relations, transcendence inequalities, lift criteria and multiplicative
relations.
-/

import P.SpecialSubvarieties.F.FactorialLevelDivisibility

set_option autoImplicit false

namespace ZilberPink3
open MixedShimura2

def holdsAtLevel (k g : ℕ) (P : ℕ → Prop) : Prop := ∀ M, logT k g M → P M
def holdsForAllData (k : ℕ) (P : ∀ (g r M : ℕ) (𝔲 : Sub r), AsympMonotone g r M 𝔲 → Prop) : Prop :=
  ∀ g, holdsAtLevel k g fun M => ∀ r 𝔲 D, P g r M 𝔲 D

variable {k g : ℕ} {P Q : ℕ → Prop}
theorem holdsAtLevel.conj2 (h : holdsAtLevel k g P) (h' : holdsAtLevel k g Q) : holdsAtLevel k g fun M => P M ∧ Q M := fun M l => ⟨h M l, h' M l⟩
theorem holdsAtLevel.mono (h : holdsAtLevel k g P) (h' : ∀ M, 0 < M → P M → Q M) : holdsAtLevel k g Q := fun M l => h' M l.1 (h M l)
theorem holdsAtLevel.up (h : holdsAtLevel k g P) : holdsAtLevel (k + 1) g P := fun M l => h M (l.mono (Nat.le_succ k) le_rfl)
theorem holdsAtLevel.approximable_level_step_sub_inv (h : holdsAtLevel k (g + g) P) : holdsAtLevel (k + 1) g P := fun M l => h M l.approximable_level_step_sub_inv

end ZilberPink3

section
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open ZilberPink3 (holdsAtLevel holdsForAllData)

def growthFunctionExists (level8 : ℕ) : Prop := ∀ g, holdsAtLevel level8 g fun M => ∃ c 𝒯, Good g M c 𝒯

end MixedShimura2
end
end

section
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ZilberPink3 (holdsAtLevel holdsForAllData)

def datumExists (level8 : ℕ) : Prop := ∀ g, holdsAtLevel level8 g fun M => ∀ r (𝔲 : Sub r), (∀ S ∈ 𝔲, S.IsSymm) → Nonempty (AsympMonotone g r M 𝔲)

end MixedShimura2
end
end

section
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ZilberPink3 (holdsAtLevel holdsForAllData)

def dimensionFormula (level8 : ℕ) : Prop := holdsForAllData level8 fun g r M 𝔲 D => F.Spec (siegelBlockMatrices g r) D.θ D.SpecialSet2 D.toFamily2 D.KernelTestBounds (ex (1 / (2 * M ^ 2))) ∧
  ∀ 𝔥 T, IsAdmissibleExtension 𝔥 T → modular_uniform_below_budget g 𝔲 ≤ 𝔥 →
    F.dim (siegelBlockMatrices g r) D.coordForm (orbitSet (degree_closure_realization g r M) (lieLocus 𝔥 T)) + Module.finrank ℚ 𝔲 = hFinMod 𝔥 T

end MixedShimura2
end
end

section
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open ZilberPink3 (holdsAtLevel holdsForAllData)

def pairRelationEquations (level8 : ℕ) : Prop := ∀ g, holdsAtLevel level8 g fun M => ∀ r (𝔮 𝔟 ambientLie : Lie (g + r)) uPrime2 (a a' : CoordinateFamily (g + r)), AdmissibleLieDecomposition 𝔮 𝔟 ambientLie uPrime2 → IsAdmissibleExtension 𝔮 a →
  a' ∈ lieLocus 𝔟 a → IsAdmissibleExtension ambientLie a' →
    (∀ 𝔲 (D : AsympMonotone g r M 𝔲) (D₁ : AsympMonotone g r M uPrime2), modular_uniform_below_budget g 𝔲 ≤ 𝔟 → IsRatioAlgebraic F.AlgNumbers (D.θ a) (D₁.θ a')) ∧
    ∃ 𝒬 : Finset (MvPolynomial (PreservesUpper g r M × PreservesUpper g r M) ℂ), (∀ P ∈ 𝒬, (∀ m, P.coeff m ∈ F.AlgNumbers) ∧ ∃ k, P.IsHomogeneous k) ∧
      ∀ p ∈ siegelBlockMatrices g r, ∀ p' ∈ siegelBlockMatrices g r, (∀ P ∈ 𝒬, eval (fun k => co M p k.1 * co M p' k.2) P = 0) ↔
        ∃ γ ∈ degree_closure_realization g r M, ∃ γ' ∈ degree_closure_realization g r M, IsAdmissibleExtension 𝔮 (act2 γ.1 p) ∧ IsAdmissibleExtension ambientLie (act2 γ'.1 p') ∧ act2 γ'.1 p' ∈ lieLocus 𝔟 (act2 γ.1 p)

end MixedShimura2
end
end

section
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ZilberPink3 (holdsAtLevel holdsForAllData)

def transcendenceLowerBound (level8 : ℕ) : Prop := ∀ g, holdsAtLevel level8 g fun M => ∀ r (T : ℂ → CoordinateFamily (g + r)) (c₀ : PreservesUpper g r M), IsAdmissibleDisc2 T →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, co M (T t) c₀ ≠ 0) →
  ∃ 𝔩, TorsionMatrixCompatibility 𝔩 (T 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ lieLocus 𝔩 (T 0)) ∧
    ∀ a b, HasTranscendenceDegreeAtMost a (partitionEntropy T) → HasTranscendenceDegreeAtMost b (fun t => F.embed2 (co M) c₀ (T t)) → hFinMod 𝔩 (T 0) + 1 ≤ a + b

end MixedShimura2
end
end

section
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ZilberPink3 (holdsAtLevel holdsForAllData)

def subvarietyMonodromy (level8 : ℕ) : Prop := ∀ g, holdsAtLevel level8 g fun M => ∀ r (W : Set (CoordinateFamily (g + r))), F.Subvariety2 (siegelBlockMatrices g r) (F.coordForm (co M)) W →
  ∃ (B : Set (CoordinateFamily (g + r))) (h : CoordinateFamily (g + r) → ℂ) (𝔩 : Lie (g + r)), B ⊆ W ∧ h ∈ F.coordForm (co M) ∧ (∃ T ∈ W, h T ≠ 0) ∧
    (∀ T ∈ W, h T ≠ 0 → T ∈ orbitSet (degree_closure_realization g r M) B) ∧
    (∀ T ∈ B, TorsionMatrixCompatibility 𝔩 T ∧ B ⊆ lieLocus 𝔩 T ∧ ∀ liePrime, B ⊆ lieLocus liePrime T → 𝔩 ≤ liePrime) ∧
    ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → SubFamily (g + r)),
      (∀ i, γ i ∈ degree_closure_realization g r M ∧ ∀ T ∈ B, act2 (γ i).1 T ∈ B) ∧ ∀ Y, IsParabolicInfinitesimal Y →
        A * Y - Y * A = ∑ i, c i • (intToRat (γ i).1 * Y * intToRat (γ i)⁻¹.1 - Y)

end MixedShimura2
end
end

section
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open ZilberPink3 (holdsAtLevel holdsForAllData)

def curveLiftCriterion (level8 : ℕ) : Prop := holdsForAllData level8 fun g r M 𝔲 D => ∀ V (Z : coefficientSpace g r M 𝔲) (T : ℂ → CoordinateFamily (g + r)), F.Closed2 (siegelBlockMatrices g r) D.coordForm V →
  IsAdmissibleDisc2 T → T 0 ∈ Z.CoordPolynomial → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V ∩ Z.Z) → (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ≠ T 0) →
  (∀ 𝔩, TorsionMatrixCompatibility 𝔩 (T 0) → (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ lieLocus 𝔩 (T 0)) →
    HasTranscendenceDegreeAtMost (1 + hFinMod (𝔩 ⊓ specialHull 𝔲 (T 0)) (T 0)) (partitionEntropy T)) → D.IsOptimalAt V (T 0)

end MixedShimura2
end
end

section
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial
open ZilberPink3 (holdsAtLevel holdsForAllData)

def liftInvariance (level8 : ℕ) : Prop := holdsForAllData level8 fun g r _ _ D => ∀ V, F.Closed2 (siegelBlockMatrices g r) D.coordForm V → ∀ p ∈ siegelBlockMatrices g r,
  (∀ p' ∈ siegelBlockMatrices g r, NonzeroScalarProportional (D.θ p) (D.θ p') → D.toFamily2 p' = D.toFamily2 p ∧ (D.IsOptimalAt V p' → D.IsOptimalAt V p)) ∧
  ∀ γ, FixesLowVectors γ → F.Closed2 (siegelBlockMatrices g r) D.coordForm (act2 γ.1 '' V) ∧ D.toFamily2 (act2 γ.1 p) = act2 γ.1 '' D.toFamily2 p ∧
    (D.IsOptimalAt (act2 γ.1 '' V) (act2 γ.1 p) → D.IsOptimalAt V p)

end MixedShimura2
end
end

section
set_option autoImplicit false
noncomputable section
namespace MixedShimura2
open Matrix Complex Siegel2 Filter
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open ZilberPink3 (holdsAtLevel holdsForAllData)

def nonconstantCurveLift (level8 : ℕ) : Prop := holdsForAllData level8 fun g r _ 𝔲 D => ∀ V (T : ℂ → CoordinateFamily (g + r)), F.Closed2 (siegelBlockMatrices g r) D.coordForm V → IsAdmissibleDisc2 T →
  (∀ t ∈ Metric.ball (0 : ℂ) 1, T t ∈ V) → HasTranscendenceDegreeAtMost 1 (partitionEntropy T) →
  (∃ t ∈ Metric.ball (0 : ℂ) 1, T t ∉ lieLocus (modular_uniform_below_budget g 𝔲) (T 0)) → D.IsOptimalAt V (T 0)

end MixedShimura2
end
end

section
set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField Filter Topology IsDedekindDomain
open Real (posLog)
variable {g : ℕ}
open ZilberPink3 (holdsAtLevel holdsForAllData)

def torsionProductRelations (level8 : ℕ) : Prop := holdsForAllData level8 fun g r M 𝔲 D => (∀ T ∈ siegelBlockMatrices g r, ∀ (k : ComplexSubfield) (e : PreservesUpper g r M → ℤ), seq2 M ∈ k →
    (∀ i, coordinateRatio (D.θ T) i ∈ k) → ∑ j, e j = 0 → (∀ S ∈ 𝔲, ∑ j, (e j : ℚ) * j.1.elim 0 (pairIndicatorQuadraticValue S) = 0) →
      ∏ j, MixedShimura2.co M T j ^ e j ∈ k) ∧
  ∀ i i', (∃ T ∈ siegelBlockMatrices g r, D.θ T i * D.θ T i' ≠ 0) → ∑ j, D.α i j = ∑ j, D.α i' j ∧
    ∀ S ∈ 𝔲, ∑ j, ((D.α i j : ℚ) - D.α i' j) * j.1.elim 0 (pairIndicatorQuadraticValue S) = 0

end MixedShimura2.Special2
end
end
