/- Reading edition
States algebraic propositions about invariant hypersurfaces of homogeneous endomorphisms,
excluding invariant conics and cubics, and records implications leading to linearity of
commuting birational maps and height consequences.
-/

import Mathlib
import P.AdditionalResults.H.HeightReductionStatementsForMaps
import P.AdditionalResults.H.HomogeneousMapsAndJacobianIteration
set_option autoImplicit false
noncomputable section
namespace SupplementaryConditions.L
open MvPolynomial
open ArithmeticBackground

section
variable {k : Type} [Field k] {N : ℕ}
def Invariant2 (f : ArithmeticBackground.HomogeneousSelfMap k N) (q : ArithmeticCompatibleForms k N) : Prop := ∃ c : k, f.pull q = C c * q ^ f.d
def IsPeriodicCurve (f : ArithmeticBackground.HomogeneousSelfMap k N) (q : ArithmeticCompatibleForms k N) : Prop := Prime q ∧ CoordDual q ∧ ∃ l, 0 < l ∧ Invariant2 (f.pow l) q
def HasTwoInvariantCurves (f : ArithmeticBackground.HomogeneousSelfMap k N) : Prop := ∃ q q', IsPeriodicCurve f q ∧ IsPeriodicCurve f q' ∧ ¬ Associated q q'
def ratio_scalar_descends (n : Fin (N + 1) → k) : ArithmeticCompatibleForms k N := ∑ i, C (n i) * X i
def directionalDeriv (v : Fin (N + 1) → k) (q : ArithmeticCompatibleForms k N) : ArithmeticCompatibleForms k N := ∑ i, C (v i) * pderiv i q
def noCommonZero (A B D : ArithmeticCompatibleForms k 2) : Prop := ∀ y, eval y A = 0 → eval y B = 0 → eval y D = 0 → y = 0
end
abbrev P (N : ℕ) := ArithmeticCompatibleForms Qbar N
abbrev ProjectiveSelfMap (N : ℕ) := ArithmeticBackground.HomogeneousSelfMap Qbar N

def primePullbackPrime : Prop := ∀ N (f : ProjectiveSelfMap N) (p : P N), Prime p → ∃ q, Prime q ∧ ∀ a, p ∣ f.pull a ↔ q ∣ a
def LinearGeometryAxioms : Prop := (∀ A B : P 1, (∀ y, eval y A = 0 → eval y B = 0 → y = 0) → IsRelPrime A B) ∧
  ∀ n : Fin 3 → Qbar, n ≠ 0 → Prime (ratio_scalar_descends n) ∧ ∀ A : P 2, (eval 0 A = 0 → ∃ y, y ≠ 0 ∧ eval y (ratio_scalar_descends n) = 0 ∧ eval y A = 0) ∧
    ∀ p s, n = crossProduct p s → (∀ a b : Qbar, eval (a • p + b • s) A = 0) → ratio_scalar_descends n ∣ A
def saturationByCoprimeForm : Prop := ∀ (A B D u : P 2) (n : ℕ), CoordDual A → CoordDual B → CoordDual D → 0 < A.totalDegree → 0 < B.totalDegree →
  0 < D.totalDegree → noCommonZero A B D → D ^ n * u ∈ Ideal.span {A, B} → u ∈ Ideal.span {A, B}
def SaturationReduction : Prop := LinearGeometryAxioms → saturationByCoprimeForm
def SelfMapDivisorAxioms : Prop := ∀ N (f : ProjectiveSelfMap N), 2 ≤ f.d → (∀ q, Prime q → Invariant2 f q → q ^ (f.d - 1) ∣ f.base_scale_input) ∧
  (∀ q l n, Invariant2 (f.pow l) q → Invariant2 (f.pow (l * n)) q) ∧
  ∀ s : Finset (P N), (∀ q ∈ s, IsPeriodicCurve f q) → (∀ q ∈ s, ∀ q' ∈ s, Associated q q' → q = q') → ∑ q ∈ s, q.totalDegree ≤ N + 1
def pullbackImpliesFactorBounds : Prop := primePullbackPrime → SelfMapDivisorAxioms
def primitiveSpecializationsDefinable : Prop := ∀ N (f : ProjectiveSelfMap N) (M q : P N), CoordDual M → Invariant2 f M → Prime q → q ∣ M → IsPeriodicCurve f q
def pullbackImpliesPrimitive : Prop := primePullbackPrime → primitiveSpecializationsDefinable
def noInvariantConic : Prop := ∀ (f : ProjectiveSelfMap 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 2 → ¬ Invariant2 f q
def conicExclusionReduction : Prop := LinearGeometryAxioms → saturationByCoprimeForm → noInvariantConic
def polynomialClosureProperties : Prop := ∀ q : P 2, Prime q → q.IsHomogeneous 3 → ∃ v w n : Fin 3 → Qbar, v ≠ 0 ∧ n ≠ 0 ∧ ratio_scalar_descends n ∣ directionalDeriv v q ∧
  noCommonZero (ratio_scalar_descends n) (directionalDeriv w q) q
def cubicTangentReduction : Prop := LinearGeometryAxioms → polynomialClosureProperties
def noInvariantCubic : Prop := ∀ (f : ProjectiveSelfMap 2) (q : P 2), 2 ≤ f.d → Prime q → q.IsHomogeneous 3 → ¬ Invariant2 f q
def cubicExclusionReduction : Prop := primePullbackPrime → LinearGeometryAxioms → saturationByCoprimeForm → SelfMapDivisorAxioms → polynomialClosureProperties → noInvariantCubic
def weightedEvalLeadingCoeff : Prop := ∀ (σ R : Type) [CommRing R] [Algebra Qbar R] (g : σ → Polynomial R) (b : σ → ℕ) (φ : MvPolynomial σ Qbar)
  (n : ℕ), (∀ i, (g i).natDegree ≤ b i) → weightedTotalDegree b φ ≤ n → (aeval g φ).natDegree ≤ n ∧
    (aeval g φ).coeff n = aeval (fun i => (g i).coeff (b i)) (weightedHomogeneousComponent b n φ)
def birationalDegreeOne : Prop := ∀ (f f' : ProjectiveSelfMap 2) (G H : Fin 3 → P 2) (e e' : ℕ), 3 ≤ f.d → f'.d = f.d → 0 < e → 0 < e' →
  (∀ i, (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') → f.F 2 = X 2 ^ f.d → f'.F 2 = X 2 ^ f.d → G 2 = X 2 ^ e →
    H 2 = X 2 ^ e' → (∃ i, ¬ X 2 ∣ G i) → (∃ i, ¬ X 2 ∣ H i) → (∀ i, bind₁ G (H i) = X 2 ^ (e * e' - 1) * X i) →
    (∀ i, bind₁ H (G i) = X 2 ^ (e * e' - 1) * X i) → (∀ i, bind₁ G (f'.F i) = f.pull (G i)) → e = 1
def degreeOneReduction : Prop := LinearGeometryAxioms → weightedEvalLeadingCoeff → birationalDegreeOne
def HomogeneousInverseFactorization : Prop := ∀ N (k : ℕ) (γ : Fin (N + 1) → P N), 1 ≤ N → IsBirationalOfDegree k γ → ∃ (G H : Fin (N + 1) → P N) (h M M' : P N) (e e' : ℕ),
  h ≠ 0 ∧ (∀ i, γ i = h * G i ∧ (G i).IsHomogeneous e ∧ (H i).IsHomogeneous e') ∧ CoordDual M ∧ CoordDual M' ∧
    (∀ p, Prime p → (∃ i, ¬ p ∣ G i) ∧ ∃ i, ¬ p ∣ H i) ∧ (∀ i, bind₁ G (H i) = M * X i ∧ bind₁ H (G i) = M' * X i) ∧
    M.totalDegree + 1 = e * e' ∧ bind₁ G M' = M ^ e ∧ Function.Injective (bind₁ G) ∧ (e = 1 → IsScaledLinearChange γ)
def linearityReduction : Prop := LinearGeometryAxioms → HomogeneousInverseFactorization → birationalLineIsLinear
def uniformLevelBound : Prop := ∀ (f f' : ProjectiveSelfMap 2) (k : ℕ) (γ : Fin 3 → P 2), 2 ≤ f.d → f'.d = f.d → IsBirationalOfDegree k γ →
  (∀ i j, f.pull (γ i) * bind₁ γ (f'.F j) = f.pull (γ j) * bind₁ γ (f'.F i)) → IsScaledLinearChange γ ∨ HasTwoInvariantCurves f ∨ HasTwoInvariantCurves f'
def UniformLevelBoundOfBirationalDegreeOne : Prop := primePullbackPrime → SelfMapDivisorAxioms → primitiveSpecializationsDefinable → noInvariantConic → noInvariantCubic → birationalDegreeOne → HomogeneousInverseFactorization → uniformLevelBound
def GeneralPositionBoundOfExplicitAbc : Prop := ∃ c : ℕ, ∀ δ, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : ProjectiveEndomorphism K δ) (σ : K →+* Qbar) (g : ProjectiveSelfMap 2),
  g.d = δ → (∀ i, g.F i = map σ (f.F i)) → HasTwoInvariantCurves g → ¬ GeneralPosition2 (c * Module.finrank ℚ K ^ 4) {x : CoordSpace K 2 | x ≠ 0 ∧ f.FrameReduction x}
def exceptionalHeightReduction : Prop := SelfMapDivisorAxioms → noInvariantConic → noInvariantCubic → GeneralPositionBoundOfExplicitAbc
def commutingMapsReduction : Prop := uniformLevelBound → GeneralPositionBoundOfExplicitAbc → GaloisAnnihilatorHeightBound

end SupplementaryConditions.L
