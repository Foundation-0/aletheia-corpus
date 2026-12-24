/- Reading edition
Defines bounded polynomial dependence, differential lifting and counting hypotheses, then
combines them to obtain conditional bounds for modular relations and optimal subvarieties.
-/

import Mathlib
import P.AdditionalResults.E.EffectiveOptimalModularLoci
import P.AdditionalResults.M.ModularBranchCountingFramework
import P.AdditionalResults.U.UltrapowerModularRankReduction
import P.AdditionalResults.T.TorusRelationRankReductionChain
import P.AdditionalResults.S.StripParametrizationByReals

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EffectiveModularRelations

open ModularUnlikelyIntersections ModularFiniteness EffectiveZilberPink MvPolynomial Filter Topology
open ModularFiniteness.Z (hasModularRankAtMost GradedPairingData baseChangeGenerators)
open TorusUnlikelyIntersections (rangeTrDeg)

noncomputable section

section
variable (K : Type) {F F' ι I : Type} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
def UniformPowerComparison (δ : ℕ) (y : ι → F) (S : Finset ι) : Prop :=
  ∃ G : MvPolynomial ι K, G ≠ 0 ∧ G.totalDegree ≤ δ ∧ (∀ i ∈ G.vars, i ∈ S) ∧ aeval y G = 0
def HasLocalProductExpansion (δ z : ℕ) (y : ι → F) : Prop := ∀ S : Finset ι, S.card = z + 1 → UniformPowerComparison K δ y S
def BoundedRelationSpecialization (δ e : ℕ) (η : ι → F) (y : ι → F') : Prop :=
  (∀ G : MvPolynomial ι K, aeval η G = 0 → aeval y G = 0) ∧
  (∀ G : MvPolynomial ι K, G.totalDegree ≤ e → aeval y G = 0 → aeval η G = 0) ∧
  ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ UniformPowerComparison K δ η S
variable {K}
def evalTwoAeval (t : I → F) (u : F) (m : Polynomial (MvPolynomial I K)) : F :=
  Polynomial.eval₂ (aeval t : MvPolynomial I K →ₐ[K] F).toRingHom u m
end

def BoundedSeminormKernelGenerators : Prop :=
  ∀ (K F I ι : Type) [Field K] [Field F] [Algebra K F] [Fintype I] [Fintype ι] (M δ : ℕ) (t : I → F) (η : ι → F)
    (m : ι → Polynomial (MvPolynomial I K)) (G : MvPolynomial ι K), Fintype.card I ≤ M → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → (∀ j, (m j).natDegree ≤ δ ∧ (∀ k, ((m j).coeff k).totalDegree ≤ δ) ∧ aeval t (m j).leadingCoeff ≠ 0 ∧
      evalTwoAeval t (η j) (m j) = 0) → G.totalDegree ≤ δ → aeval η G ≠ 0 → ∃ R : Polynomial (MvPolynomial I K),
        R.coeff 0 ≠ 0 ∧ (R.coeff 0).totalDegree ≤ δ ^ (2 * M + 4) ∧ evalTwoAeval t (aeval η G) R = 0

def AnalyticLiftStatement : Prop :=
  ∀ (K Ω F I ι : Type) [Field K] [Field Ω] [IsAlgClosed Ω] [Field F] [Algebra K Ω] [Algebra K F] [Fintype ι]
    (t : I → Ω) (z : I → F) (y : ι → F) (m : ι → Polynomial (MvPolynomial I K)), AlgebraicIndependent K t →
    (∀ j, aeval z (m j).leadingCoeff ≠ 0 ∧ evalTwoAeval z (y j) (m j) = 0) → ∃ η : ι → Ω, (∀ j, evalTwoAeval t (η j) (m j) = 0) ∧
      ∀ G : MvPolynomial (I ⊕ ι) K, aeval (Sum.elim t η) G = 0 → aeval (Sum.elim z y) G = 0

def BoundedGenericLift2 : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ), Countable K → Fintype.card ι ≤ M → M ≤ δ →
    2 ≤ δ → ∃ (degreeBound25 : ℕ) (η : ι → ℂ), δ ≤ degreeBound25 ∧ degreeBound25 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ BoundedRelationSpecialization K degreeBound25 (degreeBound25 ^ 2) η y

def DerivationFromBoundedRelations : Prop :=
  ∀ (K F ι : Type) [Field K] [CharZero K] [Field F] [Algebra K F] [Fintype ι] (δ : ℕ) (η l : ι → F),
    (∀ S : Finset ι, AlgebraicIndependent K (fun i : S => η i) ∨ UniformPowerComparison K δ η S) → (∀ G : MvPolynomial ι K, G.totalDegree ≤ δ →
      aeval η G = 0 → ∑ j, aeval η (pderiv j G) * l j = 0) → ∃ D : Derivation K F F, ∀ j, D (η j) = l j

def boundedSectionSpan : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (F ι κ : Type) [Field F] [Algebra K F] [Fintype ι] [Fintype κ] (y l : ι → F) (w : κ → F),
    Countable K → (∀ G : MvPolynomial ι K, aeval y G = 0 → ∑ j, aeval y (pderiv j G) * l j = 0) →
    ∃ (E : IntermediateField K F) (φ : E →ₐ[K] ℂ) (D : Derivation K ℂ ℂ) (y' l' : ι → E) (w' : κ → E),
      (∀ j, y' j = y j ∧ l' j = l j ∧ D (φ (y' j)) = φ (l' j)) ∧ ∀ k, w' k = w k

def BoundedDifferentialLift : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) (ι : Type) [Fintype ι] (M δ : ℕ) (y : ι → ℂ) (D : Derivation K ℂ ℂ), Countable K →
    2 * Fintype.card ι ≤ M → M ≤ δ → 2 ≤ δ → ∃ (degreeBound25 : ℕ) (η : ι → ℂ) (D' : Derivation K ℂ ℂ), δ ≤ degreeBound25 ∧
      degreeBound25 ≤ δ ^ (4 * M + 8) ^ 2 ^ M ∧ BoundedRelationSpecialization K degreeBound25 degreeBound25 (Sum.elim η fun i => D' (η i)) (Sum.elim y fun i => D (y i))

def SatisfiesRamanujanSystem (D : ℂ → ℂ) (t P Q R : ℂ) : Prop :=
  Q ^ 3 ≠ R ^ 2 ∧ D P = D t * (P ^ 2 - Q) ∧ D Q = D t * (4 * (P * Q - R)) ∧ D R = D t * (6 * (P * R - Q ^ 2))

def AnalyticRelationPropagation : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (ι : Type) (f : ι → ℂ → ℂ) (A B : ι → MvPolynomial ι C),
    (∀ i, AnalyticAt ℂ (f i) 0 ∧ aeval (fun k => f k 0) (B i) ≠ 0 ∧ D (f i 0) = deriv (f i) 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), deriv (f i) s * aeval (fun k => f k s) (B i) = aeval (fun k => f k s) (A i)) →
    ∀ H : MvPolynomial ι C, aeval (fun k => f k 0) H = 0 → ∀ᶠ s in 𝓝 (0 : ℂ), aeval (fun k => f k s) H = 0

def RationalImageAndCanonicalHeightBound : Prop :=
  ∀ (C : IntermediateField ℚ ℂ) (D : Derivation C ℂ ℂ) (t P Q R : Fin 2 → ℂ) (H G : MvPolynomial (Fin 2) C),
    (∀ i, D (t i) ≠ 0 ∧ SatisfiesRamanujanSystem D (t i) (P i) (Q i) (R i)) → H ≠ 0 → G ≠ 0 → aeval t H = 0 → aeval (jInvariantFromQR Q R) G = 0 →
      ∃ N ≤ G.totalDegree, IsModularRelated N (jInvariantFromQR Q R 0) (jInvariantFromQR Q R 1)

structure SlotIndex {n : ℕ} (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)) : Prop where
  left_independent_input_proof : Countable k
  hDegBound7 : algebraicClosure ℚ ℂ ≤ k
  mem : ∀ i, i ∈ J ↔ IsAlgebraic k (x i)
  sub : I ⊆ T1
  ne : I.Nonempty
  ind : AlgebraicIndependent k fun i : I => x i
  alg : ∀ i, IsAlgebraic (IntermediateField.adjoin k (x '' (I : Set (Fin n)))) (x i)
  exists_consistency_pow : ∀ i, i ∉ J → ∃ a ∈ T1, ∃ N, IsModularRelated N (x i) (x a)

def LogarithmExistence : Prop :=
  ∀ (n : ℕ) (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), SlotIndex k x J T1 I →
    ∃ (D : Derivation k ℂ ℂ) (t P Q R : Fin n → ℂ) (w : Option (Fin n) → ℂ) (a : Fin n → Option (Fin n))
      (g : Fin n → Fin 4 → ℂ), (∀ G : MvPolynomial (Fin n) k, aeval (jInvariantFromQR Q R) G = 0 ↔ aeval x G = 0) ∧
      ∀ i, SatisfiesRamanujanSystem D (t i) (P i) (Q i) (R i) ∧ (D (t i) = 0 ↔ i ∈ J) ∧ (∀ e, D (g i e) = 0) ∧ (i ∉ J →
        (∀ b, a i = some b → b ∈ T1 \ I) ∧ g i 2 * w (a i) + g i 3 ≠ 0 ∧
          t i * (g i 2 * w (a i) + g i 3) = g i 0 * w (a i) + g i 1)

def ExistsFrobFrameOperator : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ Φ : MvPolynomial (Fin 2) ℚ, Φ.totalDegree ≤ 2 * N ^ 4 ∧
    ∀ x y : ℂ, aeval ![x, y] Φ = 0 ↔ IsModularRelated N x y

def boundedThetaComparisonData : Prop :=
  ∀ (n δ : ℕ) (K k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k → SlotIndex k x J T1 I → 2 ≤ δ →
    ∃ ξ : Fin n → ℂ, BoundedRelationSpecialization K (δ ^ ex n) δ ξ x ∧ (∀ i a N, i ∉ J → IsModularRelated N (ξ i) (ξ a) → N ≤ δ ^ ex n) ∧
      ∀ S : Finset (Fin n), Disjoint S J → (∀ i ∈ S, ∀ a ∈ S, i ≠ a → ∀ N, ¬ IsModularRelated N (ξ i) (ξ a)) →
        S.card + rangeTrDeg K (fun i : J => ξ i) + I.card ≤ T1.card + rangeTrDeg K ξ

def FinitelyGeneratedOfDegree2 (D : ℕ) (K : IntermediateField ℚ ℂ) : Prop :=
  ∃ (r : ℕ) (t : Fin r → ℂ) (K₀ : IntermediateField (ModularUnlikelyIntersections.C.DescentData t) ℂ), AlgebraicIndependent ℚ t ∧
    FiniteDimensional (ModularUnlikelyIntersections.C.DescentData t) K₀ ∧ Module.finrank (ModularUnlikelyIntersections.C.DescentData t) K₀ ≤ D ∧ K₀.restrictScalars ℚ = K

def HasAlgebraicMobiusAccumulation {n : ℕ} (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (fiberTranslationCentralizer : Finset (Fin n)) (p : Fin n → ℂ) : Prop :=
  ∃ H : Fin n → Fin 2 → Fin 2 → Polynomial (Polynomial ℂ), ∃ᶠ z in 𝓝[≠] p, ModularFiniteness.jMap z ∈ ModularFiniteness.commonZeros generators6 ∧
    ∃ (g : Fin n → Matrix (Fin 2) (Fin 2) ℂ) (t : ℂ), ∀ i, (g i).det ≠ 0 ∧
      g i 0 0 * z (a i) + g i 0 1 = z i * (g i 1 0 * z (a i) + g i 1 1) ∧ (i ∈ fiberTranslationCentralizer → g i 1 0 ≠ 0) ∧
      ∀ r s, (H i r s).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H i r s).evalEval t (g i r s) = 0

def MobiusPointCountingBound (ν : ℕ → ℕ) (h n₀ : ℕ) : Prop :=
  ∀ n ≤ n₀, ∀ (δ : ℕ) (generators6 : Finset (MvPolynomial (Fin n) ℂ)) (a : Fin n → Fin n) (fiberTranslationCentralizer : Finset (Fin n)) (T : ℝ)
    (CellAssignment : Finset (Fin n → ℂ)), (∀ G ∈ generators6, G.totalDegree ≤ δ) → 1 ≤ T →
    (∀ z ∈ CellAssignment, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T) ∧ IsModularIncidence generators6 a fiberTranslationCentralizer g z) →
    (ν δ : ℝ) * T ^ ((1 : ℝ) / h) < (CellAssignment.card : ℝ) → ∃ p ∈ CellAssignment, HasAlgebraicMobiusAccumulation generators6 a fiberTranslationCentralizer p

def conicParam (z : ℂ) : Fin 4 → ℂ := ![2 * Real.pi * Complex.I * z / 12, EisensteinSeries.E2 (UpperHalfPlane.ofComplex z),
  ModularForm.E₄ (UpperHalfPlane.ofComplex z), ModularForm.E₆ (UpperHalfPlane.ofComplex z)]
def ramanujanVectorField {F : Type} [CommRing F] (y : Fin 4 → F) : Fin 4 → F :=
  ![1, y 1 ^ 2 - y 2, 4 * (y 1 * y 2 - y 3), 6 * (y 1 * y 3 - y 2 ^ 2)]

def ThetaTorsionAndClosedSubgroupBounds : Prop :=
  ∀ (n : ℕ) (F : Fin n → MvPolynomial (Fin n × Fin 4) ℂ) (p : Fin n → ℂ), (∀ i, 0 < (p i).im) → ∀ᶠ z in 𝓝[≠] p,
    (∀ j, eval (fun k => conicParam (z k.1) k.2) (F j) = 0) → (Matrix.of fun j i => ∑ e,
      eval (fun k => conicParam (z k.1) k.2) (pderiv (i, e) (F j)) * ramanujanVectorField (conicParam (z i)) e).det = 0

def LocallyRigidOutside {ι : Type} [Fintype ι] (g : PfaffianCounting.hasGraphSizeBound ι) (Λ : Finset ι) (p : ι → ℝ) : Prop :=
  ∀ H : ι → Polynomial (Polynomial ℝ), ∀ᶠ x in 𝓝 p, g x = 0 → (∃ t, ∀ l ∈ Λ,
    (H l).map (Polynomial.evalRingHom t) ≠ 0 ∧ (H l).evalEval t (x l) = 0) → ∀ i, i ∉ Λ → x i = p i

def GaussianFiltrationData {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℕ} (K : PfaffianCounting.SchemeClass c) (S : ℕ) (L : List (PfaffianCounting.hasGraphSizeBound ι)) (g : PfaffianCounting.hasGraphSizeBound ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)) : Prop :=
  K.ok S L ∧ g ∈ PfaffianCounting.W L ^ S ∧ 1 ≤ T ∧
    (∀ p, ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ S ∧ ∀ x, eval x F = g (Λ.piecewise x p)) ∧
    ∀ p ∈ P, g p = 0 ∧ (∀ l ∈ Λ, |p l| ≤ T ∧ ∃ k : ℤ, p l = k) ∧ ∀ p' ∈ P,
      (g (Λ.piecewise p' p) = 0 → LocallyRigidOutside g Λ (Λ.piecewise p' p)) ∧ ((∀ i, i ∉ Λ → p i = p' i) → p = p')

def PfaffianCountingBound : Prop :=
  ∀ (c : ℕ) (K : PfaffianCounting.SchemeClass c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (PfaffianCounting.hasGraphSizeBound ι)) (g : PfaffianCounting.hasGraphSizeBound ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), GaussianFiltrationData K S L g Λ T P → ∀ p' ∈ P, (∀ p ∈ P, g (Λ.piecewise p' p) = 0) →
      P.card ≤ PfaffianCounting.slotDegree (c + 1) S

def DuplicationModelHeightLowerBound : Prop :=
  ∀ (c : ℕ) (K : PfaffianCounting.SchemeClass c) (ι : Type) [Fintype ι] [DecidableEq ι] (S e : ℕ) (L : List (PfaffianCounting.hasGraphSizeBound ι)) (g : PfaffianCounting.hasGraphSizeBound ι)
    (Λ J : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), GaussianFiltrationData K S L g Λ T P → S ≤ e → e ≤ 2 ^ (2 * S) → J ⊆ Λ →
    (∀ j ∈ Λ, j ∉ J → PfaffianCounting.vanishingRelations ((2 * e) ^ S) (insert j J) P) → P.Nonempty →
      ∃ P', PfaffianCounting.IsLargeSubset (PfaffianCounting.slotDegree (Λ.card + c + 8) S * T ^ (8 * (S : ℝ) ^ 2 / e)) P P' ∧
        (PfaffianCounting.vanishingRelations ((2 * e) ^ S) J P' ∨ ∃ p' ∈ P', ∀ p ∈ P', g (Λ.piecewise p' p) = 0)

def existsCountingInput : Prop :=
  ∀ (c : ℕ) (K : PfaffianCounting.SchemeClass c) (ι : Type) [Fintype ι] [DecidableEq ι] (S : ℕ) (L : List (PfaffianCounting.hasGraphSizeBound ι)) (g : PfaffianCounting.hasGraphSizeBound ι)
    (Λ : Finset ι) (T : ℝ) (P : Finset (ι → ℝ)), GaussianFiltrationData K S L g Λ T P →
      (P.card : ℝ) ≤ PfaffianCounting.slotDegree (Λ.card + c + 11) S * T ^ (1 / (S : ℝ))

def nu2 (n h δ : ℕ) : ℕ := slotDegree (4 * n + 19) (8 * δ + h + 6 * n + 16)
def auxiliaryStatement2 : Prop := ∀ n h : ℕ, 1 ≤ h → MobiusPointCountingBound (nu2 n h) h n

def ModularDataFromAccumulation : Prop :=
  ∀ (n : ℕ) (K : IntermediateField ℚ ℂ) (generators6 : Finset (MvPolynomial (Fin n) K)) (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n)
    (p : Fin n → ℂ), Countable K → (∀ i, 0 < (p i).im) → (∀ i ∈ fiberTranslationCentralizer, a i = i) → (∀ i, i ∉ fiberTranslationCentralizer → a i ∈ T) →
    HasAlgebraicMobiusAccumulation (baseChangeGenerators generators6) a fiberTranslationCentralizer p → ∃ (k : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (J T1 I : Finset (Fin n)), K ≤ k ∧
      SlotIndex k x J T1 I ∧ T1.card + ((J \ fiberTranslationCentralizer).image a).card ≤ I.card + T.card ∧ (∀ G ∈ generators6, aeval x G = 0) ∧
      ∀ G : MvPolynomial (Fin n) K, aeval x G = 0 → aeval (ModularFiniteness.jMap p) G = 0

structure Assumptions (A B : ℕ) (ν : ℕ → ℕ) (n : ℕ) : Prop where
  one : 1 ≤ A
  abc : CyclicIsogenyBounds.UniformHeightInequality A B
  mono : Monotone ν
  le : ∀ x, x ≤ ν x
  scale2 : MobiusPointCountingBound ν (4 * ackermannBound2 B) n

def modularRelationBound (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (2 * ackermannBound2 B)
def IsEquivariantLift {n : ℕ} (X : ℕ) (x : Fin n → ℂ) : Prop := ∃ i k, ∃ N ≤ X, ModularUnlikelyIntersections.IsTranslationBound N x i k

def OperatorAnticommutators : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ) (generators6 : Finset (MvPolynomial (Fin n) K)),
    Assumptions A B ν n → FinitelyGeneratedOfDegree2 D K → 2 ≤ δ → (∀ i, IsAlgebraic K (x i)) → hasModularRankAtMost x r → r < n →
    (∀ G ∈ generators6, G.totalDegree ≤ δ ∧ aeval x G = 0) → IsEquivariantLift ((4 * A * D * ν δ) ^ (2 * ackermannBound2 B)) x ∨
      ∃ (σ : ℂ →ₐ[K] ℂ) (T fiberTranslationCentralizer : Finset (Fin n)) (a : Fin n → Fin n) (p : Fin n → ℂ), T.card ≤ r ∧ GradedPairingData T fiberTranslationCentralizer a x ∧
        (∀ i, 0 < (p i).im) ∧ HasAlgebraicMobiusAccumulation (baseChangeGenerators generators6) a fiberTranslationCentralizer p ∧ ModularFiniteness.jMap p = fun i => σ (x i)

def Core (al : Prop) : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D r v : ℕ) (K : IntermediateField ℚ ℂ) (x : Fin n → ℂ), Assumptions A B ν n → FinitelyGeneratedOfDegree2 D K → 2 ≤ δ →
    (al → ∀ i, IsAlgebraic K (x i)) → HasLocalProductExpansion K δ v x → hasModularRankAtMost x r → r + v < n + rangeTrDeg K x → IsEquivariantLift (modularRelationBound ν A B D n δ) x

def ModularRelationFromDefectDrop : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p q : Ideal (MvPolynomial (Fin n) ℂ)), Assumptions A B ν n →
    FinitelyGeneratedOfDegree2 D K → 2 ≤ δ → p.IsPrime → q.IsPrime → p ≤ q → HasBoundedThetaRelations K δ p → sectionMassDefect q < sectionMassDefect p →
      ∃ i k, ∃ N ≤ modularRelationBound ν A B D n δ, (∀ y ∈ complexZeroLocus q, IsModularRelated N (y i) (y k)) ∧ ¬ ∀ y ∈ complexZeroLocus p, IsModularRelated N (y i) (y k)

def On2 {k ι : Type} [Field k] (K : Set k) (δ : ℕ) (S : Finset ι) (G : MvPolynomial ι k) : Prop :=
  G ≠ 0 ∧ G.totalDegree ≤ δ ∧ G.vars ⊆ S ∧ ∀ m, G.coeff m ∈ K

def BoundedPrimeDecomposition : Prop :=
  ∀ (k ι : Type) [Field k] [Fintype ι] [DecidableEq ι] (n δ : ℕ) (K : Subfield k) (I : Finset ι) (G : ι → MvPolynomial ι k),
    Fintype.card ι ≤ n → n ≤ δ → 2 ≤ δ → (∀ j, j ∉ I → On2 K δ (insert j I) (G j)) →
    ∃ (R : ι → MvPolynomial ι k) (Qs : Finset (Ideal (MvPolynomial ι k))), Qs.card ≤ δ ^ n ∧
      (∀ j, On2 K δ I (R j) ∧ (j ∉ I → ∀ x, eval x (R j) ≠ 0 → {u | eval (Function.update x j u) (G j) = 0}.Finite)) ∧
      (∀ q' ∈ Qs, q'.IsPrime ∧ (∀ j, j ∉ I → G j ∈ q') ∧ (∀ F ∈ q', F.vars ⊆ I → F = 0) ∧ ∀ e F, δ ≤ e →
        On2 K e Finset.univ F → F ∉ q' → ∃ R' ∈ q' ⊔ Ideal.span {F}, On2 K (e ^ (2 * n + 4)) I R') ∧
      ∀ q : Ideal (MvPolynomial ι k), q.IsPrime → (∀ j, j ∉ I → G j ∈ q) → (∃ j, R j ∈ q) ∨ ∃ q' ∈ Qs, q' ≤ q

def PrimeFamilyBoundFromSeparators : Prop :=
  ∀ (n δ : ℕ) (K : IntermediateField ℚ ℂ) (f : ℕ → ℕ) (𝒬 : Set (Ideal (MvPolynomial (Fin n) ℂ))), n ≤ δ → 2 ≤ δ →
    Monotone f → (∀ x, x ≤ f x) → (∀ q ∈ 𝒬, q.IsPrime) →
    (∀ e q', δ ≤ e → q'.IsPrime → HasBoundedThetaRelations K e q' → ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f e ∧
      (∀ F ∈ Fs, On2 (K : Set ℂ) (f e) Finset.univ F ∧ F ∉ q') ∧ ∀ q ∈ 𝒬, q' < q → ∃ F ∈ Fs, F ∈ q) →
    𝒬.Finite ∧ 𝒬.ncard ≤ ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) ^ (n + 1) ^ 2 ∧
      ∀ q ∈ 𝒬, HasBoundedThetaRelations K ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] δ) q

def CMAndModularLevelBounds : Prop :=
  ∀ (A B n e D : ℕ) (K : IntermediateField ℚ ℂ) (q : Ideal (MvPolynomial (Fin n) ℂ)), 1 ≤ A → CyclicIsogenyBounds.UniformHeightInequality A B → FinitelyGeneratedOfDegree2 D K →
    1 ≤ e → q.IsPrime → HasBoundedThetaRelations K e q → (∀ i c, IsCM2 c → (∀ x ∈ complexZeroLocus q, x i = c) → HasBoundedCMDisc ((2 * A * D * e) ^ ackermannBound2 B : ℕ) c) ∧
      ∀ (i k : Fin n) (N : ℕ), (∃ x ∈ complexZeroLocus q, ¬ IsCM2 (x i)) → (∀ x ∈ complexZeroLocus q, IsModularRelated N (x i) (x k)) →
        N ≤ (2 * A * D * e) ^ ackermannBound2 B

def iteratedBound3 (ν : ℕ → ℕ) (A B D n δ : ℕ) : ℕ := (4 * A * D * ν (δ ^ ex n ^ (n + 1))) ^ (ackermannBound2 B * 2 ^ (n + 10))

def EffectiveOptimalSubvarietyBound : Prop :=
  ∀ (A B : ℕ) (ν : ℕ → ℕ) (n δ D : ℕ) (K : IntermediateField ℚ ℂ) (p : Ideal (MvPolynomial (Fin n) ℂ)), Assumptions A B ν n →
    FinitelyGeneratedOfDegree2 D K → n ≤ δ → 2 ≤ δ → IsCutOutByThetaEquations K δ p → FewOptimal2 K ((iteratedBound3 ν A B D n)^[n + 2] δ) p

structure PreliminaryHeightHypotheses : Prop where
  rel : BoundedSeminormKernelGenerators
  lift : AnalyticLiftStatement
  hDecompose2 : BoundedSeminormKernelGenerators → AnalyticLiftStatement → BoundedGenericLift2
  jets : DerivationFromBoundedRelations
  emb : DerivationFromBoundedRelations → boundedSectionSpan
  hCompose2 : DerivationFromBoundedRelations → BoundedGenericLift2 → BoundedDifferentialLift
  binomialMatrix : AnalyticRelationPropagation
  rat : AnalyticRelationPropagation → RationalImageAndCanonicalHeightBound
  log : boundedSectionSpan → ExistsFrobFrameOperator → LogarithmExistence
  phi : ExistsFrobFrameOperator
  wz : BoundedDifferentialLift → RationalImageAndCanonicalHeightBound → LogarithmExistence → ExistsFrobFrameOperator → boundedThetaComparisonData
  interp : boundedThetaComparisonData → ExistsFrobFrameOperator → EffectiveDomainAndChartBounds
  fork : BoundedSeminormKernelGenerators → AnalyticLiftStatement → BoundedPrimeDecomposition
  constantLift : PfaffianCounting.ThetaAlgebraicityFromTorsion → PfaffianCounting.GramDeterminantAndGenerationBounds → PfaffianCountingBound
  low : PfaffianCounting.ThetaAlgebraicityFromTorsion → PfaffianCounting.LargeSubsetVanishingRelations → BoundedPrimeDecomposition → DuplicationModelHeightLowerBound
  left_independent_input_proof : PfaffianCounting.ThetaAlgebraicityFromTorsion → PfaffianCountingBound → DuplicationModelHeightLowerBound → existsCountingInput
  scale2 : PfaffianCounting.ThetaAlgebraicityFromTorsion → EffectiveZilberPink.K.hProj4 → existsCountingInput → auxiliaryStatement2
  fin : ThetaTorsionAndClosedSubgroupBounds
  acc : boundedSectionSpan → RationalImageAndCanonicalHeightBound → ExistsFrobFrameOperator → ThetaTorsionAndClosedSubgroupBounds → ModularDataFromAccumulation
  k2 : IsogenyEntryBound → CMHeightBounds → OperatorAnticommutators
  hPowEq19 : OperatorAnticommutators → ModularDataFromAccumulation → boundedThetaComparisonData → ExistsFrobFrameOperator → Core True
  k1_2 : Core True → Core False
  weight_one : Core False → ModularRelationFromDefectDrop
  tree : BoundedPrimeDecomposition → PrimeFamilyBoundFromSeparators
  cmBounds : CMHeightBounds → CMAndModularLevelBounds
  top : PrimeFamilyBoundFromSeparators → ModularRelationFromDefectDrop → ExistsFrobFrameOperator → CMAndModularLevelBounds → EffectiveOptimalSubvarietyBound
  num : auxiliaryStatement2 → EffectiveOptimalSubvarietyBound → effectiveOptimalLociBound

theorem cases_of_input_bound (l : PreliminaryHeightHypotheses) : EffectiveDomainAndChartBounds ∧ (PfaffianCounting.ThetaAlgebraicityFromTorsion → PfaffianCounting.GramDeterminantAndGenerationBounds → PfaffianCounting.LargeSubsetVanishingRelations → EffectiveZilberPink.K.hProj4 → IsogenyEntryBound → CMHeightBounds → auxiliaryStatement2 ∧ effectiveOptimalLociBound) :=
  have e := l.emb l.jets
  have r := l.rat l.binomialMatrix
  have w := l.wz (l.hCompose2 l.jets (l.hDecompose2 l.rel l.lift)) r (l.log e l.phi) l.phi
  have f := l.fork l.rel l.lift
  ⟨l.interp w l.phi, fun al hAl hy hSpec h7 lo =>
    have p := l.scale2 al hSpec (l.left_independent_input_proof al (l.constantLift al hAl) (l.low al hy f))
    ⟨p, l.num p (l.top (l.tree f) (l.weight_one (l.k1_2 (l.hPowEq19 (l.k2 h7 lo) (l.acc e r l.phi l.fin) w l.phi))) l.phi (l.cmBounds lo))⟩⟩

end

end EffectiveModularRelations
