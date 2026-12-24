/- Reading edition
Defines parameterized polynomial zero sets and formulates effective specialization, field
generation, height, and covering conditions leading to uniform point bounds.
-/

import P.UniformPoints.I.ImportedIrreducibleCoverImplication
import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.UniformPoints.L.LieDomainReductionStatements
import P.UniformPoints.A.AckermannPointBoundStatements

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.Y
open MvPolynomial IntermediateField Set GT Module NumberField
open UniformBounds2 (ForAllAlgClosedCharZero ForAllFieldExtensions ForAllBaseChangeEmbeddings PrimeDefects FinitelyGeneratedExtension GridBoundary FinitenessOverClosure)
open UniformBounds2.GeneralPosition2 (CutOutInWeight2 points2)
open UniformPoints2.W (ackIterate)
open UniformPoints2.S (lastGeneratorDegree ratioOfLinearForms)
open ImportedFramework (productCoeff BoundedDefectTuple FrameworkConditions U)
open BoundContext (defectIdeal)
open Fintype (card)
open Coordinates4 (Qbar Irred2)
def HasUniformBound (k d : ℕ) (p : ℕ → ℕ → Prop) : Prop := ∃ C : ℕ → ℕ, (∀ s, C s ≤ ackIterate k (100 ^ d) s) ∧ ∀ s, p s (C s)
section
variable {K ι ν : Type} [Field K] [Algebra Qbar K]
def parameterFiber (T : Set (MvPolynomial (ι ⊕ ν) Qbar)) (κ : ι → K) : Set (ν → K) := {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}
def BoundedAlgebraicOver (n : ℕ) (x : ι → K) (a : K) : Prop := ∃ P : MvPolynomial (Option ι) Qbar, productCoeff n P ∧ aeval (·.elim a x) P = 0 ∧ ∃ a' : K, aeval (·.elim a' x) P ≠ 0
end
def ForBoundedPolynomialFamilies (s : ℕ) (p : ∀ (K ι : Type) [Field K] [Algebra Qbar K] [Fintype ι] (N : ℕ), Set (MvPolynomial (ι ⊕ Fin N) Qbar) → (ι → K) → Prop) : Prop :=
  ∀ (K ι : Type) [Field K] [Algebra Qbar K] [IsAlgClosed K] [Uncountable K] [Fintype ι] N T κ, card ι + N ≤ s → (∀ A ∈ T, productCoeff s A) → p K ι N T κ
def ExceptionalOrBoundedHeight : Prop := HasUniformBound 19 1 fun g C => ∀ (K : Type) [Field K] [CharZero K], ∀ M ≤ g, ∀ n (x : Fin M → K) (T : Fin n → Fin M), adjoin ℚ (range x) = ⊤ → IsTranscendenceBasis ℚ (x ∘ T) →
  (∀ b, EffectiveAlgebra.Vojta.AlgOfSize2 g (x ∘ T) (x b)) → GeneralType2 ℚ K → ∀ (F : Type) [Field F] [NumberField F] (y : Fin M → F), finrank ℚ F ≤ g → (discr F).natAbs ≤ g → defectIdeal ℚ x ≤ defectIdeal ℚ y →
    EffectiveAlgebra.Vojta.Exceptional2 C (y ∘ T) ∨ ∀ i, Height.logHeight₁ (y i) ≤ C
def LatticeModel : Prop := HasUniformBound 19 2 fun g C => ∀ (K σ : Type) [Field K] [Algebra Qbar K] [Fintype σ] (w : σ → K), BoundedDefectTuple g w → GeneralType2 Qbar (adjoin Qbar (range w)) → adjoin Qbar (range w) ≠ ⊥ →
  ∃ P ∉ defectIdeal Qbar w, productCoeff C P ∧ ∀ y : σ → Qbar, (∀ i, y i ∈ BoundConditions.exceptionalField g) → defectIdeal Qbar w ≤ defectIdeal Qbar y → eval y P = 0
def heightNoetherNormalization : Prop := ∀ (K ι : Type) [Field K] [Algebra Qbar K] [IsAlgClosed K] [Uncountable K] [Fintype ι] (G : ℕ → ℕ), Monotone G → (∀ n, n ≤ G n) → ∀ t : ι → K,
  ∃ n ≤ (U 30 ∘ G)^[card ι + 1] (card ι), ∃ ξ : ι → K, BoundedDefectTuple n ξ ∧ FrameworkConditions (G n) (defectIdeal Qbar ξ) t
def GeneralTypeFromSpecialization : Prop := PrimeDefects fun k F L _ _ _ _ _ _ => ∀ (F' L' π σ : Type) [Field F'] [Field L'] [Algebra k F'] [Algebra F' L'] [Fintype π] [Fintype σ] (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (η : π → F) (p : π → F') (w : Option σ → L) (w' : Option σ → L'), adjoin k (range η) = ⊤ → adjoin k (range p) = ⊤ → defectIdeal k η ≤ defectIdeal k p → adjoin F (range w) = ⊤ → adjoin F' (range w') = ⊤ →
    AlgebraicIndependent F (w ∘ some) → AlgebraicIndependent F' (w' ∘ some) → aeval w (map (aeval η).toRingHom R) = 0 → aeval w' (map (aeval p).toRingHom R) = 0 →
      map (aeval p).toRingHom R ≠ 0 → R.degreeOf none ≤ lastGeneratorDegree F' w' → GeneralType2 F' L' → GeneralType2 F L
def DominanceTransferToParameters : Prop := CertificateWiring.generalTypeRatiosGenerate → HasUniformBound 7 3 fun s C => ForBoundedPolynomialFamilies s fun K ι _ _ _ _ T κ => ∀ η : ι → K, BoundedDefectTuple s η → FrameworkConditions C (defectIdeal Qbar η) κ → (∃ e, UniformBounds2.GeneralPosition2.Dominates2 e (parameterFiber T κ)) → ∃ e, UniformBounds2.GeneralPosition2.Dominates2 e (parameterFiber T η)
def ConstancyOfGeneralTypeSubfields : Prop := ForAllAlgClosedCharZero fun k _ => ∀ (L π ρ σ : Type) [Field L] [Algebra k L] [Fintype π] [Fintype ρ] [Fintype σ] (β : ρ → L) (i : Option (Option σ) → ρ → π) (R : MvPolynomial (Option σ) (MvPolynomial π k))
  (Z : Set (π → k)), let w := fun p : π → k => ratioOfLinearForms β fun o l => p (i o l)
  let G := {p ∈ Z | ∑ l, p (i none l) • β l ≠ 0 ∧ map (eval p) R ≠ 0 ∧ AlgebraicIndependent k (w p ∘ some) ∧ R.degreeOf none ≤ lastGeneratorDegree k (w p)}
  FinitelyGeneratedExtension k L → Irred2 univ Z → (∀ p ∈ Z, ∑ l, p (i none l) • β l ≠ 0 → aeval (w p) (map (eval p) R) = 0) → ∀ p ∈ G, ∀ p' ∈ G, GeneralType2 k (adjoin k (range (w p))) → adjoin k (range (w p)) = adjoin k (range (w p'))
def MinimalPrimeBoundedPoints : Prop := HasUniformBound 7 3 fun s C => ∀ (K ι π : Type) [Field K] [Algebra Qbar K] [IsAlgClosed K] [Uncountable K] [Fintype ι] [Fintype π] (S : Set (ι ⊕ π → K)) (κ : ι → K), card ι + card π ≤ s → ImportedFramework.sectionDefect s S →
  ∀ q ∈ (vanishingIdeal K {p | Sum.elim κ p ∈ S}).minimalPrimes, ∃ p, Sum.elim κ p ∈ S ∧ q ≤ defectIdeal K p ∧ ∀ l, BoundedAlgebraicOver C κ (p l)
def BoundedSubfieldGenerators : Prop := CertificateWiring.generalTypeRatiosGenerate → HasUniformBound 7 4 fun s C => ForBoundedPolynomialFamilies s fun K _ _ _ _ N T κ => ∀ (L : Type) [Field L] [Algebra K L] (ξ : Fin N → L), (∀ P, aeval ξ P = 0 ↔ ∀ x ∈ parameterFiber T κ, eval x P = 0) →
  ∀ W ≤ adjoin K (range ξ), GeneralType2 K W → ∃ (a : Option (Fin (N + 1)) → MvPolynomial (Fin N) K), (∀ o, (a o).totalDegree ≤ C ∧ ∀ α, BoundedAlgebraicOver C κ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
    W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none))
def BoundedGeneralTypePresentation : Prop := HasUniformBound 7 2 fun s C => PrimeDefects fun k Ω R _ _ _ _ _ _ => ∀ (F L κ μ : Type) [Field F] [Field L] [Algebra Ω F] [Algebra F L] [Algebra Ω L] [Algebra k L] [IsScalarTower Ω F L] [IsScalarTower k Ω L]
  [Fintype κ] [Fintype μ] (j : R →ₐ[Ω] L) q (t : Fin q → Ω) (y : κ → R) (ω : F) (w : μ → L) (e : μ → Ω), let z := Sum.elim (algebraMap Ω R ∘ t) y
  IsAlgClosed F → Algebra.IsAlgebraic Ω F → FinitenessOverClosure Ω R → GridBoundary F j → IsTranscendenceBasis k t → adjoin k (range e) = ⊤ → V.BoundedAlgebraicPresentation k s z → card μ ≤ s →
    (∀ i, w i ∈ adjoin Ω (insert (algebraMap F L ω) (range j))) → (∀ a ∈ insert (algebraMap F L ω) (range w ∪ range (algebraMap Ω L ∘ e)), ∃ P ≠ (0 : MvPolynomial (Option (Fin q ⊕ κ)) k),
      P.totalDegree ≤ s ∧ aeval (·.elim a (j ∘ z)) P = 0) → GeneralType2 F (adjoin F (range w)) → adjoin F (range w) ≠ ⊥ →
      ∃ (E : IntermediateField Ω R) (d : ℕ) (u : Fin d → E) (θ : E) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k), let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) (u ·)))
        0 < d ∧ GeneralType2 Ω E ∧ IsTranscendenceBasis Ω u ∧ (adjoin k (range x) : Set R) = E ∧ P ≠ 0 ∧ aeval x P = 0 ∧ q + d + P.totalDegree ≤ C
def GeneralTypeSubfieldOfFiberPower : Prop := CertificateWiring.generalTypeRatiosGenerate → generalTypeSubfieldInPowers → HasUniformBound 8 1 fun s C => ForBoundedPolynomialFamilies s fun K _ _ _ _ N T η => BoundedDefectTuple s η → (∃ e, UniformBounds2.GeneralPosition2.Dominates2 e (parameterFiber T η)) → ∃ n ≤ C, ∃ ξ : Fin n × Fin N → K,
  (∀ i, (fun l => ξ (i, l)) ∈ parameterFiber T η) ∧ (∀ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ parameterFiber T η) → defectIdeal Qbar (Sum.elim η ξ) ≤ defectIdeal Qbar (Sum.elim η x)) ∧
    ∃ W ≤ adjoin Qbar (range (Sum.elim η ξ)), W ≠ ⊥ ∧ GeneralType2 Qbar W
def PolynomialObstructionOnFiberPower : Prop := CertificateWiring.generalTypeRatiosGenerate → generalTypeSubfieldInPowers → HasUniformBound 19 3 fun s C => ForBoundedPolynomialFamilies s fun K ι _ _ _ N T η => BoundedDefectTuple s η → (∃ e, UniformBounds2.GeneralPosition2.Dominates2 e (parameterFiber T η)) → ∃ n ≤ C, ∃ P : MvPolynomial (ι ⊕ Fin n × Fin N) Qbar, productCoeff C P ∧
  (∃ x : Fin n × Fin N → K, (∀ i, (fun l => x (i, l)) ∈ parameterFiber T η) ∧ aeval (Sum.elim η x) P ≠ 0) ∧ ∀ (κ : ι → ℚ) (x : Fin n × Fin N → ℚ), defectIdeal Qbar η ≤ defectIdeal Qbar (fun i => (κ i : Qbar)) →
    (∀ i, (fun l => (x (i, l) : Qbar)) ∈ parameterFiber T fun i => (κ i : Qbar)) → eval (fun o => ((Sum.elim κ x o : ℚ) : Qbar)) P = 0
def UniformOverIndependentParameters (k d : ℕ) (p : ∀ {k : Type} [Field k] {N : ℕ}, ℕ → ℕ → Set k → Set (Fin N → k) → Prop) : Prop := HasUniformBound k d fun s C => ∀ (k : Type) [Field k] [IsAlgClosed k] [CharZero k], ∀ N ≤ s, ∀ t : Set k,
  AlgebraicIndepOn ℚ id t → ∀ X : Set (Fin N → k), p s C (adjoin ℚ t) X
def UniformBoxBoundFromDominance : Prop := CertificateWiring.generalTypeRatiosGenerate → generalTypeSubfieldInPowers → UniformOverIndependentParameters 20 1 fun s C Ω X => (∃ T : Set (MvPolynomial _ _), (∀ A ∈ T, A.totalDegree ≤ s ∧ ∀ α, A.coeff α ∈ Ω) ∧ X = {x | ∀ A ∈ T, eval x A = 0}) →
  (∃ e, UniformBounds2.GeneralPosition2.Dominates2 e X) → PointsInBoundedHypersurface C Ω X
def ComponentAndLinearImageBounds : Prop := HasUniformBound 7 3 fun s C => ForAllAlgClosedCharZero fun k _ => ∀ N ≤ s, ∀ X : Set (Fin N → k), CutOutInWeight2 s X → (∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ ⋃₀ 𝒵 = X ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ CutOutInWeight2 C Z) ∧
  ∀ M ≤ s, ∀ f : (Fin N → k) →ₗ[k] Fin M → k, CutOutInWeight2 C {y | ∀ P, (∀ x ∈ X, eval (f x) P = 0) → eval y P = 0}
def BoundedNondominatingIrreducibleCover : Prop := CertificateWiring.generalTypeRatiosGenerate → generalTypeSubfieldInPowers → UniformOverIndependentParameters 21 1 fun s C Ω X => CutOutInWeight2 s X → ∃ 𝒵 : Set (Set _), 𝒵.encard ≤ C ∧ points2 Ω X ⊆ ⋃₀ 𝒵 ∧ ∀ Z ∈ 𝒵, Irred2 X Z ∧ CutOutInWeight2 C Z ∧ ∀ e, ¬ UniformBounds2.GeneralPosition2.Dominates2 e Z
def PointBoundsFromFieldInputs : Prop := CertificateWiring.generalTypeRatiosGenerate → generalTypeSubfieldInPowers → PointBounds2.Uniform3 ∧ PointBounds2.Lang2 ∧ PointBounds2.Count2
end UniformPoints2.Y
