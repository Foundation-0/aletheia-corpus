/- Reading edition
Defines characteristic covering sets, height and conductor conditions, valuation
compatibility, inertia, shifted polynomials, and the Prop-level statements bounding
heights and prime sums in the Galois-theoretic reduction.
-/

import P.Siegel.D.DyadicThetaDependenceHypotheses
import P.Siegel.A.AlgebraicHeightBoundHypotheses
import P.Siegel.T.ThetaFunctionalEquationAxioms
import P.Siegel.S.SiegelChainAndBlockDefinitions
import P.Siegel.R.ReductionAndMetricComparisonStatements
import P.Siegel.Z.ZilberPinkFromThetaAndCountingInputs
import P.Siegel.T.ThetaUniformizationAssembly
set_option autoImplicit false
noncomputable section
namespace Siegel2.uniformHeightOrSubspace
open Matrix Complex
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.ThetaAndLieBounds (ComplexSubfield Support2 HasIntegralHeightBound)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g M m : ℕ}

def SchemeClass (a : AuxVar2 g) (c : LayeredIndex g M) : Prop := ∀ i, (2 * M : ℤ) ∣ 4 * ((c i : ℕ) : ℤ) - M * a i
def IsCharacteristicCover (T : Finset (LayeredIndex g M)) : Prop := T.card = 4 ^ g ∧ ∀ a : AuxVar2 g, ∃ c ∈ T, SchemeClass a c
def kernelLevelBound (g M : ℕ) : Prop := ∃ c : ℕ, ∀ (τ : CoordinateFamily g) k η, Support2 M k τ → HasIntegralHeightBound M k τ η →
  ∃ N, ThetaAndLieBounds.KernelTestBounds τ N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def logT (g M : ℕ) : Prop :=
  16 ∣ M ∧ (∃ 𝒯, GradingRep g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ IsCharacteristicCover T) ∧ NormalizedThetaGaloisAtLevel g M ∧ kernelLevelBound g M
structure BoundedIndexData (g M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : LayeredIndex g M → Fin m)
abbrev IsPrimrecBoundedIndex (g M : ℕ) := (Finset (LayeredIndex g M) × LayeredIndex g M) ⊕ (Finset (LayeredIndex g M) × (LayeredIndex g M → ℕ) × LayeredIndex g M)
def Is {F : Type} [CommRing F] (I : BoundedIndexData g M m) (X : ℕ) (ξ : Fin m → F) : IsPrimrecBoundedIndex g M → Prop
  | .inl (T, c₁) => IsCharacteristicCover T ∧ ξ I.χ * ∏ c ∈ T, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ T, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => c₁ ∉ Z ∧ 0 < a c₁ ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u c₁) ∧ (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧
      (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a c₁ = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ T, IsCharacteristicCover T ∧ Disjoint T Z) ∧ ∃ b : AuxVar2 g, ∀ c, SchemeClass b c → c ∈ Z ∨ 0 < a c
def FieldInequalityAt (I : BoundedIndexData g M m) (c₀ : LayeredIndex g M) (τ τ' : CoordinateFamily g) (ξ : Fin m → ℂ) : Prop :=
  τ ∈ siegelProof g ∧ τ' ∈ siegelProof g ∧ thetaConstantAtLevel M τ c₀ ≠ 0 ∧ thetaConstantAtLevel M τ' c₀ ≠ 0 ∧ ξ I.ζ = ex (1 / (8 * M ^ 2)) ∧
    ∀ c, ξ (I.u c) = valueRatio M c₀ τ c ∧ ξ (I.u' c) = valueRatio M c₀ τ' c
def modular_uniform_below_budget (l : ℕ) (c₀ : LayeredIndex g M) (τ : CoordinateFamily g) (a : AuxVar2 g) : ℂ := hShiftIndep2 (2 * l) τ a / thetaConstantAtLevel M τ c₀
def BoundedEntries (N : ℕ) (a : MatrixFamily g ℤ) : Prop := CongruentMod N a 1 ∨ CongruentMod N a (-1)

section
variable {F : Type} [Field F] (l : ℕ) (v v' : TensorMatrix g ℤ) (ω z : F) (U U' : AuxVar2 g → F) (O : ValuationSubring F)
def IsTranslationBound (a : MatrixFamily g ℤ) : Prop := ∃ k : ℕ, ∀ x, O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def liftExists4 : Prop := ∃ γ : SubFamily g, BoundedEntries 32 γ.1 ∧ IsTranslationBound ω U U' O γ.1
def eventuallyDivisible (N : MatrixFamily g ℤ) : Prop := placeDividesInt l (Nᵀ * J (Fin g) ℤ + J (Fin g) ℤ * N) ∧ placeDividesInt l (adTensor N * v - v * adTensor N)
def BoxRow (a η : AuxVar2 g) (D k : ℕ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * l : ℤ) • η)) ^ D = O.valuation z ^ k
def IsLevelCongruent (N : MatrixFamily g ℤ) (s : ℤ) (a : AuxVar2 g) (D k : ℕ) : Prop :=
  ∃ b t : ℤ, ¬ (l : ℤ) ∣ t ∧ t * (s * l ^ 2 * k - D * toFamily2 (N *ᵥ a) a) = D * l * b
def SubmoduleModel : IsPrimrecBoundedIndex g M → Prop
  | .inl _ => ∃ γ : SubFamily g, BoundedEntries 32 γ.1 ∧ IsTranslationBound ω U U' O γ.1 ∧ placeDividesInt l (adjointKron γ * v - v' * adjointKron γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ eventuallyDivisible l v N ∧ ∀ a, ∃ η D k, BoxRow l z U O a η D k ∧ IsLevelCongruent l N s a D k
def relMatrix : IsPrimrecBoundedIndex g M → Prop
  | .inl _ => ∀ γ : SubFamily g, BoundedEntries 32 γ.1 → IsTranslationBound ω U U' O γ.1 → placeDividesInt l (adjointKron γ * v - v' * adjointKron γ)
  | .inr _ => ∃ N s, ¬ (l : ℤ) ∣ s ∧ eventuallyDivisible l v N ∧ ∀ a η D k, BoxRow l z U O a η D k → IsLevelCongruent l N s a D k
end
def IsInertiaOnAlgebraic (O : ValuationSubring ℂ) (σ : ℂ ≃+* ℂ) : Prop :=
  ∀ a, IsAlgebraic ℚ a → a ∈ O → O.valuation (σ a - a) < 1

section
variable {n : ℕ} {L : Type} [Field L] [CharZero L]
structure GeneralPosition2 (g : ℕ) (L : Type) [Field L] where
  ζ : ℤ → L
  (U U' : AuxVar2 g → L)
  j : L →+* ℂ
  (τ τ' : CoordinateFamily g)
structure GeneralPosition2.withinBounds (G : GeneralPosition2 g L) (I : BoundedIndexData g M m) (c₀ : LayeredIndex g M) (l : ℕ) (ξ : Fin m → L) : Prop where
  loc : FieldInequalityAt I c₀ G.τ G.τ' fun i => G.j (ξ i)
  root : ∀ k, G.j (G.ζ k) = intToComplex (2 * l) k
  sys : ∀ a, G.j (G.U a) = modular_uniform_below_budget l c₀ G.τ a ∧ G.j (G.U' a) = modular_uniform_below_budget l c₀ G.τ' a
def GeneralPosition2.IsSpecialization3 (G : GeneralPosition2 g L) (c₀ : LayeredIndex g M) (l : ℕ) (φ : L → ℂ) (τ τ' : CoordinateFamily g) : Prop :=
  (∀ k, φ (G.ζ k) = intToComplex (2 * l) k) ∧ ∀ a, φ (G.U a) = modular_uniform_below_budget l c₀ τ a ∧ φ (G.U' a) = modular_uniform_below_budget l c₀ τ' a
def GeneralPosition2.K (G : GeneralPosition2 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L) : IntermediateField (baseKernel T) L :=
  IntermediateField.adjoin (baseKernel T) (Set.range ξ ∪ Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
def upper_companion {K : Type} [Field K] [Algebra K L] (E : IntermediateField K L) (σ : L ≃ₐ[K] L) : E →ₐ[K] L :=
  σ.toAlgHom.comp E.val
def bracket2 {K : Type} [Field K] [Algebra K L] (O : ValuationSubring L) (σ : L ≃ₐ[K] L) : ValuationSubring L :=
  O.comap (σ : L →+* L)
def IsValuationCompatible (T : Fin (n + 1) → L) (E : IntermediateField (baseKernel T) L) (ev : integralClosureSubring T →+* ℂ) (w : ValuationSubring ℂ)
    (O : ValuationSubring L) : Prop :=
  ∀ a ∈ integralHull T, a ∈ E → O.valuation a < 1 → w.valuation (val ev a) < 1
structure GaussianFiltrationData (I : BoundedIndexData g M m) (c₀ : LayeredIndex g M) (t : IsPrimrecBoundedIndex g M) (τ τ' : CoordinateFamily g) (S : Fin m → ℂ) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : integralClosureSubring T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ImportedModel S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, FrobeniusProjectiveFiltration.HasPermutationExpansion Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  loc : FieldInequalityAt I c₀ τ τ' S
  ty : Is I X ξ t
def netParams (w : Fin (n + 1) → ℂ) : Option (Fin n) → ℂ := fun o => w ((finSuccEquiv n).symm o)
def shiftedRenamedPoly (J : MvPolynomial (Fin (n + 1)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  MvPolynomial.rename (finSuccEquiv n) (MvPolynomial.X 0 * J)
abbrev baseMultiplicity (g n m : ℕ) := ParameterFiberPair (g + g) (Option (Fin n)) (Fin m)
def zilber_pink_main (q : StepFiber (g + g) (Fin m)) : CoordinateFamily g := sym (blockComponent3 false q.1)
def symTrueBlock (q : StepFiber (g + g) (Fin m)) : CoordinateFamily g := sym (blockComponent3 true q.1)
structure RestrictsWithDiagonal (I : BoundedIndexData g M m) (c₀ : LayeredIndex g M) (T : Fin (n + 1) → L) (ξ : Fin m → L) (Y : ℕ)
    (J : MvPolynomial (Fin (n + 1)) ℤ) (S : Set (baseMultiplicity g n m)) (Γ : Subgroup (SubFamily (g + g)))
    (ρ : Bool → Γ →* SubFamily g) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  size : IsHeightBounded3 Y (shiftedRenamedPoly J)
  deg : J.totalDegree ≤ Y
  cast_val_of_dvd : IsEquivariantSheetCover (complexify2 (shiftedRenamedPoly J)) S Γ
  hs : ∀ p ∈ S, p.2.1 ∈ AnalyticUniformization.heightSubmodule (g + g)
  stab : ∀ γ : Γ, ∀ p ∈ S, zilber_pink_main (AnalyticUniformization.actFiber γ.1 p.2) = act2 (ρ false γ).1 (zilber_pink_main p.2) ∧
    symTrueBlock (AnalyticUniformization.actFiber γ.1 p.2) = act2 (ρ true γ).1 (symTrueBlock p.2)
  conn : IsConnected S
  matrixBlock : IsBlockDiagonalFamily S Γ ρ
  four : ∀ γ ∈ Γ, CongruentMod 4 γ.1 1
  st : ∀ j γ, ρ j γ ∈ diagonal_equalizer_stable g M ∧ CongruentMod 4 (ρ j γ).1 1
  bound7 : IsFiniteUpToGroup Y S Γ
  periodPoints2 : ∀ p ∈ S, FieldInequalityAt I c₀ (zilber_pink_main p.2) (symTrueBlock p.2) p.2.2 ∧ ∃ φ : integralClosureSubring T →+* ℂ,
    p.1 = netParams (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : L ≃ₐ[baseKernel T] L) i, σ (ξ i) ≠ ξ i → ∃ b ∈ integralClosureSubring T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * intPolyEval T J) ^ k
end

def FrobeniusCharacterization : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ 𝒯, GradingRep g M 𝒯 ∧ ∀ T, T ∈ 𝒯 ↔ IsCharacteristicCover T
def ThetaRatioHeightBound : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => ∃ A B : ℕ, ∀ (τ : CoordinateFamily g) (k : ComplexSubfield) [NumberField k] (c₀ : LayeredIndex g M) (y : LayeredIndex g M → k),
  Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = valueRatio M c₀ τ c) →
    Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|)
def PrimeSumHeightBound2 : Prop := ∀ g M, logT g M → ∃ c : ℕ, ∀ (τ : CoordinateFamily g) (k : ComplexSubfield) [NumberField k] (c₀ : LayeredIndex g M) (y : LayeredIndex g M → k)
  (𝔥 : Lie g) (N A P : ℕ) (𝒬 : Finset ℕ), Support2 M k τ → thetaConstantAtLevel M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = valueRatio M c₀ τ c) →
  IsSubalgebraAdmissible 𝔥 τ → PrimePowerOrbitLocalSpec (𝔥 : Set (MatrixFamily g ℚ)) N → 2 ≤ P → 0 < A → A ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ ¬ p ∣ M ∧ ∃ O σ, O.valuation (p : ℂ) < 1 ∧ IsInertiaOnAlgebraic O σ ∧ ∃ c, σ (y c) ≠ y c) →
  Small2 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight y / A + P ^ c
def SchemeClassFromZeroBound : Prop := ∀ g M m, logT g M → ∃ c : ℕ, ∀ (I : BoundedIndexData g M m) (c₀ : LayeredIndex g M) (t : IsPrimrecBoundedIndex g M) (τ τ' : CoordinateFamily g)
  (k : ComplexSubfield) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : TensorMatrix g ℤ) (v' : ℕ → TensorMatrix g ℤ) (𝒬 : Finset ℕ),
  FieldInequalityAt I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N v → 2 ≤ P →
  Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
  (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
    w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
      l ≠ p → relMatrix l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (modular_uniform_below_budget l c₀ τ) (modular_uniform_below_budget l c₀ τ') O t) →
  Small2 τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / P + P ^ c
def CanonicalHeights2 : Prop := ∀ g M m n, logT g M → ∃ c : ℕ, ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
  (I : BoundedIndexData g M m) c₀ t τ τ' S X Z (T : Fin (n + 1) → L) ξ ev N (𝔥 : Lie g) N₀ v (K : ℕ),
  GaussianFiltrationData I c₀ t τ τ' S X Z T ξ ev N → X ^ c ≤ Z → IsSubalgebraAdmissible 𝔥 τ → IsCellProjection 𝔥 N₀ v → N₀ ≤ 2 ^ X →
  Small2 τ (X ^ c) ∨ ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (levelPowerOperator : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧
    0 < levelPowerOperator ∧ levelPowerOperator ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → X ^ c < l →
    ∃ (G : GeneralPosition2 g L) (altEval : integralClosureSubring T →+* ℂ) (O : ValuationSubring L), GaussianFiltrationData I c₀ t τ τ' S X Z T ξ altEval N ∧
      G.withinBounds I c₀ l ξ ∧ G.IsSpecialization3 c₀ l (val altEval) τ τ' ∧ SeparatedByPoints T (G.K T ξ) (T 0 * MvPolynomial.aeval T J) ∧
      FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O ∧
      (t.isLeft → ∀ σ : L ≃ₐ[baseKernel T] L, O.valuation (σ (ξ I.z)) < 1 → liftExists4 (ξ I.ζ) G.U G.U' (bracket2 O σ)) ∧
      ∀ v', ∃ B : Finset (G.K T ξ →ₐ[baseKernel T] L), B.card * K ≤ c * Module.finrank (baseKernel T) (G.K T ξ) ∧ IsSaturated2 O B ∧
        ∀ σ : L ≃ₐ[baseKernel T] L, O.valuation (σ (ξ I.z)) < 1 →
          SubmoduleModel l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (bracket2 O σ) t → upper_companion (G.K T ξ) σ ∈ B
end Siegel2.uniformHeightOrSubspace
