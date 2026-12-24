/- Reading edition
States the theta-value axioms, Galois and modular transformation rules, congruence
rigidity, field integrality and separation, and specialization properties, then chains
them into assembly implications toward uniform level and place-count conclusions.
-/

import P.Siegel.R.RamificationHeightStatements
import P.MixedShimura.M.MonodromyAndPlaceCountingInputs

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2 diagonalEqualizer HasPermutationExpansion)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 signMatrix basisThreePointLimit intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSmallRationalPoint IsSpanQuotient upper_companion StructuralData IsShortProduct IsValuationCompatible isAlgebraicAlongCurve hasExpAsymptotic IsAdaptedPoint)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

structure ThetaValueAxioms {F : Type} [CommRing F] (h : ℤ) (ζ : ℤ → F) (u : AuxVar2 (g + r) → F) : Prop where
  pure : Siegel2.uniformHeightOrSubspace.Scheme2 h ζ fun a => u (toGeometricPoint3 a)
  even : ∀ a, u (-a) = u a
  remaining_condition : ∀ a n, u (a + (2 * h) • toGeometricPoint3 n) = ζ (4 * h ^ 2 * signMatrix n + 2 * h * toFamily2 (toGeometricPoint3 n) a) * u a
  low : ∀ a j, u (a + low ℤ g j) = ζ (toFamily2 (low ℤ g j) a) * u a
  exists_complex_compatible_form : ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 → 2 ^ g * (u a * u b * u c * u d) = ∑ e : SymplecticIndex g → Fin 2,
    ζ (2 * h * toFamily2 y (toGeometricPoint3 (basisThreePointLimit e))) * (u (a + y + h • toGeometricPoint3 (basisThreePointLimit e)) * u (b + y + h • toGeometricPoint3 (basisThreePointLimit e)) * u (c + y + h • toGeometricPoint3 (basisThreePointLimit e)) *
      u (d + y + h • toGeometricPoint3 (basisThreePointLimit e)))
  nz : ∀ a, ∃ e, u (a + h • toGeometricPoint3 e) ≠ 0
def ThetaTorsionAxiomsStatement : Prop := ∀ g r (h : ℕ), 0 < h → ∀ T ∈ siegelBlockMatrices g r, ThetaValueAxioms h (intToComplex h) fun a => rankStructure T fun i => (a i : ℚ) / (2 * h)
def adjointProjector (L : ℕ) (a : MatrixFamily (g + r) ℤ) : Prop := CongruentMod 32 (castBlock a) 1 ∧
  CongruentMod (32 * L ^ 2) (aᵀ * J (Fin (g + r)) ℤ * a) (J (Fin (g + r)) ℤ) ∧
  ∀ j, a (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 ∧ ∀ i, (16 : ℤ) ∣ a (e3 g r (.inl i)) (.inr (Fin.natAdd g j))
def TaggedIndex (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) (O : ValuationSubring ℂ) : Prop := (∀ c, F.embed2 (MixedShimura2.co M) (none, c₀) T c ∈ O) ∧
  ∃ U : Finset (PreservesUpper g r M), isCoveringSet U ∧ ∀ c ∈ U, O.valuation (F.embed2 (MixedShimura2.co M) (none, c₀) T c) = 1
def ThetaCongruenceRigidityStatement : Prop := ∀ g r M (L : ℕ) (c₀ : LayeredIndex g M), 64 ∣ M → Odd L → ∀ T ∈ siegelBlockMatrices g r, ∀ (κ : ℂ) (O : ValuationSubring ℂ)
  (a b : MatrixFamily (g + r) ℤ), O.valuation (M * L : ℂ) = 1 → O.valuation κ = 1 → TaggedIndex c₀ T O → adjointProjector L a → adjointProjector L b →
  (∀ x, BoundedWittIndex L x → O.valuation (hom_isSaturated_mono L c₀ T (a *ᵥ x) - κ * hom_isSaturated_mono L c₀ T (b *ᵥ x)) < 1) → CongruentMod L a b ∧
    ((∃ e : ℕ, κ ^ (M * L) ^ e = 1) → ∀ x, BoundedWittIndex L x → hom_isSaturated_mono L c₀ T (a *ᵥ x) = κ * hom_isSaturated_mono L c₀ T (b *ᵥ x))
def GaloisThetaActionStatement : Prop := ∀ g r M, Lw g M → ∀ (σ : ℂ ≃+* ℂ) (c₀ : LayeredIndex g M), ∀ T ∈ siegelBlockMatrices g r, ∀ T' ∈ siegelBlockMatrices g r,
  MixedShimura2.co M T (none, c₀) ≠ 0 → σ (Special2.seq2 M) = Special2.seq2 M → (∀ c, σ (F.embed2 (MixedShimura2.co M) (none, c₀) T c) = F.embed2 (MixedShimura2.co M) (none, c₀) T' c) →
  ∃ u, GaloisThetaTransport2 σ T T' u ∧ ∃ k : ℕ, ∀ L N : ℕ, 0 < N → 32 * L ^ 2 ∣ N → (σ (intToComplex (2 * L) 1) = intToComplex (2 * L) 1 → adjointProjector L (u N)) ∧
    ∀ a, σ (hom_isSaturated_mono L c₀ T a) = Special2.seq2 M ^ k * hom_isSaturated_mono L c₀ T' (u N *ᵥ a)
def ModularThetaTransformStatement : Prop := ∀ g r M, Lw g M → ∀ (c₀ : LayeredIndex g M) (γ : SubFamily (g + r)), γ ∈ degree_closure_realization g r M → CongruentMod 4 (castBlock γ.1) 1 → HasLocalProductExpansion M γ ∧
  (∀ L, adjointProjector L γ.1) ∧ ∃ k : ℕ, ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L →
    (∀ a, hom_isSaturated_mono L c₀ T a = Special2.seq2 M ^ k * hom_isSaturated_mono L c₀ (act2 γ.1 T) (γ.1 *ᵥ a)) ∧
    (CongruentMod (32 * L ^ 2 * M ^ 2) γ.1 1 → hom_isSaturated_mono L c₀ (act2 γ.1 T) = hom_isSaturated_mono L c₀ T)
def LocalPlaceRelationStatement : Prop := ∀ g r M m, Lw g M → ∀ (I : RefinementWitness g r M m) c₀ a T T' (S : Fin m → ℂ) C X 𝔲 (L : ℕ) (O : ValuationSubring ℂ) σ,
  FieldInequalityAt I c₀ T T' S → Is I C X S (.inl a) → (∀ i, IsAlgebraic ℚ (S i)) → depth4 𝔲 → Odd L → O.valuation (M * L : ℂ) = 1 →
  (∀ i, S i ∈ O) → IsInertiaOnAlgebraic O σ → (∀ c, σ (S (I.u c)) = S (I.u' c)) →
    relMatrix L (CaseMatrixCondition L 𝔲 T T' (.inl a)) (S I.ζ) (S I.z) (hom_isSaturated_mono L c₀ T) (hom_isSaturated_mono L c₀ T') O (.inl a : CaseIndex g r M)
def TameRamificationLevelStatement : Prop := ∀ g r M, Lw g M → ∀ (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y 𝔲 (l n a₁ : ℕ)
  (O : ValuationSubring ℂ) (z π : ℂ), specializationData4 M T k y → MixedShimura2.co M T (none, c₀) ≠ 0 → depth4 𝔲 → l.Prime → M + 2 * (g + r) < l →
  O.valuation (M * l : ℂ) = 1 → π ∈ k → π ≠ 0 → O.valuation π < 1 →
  (∀ x ∈ k, O.valuation x < 1 → O.valuation x ≤ O.valuation π) → O.valuation z = O.valuation π ^ a₁ → ¬ l ∣ a₁ →
  ∃ N, ∃ s : ℤ, IsCoprime s ((l ^ n : ℕ) : ℤ) ∧ eventuallyDivisible (l ^ n) N ∧ BoundedCoefficients (l ^ n) (beta2 𝔲 T) N ∧
    ∀ a η D j, valuationPowerRelation (l ^ n) z (hom_isSaturated_mono (l ^ n) c₀ T) O a η D j → IsLevelCongruent (l ^ n) N s a D j

section
variable {n : ℕ} {𝕃 : Type} [Field 𝕃] [CharZero 𝕃]
structure PairedEvaluationData (g r : ℕ) (𝕃 : Type) [Field 𝕃] where
  ζ : ℕ → ℤ → 𝕃
  (U U' : ℕ → AuxVar2 (g + r) → 𝕃)
  j : 𝕃 →+* ℂ
  (T T' : CoordinateFamily (g + r))
def PairedEvaluationData.IsSpecialization3 (G : PairedEvaluationData g r 𝕃) (c₀ : LayeredIndex g M) (w : 𝕃) (e L : ℕ) (φ : 𝕃 → ℂ) (T T' : CoordinateFamily (g + r)) : Prop :=
  (∀ k, φ (G.ζ L k) = intToComplex (2 * L) k) ∧ ∀ a, BoundedWittIndex L a →
    φ (w ^ e * G.U L a) = φ w ^ e * hom_isSaturated_mono L c₀ T a ∧ φ (w ^ e * G.U' L a) = φ w ^ e * hom_isSaturated_mono L c₀ T' a
def PairedEvaluationData.withinBounds (G : PairedEvaluationData g r 𝕃) (I : RefinementWitness g r M m) (c₀ : LayeredIndex g M) (ξ : Fin m → 𝕃) : Prop := FieldInequalityAt I c₀ G.T G.T' (fun i => G.j (ξ i)) ∧
  ∀ L, Odd L → (∀ k, G.j (G.ζ L k) = intToComplex (2 * L) k) ∧ ∀ a, G.j (G.U L a) = hom_isSaturated_mono L c₀ G.T a ∧ G.j (G.U' L a) = hom_isSaturated_mono L c₀ G.T' a
def PairedEvaluationData.K (G : PairedEvaluationData g r 𝕃) (L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) : IntermediateField (baseKernel T) 𝕃 :=
  IntermediateField.adjoin (baseKernel T) (Set.range ξ ∪ Set.range (G.ζ L) ∪ G.U L '' {a | BoundedWittIndex L a} ∪ G.U' L '' {a | BoundedWittIndex L a})
structure Datum2 (I : RefinementWitness g r M m) (C : ℕ) (t : CaseIndex g r M) (S : Fin m → ℂ) (X Z : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃)
    (ev : integralClosureSubring T →+* ℂ) (N : ℕ) : Prop where
  two : 2 ≤ X
  mod : ImportedModel S X Z T ξ ev N
  div : ∃ Q : MvPolynomial (Fin m) ℤ, HasPermutationExpansion Q X (2 ^ X) ∧ T 0 = ξ I.z * MvPolynomial.aeval ξ Q
  ty : Is I C X ξ t
  ne : S I.z ≠ 0
abbrev TM (g r n m : ℕ) := ParameterFiberPair (augmentedCoordinates g r) (Option (Fin n)) (Fin m)
structure countingCurveCriterion (I : RefinementWitness g r M m) (c₀ : LayeredIndex g M) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (c Y : ℕ) (J : MvPolynomial (Fin (n + 1)) ℤ)
    (S : Set (TM g r n m)) (Γ : Subgroup (SubFamily (augmentedCoordinates g r))) (ρ : Bool → Γ →* SubFamily (g + r)) : Prop where
  nd : ¬ MvPolynomial.X 0 ∣ J
  intCast_mulVec_eq : ApproximableFamily c Y (shiftedRenamedPoly J) S Γ ρ
  st : ∀ j γ, HasLocalProductExpansion M (ρ j γ)
  periodPoints2 : ∀ p ∈ S, FieldInequalityAt I c₀ (principalSymmetricBlock false p.2.1) (principalSymmetricBlock true p.2.1) p.2.2 ∧ ∃ φ : integralClosureSubring T →+* ℂ,
    p.1 = netParams (fun i => val φ (T i)) ∧ ∀ i, p.2.2 i = val φ (ξ i)
  sep : ∀ (σ : 𝕃 ≃ₐ[baseKernel T] 𝕃) i, σ (ξ i) ≠ ξ i → ∃ b ∈ integralClosureSubring T, ∃ k : ℕ, (σ (ξ i) - ξ i) * b = (T 0 * intPolyEval T J) ^ k
def UniformResiduesBelowDepth (G : PairedEvaluationData g r 𝕃) (c₀ : LayeredIndex g M) (e L : ℕ) (T : Fin (n + 1) → 𝕃) (ξ : Fin m → 𝕃) (φ : 𝕃 → ℂ) (p : TM g r n m) : Prop :=
  p.1 = netParams (fun i => φ (T i)) ∧ (∀ i, p.2.2 i = φ (ξ i)) ∧ G.IsSpecialization3 c₀ (T 0) e L φ (principalSymmetricBlock false p.2.1) (principalSymmetricBlock true p.2.1)
end
def CountingCurveExistenceStatement : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N,
  Datum2 I C t S X Z T ξ ev N → FieldInequalityAt I c₀ T₁ T₂ S → X ^ c ≤ Z → ∃ J 𝒮 Γ ρ, countingCurveCriterion I c₀ T ξ c (X ^ c) J 𝒮 Γ ρ ∧
    ∃ p ∈ 𝒮, p.1 = netParams (fun i => val ev (T i)) ∧ principalSymmetricBlock false p.2.1 = T₁ ∧ principalSymmetricBlock true p.2.1 = T₂ ∧ p.2.2 = S
def ThetaFieldIntegralityStatement : Prop := ∀ g r M m n, Lw g M → ∃ c : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N
  (G : PairedEvaluationData g r 𝕃) (L : ℕ), Datum2 I C t S X Z T ξ ev N → Odd L → G.withinBounds I c₀ ξ → (∀ k, G.ζ L k ∈ integralHull T) ∧
  (∀ a, BoundedWittIndex L a → ∀ e, (t.isLeft ∨ X ^ c ≤ e) → (2 * N) ^ X ^ c * T 0 ^ e * G.U L a ∈ integralHull T ∧
    (2 * N) ^ X ^ c * T 0 ^ e * G.U' L a ∈ integralHull T) ∧ FiniteDimensional (baseKernel T) (G.K L T ξ) ∧
  Module.finrank (baseKernel T) (G.K L T ξ) ≤ (X + L) ^ c ∧ (∀ l, l ∣ L → G.K l T ξ ≤ G.K L T ξ) ∧
  ∃ (κ : Type) (_ : Fintype κ) (x : κ → 𝕃), Fintype.card κ ≤ (X + L) ^ c ∧
    G.K L T ξ = IntermediateField.adjoin (baseKernel T) (Set.range x) ∧ ∀ i, diagonalEqualizer T (x i) (X ^ c) (2 ^ X ^ c)
def ThetaFieldSeparationStatement : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ
  (G : PairedEvaluationData g r 𝕃) (l : ℕ), Datum2 I C t S X Z T ξ ev N → countingCurveCriterion I c₀ T ξ c Y J 𝒮 Γ ρ → Odd l → G.withinBounds I c₀ ξ →
    SeparatedByPoints T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J)
def SpecializationGaloisStatement : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c Y J 𝒮 Γ ρ,
  Datum2 I C t S X Z T ξ ev N → countingCurveCriterion I c₀ T ξ c Y J 𝒮 Γ ρ → ∀ p₀ ∈ 𝒮, AlgebraicIndependent ℚ p₀.1 → ∃ (G : PairedEvaluationData g r 𝕃) (e₀ : ℕ),
    G.withinBounds I c₀ ξ ∧ G.T = principalSymmetricBlock false p₀.2.1 ∧ G.T' = principalSymmetricBlock true p₀.2.1 ∧ p₀.1 = netParams (fun i => G.j (T i)) ∧ ∀ L, Odd L → ∀ e, e₀ ≤ e →
      (∀ p ∈ 𝒮, ∃ φ : integralClosureSubring T →+* ℂ, UniformResiduesBelowDepth G c₀ e L T ξ (val φ) p) ∧
      (∀ p ∈ 𝒮, p.1 = p₀.1 → ∃ σ : 𝕃 ≃ₐ[baseKernel T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ UniformResiduesBelowDepth G c₀ e L T ξ (fun a => G.j (σ a)) p) ∧
      ∀ σ : 𝕃 ≃ₐ[baseKernel T] 𝕃, (∀ a, IsAlgebraic ℚ a → σ a = a) → ∃ p ∈ 𝒮, UniformResiduesBelowDepth G c₀ e L T ξ (fun a => G.j (σ a)) p
def CurveAlgebraicityStatement : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮 Γ ρ
  s y k β remaining_condition R, Datum2 I C t S X Z T ξ ev N → countingCurveCriterion I c₀ T ξ c Y J 𝒮 Γ ρ → PeriodicBranchData (complexify2 (shiftedRenamedPoly J)) 𝒮 Γ ρ Y s y k β remaining_condition R → ∀ i,
    (∀ j, isAlgebraicAlongCurve s y fun u => (β i u).2 j) ∧ ((∃ q, 0 < q ∧ hasExpAsymptotic (fun u => (β i u).2 I.z) q) →
      ∃ κ, hBound6 ρ (fun u => (β i u).1) κ (R i) t)
def MonodromyTransportStatement : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ C t S X Z (T : Fin (n + 1) → 𝕃) ξ ev N c (Y : ℕ) J 𝒮
  (Γ : Subgroup (SubFamily (augmentedCoordinates g r))) ρ s y k β remaining_condition R i (γ : Γ) κ u₀ O (l n₀ : ℕ) 𝓗, Datum2 I C t S X Z T ξ ev N →
  countingCurveCriterion I c₀ T ξ c Y J 𝒮 Γ ρ → PeriodicBranchData (complexify2 (shiftedRenamedPoly J)) 𝒮 Γ ρ Y s y k β remaining_condition R → IsAdaptedPoint s y u₀ O → O.valuation ((β i u₀).2 I.z) < 1 →
  hBound6 ρ (fun u => (β i u).1) κ (R i) t → l.Prime → M + Y < l → (∀ a b, IsCongruentUpToUnit (l ^ n₀) t.isLeft a b → 𝓗 b → 𝓗 a) →
    let q := actFiber γ.1 (β i u₀)
    (SubmoduleModel (l ^ n₀) 𝓗 (q.2 I.ζ) (q.2 I.z) (hom_isSaturated_mono (l ^ n₀) c₀ (principalSymmetricBlock false q.1)) (hom_isSaturated_mono (l ^ n₀) c₀ (principalSymmetricBlock true q.1)) O t ↔
      𝓗 (transformedAction ρ κ (R i) γ t))
def LocalValuationTransferStatement : Prop := ∀ g r M m n, Lw g M → ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ C t T₁ T₂ S X Z (T : Fin (n + 1) → 𝕃) ξ ev N (L e : ℕ)
  (G : PairedEvaluationData g r 𝕃) 𝓗 (w : ValuationSubring ℂ) (O : ValuationSubring 𝕃), Datum2 I C t S X Z T ξ ev N → FieldInequalityAt I c₀ T₁ T₂ S → Odd L →
  G.withinBounds I c₀ ξ → G.IsSpecialization3 c₀ (T 0) e L (val ev) T₁ T₂ → (∀ a, BoundedWittIndex L a → T 0 ^ e * G.U L a ∈ integralClosureSubring T ∧ T 0 ^ e * G.U' L a ∈ integralClosureSubring T) →
  val ev (T 0) ≠ 0 → w.valuation (M * N : ℂ) = 1 → (∀ i, S i ∈ w) → relMatrix L 𝓗 (S I.ζ) (S I.z) (hom_isSaturated_mono L c₀ T₁) (hom_isSaturated_mono L c₀ T₂) w t →
  FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O → O.valuation (ξ I.z) < 1 → IsValuationCompatible T (G.K L T ξ) ev w O →
  (t.isLeft → liftExists4 L (ξ I.ζ) (G.U L) (G.U' L) O M) → SubmoduleModel L 𝓗 (ξ I.ζ) (ξ I.z) (G.U L) (G.U' L) O t
def SegmentOrPolynomialStatement : Prop := ∀ g r M m n, Lw g M → ∃ C c : ℕ, ∀ X : ℕ, ∃ B : ℕ, ∀ (𝕃 : Type) [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] (I : RefinementWitness g r M m) c₀ t T₁ T₂ S Z
  (T : Fin (n + 1) → 𝕃) ξ ev N 𝔲 (K : ℕ), Datum2 I C t S X Z T ξ ev N → FieldInequalityAt I c₀ T₁ T₂ S → X ^ c ≤ Z → depth4 𝔲 →
  Module.finrank ℚ (beta2 𝔲 T₁) = Module.finrank ℚ (beta2 𝔲 T₂) → SegmentOutputs 𝔲 (X ^ c) B T₁ T₂ t ∨
  ∃ (J : MvPolynomial (Fin (n + 1)) ℤ) (levelPowerOperator : ℕ), ¬ MvPolynomial.X 0 ∣ J ∧ J.totalDegree ≤ X ^ c ∧ 0 < levelPowerOperator ∧
    levelPowerOperator ≤ 2 ^ (X + K) ^ c ∧ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → X ^ c < l → ∃ (n₀ e : ℕ) (G : PairedEvaluationData g r 𝕃) (altEval : integralClosureSubring T →+* ℂ)
      (O : ValuationSubring 𝕃) (𝓑 : Finset (G.K l T ξ →ₐ[baseKernel T] 𝕃)), 0 < n₀ ∧ Datum2 I C t S X Z T ξ altEval N ∧ G.withinBounds I c₀ ξ ∧
      G.IsSpecialization3 c₀ (T 0) e (l ^ n₀) (val altEval) T₁ T₂ ∧
      (∀ a, BoundedWittIndex (l ^ n₀) a → T 0 ^ e * G.U (l ^ n₀) a ∈ integralClosureSubring T ∧ T 0 ^ e * G.U' (l ^ n₀) a ∈ integralClosureSubring T) ∧
      SeparatedByPoints T (G.K l T ξ) (T 0 * MvPolynomial.aeval T J) ∧ FrobeniusProjectiveFiltration.Over (intPolyEval T) (MvPolynomial.X 0) O ∧
      𝓑.card * K ≤ X ^ c * Module.finrank (baseKernel T) (G.K l T ξ) ∧ IsSaturated2 O 𝓑 ∧ ∀ σ : 𝕃 ≃ₐ[baseKernel T] 𝕃, O.valuation (σ (ξ I.z)) < 1 →
        (t.isLeft → liftExists4 (l ^ n₀) (ξ I.ζ) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (Siegel2.uniformHeightOrSubspace.bracket2 O σ) M) ∧
        (SubmoduleModel (l ^ n₀) (CaseMatrixCondition (l ^ n₀) 𝔲 T₁ T₂ t) (ξ I.ζ) (ξ I.z) (G.U (l ^ n₀)) (G.U' (l ^ n₀)) (Siegel2.uniformHeightOrSubspace.bracket2 O σ) t → upper_companion (G.K l T ξ) σ ∈ 𝓑)
def SegmentOrPolynomialAssembly : Prop := ApproximationLevelStatement → CountingCurveExistenceStatement → ThetaFieldIntegralityStatement → ThetaFieldSeparationStatement → SpecializationGaloisStatement → CurveAlgebraicityStatement → MonodromyTransportStatement → ModularThetaTransformStatement → Siegel2.uniformHeightOrSubspace.EmbeddingValuationEquidistribution → Siegel2.uniformHeightOrSubspace.AlgebraicFunctionHasExpOrder → Siegel2.uniformHeightOrSubspace.GenericPointWithCuspValuation →
  Siegel2.uniformHeightOrSubspace.QuotientDensityBound → Siegel2.uniformHeightOrSubspace.UnionDensityBound → SegmentOrPolynomialStatement
def UniformLevelAssembly : Prop := FrobeniusProjectiveFiltration.ModelWithNormalizedGenerator → FrobeniusProjectiveFiltration.AuxiliaryElementExists → FrobeniusProjectiveFiltration.vanishingCriterion → Siegel2.uniformHeightOrSubspace.BoundedSeminormKernelGenerators → SegmentOrPolynomialStatement → ThetaFieldIntegralityStatement → LocalValuationTransferStatement → Siegel2.uniformHeightOrSubspace.valuationTransfer → Siegel2.uniformHeightOrSubspace.DiscreteValueAndLogHeightBounds → ValuationDominationCountStatement → WeightedTensor →
  Siegel2.uniformHeightOrSubspace.BoundedExistenceStatement → LocalIsogenyEstimate
def NonsplitPlaceCountAssembly : Prop := LatticeModel → LocalIsogenyEstimate → LocalPlaceRelationStatement → GaloisThetaActionStatement → GaloisTransportOfNormalizer → Siegel2.uniformHeightOrSubspace.CartanConjugacy → WeightedTensor → isBoundedMeasurable2 → ProductCompatibilityStatement → NonsplitPlaceCountStatement
def TameLevelAssembly : Prop := LocalIsogenyEstimate → TameRamificationLevelStatement → WeightedTensor → hBOne → MixedCoordinateStatement → SpecialOrSmallPlaces
end MixedShimura2.Special2
