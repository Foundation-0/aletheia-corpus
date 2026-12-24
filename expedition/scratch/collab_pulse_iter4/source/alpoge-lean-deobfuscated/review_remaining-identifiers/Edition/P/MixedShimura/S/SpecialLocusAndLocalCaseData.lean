/- Reading edition
Defines symmetric spans, normalizer Lie algebras, special-in-weight conditions, two-case
local valuation data and approximable families, stating dichotomies between small place
sums and special structure.
-/

import P.Siegel.G.GaloisTorsionFieldStatements
import P.MixedShimura.P.PlaceCountsAndSpecialHeights
import P.MixedShimura.T.ThetaUnlikelyIntersectionInputs

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.Special2
open Matrix Complex Siegel2 NumberField Filter Topology
open Siegel2.AnalyticUniformization (Point3 sym ParameterFiberPair StepFiber IsEquivariantSheetCover upperHalf actFiber)
open Siegel2.FrobeniusProjectiveFiltration (integralHull integralClosureSubring baseKernel val intPolyEval ImportedModel SeparatedByPoints IsSaturated2)
open Siegel2.uniformHeightOrSubspace (AuxVar2 toFamily2 intToComplex IsCharacteristicCover placeDividesInt Control IsHeightBounded3 complexify2 shiftedRenamedPoly netParams IsFiniteUpToGroup IsUpperRayLift upperRay IsSmallRationalPoint IsSpanQuotient upper_companion bracket2 StructuralData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M m : ℕ}

def symmetricSpan (r : ℕ) : Sub r := Submodule.span ℚ {S | S.IsSymm}
def beta2 (𝔲 : Sub r) (T : CoordinateFamily (g + r)) : Lie (g + r) := (specialHull 𝔲 T).normalizer ⊓ LieSubalgebra.lieSpan ℚ _ {A | IsParabolicInfinitesimal A}
def LieSizeBound (g M : ℕ) : Prop := ∀ r, ∃ c : ℕ, ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y, specializationData4 M T k y →
  ∃ N : ℕ, SizeAtMost2 (beta2 ⊥ T) N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + ht y + 2) ^ c
def UniformFrobeniusCondition : Prop := ∀ g, EventuallyOnPositiveMultiples (LieSizeBound g)
def Lw (g M : ℕ) : Prop := 64 ∣ M ∧ (∀ G, G = g ∨ G = g + g → ∃ c 𝒯, Good G M c 𝒯 ∧ ∀ U, U ∈ 𝒯 ↔ IsCharacteristicCover U) ∧ LieSizeBound (g + g) M
def eligible {G : ℕ} (L : ℕ) (𝔥 hPrime7 : Lie G) (u : MatrixFamily G ℤ) : Prop :=
  ∀ A, intToRat A ∈ 𝔥 → ∃ B, intToRat B ∈ hPrime7 ∧ CongruentMod L (u * A) (B * u)
def BoundedCoefficients {G : ℕ} (L : ℕ) (𝔥 : Lie G) (N : MatrixFamily G ℤ) : Prop := ∀ A, intToRat A ∈ 𝔥 → ∃ B, intToRat B ∈ 𝔥 ∧ CongruentMod L (N * A - A * N) B
def GaloisTransportOfNormalizer : Prop := ∀ g r σ (T T' : CoordinateFamily (g + r)) u (𝔲 : Sub r), GaloisThetaTransport2 σ T T' u → depth4 𝔲 →
  Module.finrank ℚ (beta2 𝔲 T) = Module.finrank ℚ (beta2 𝔲 T') ∧ ∀ L, 0 < L → eligible L (beta2 𝔲 T) (beta2 𝔲 T') (u L)
def CutOutInWeight2 (N : ℕ) (T : CoordinateFamily (g + r)) : Prop := ∃ (e : MatrixFamily g ℤ) (𝔨 : Lie g) (B : Submodule ℚ (MixedShimura2.IsPowerProductForm g r ℚ)) (v₀ : MixedShimura2.IsPowerProductForm g r ℤ),
  0 < N ∧ e * e = N • e ∧ eᵀ * J (Fin g) ℤ = J (Fin g) ℤ * e ∧ Control (N ^ 2) e ∧ Control (N ^ 2) v₀ ∧ IsSymplecticLieSubalgebra 𝔨 ∧
  SpannedByBounded 𝔨.toSubmodule N ∧ SpannedByBounded B N ∧ (∀ A ∈ 𝔨, intToRat e * A = N • A ∧ ∀ b ∈ B, A * b ∈ B) ∧
  (∀ b ∈ B, intToRat e * b = N • b ∧ toSubmodule2 0 0 b 0 ∈ specialHull (symmetricSpan r) T) ∧ toR (intToRat e) * hcLe2 (tau2 T) ∈ project2 𝔨 ∧
  toR (intToRat e) * lowerUnit T - v₀.map Int.cast ∈ baseChangeSubmodule ℝ B ∧ Siegel2.lieLocus 𝔨 (tau2 T) ⊆ Siegel2.lieLocus (Siegel2.partner (tau2 T)) (tau2 T) ∧
  ∃ τ' ∈ Siegel2.lieLocus 𝔨 (tau2 T), τ' ≠ tau2 T
def isSpecialUpTo (X : ℝ) (T : CoordinateFamily (g + r)) : Prop := ∃ (γ : SubFamily (g + r)) (N : ℕ), FixesLowVectors γ ∧ (N : ℝ) ≤ X ∧ CutOutInWeight2 N (act2 γ.1 T)
def SpecialOrSmallPlaces : Prop := ∀ g M, Lw g M → ∀ r, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ (T : CoordinateFamily (g + r)) (k : ComplexSubfield) [NumberField k] y,
  specializationData4 M T k y → LaurentPoly k (fun O => ¬ maximalThetaAtPlace M T O) (ht y / A + A ^ c) ∨ isSpecialUpTo (A ^ c) T

def hom_isSaturated_mono (L : ℕ) (c₀ : LayeredIndex g M) (T : CoordinateFamily (g + r)) (y : AuxVar2 (g + r)) : ℂ :=
  rankStructure T (fun i => (y i : ℚ) / (4 * L)) / MixedShimura2.co M T (none, c₀)
def HasLinearLift (L : ℕ) (y : AuxVar2 (g + r)) : Prop := ∃ (o : UpperIndex r) (μ : ℤ), |μ| ≤ L ∧ ∀ j, (y (.inr (Fin.natAdd g j)) : ℚ) = μ * pairIndicator o j
def BoundedWittIndex (L : ℕ) (y : AuxVar2 (g + r)) : Prop := ∃ a, HasLinearLift L a ∧ ∀ j, y (.inr (Fin.natAdd g j)) = 4 * a (.inr (Fin.natAdd g j))
def toGeometricPoint3 (η : AuxVar2 g) : AuxVar2 (g + r) := Sum.elim η 0 ∘ (e3 g r).symm
structure RefinementWitness (g r M m : ℕ) where
  (z ζ χ χ' : Fin m)
  (u u' ρ ρ' : PreservesUpper g r M → Fin m)
abbrev CaseIndex (g r M : ℕ) := (Finset (PreservesUpper g r M) × PreservesUpper g r M) ⊕ (Finset (PreservesUpper g r M) × (PreservesUpper g r M → ℕ) × LayeredIndex g M)
def isCoveringSet (U : Finset (PreservesUpper g r M)) : Prop := (∃ U₀, IsCharacteristicCover U₀ ∧ ∀ c ∈ U₀, (none, c) ∈ U) ∧ ∀ o, ∃ c, (o, c) ∈ U
def Is {F : Type} [CommRing F] (I : RefinementWitness g r M m) (C X : ℕ) (ξ : Fin m → F) : CaseIndex g r M → Prop
  | .inl (U, c₁) => isCoveringSet U ∧ ξ I.χ * ∏ c ∈ U, ξ (I.u c) = 1 ∧ ξ I.χ' * ∏ c ∈ U, ξ (I.u' c) = 1 ∧
      ξ I.z = ξ (I.u c₁) - ξ (I.u' c₁) ∧ ∀ c, ξ (I.u c) - ξ (I.u' c) = ξ I.z * ξ (I.ρ c)
  | .inr (Z, a, c₁) => (none, c₁) ∉ Z ∧ 0 < a (none, c₁) ∧ (∀ c, a c ≤ X) ∧ ξ I.z = ξ (I.u (none, c₁)) ∧
      (∀ c, ξ (I.u' c) = ξ (I.u c)) ∧ (∀ c ∈ Z, ξ (I.u c) = 0) ∧
      (∀ c ∉ Z, ξ (I.u c) ^ a (none, c₁) = ξ I.z ^ a c * ξ (I.ρ c) ∧ ξ (I.ρ c) * ξ (I.ρ' c) = 1) ∧
      (∃ U, isCoveringSet U ∧ Disjoint U Z) ∧ (∃ b : AuxVar2 g, ∀ c, Siegel2.uniformHeightOrSubspace.SchemeClass b c → (none, c) ∈ Z ∨ 0 < a (none, c)) ∧
      ∃ N₀ : ℕ, ∀ c ∉ Z, C * |(a c : ℚ) - N₀ * a (none, c₁) * (pairIndicator c.1 ⬝ᵥ pairIndicator c.1)| ≤ N₀
def FieldInequalityAt (I : RefinementWitness g r M m) (c₀ : LayeredIndex g M) (T T' : CoordinateFamily (g + r)) (ξ : Fin m → ℂ) : Prop :=
  T ∈ siegelBlockMatrices g r ∧ T' ∈ siegelBlockMatrices g r ∧ MixedShimura2.co M T (none, c₀) ≠ 0 ∧ MixedShimura2.co M T' (none, c₀) ≠ 0 ∧ ξ I.ζ = Special2.seq2 M ∧
    ∀ c, ξ (I.u c) = F.embed2 (MixedShimura2.co M) (none, c₀) T c ∧ ξ (I.u' c) = F.embed2 (MixedShimura2.co M) (none, c₀) T' c
section
variable {F : Type} [Field F] (L : ℕ) (𝓗 : MatrixFamily (g + r) ℤ → Prop) (ω z : F) (U U' : AuxVar2 (g + r) → F) (O : ValuationSubring F)
def IsTranslationBound (a : MatrixFamily (g + r) ℤ) : Prop := ∃ k : ℕ, ∀ x, BoundedWittIndex L x → O.valuation (U x - ω ^ k * U' (a *ᵥ x)) < 1
def HasLocalProductExpansion (M : ℕ) (γ : SubFamily (g + r)) : Prop := γ ∈ degree_closure_realization g r M ∧ CongruentMod 32 (castBlock γ.1) 1
def liftExists4 (M : ℕ) : Prop := ∃ γ, HasLocalProductExpansion M γ ∧ IsTranslationBound L ω U U' O γ.1
def eventuallyDivisible (N : MatrixFamily (g + r) ℤ) : Prop :=
  placeDividesInt L (Nᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * N) ∧ ∀ j i, (L : ℤ) ∣ (N *ᵥ low ℤ g j) i
def valuationPowerRelation (a : AuxVar2 (g + r)) (η : AuxVar2 g) (D : ℕ) (k : ℤ) : Prop :=
  0 < D ∧ O.valuation (U ((4 : ℤ) • a + (2 * L : ℤ) • toGeometricPoint3 η)) ^ D = O.valuation z ^ k
def IsLevelCongruent (N : MatrixFamily (g + r) ℤ) (s : ℤ) (a : AuxVar2 (g + r)) (D : ℕ) (k : ℤ) : Prop :=
  ∃ b t : ℤ, IsCoprime t L ∧ t * (s * L ^ 2 * k - D * toFamily2 (N *ᵥ a) a) = D * L * b
def SubmoduleModel : CaseIndex g r M → Prop
  | .inl _ => ∃ γ, HasLocalProductExpansion M γ ∧ IsTranslationBound L ω U U' O γ.1 ∧ 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ eventuallyDivisible L N ∧ 𝓗 N ∧ ∀ a, HasLinearLift L a → ∃ η D k, valuationPowerRelation L z U' O a η D k ∧ IsLevelCongruent L N s a D k
def relMatrix : CaseIndex g r M → Prop
  | .inl _ => ∀ γ, HasLocalProductExpansion M γ → IsTranslationBound L ω U U' O γ.1 → 𝓗 γ.1
  | .inr _ => ∃ N, ∃ s : ℤ, IsCoprime s L ∧ eventuallyDivisible L N ∧ 𝓗 N ∧ ∀ a η D k, HasLinearLift L a → valuationPowerRelation L z U' O a η D k → IsLevelCongruent L N s a D k
end
def CaseMatrixCondition (L : ℕ) (𝔲 : Sub r) (T T' : CoordinateFamily (g + r)) : CaseIndex g r M → MatrixFamily (g + r) ℤ → Prop
  | .inl _ => eligible L (beta2 𝔲 T) (beta2 𝔲 T')
  | .inr _ => BoundedCoefficients L (beta2 (symmetricSpan r) T')
def SegmentOutputs (𝔲 : Sub r) (Y : ℝ) (B : ℕ) (T T' : CoordinateFamily (g + r)) : CaseIndex g r M → Prop
  | .inl _ => smallAdmissibleCorrespondence 𝔲 Y T T' ∧ ∃ 𝔫, MixedShimura2.TorsionMatrixCompatibility 𝔫 T' ∧ (∀ A ∈ 𝔫, ∀ j, A *ᵥ low ℚ g j = 0) ∧ SizeAtMost2 𝔫 B ∧
      MixedShimura2.lieLocus 𝔫 T' ⊆ MixedShimura2.lieLocus (specialHull 𝔲 T') T' ∧ T ∈ orbitSet (degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔫 T')
  | .inr _ => isSpecialUpTo Y T'
def LocalIsogenyEstimate : Prop := ∀ g r M m, Lw g M → ∃ C c : ℕ, ∀ P : ℕ, 2 ≤ P → ∃ B : ℕ, ∀ (I : RefinementWitness g r M m) (c₀ : LayeredIndex g M) t
  (T T' : CoordinateFamily (g + r)) (𝔲 : Sub r) (k : ComplexSubfield) [NumberField k] (y : Fin m → k), FieldInequalityAt I c₀ T T' (fun i => y i) → Is I C P y t →
  y I.z ≠ 0 → depth4 𝔲 → Module.finrank ℚ (beta2 𝔲 T) = Module.finrank ℚ (beta2 𝔲 T') → SegmentOutputs 𝔲 (P ^ c) B T T' t ∨
    LaurentPoly k (fun O => (∀ i, (y i : ℂ) ∈ O) ∧ O.valuation (y I.z : ℂ) < 1 ∧ ∀ O' : ValuationSubring ℂ,
      O'.comap (algebraMap k ℂ) = O.comap (algebraMap k ℂ) → ∀ l n : ℕ, l.Prime → P + M + 2 * (g + r) < l → 0 < n →
        O'.valuation (l : ℂ) = 1 → relMatrix (l ^ n) (CaseMatrixCondition (l ^ n) 𝔲 T T' t) (y I.ζ : ℂ) (y I.z : ℂ) (hom_isSaturated_mono (l ^ n) c₀ T)
          (hom_isSaturated_mono (l ^ n) c₀ T') O' t) (ht y / P + P ^ c)

abbrev augmentedCoordinates (g r : ℕ) := (g + g) + (r + r)
def finiteIndex (j : Bool) (i : Fin (g + r)) : Fin (augmentedCoordinates g r) := blockIndexEquiv g r g r (cond j (.inr i) (.inl i))
def principalSymmetricBlock (j : Bool) (v : Point3 (augmentedCoordinates g r)) : CoordinateFamily (g + r) := (sym v).submatrix (finiteIndex j) (finiteIndex j)
structure ApproximableFamily {d e : Type} [Fintype d] [Fintype e] (c₀ : ℕ) (X : ℝ) (h : MvPolynomial d ℤ) (S : Set (ParameterFiberPair (augmentedCoordinates g r) d e))
    (Γ : Subgroup (SubFamily (augmentedCoordinates g r))) (ρ : Bool → Γ →* SubFamily (g + r)) : Prop where
  size : IsHeightBounded3 X h
  cast_val_of_dvd : IsEquivariantSheetCover (complexify2 h) S Γ
  conn : IsConnected S
  matrixBlock : ∀ p ∈ S, sym p.2.1 ∈ siegelBlockMatrices (g + g) (r + r) ∧ sym p.2.1 = reindexedBlockDiagonal (principalSymmetricBlock false p.2.1) (principalSymmetricBlock true p.2.1)
  grp : ∀ γ : Γ, γ.1.1 = left_auxiliary_condition_proof (ρ false γ).1 (ρ true γ).1 ∧ CongruentMod 4 γ.1.1 1 ∧ ∀ j, FixesLowVectors (ρ j γ)
  bound7 : IsFiniteUpToGroup X S Γ
  low : ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → ∀ j,
    ((hSignSq (principalSymmetricBlock j p.2.1)).map im + (X * R) • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef
  two : ∃ C : ℝ, ∀ p ∈ S, ∀ R : ℝ, 1 ≤ R → ‖p.1‖ ≤ Real.exp R → Real.exp (-R) ≤ ‖MvPolynomial.eval p.1 (complexify2 h)‖ →
    ∀ j i i', |(hSignSq (principalSymmetricBlock j p.2.1) i i').im| ≤ C * R
  admissible_of_index : ∀ Z : ℝ, 0 ≤ Z → ∀ p ∈ S, IsSmallRationalPoint Z p.1 → (∃ N : ℕ, SizeAtMost2 (beta2 ⊥ (sym p.2.1 : CoordinateFamily (augmentedCoordinates g r))) N ∧ (N : ℝ) ≤ (X + Z) ^ c₀) ∧
    ∀ j, ∃ α : SubFamily (g + r), FixesLowVectors α ∧ Control (Real.exp ((X + Z) ^ c₀)) (inducedMap (act2 α.1 (principalSymmetricBlock j p.2.1)))
def isCuspLimit (β : ℂ → CoordinateFamily (g + r)) (b : CoordinateFamily (g + r)) : Prop := b ∈ siegelBlockMatrices g r ∧ Tendsto (fun y : ℝ => β (y * I)) atTop (𝓝 b)
def hasBoundedReturns (β : ℂ → CoordinateFamily (g + r)) : Prop :=
  ∃ B : ℝ, ∃ᶠ y : ℝ in atTop, ∃ γ : SubFamily (g + r), FixesLowVectors γ ∧ Control B (inducedMap (act2 γ.1 (β (y * I))))
structure PeriodicBranchData {d e : Type} [Fintype e] (h : MvPolynomial (Option d) ℂ) (S : Set (ParameterFiberPair (augmentedCoordinates g r) (Option d) e))
    (Γ : Subgroup (SubFamily (augmentedCoordinates g r))) (ρ : Bool → Γ →* SubFamily (g + r)) (X s : ℝ) (y : d → ℂ) (n : ℕ)
    (β : Fin n → ℂ → StepFiber (augmentedCoordinates g r) e) (remaining_condition : Fin n → ℕ) (T : Fin n → Γ) : Prop where
  ind : AlgebraicIndependent ℚ y
  pos : 0 < s
  ne : ∀ u ∈ upperHalf, MvPolynomial.eval (upperRay s y u) h ≠ 0
  card : (n : ℝ) ≤ X
  monoElt : ∀ i, IsUpperRayLift S s y (β i)
  all : ∀ β', IsUpperRayLift S s y β' → ∃ i, ∃ γ ∈ Γ, ∀ u ∈ upperHalf, β' u = actFiber γ (β i u)
  existsUnique_lift2 : ∀ u ∈ upperHalf, ∀ q, (upperRay s y u, q) ∈ S → ∃ β', IsUpperRayLift S s y β' ∧ β' u = q
  remaining_condition : ∀ i, 0 < remaining_condition i ∧ (remaining_condition i : ℝ) ≤ X ∧ ∀ u ∈ upperHalf, β i (u + remaining_condition i) = actFiber (T i).1 (β i u)
  wittVariables : ∀ i j, ((ρ j (T i)).1 - 1) * ((ρ j (T i)).1 - 1) = 0 ∧ IsInfinitesimallySymplectic ((ρ j (T i)).1 - 1)
  lim : ∀ i j, (hasBoundedReturns (fun u => principalSymmetricBlock j (β i u).1) → ∃ b, isCuspLimit (fun u => principalSymmetricBlock j (β i u).1) b) ∧
    (castBlock (ρ j (T i)).1 = 1 → ∃ b ∈ siegelProof g, Tendsto (fun y : ℝ => tau2 (principalSymmetricBlock j (β i (y * I)).1)) atTop (𝓝 b))
def transformedAction {Γ : Type} [Group Γ] (ρ : Bool → Γ →* SubFamily (g + r)) (κ : SubFamily (g + r)) (R γ : Γ) : CaseIndex g r M → MatrixFamily (g + r) ℤ
  | .inl _ => (ρ true γ * κ * (ρ false γ)⁻¹).1
  | .inr _ => (ρ true (γ * R * γ⁻¹)).1 - 1
def IsCongruentUpToUnit {G : ℕ} (l : ℕ) (b : Bool) (x y : MatrixFamily G ℤ) : Prop := ∃ s : ℤ, IsCoprime s l ∧ (b = true → s = 1) ∧ CongruentMod l x (s • y)
def hBound6 {Γ : Type} [Group Γ] (ρ : Bool → Γ →* SubFamily (g + r)) (β : ℂ → Point3 (augmentedCoordinates g r)) (κ : SubFamily (g + r)) (R : Γ) : CaseIndex g r M → Prop
  | .inl _ => HasLocalProductExpansion M κ ∧ ∃ b, isCuspLimit (fun u => principalSymmetricBlock false (β u)) b ∧ isCuspLimit (fun u => principalSymmetricBlock true (β u)) (act2 κ.1 b)
  | .inr _ => castBlock (ρ true R).1 ≠ 1
def ApproximationLevelStatement : Prop := ∀ (g r M c₀ : ℕ) (d : Type) [Fintype d], ∃ c : ℕ, ∀ X : ℕ, 2 ≤ X → ∃ B : ℕ, ∀ (e : Type) [Fintype e]
  (h : MvPolynomial (Option d) ℤ) (S : Set (ParameterFiberPair (augmentedCoordinates g r) (Option d) e)) Γ ρ, MvPolynomial.X none ∣ h → ApproximableFamily c₀ X h S Γ ρ →
  ∃ s y n β remaining_condition T, PeriodicBranchData (complexify2 h) S Γ ρ X s y n β remaining_condition T ∧ ∀ (K : ℕ) (κ : Fin n → SubFamily (g + r)) (t : CaseIndex g r M), ∃ levelPowerOperator : ℕ, 0 < levelPowerOperator ∧
    (levelPowerOperator : ℝ) ≤ Real.exp ((X + K) ^ c) ∧ ∀ p ∈ S, ∀ 𝔲 : Sub r, depth4 𝔲 →
      Module.finrank ℚ (beta2 𝔲 (principalSymmetricBlock false p.2.1)) = Module.finrank ℚ (beta2 𝔲 (principalSymmetricBlock true p.2.1)) →
      SegmentOutputs 𝔲 (X ^ c) B (principalSymmetricBlock false p.2.1) (principalSymmetricBlock true p.2.1) t ∨ ∀ l : ℕ, l.Prime → ¬ l ∣ levelPowerOperator → ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ i,
        hBound6 ρ (fun u => (β i u).1) (κ i) (T i) t → IsSpanQuotient K c fun γ : Γ => ∃ γ', IsCongruentUpToUnit l t.isLeft (transformedAction ρ (κ i) (T i) γ t)
          (transformedAction ρ (κ i) (T i) γ' t) ∧ CaseMatrixCondition (l ^ n₀) 𝔲 (principalSymmetricBlock false p.2.1) (principalSymmetricBlock true p.2.1) t (transformedAction ρ (κ i) (T i) γ' t)
end MixedShimura2.Special2
