/- Reading edition
Defines the propositional interfaces of the reduction, including derivations, Lie
gradings, ℓ-adic neatness, scalar extension data and weight filtrations, plus implications
that assemble them into the final lifting statement.
-/

import P.PureShimura.A.AdicGaloisImageSemisimplicity
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions

set_option autoImplicit false
noncomputable section
namespace PureShimura2.baseMultiplicity
open Matrix

section
variable {n : ℕ} (L : LieLattice2 n) {K : Type} [Field K]
def IsLieAutomorphism (g : SquareMatrix n K) : Prop := IsUnit g ∧ ∀ x, g * ad L K x = ad L K (g *ᵥ x) * g
def IsDerivation (d : SquareMatrix n K) : Prop := ∀ x, d * ad L K x - ad L K x * d = ad L K (d *ᵥ x)
structure respectsWeights (T : Finset ℤ) (P : ℤ → SquareMatrix n K) : Prop where
  sum : ∑ k ∈ T, P k = 1
  off : ∀ k ∉ T, P k = 0
  kernel_iff_of_simple_factors : ∀ k l, k ≠ l → P k * P l = 0
  monoElt : ∀ k l m x, m ≠ k + l → P m * ad L K (P k *ᵥ x) * P l = 0
def Filtration2 (P : ℤ → SquareMatrix n K) (g : SquareMatrix n K) : Prop := ∀ k l, l < k → P l * g * P k = 0
def VanishesBelowZero (P : ℤ → SquareMatrix n K) (U : RationalSubspace n) : Prop := ∀ a ∈ U, ∀ k < 0, (P k *ᵥ fun i => (a i : K)) = 0
def IsNeat (g : SquareMatrix n ℂ) : Prop := ∀ z ∈ Subgroup.closure {u : ℂˣ | g.charpoly.IsRoot u}, IsOfFinOrder z → z = 1
variable (ℓ : ℕ) [Fact ℓ.Prime]
def EntrywiseNormBound2 {m : ℕ} (c : ℤ) (g : Matrix (Fin m) (Fin n) ℚ_[ℓ]) : Prop := ∀ i k, ‖g i k‖ ≤ (ℓ : ℝ) ^ (-c)
def CoordinateRankEmbedding (j : ℚ_[ℓ] →+* ℂ) : Prop := ∀ z : ℂ, ∃ p : Polynomial ℚ_[ℓ], p ≠ 0 ∧ p.eval₂ j z = 0
end
def ForAllThetaCoordinateModels (P : ∀ (D : Datum2) (_ : D.ThetaFamilyData) (ℓ : ℕ) [Fact ℓ.Prime], Vec2 D.n ℝ → Prop) (S : Scheme2) : Prop :=
  ∀ (D : Datum2) (ℓ : ℕ) [Fact ℓ.Prime], ∀ y ∈ D.X, P D (S.C D) ℓ y

def AllPrimesHaveEmbedding : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime], ∃ j, CoordinateRankEmbedding ℓ j
def neatOfCongruenceModSq : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (g : SquareMatrix n ℚ_[ℓ]), EntrywiseNormBound2 ℓ 2 (g - 1) → IsNeat (g.map j)
def NeatSubalgebraStatement : Prop := ∀ n (L : LieLattice2 n) (g : SquareMatrix n ℂ), IsLieAutomorphism L g → IsNeat g → ∃ 𝔥 : Set (SquareMatrix n ℂ),
  (∀ x ∈ 𝔥, IsDerivation L x ∧ ∀ v, g *ᵥ v = v → x *ᵥ v = 0) ∧ ∀ W, PreservesSubmodule 𝔥 W ↔ PreservesSubmodule {g} W
def GradingDecompositionStatement : Prop := ∀ n (L : LieLattice2 n) (p : SquareMatrix n ℂ), IsDerivation L p → ⨆ t : ℝ, Module.End.eigenspace p.mulVecLin t = ⊤ →
  ∃ (T : Finset ℤ) (P : ℤ → SquareMatrix n ℂ) (t : ℤ → ℝ), respectsWeights L T P ∧ StrictMonoOn t (insert 0 T) ∧ t 0 = 0 ∧ ∀ k, p * P k = (t k : ℂ) • P k
def SemisimpleComplementStatement : Prop := ∀ D : Datum2, ∀ y ∈ D.X, ∀ 𝔥 : Set (SquareMatrix D.n ℂ), (∀ x ∈ 𝔥, IsDerivation D.L x ∧ ∀ c ∈ degreeBlock (D.lieCenter (D.partner y)), x *ᵥ c = 0) →
  (∀ T P, respectsWeights D.L T P → (∀ x ∈ 𝔥, Filtration2 P x) → VanishesBelowZero P (D.partner y)) →
    (∀ a, (∀ x ∈ 𝔥, x *ᵥ a = 0) → a ∈ degreeBlock (D.lieCenter (D.partner y))) ∧ ∀ W, PreservesSubmodule 𝔥 W → ∃ W', IsCompl W W' ∧ PreservesSubmodule 𝔥 W'
def gradingImpliesComplements : Prop := GradingDecompositionStatement → SemisimpleComplementStatement
def subgroupCountBound : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) n (H : Submonoid (SquareMatrix n ℚ_[ℓ])), (∀ g ∈ H, EntrywiseNormBound2 ℓ 0 g ∧ ∃ g' ∈ H, g' * g = 1) →
  (∀ W, PreservesSubmodule ((·.map j) '' {g ∈ H | EntrywiseNormBound2 ℓ 2 (g - 1)}) W → ∃ W', IsCompl W W' ∧ PreservesSubmodule ((·.map j) '' {g ∈ H | EntrywiseNormBound2 ℓ 2 (g - 1)}) W') →
    ∀ W, PreservesSubmodule (H : Set (SquareMatrix n ℚ_[ℓ])) W → ∃ W', IsCompl W W' ∧ PreservesSubmodule (H : Set (SquareMatrix n ℚ_[ℓ])) W'
def SplittingStatement : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] j, CoordinateRankEmbedding ℓ j → ∀ Z : Finset ℂ, ∃ (f : Polynomial ℤ) (θ : ℂ), f.Monic ∧
  (f.aroots ℝ).toFinset.card = f.natDegree ∧ Polynomial.aeval θ f = 0 ∧ Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) ∧
    ∀ z ∈ Z, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = z
structure Reduction4 (D D₁ : Datum2) (f : Polynomial ℤ) (ι : Matrix (Fin D₁.n) (Fin D.n) ℤ) (Ω : SquareMatrix D₁.n ℤ) : Prop where
  hom : D.Hom D₁ (ι.map (Int.cast : ℤ → ℚ))
  lieCenter : ∀ x, Ω * ad D₁.L ℤ x = ad D₁.L ℤ x * Ω
  rel : f.Monic ∧ Polynomial.aeval Ω f = 0
  bas : Function.Bijective fun a : Fin f.natDegree → Vec2 D.n ℤ => ∑ k : Fin f.natDegree, Ω ^ (k : ℕ) *ᵥ ι *ᵥ a k
def TotallyRealReductionStatement : Prop := ∀ (D : Datum2) (f : Polynomial ℤ), f.Monic → 0 < f.natDegree → (f.aroots ℝ).toFinset.card = f.natDegree →
  ∃ D₁ ι Ω, Reduction4 D D₁ f ι Ω
def uniformDimensionWitnessBound : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (j : ℚ_[ℓ] →+* ℂ) (D D₁ : Datum2) f ι Ω (θ : ℂ) T P, Reduction4 D D₁ f ι Ω →
  Polynomial.aeval θ f = 0 → Irreducible (f.map (Int.castRingHom ℚ_[ℓ])) → respectsWeights D.L T P →
  (∀ k a b, ∃ q : Polynomial ℚ_[ℓ], q.eval₂ j θ = P k a b) → ∃ P₁ : ℤ → SquareMatrix D₁.n ℚ_[ℓ], respectsWeights D₁.L T P₁ ∧
    (∀ U, VanishesBelowZero P₁ (U.map (ι.map (Int.cast : ℤ → ℚ)).mulVecLin) → VanishesBelowZero P U) ∧ ∀ (g : SquareMatrix D.n ℚ_[ℓ]) (g₁ : SquareMatrix D₁.n ℚ_[ℓ]),
      g₁ * ι.map Int.cast = ι.map Int.cast * g → g₁ * Ω.map Int.cast = Ω.map Int.cast * g₁ → Filtration2 P (g.map j) → Filtration2 P₁ g₁
def LatticeReductionStatement : Prop := ∀ (ℓ : ℕ) [Fact ℓ.Prime] (D : Datum2) (g : SquareMatrix D.n ℚ_[ℓ]), IsLieAutomorphism D.L g → ∃ (L' : LieLattice2 D.n) (J : Vec2 D.n ℝ) (h : J ∈ periodPoints2 L')
  (e : ℕ) (A A' : SquareMatrix D.n ℤ) (α : SquareMatrix D.n ℚ), D.EquivariantBasisChanges ⟨_, L', J, h⟩ α ∧ (killingMatrix2 L' ℤ).det = (killingMatrix2 D.L ℤ).det ∧
    A.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α ∧ A'.map (Int.cast : ℤ → ℚ) = (ℓ ^ e : ℚ) • α⁻¹ ∧
    EntrywiseNormBound2 ℓ 0 (α.map Rat.cast * g⁻¹) ∧ EntrywiseNormBound2 ℓ 0 (g * α⁻¹.map Rat.cast)
def FiniteLatticeClassesStatement : Prop := ∀ (n : ℕ) (Δ : ℤ), ∃ 𝒟 : Set (LieLattice2 n × Vec2 n ℝ), 𝒟.Finite ∧ ∀ (L : LieLattice2 n) J (h : J ∈ periodPoints2 L), (killingMatrix2 L ℤ).det = Δ →
  ∃ p ∈ 𝒟, ∃ (h' : p.2 ∈ periodPoints2 p.1) (κ : IntGL n), Datum2.EquivariantBasisChanges ⟨n, L, J, h⟩ ⟨n, p.1, p.2, h'⟩ (castMap2 κ)

def neatLevelThreeAction : Prop := ∀ D : Datum2, (∀ g : SquareMatrix D.n ℤ, IsLieAutomorphism D.L (g.map (Int.cast : ℤ → ℚ)) → ∀ y ∈ D.X, realMatrix (g.map Int.cast) *ᵥ y ∈ D.X →
  ∃ γ ∈ D.level2 1, γ.1 = g) ∧ ∀ γ ∈ D.level2 3, ∀ y ∈ D.X, act2 γ y = y → γ = 1
def GaloisLimitStatement (S : Scheme2) : Prop := ForAllThetaCoordinateModels (S := S) fun D C ℓ _ y => (∀ σ u, C.GaloisCompatibleData σ y y u → (∃! g, HasTaggedMatrixLimit ℓ u g) ∧
    ∀ u', C.GaloisCompatibleData σ y y u' → ∀ N, 0 < N → sameValueAt N (u N) (u' N)) ∧
  (∀ M, 0 < M → ∃ s : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, C.GaloisCompatibleData σ y y u ∧ sameValueAt M (u M) 1) ∧
  ∀ s, ∃ H : Submonoid (SquareMatrix D.n ℚ_[ℓ]), C.rho2 ℓ s y = H ∧ ∀ g ∈ H, IsLieAutomorphism D.L g ∧ EntrywiseNormBound2 ℓ 0 g ∧ (∃ g' ∈ H, g' * g = 1) ∧
    ∀ b, LinearGroup.IsKilledByAd D y b → (g *ᵥ fun i => (b i : ℚ_[ℓ])) = fun i => (b i : ℚ_[ℓ])
def galoisTransferAlongExtension : Prop := ∀ (D D₁ : Datum2) (C : D.ThetaFamilyData) (C₁ : D₁.ThetaFamilyData) f ι Ω σ y u v, Reduction4 D D₁ f ι Ω → C.GaloisCompatibleData σ y y u →
  C₁.GaloisCompatibleData σ (realMatrix (ι.map Int.cast) *ᵥ y) (realMatrix (ι.map Int.cast) *ᵥ y) v → ∀ N, 0 < N → sameValueAt N (v N * ι) (ι * u N) ∧ sameValueAt N (v N * Ω) (Ω * v N)
def DenominatorBoundStatement (S : Scheme2) : Prop := ∀ D : Datum2, ∀ y ∈ D.X, ∀ (s : Finset ℂ) (L' : LieLattice2 D.n) J (h : J ∈ periodPoints2 L'), ∃ N : ℕ, 0 < N ∧
  ∀ (d : ℕ) (A A' : SquareMatrix D.n ℤ) (α : SquareMatrix D.n ℚ), 0 < d → D.EquivariantBasisChanges ⟨_, L', J, h⟩ α → A.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α →
    A'.map (Int.cast : ℤ → ℚ) = (d : ℚ) • α⁻¹ →
    (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ s, σ z = z) → ∃ u, (S.C D).GaloisCompatibleData σ y y u ∧ sameValueAt (d ^ 2) (A * u (d ^ 2) * A') 0) →
      ∀ a, matrixCentralizer a ∈ D.partner y → ∃ b, (N : ℚ) • α *ᵥ matrixCentralizer a = matrixCentralizer b
def BoundedConjugationStatement (S : Scheme2) : Prop := ForAllThetaCoordinateModels (S := S) fun D C ℓ _ y => ∀ s (c : ℕ), ∃ B : ℝ, ∀ g, IsLieAutomorphism D.L g →
  (∀ h ∈ C.rho2 ℓ s y, EntrywiseNormBound2 ℓ c (h - 1) → EntrywiseNormBound2 ℓ 0 (g * h * g⁻¹)) → ∀ a, matrixCentralizer a ∈ D.partner y → ‖g *ᵥ fun i => (a i : ℚ_[ℓ])‖ ≤ B
def reductionChain : Prop := LatticeReductionStatement → FiniteLatticeClassesStatement → ∀ S, GaloisLimitStatement S → DenominatorBoundStatement S → BoundedConjugationStatement S
def filtrationWeightsNonneg (S : Scheme2) : Prop := ForAllThetaCoordinateModels (S := S) fun D C ℓ _ y => ∀ s T (P : ℤ → SquareMatrix D.n ℚ_[ℓ]), respectsWeights D.L T P →
  (∀ g ∈ C.rho2 ℓ s y, Filtration2 P g) → VanishesBelowZero P (D.partner y)
def boundedImpliesNonnegWeights : Prop := ∀ S, BoundedConjugationStatement S → filtrationWeightsNonneg S
def FiltrationVanishingStatement (S : Scheme2) : Prop := ForAllThetaCoordinateModels (S := S) fun D C ℓ _ y => ∀ j, CoordinateRankEmbedding ℓ j → ∀ s T (P : ℤ → SquareMatrix D.n ℂ), respectsWeights D.L T P →
  (∀ g ∈ C.rho2 ℓ s y, EntrywiseNormBound2 ℓ 2 (g - 1) → Filtration2 P (g.map j)) → VanishesBelowZero P (D.partner y)
def congruenceWeightsFromInputs : Prop := SplittingStatement → TotallyRealReductionStatement → uniformDimensionWitnessBound → galoisTransferAlongExtension → ∀ S, GaloisLimitStatement S → filtrationWeightsNonneg S → FiltrationVanishingStatement S
def uniformFromCore : Prop := AllPrimesHaveEmbedding → neatOfCongruenceModSq → NeatSubalgebraStatement → SemisimpleComplementStatement → subgroupCountBound → Nonempty Scheme2 → (∀ S, GaloisLimitStatement S ∧ FiltrationVanishingStatement S) → MonodromySemisimplicity

end PureShimura2.baseMultiplicity
