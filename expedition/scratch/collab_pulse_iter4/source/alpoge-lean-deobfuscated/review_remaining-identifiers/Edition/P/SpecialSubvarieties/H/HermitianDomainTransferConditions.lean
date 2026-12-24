/- Reading edition
Defines growth bounds, automorphic forms, arithmetic action comparisons, and the analytic
and Lie algebra conditions for transferring Zilber–Pink statements between domain models.
-/

import P.SpecialSubvarieties.T.ThetaReductionSubstatements
import P.AdditionalResults.H.HermitianPeriodRepresentation

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer
open Matrix Complex Siegel4 Siegel4.Uniformity2
open Siegel2 (CoordinateFamily MatrixFamily SubFamily Lie act2 den isComplexStructureAt domain2 siegelProof hcLe2 toR intToRat IsAdmissibleExtension hFinMod)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 Frame2 IsAdaptedFrame2 IsAut2 IsArithmeticSubgroup)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def growthWeight (τ : CoordinateFamily g) : ℝ := 1 + ((hcLe2 τ)ᵀ * hcLe2 τ).trace
def polynomialGrowthFunctions (𝔥 : Lie g) : Set (CoordinateFamily g → ℂ) := {f | IsHolomorphicAtIdentity (domain2 𝔥) f ∧ ∃ (C : ℝ) (n : ℕ), ∀ τ ∈ domain2 𝔥, ‖f τ‖ ≤ C * growthWeight τ ^ n}
def arithmeticSubgroup (𝔥 : Lie g) : Subgroup (SubFamily g) := Subgroup.closure {δ | IsPlaneNorm 𝔥 (graphPoint δ)}
section
variable (𝔥 : Lie g) {G : Type} [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) (j : G → CoordinateFamily g → ℂ) (ν : CoordinateFamily g → ℝ)
def Upper : Prop := ∃ G₀ : Subgroup G, G₀.FiniteIndex ∧ ∀ γ ∈ G₀, ∃ δ ∈ arithmeticSubgroup 𝔥, ∀ τ ∈ domain2 𝔥, a γ τ = act2 δ.1 τ
def Lower2 : Prop := ∃ Λ : Subgroup (arithmeticSubgroup 𝔥), Λ.FiniteIndex ∧ ∀ δ ∈ Λ, ∃ γ, ∀ τ ∈ domain2 𝔥, a γ τ = act2 δ.1.1 τ
def hDivMul2 : Prop := ∃ (C : ℝ) (n : ℕ), 0 < n ∧ ∀ τ ∈ domain2 𝔥, 0 < ν τ ∧ 1 ≤ C * ν τ * growthWeight τ ^ n ∧ ν τ ^ n * growthWeight τ ≤ C
structure GaussianFiltrationData : Prop where
  sp : Siegel2.IsSymplecticLieSubalgebra 𝔥
  ne : (domain2 𝔥).Nonempty
  mul : ∀ τ ∈ domain2 𝔥, a 1 τ = τ ∧ ∀ γ, a γ τ ∈ domain2 𝔥 ∧
    ∀ δ, a (δ * γ) τ = a δ (a γ τ) ∧ j (δ * γ) τ = j δ (a γ τ) * j γ τ
  holomorphic : ∀ γ, IsHolomorphicAtIdentity (domain2 𝔥) (j γ) ∧ ∀ p q, IsHolomorphicAtIdentity (domain2 𝔥) fun τ => a γ τ p q
  rat : ∀ γ, ∃ (φ : 𝔥 ≃ₗ⁅ℚ⁆ 𝔥) (ψ : MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ), (∀ A : 𝔥, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ τ ∈ domain2 𝔥, hcLe2 (a γ τ) = ψ (hcLe2 τ)
  wittVariables : ∀ γ, ∀ τ ∈ domain2 𝔥, ‖j γ τ‖ ^ 2 * ν (a γ τ) = ν τ
  nu : hDivMul2 𝔥 ν
  ker : {γ | ∀ τ ∈ domain2 𝔥, a γ τ = τ}.Finite
  up : Upper 𝔥 a
def boundedAutomorphicForms (Γ : Subgroup G) : Set (CoordinateFamily g → ℂ) := {f | ∃ k : ℕ, IsHolomorphicAtIdentity (domain2 𝔥) f ∧
  (∀ γ ∈ Γ, ∀ τ ∈ domain2 𝔥, f (a γ τ) = j γ τ ^ k * f τ) ∧ ∃ C : ℝ, ∀ τ ∈ domain2 𝔥, ‖f τ‖ ^ 2 * ν τ ^ k ≤ C}
end

def AnalyticityAndNormalSums : Prop := ∀ g (𝔥 : Lie g) τ₀, IsAdmissibleExtension 𝔥 τ₀ → (∀ f, IsHolomorphicAtIdentity (domain2 𝔥) f →
    AnalyticOn ℂ (fun τ : Fin g → Fin g → ℂ => f (Matrix.of τ)) {τ | Matrix.of τ ∈ domain2 𝔥}) ∧
  ∀ (ι : Type) (f : ι → CoordinateFamily g → ℂ), (∀ i, IsHolomorphicAtIdentity (domain2 𝔥) (f i)) →
    (∀ R : ℝ, ∃ u : ι → ℝ, Summable u ∧ ∀ i, ∀ τ ∈ domain2 𝔥, growthWeight τ ≤ R → ‖f i τ‖ ≤ u i) →
      IsHolomorphicAtIdentity (domain2 𝔥) fun τ => ∑' i, f i τ
def AutomorphicClosedSetCriterion : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) j ν, GaussianFiltrationData 𝔥 a j ν → ∀ Γ W,
  Closed2 (domain2 𝔥) (boundedAutomorphicForms 𝔥 a j ν Γ) W ↔ Closed2 (domain2 𝔥) (polynomialGrowthFunctions 𝔥) W ∧ hom_isSaturated a Γ W = W
def ClosedSetReduction : Prop := AnalyticityAndNormalSums → AutomorphicClosedSetCriterion
def ArithmeticActionClosedSetCriterion : Prop := ∀ g (𝔥 : Lie g) τ₀, IsAdmissibleExtension 𝔥 τ₀ →
  ActionCompatibilityData 𝔥 (fun δ : arithmeticSubgroup 𝔥 => act2 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 ∧ ∀ Γ W,
    Closed2 (domain2 𝔥) (forms2 𝔥 (fun δ : arithmeticSubgroup 𝔥 => act2 δ.1.1) (fun δ τ => (den δ.1.1 τ).det) 1 Γ) W ↔
      Closed2 (domain2 𝔥) (polynomialGrowthFunctions 𝔥) W ∧ hom_isSaturated (fun δ : arithmeticSubgroup 𝔥 => act2 δ.1.1) Γ W = W
def ArithmeticClosedSetReduction : Prop := BoundedThetaActionMatrices → AutomorphicClosedSetCriterion → ArithmeticActionClosedSetCriterion
def FiniteIndexZilberPink : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) j w, ActionCompatibilityData 𝔥 a j w →
  ∀ Λ : Subgroup G, Λ.FiniteIndex → Siegel2.F.NoetherianClosedSystem (domain2 𝔥) (forms2 𝔥 a j w Λ) ∧ ∀ τ ∈ domain2 𝔥,
    ZilberPinkHolds2 (domain2 𝔥) (forms2 𝔥 a j w Λ) (IsSpecialSet 𝔥 a Λ) (fun p q => ∃ γ ∈ Λ, q = a γ p) (hFinMod 𝔥 τ)
def BoundedAutomorphicZilberPink : Prop := ∀ g (𝔥 : Lie g) (G : Type) [Group G] (a : G → CoordinateFamily g → CoordinateFamily g) j ν, GaussianFiltrationData 𝔥 a j ν → Lower2 𝔥 a →
  ∀ τ ∈ domain2 𝔥, ZilberPinkHolds2 (domain2 𝔥) (boundedAutomorphicForms 𝔥 a j ν ⊤) (IsSpecialSet 𝔥 a ⊤) (fun p q => ∃ γ, q = a γ p) (hFinMod 𝔥 τ)
def AutomorphicZilberPinkReduction : Prop := AutomorphicClosedSetCriterion → ArithmeticActionClosedSetCriterion → FiniteIndexZilberPink → BoundedAutomorphicZilberPink

namespace PeriodRepresentation
variable {n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ} (c : PeriodRepresentation L J₀ g m)
def rho2 (R : Type) [Field R] (x : Fin n → R) : MatrixFamily g R := ∑ i, x i • (c.ρ i).map (Rat.cast : ℚ → R)
def coordinateEmbedding2 (x : Fin n → ℝ) : MatrixFamily g ℝ := (2 : ℝ) • c.rho2 ℝ x + ∑ k, c.t k • toR (c.z k)
def logHeight2 : Lie g := LieSubalgebra.lieSpan ℚ _ (Set.range c.ρ ∪ Set.range c.z)
def Corresponds (τ : CoordinateFamily g) (x : Fin n → ℝ) : Prop := τ ∈ domain2 c.logHeight2 ∧ Siegel2.hcLe2 τ = c.coordinateEmbedding2 x
def GroupAction2 {Γ : Subgroup (GL (Fin n) ℤ)} (a : Γ → CoordinateFamily g → CoordinateFamily g) : Prop := ∀ γ τ x, c.Corresponds τ x → c.Corresponds (a γ τ) (PureShimura2.act2 γ.1 x)
end PeriodRepresentation
def everyAtom (P : ∀ {g n m : ℕ} {L : LieLattice2 n} {J₀ : Fin n → ℝ}, PeriodRepresentation L J₀ g m → Prop) : Prop :=
  ∀ g n m (L : LieLattice2 n) J₀ (c : PeriodRepresentation L J₀ g m), J₀ ∈ periodPoints2 L → P c

def RepresentationIdentities : Prop := everyAtom fun {_ n m L J₀} c => IsAdmissibleExtension c.logHeight2 c.τ₀ ∧ c.Corresponds c.τ₀ J₀ ∧ complexDimension2 L J₀ = hFinMod c.logHeight2 c.τ₀ ∧ (killingMatrix2 L ℚ).det ≠ 0 ∧
  (∀ A, A ∈ c.logHeight2 ↔ ∃ (x : Fin n → ℚ) (y : Fin m → ℚ), A = c.rho2 ℚ x + ∑ k, y k • c.z k) ∧
  ∀ (R : Type) [Field R] [CharZero R], Function.Injective (c.rho2 R) ∧ Function.Injective (ad L R) ∧ ∀ x y,
    c.rho2 R (ad L R x *ᵥ y) = c.rho2 R x * c.rho2 R y - c.rho2 R y * c.rho2 R x ∧
    ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x ∧
    x ⬝ᵥ killingMatrix2 L R *ᵥ y = (ad L R x * ad L R y).trace ∧ (ad L R x)ᵀ * killingMatrix2 L R + killingMatrix2 L R * ad L R x = 0
def DomainPointsHaveHermitianLifts : Prop := everyAtom fun {_ _ _ L J₀} c => ∀ τ ∈ domain2 c.logHeight2, ∃ x ∈ hermitianDomain2 L J₀, c.Corresponds τ x
def HermitianPointsHaveDomainLifts : Prop := everyAtom fun {_ _ _ L J₀} c => ∀ x ∈ hermitianDomain2 L J₀, ∃ τ, c.Corresponds τ x
def AnalyticFrameCoordinates : Prop := everyAtom fun {g _ _ L J₀} c => ∃ (B : CoordinateFamily g → Frame2 L J₀) (T : Frame2 L J₀ → Fin g → Fin g → ℂ) (d : Frame2 L J₀ → ℂ),
  (∀ p q, IsHolomorphicAtIdentity (domain2 c.logHeight2) fun τ => B τ p q) ∧ AnalyticOn ℂ T {F | ∃ x, IsAdaptedFrame2 L J₀ x F} ∧
  AnalyticOn ℂ d {F | ∃ x, IsAdaptedFrame2 L J₀ x F} ∧ ∀ τ x, c.Corresponds τ x → IsAdaptedFrame2 L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * killingMatrix2 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * killingMatrix2 L ℂ * of (B c.τ₀) ∧
    ∀ F, IsAdaptedFrame2 L J₀ x F → of (T F) = τ ∧ ∃ u : Matrix _ _ ℂ, u.det ≠ 0 ∧ of F = of (B τ) * u ∧ d F = u.det
def FrameDeterminantBounds : Prop := everyAtom fun {g _ _ L J₀} c => ∀ B : CoordinateFamily g → Frame2 L J₀, (∀ τ x, c.Corresponds τ x → IsAdaptedFrame2 L J₀ x (B τ) ∧
    (of (B c.τ₀))ᴴ * killingMatrix2 L ℂ * of (B τ) = (of (B c.τ₀))ᴴ * killingMatrix2 L ℂ * of (B c.τ₀)) →
  hDivMul2 c.logHeight2 fun τ => ‖((of (B τ))ᴴ * killingMatrix2 L ℂ * of (B τ)).det‖
def UpperComparisonAndFiniteKernel : Prop := everyAtom fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → CoordinateFamily g → CoordinateFamily g),
  (∀ γ ∈ Γ, IsAut2 L J₀ γ) → c.GroupAction2 a → Upper c.logHeight2 a ∧ {γ | ∀ τ ∈ domain2 c.logHeight2, a γ τ = τ}.Finite
def LowerComparison : Prop := everyAtom fun {g n _ L J₀} c => ∀ (Γ : Subgroup (GL (Fin n) ℤ)) (a : Γ → CoordinateFamily g → CoordinateFamily g),
  IsArithmeticSubgroup L J₀ Γ → c.GroupAction2 a → Lower2 c.logHeight2 a
def LieSlicesAndActionCompatibility : Prop := everyAtom fun {g n _ L J₀} c => (∀ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) →
    ∃ 𝔨 ≤ c.logHeight2, ∀ τ x, c.Corresponds τ x → (τ ∈ domain2 𝔨 ↔ x ∈ PureShimura2.domain2 L J₀ U)) ∧
  (∀ 𝔨 ≤ c.logHeight2, (domain2 𝔨).Nonempty → ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧
    ∀ τ x, c.Corresponds τ x → (τ ∈ domain2 𝔨 ↔ x ∈ PureShimura2.domain2 L J₀ U)) ∧
  ∀ γ, IsAut2 L J₀ γ → ∃ (φ : c.logHeight2 ≃ₗ⁅ℚ⁆ c.logHeight2) (ψ : MatrixFamily g ℝ →ₗ[ℝ] MatrixFamily g ℝ), (∀ A : c.logHeight2, ψ (toR A.1) = toR (φ A).1) ∧
    ∀ x, c.coordinateEmbedding2 (PureShimura2.act2 γ x) = ψ (c.coordinateEmbedding2 x)
def HermitianZilberPinkReduction : Prop := AnalyticityAndNormalSums → BoundedAutomorphicZilberPink → RepresentationIdentities → DomainPointsHaveHermitianLifts → HermitianPointsHaveDomainLifts → AnalyticFrameCoordinates → FrameDeterminantBounds → UpperComparisonAndFiniteKernel → LowerComparison → LieSlicesAndActionCompatibility → ZilberPink2

end HermitianTransfer
