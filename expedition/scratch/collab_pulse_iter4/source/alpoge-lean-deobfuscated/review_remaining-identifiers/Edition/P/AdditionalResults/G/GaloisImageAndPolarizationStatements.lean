/- Reading edition
States Prop-level inputs about representations of a group on integral matrices, including
bounded quasi-inverses of homomorphisms, large determinant and full images modulo n,
uniqueness of complex structures, and bounded polarizations.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2
open Matrix Module
open Siegel2 (CoordinateFamily LaurentPoly)
open Siegel2.ThetaAndLieBounds (ComplexSubfield)
open GrowthBounds (ScaleAtLeast65536)
open Fintype (card)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : LatticeRepresentationData Γ ι) (L' : LatticeRepresentationData Γ κ)
def HasBoundedInverseDegree (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ a ∈ Hom L L' ⊤, HasScaledLeftInverse a 1 → ∃ a' ∈ Hom L' L ⊤, a' * a = N • 1
def ContainsCongruenceSubgroup (Δ : Subgroup Γ) : Prop := ∃ n, ∀ s, reduceMod4 n (L.ρ s) = 1 → s ∈ Δ
def BoundedImageSpanning (c D : ℕ) : Prop := ∀ Δ, ContainsCongruenceSubgroup L Δ → ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ (D * Δ.index + 2) ^ c ∧
  ∀ φ : Matrix ι ι (ZMod n), ∃ l : List Δ, N • φ = (l.map fun s => reduceMod4 n (L.ρ s)).sum
def GradingRep (M : ℕ) : Prop := ∀ (n : ℕ+) (a : Matrix ι ι (ZMod n)), a.det = 1 → (∃ Y : Matrix ι ι (ZMod n), a = 1 + M • Y) →
  ∃ s ∈ commutator Γ, reduceMod4 n (L.ρ s) = a
def HasLargeDeterminantImage (D : ℕ) : Prop := ∀ n : ℕ+, (n : ℕ).totient ≤ D * Nat.card (Set.range fun s => (reduceMod4 n (L.ρ s)).det)
def BoundedIndexData (X : ℕ) : Prop := ∀ n : ℕ+, Nat.card (GL ι (ZMod n)) ≤ X * Nat.card (Set.range fun s => reduceMod4 n (L.ρ s))
end

def ProjectionHomBoundStatement : Prop := ForallSchemePairs fun L L' => ∀ χ N, ArithmeticCompatibleForms χ L → Proj (Hom (L.sum2 L') (L.sum2 L') ⊤) N → HasBoundedInverseDegree L L' N
def InjectiveModAllStatement : Prop := ∀ (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] (a : Matrix κ ι ℤ),
  (∀ (n : ℕ+) p, intMatrixCast4 (ZMod n) a *ᵥ p = 0 → p = 0) → HasScaledLeftInverse a 1
def ComplexStructureDeterminedByHull : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (j j' : Matrix ι ι ℝ) E, j * j = -1 → j' * j' = -1 →
  IsPositiveAlternatingForm j E → IsPositiveAlternatingForm j' E → lieHullOfMatrix j = lieHullOfMatrix j' → IsLieAbelian (lieHullOfMatrix j) → j = j'
def PeriodStructureAbelianTransfer : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] g Λ (P P' : Matrix (Fin g) ι ℂ) j j', IsLatticePeriodMatrix Λ P j →
  IsLatticePeriodMatrix Λ P' j' → j * j = -1 ∧ (IsLieAbelian (lieHullOfMatrix j) → IsLieAbelian (lieHullOfMatrix j'))
def ExistsDualPolarizedRep : Prop := One fun {Γ ι} _ _ _ L => ∀ χ E, IsPolarizationForm2 χ L E → ∃ (L' : LatticeRepresentationData Γ ι) (E' : _) (t : ℕ), L'.j = -L.jᵀ ∧
  (∀ s, (L.ρ s)ᵀ * L'.ρ s = χ s • 1) ∧ IsPolarizationForm2 χ L' E' ∧ E ∈ Hom L L' ⊤ ∧ E' ∈ Hom L' L ⊤ ∧ 0 < t ∧ -E' * E = t • 1 ∧
    L'.jᵀ * intMatrixCast4 ℝ E' = (t : ℝ) • (L.jᵀ * intMatrixCast4 ℝ E)⁻¹
def PosDefOfTraceMoments : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q b c : Matrix ι ι ℝ), Q.PosDef → (Q * b).PosDef →
  (Q * c).IsSymm → (∀ k : ℕ, (c * c ^ k).trace = (b * c ^ k).trace) → (Q * c).PosDef
def BoundedTraceDualProjection : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (R X : ℕ) (U : AddSubgroup (Matrix ι ι ℤ)) (x : Matrix ι ι ℤ),
  ScaleAtLeast65536 R → card ι ≤ R → Small2 X (U : Set (Matrix ι ι ℤ)) → (∀ y ∈ U, (∀ z ∈ U, (y * z).trace = 0) → y = 0) →
    (∀ i j, |x i j| ≤ X) → ∃ N : ℕ, ∃ y ∈ U, 0 < N ∧ (∀ i j, |y i j| ≤ scale2 1 R X) ∧ ∀ z ∈ U, ((N • x - y) * z).trace = 0
def SmallPolarizationExists : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] h R X (τ : CoordinateFamily h) (j : Matrix ι ι ℝ) E w, Sc h R → IsComplexStructureRetract j τ →
  Core τ X → IsPositiveAlternatingForm j E → LaurentPoly (1 / (card ι + 1).factorial) (jᵀ * intMatrixCast4 ℝ E) w →
    ∃ E₀, IsPositiveAlternatingForm j E₀ ∧ ∀ a b, |E₀ a b| ≤ scale2 24 R X
def BoundedRiemannFormStatement : Prop := One fun L => ∀ h R X (τ : CoordinateFamily h) χ, Sc h R → IsComplexStructureRetract L.j τ → Core τ X → ArithmeticCompatibleForms χ L → IsometricProjectionBound (L.sum2 L) ⊤ X →
  ∃ E, IsPolarizationForm2 χ L E ∧ E.det ≤ scale2 30 R X
def DeterminantCriterion : Prop := ∀ (k : ComplexSubfield) (ι : Type) [Fintype ι] [DecidableEq ι] (L : LatticeRepresentationData (FixingAutomorphisms k) ι), card ι = 2 →
  FiniteDimensional ℚ k → HasSiegelModel k L → HasLargeDeterminantImage L (finrank ℚ k)
def GradingImpliesIndexBound : Prop := One fun {_ ι} _ _ _ L => ∀ M D, card ι = 2 → 0 < M → GradingRep L M → HasLargeDeterminantImage L D → BoundedIndexData L (D * M ^ 4)
def ExistsBoundedGrading : Prop := One fun {_ ι} _ _ _ L => ∀ R k D, card ι = 2 → ScaleAtLeast65536 R → BoundedImageSpanning L (GrowthBounds.E k R) D →
  ∃ M, 0 < M ∧ M ≤ scale2 (k + 5) R D ∧ GradingRep L M

end TorsionPoints2
