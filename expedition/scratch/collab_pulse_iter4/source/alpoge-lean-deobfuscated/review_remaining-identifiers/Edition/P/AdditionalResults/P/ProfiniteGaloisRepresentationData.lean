/- Reading edition
Defines profinite integers, complex structure with profinite Galois representation,
morphism groups, isogeny, polarization forms and many uniform bound properties for
endomorphisms, projectors, torsion and Galois lifting.
-/

import P.AdditionalResults.L.LatticeOrdersAndComplexStructures
import P.AdditionalResults.I.IteratedExponentialTowerCalculus
import P.Siegel.E.ExplicitEstimateStatements
import P.Siegel.E.EffectiveTransferStatements

set_option autoImplicit false
noncomputable section
namespace TorsionPoints2
open Matrix
open Siegel2 (CoordinateFamily MatrixFamily SymplecticIndex siegelProof hcLe2 GaloisCompatibleData LaurentPoly)
open Siegel2.ThetaAndLieBounds (ComplexSubfield)
open GrowthBounds (ScaleAtLeast65536)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ProfiniteIntegers : Subring (∀ N : ℕ+, ZMod N) := ⨅ (N : ℕ+) (N' : ℕ+) (h : (N : ℕ) ∣ N'),
  RingHom.eqLocus ((ZMod.castHom h (ZMod N)).comp (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N'))
    (Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
def scale2 (k R X : ℕ) : ℕ := (X + 2) ^ GrowthBounds.E k R

section
variable {ι κ : Type}
abbrev intMatrixCast4 (R : Type) [Ring R] (a : Matrix κ ι ℤ) : Matrix κ ι R := a.map (Int.cast : ℤ → R)
def reduceMod4 (n : ℕ+) (u : Matrix κ ι ProfiniteIntegers) : Matrix κ ι (ZMod n) := u.map fun x => x.1 n
variable {R : Type} [Ring R]
theorem domainActionMatrix_add (a b : Matrix κ ι ℤ) : intMatrixCast4 R (a + b) = intMatrixCast4 R a + intMatrixCast4 R b := by ext; simp
theorem domainActionMatrix_neg (a : Matrix κ ι ℤ) : intMatrixCast4 R (-a) = -intMatrixCast4 R a := by ext; simp
theorem int_matrix_cast_mul {μ : Type} [Fintype ι] (a : Matrix κ ι ℤ) (b : Matrix ι μ ℤ) : intMatrixCast4 R (a * b) = intMatrixCast4 R a * intMatrixCast4 R b := by
  ext; simp [mul_apply]
end

structure LatticeRepresentationData (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] where
  j : Matrix ι ι ℝ
  ρ : Γ →* Matrix ι ι ProfiniteIntegers

variable {Γ Γ' ι κ : Type} [Group Γ] [Group Γ'] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (L : LatticeRepresentationData Γ ι) (L' : LatticeRepresentationData Γ κ)

def LatticeRepresentationData.sum2 : LatticeRepresentationData Γ (ι ⊕ κ) := ⟨fromBlocks L.j 0 0 L'.j, ⟨⟨fun s => fromBlocks (L.ρ s) 0 0 (L'.ρ s), by
  simp only [map_one, fromBlocks_one]⟩, fun s t => by simp [fromBlocks_multiply]⟩⟩
def LatticeRepresentationData.pow (μ : Type) [Fintype μ] [DecidableEq μ] : LatticeRepresentationData Γ (ι × μ) := ⟨blockDiagonal fun _ => L.j,
  ⟨⟨fun s => blockDiagonal fun _ => L.ρ s, by simp only [map_one]; exact blockDiagonal_one⟩, fun s t => by
    simp only [map_mul]; exact blockDiagonal_mul _ _⟩⟩
def LatticeRepresentationData.comap2 (r : Γ' →* Γ) : LatticeRepresentationData Γ' ι := ⟨L.j, L.ρ.comp r⟩
def LatticeRepresentationData.negateAndPrecompose (c : Γ →* Γ) : LatticeRepresentationData Γ ι := ⟨-L.j, L.ρ.comp c⟩
def LatticeRepresentationData.ofComplexStructure (j : Matrix ι ι ℝ) : LatticeRepresentationData Unit ι := ⟨j, 1⟩

def Hom (Δ : Subgroup Γ) : AddSubgroup (Matrix κ ι ℤ) where
  carrier := {a | intMatrixCast4 ℝ a * L.j = L'.j * intMatrixCast4 ℝ a ∧ ∀ s ∈ Δ, intMatrixCast4 ProfiniteIntegers a * L.ρ s = L'.ρ s * intMatrixCast4 ProfiniteIntegers a}
  zero_mem' := by simp [intMatrixCast4]
  add_mem' h k := ⟨by rw [domainActionMatrix_add, Matrix.add_mul, Matrix.mul_add, h.1, k.1], fun s m => by
    rw [domainActionMatrix_add, Matrix.add_mul, Matrix.mul_add, h.2 s m, k.2 s m]⟩
  neg_mem' h := ⟨by rw [domainActionMatrix_neg, Matrix.neg_mul, Matrix.mul_neg, h.1], fun s m => by
    rw [domainActionMatrix_neg, Matrix.neg_mul, Matrix.mul_neg, h.2 s m]⟩

def HasScaledLeftInverse (a : Matrix κ ι ℤ) (δ : ℕ) : Prop := 0 < δ ∧ ∃ a' : Matrix ι κ ℤ, a' * a = δ • 1
def IsometricMatch : Prop := Fintype.card ι = Fintype.card κ ∧ ∃ T ∈ Hom L L' ⊤, ∃ δ, HasScaledLeftInverse T δ
def IsPolarizationForm2 (χ : Γ → ProfiniteIntegers) (L : LatticeRepresentationData Γ ι) (E : Matrix ι ι ℤ) : Prop :=
  L.j * L.j = -1 ∧ IsPositiveAlternatingForm L.j E ∧ ∀ s, (L.ρ s)ᵀ * intMatrixCast4 ProfiniteIntegers E * L.ρ s = χ s • intMatrixCast4 ProfiniteIntegers E
def ArithmeticCompatibleForms (χ : Γ → ProfiniteIntegers) (L : LatticeRepresentationData Γ ι) : Prop := ∃ E, IsPolarizationForm2 χ L E
def TorsionMatrixCompatibility : Prop := ∀ s, ∀ a ∈ Hom L L' ⊥, ∃ a' ∈ Hom L L' ⊥, L'.ρ s * intMatrixCast4 ProfiniteIntegers a = intMatrixCast4 ProfiniteIntegers a' * L.ρ s
def Proj (U : AddSubgroup (Matrix ι ι ℤ)) (N : ℕ) : Prop := 0 < N ∧ ∀ x, ∃ y ∈ U, ∀ z ∈ U, ((N • x - y) * z).trace = 0
def IsometricProjectionBound (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ L₁ : LatticeRepresentationData Γ ι, IsometricMatch L₁ L → ∃ N ≤ X, Proj (Hom L₁ L₁ Δ) N
def IntegralAdjoints (Q : Matrix ι ι ℝ) (U : AddSubgroup (Matrix ι ι ℤ)) : Prop :=
  ∀ a ∈ U, ∃ (m : ℕ) (b : _), 0 < m ∧ b ∈ U ∧ Q * intMatrixCast4 ℝ b = m • ((intMatrixCast4 ℝ a)ᵀ * Q)
def IsSaturated2 (U : AddSubgroup (Matrix κ ι ℤ)) : Prop := ∀ (m : ℕ) a, 0 < m → m • a ∈ U → a ∈ U
def Stab (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) : Prop := ∀ s, ∀ p ∈ H, reduceMod4 n (L.ρ s) *ᵥ p ∈ H
def PreservesScaledSubgroup (n : ℕ+) (H : AddSubgroup (ι → ZMod n)) (x : Matrix ι ι ℤ) : Prop := ∀ m : ι → ℤ,
  (fun i => (m i : ZMod n)) ∈ H → ∃ m' : ι → ℤ, (fun i => (m' i : ZMod n)) ∈ H ∧ x *ᵥ m = (n : ℕ) • m'
def LevelFourRigidity (Δ : Subgroup Γ) (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, 0 < N ∧ N ≤ X ∧ ∀ x, PreservesScaledSubgroup n H x →
  ∃ y ∈ Hom L L Δ, PreservesScaledSubgroup n H y ∧ ∀ z ∈ Hom L L Δ, ((N • x - y) * z).trace = 0

def EndomorphismOrders (Δ : Subgroup Γ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (R : Subring (Matrix ι ι ℤ)), Order X R ∧ IsSaturated2 R.toAddSubgroup ∧
  ∀ a, a ∈ R ↔ γ.1 * a * γ⁻¹.1 ∈ Hom L L Δ
def BoundedGeneratorsAndForms (j : Matrix ι ι ℝ) (X : ℕ) : Prop := ∃ (γ : GL ι ℤ) (j₁ : Matrix ι ι ℝ) (E : Matrix ι ι ℤ),
  intMatrixCast4 ℝ γ.1 * j₁ = j * intMatrixCast4 ℝ γ.1 ∧ IsPositiveAlternatingForm j₁ E ∧ BoundedLieData X (lieHullOfMatrix j₁, E)
def EquivariantBasisChanges (Δ : Subgroup Γ) (X : ℕ) : Prop := (∃ a ∈ Hom L L' Δ, ∃ δ, HasScaledLeftInverse a δ) → ∃ a ∈ Hom L L' Δ, ∃ δ ≤ X, HasScaledLeftInverse a δ
def HomLiftBound (X : ℕ) : Prop := ∃ N, 0 < N ∧ N ≤ X ∧ ∀ (n : ℕ+) (φ : Matrix κ ι (ZMod n)),
  (∀ s, φ * reduceMod4 n (L.ρ s) = reduceMod4 n (L'.ρ s) * φ) → ∃ a ∈ Hom L L' ⊤, intMatrixCast4 (ZMod n) a = N • φ
def Sub (X : ℕ) : Prop := ∀ n H, Stab L n H → ∃ N, ∃ u ∈ Hom L L ⊤, 0 < N ∧ N ≤ X ∧ (∀ p, intMatrixCast4 (ZMod n) u *ᵥ p ∈ H) ∧
  ∀ p ∈ H, ∃ q, intMatrixCast4 (ZMod n) u *ᵥ q = N • p
def PairedBlockConstruction (X : ℕ) : Prop := ∀ n H, Stab L n H → (n : ℕ).Prime → X < n → ∃ u ∈ Hom L L ⊤,
  (∀ p, intMatrixCast4 (ZMod n) u *ᵥ p ∈ H) ∧ ∀ p ∈ H, intMatrixCast4 (ZMod n) u *ᵥ p = p
def CommutantGeneratedBound (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ φ : Matrix ι ι (ZMod n),
  (∀ u ∈ Hom L L ⊤, φ * intMatrixCast4 (ZMod n) u = intMatrixCast4 (ZMod n) u * φ) → ∃ l : List Γ, N • φ = (l.map fun s => reduceMod4 n (L.ρ s)).sum
def DiagonalTorsion (c : Γ →* Γ) (X : ℕ) : Prop := ∀ n : ℕ+, ∃ N, 0 < N ∧ N ≤ X ∧ ∀ p : ι → ZMod n,
  (∀ s, reduceMod4 n (L.ρ (c s)) *ᵥ p = reduceMod4 n (L.ρ s) *ᵥ p) → N • p = 0

def FixingAutomorphisms (k : ComplexSubfield) : Subgroup (RingAut ℂ) := fixingSubgroup (RingAut ℂ) (k : Set ℂ)
def IsGaloisTwistLift {h : ℕ} (σ : ℂ ≃+* ℂ) (τ : CoordinateFamily h) (u : MatrixFamily h ProfiniteIntegers) : Prop :=
  ∃ u', GaloisCompatibleData σ τ τ u' ∧ ∀ N : ℕ+, reduceMod4 N u = intMatrixCast4 (ZMod N) (u' N)
def HasSiegelModel (k : ComplexSubfield) (L : LatticeRepresentationData (FixingAutomorphisms k) ι) : Prop := ∃ (h : ℕ) (τ : CoordinateFamily h) (E : Matrix ι ι ℚ) (φ : Fin 8 → Matrix ι (SymplecticIndex h) ℤ),
  h = 4 * Fintype.card ι ∧ τ ∈ siegelProof h ∧ Eᵀ = -E ∧ ∑ i, (intMatrixCast4 ℚ (φ i))ᵀ * E * intMatrixCast4 ℚ (φ i) = J (Fin h) ℚ ∧
    (∀ i, intMatrixCast4 ℝ (φ i) * -hcLe2 τ = L.j * intMatrixCast4 ℝ (φ i)) ∧
    ∀ σ : FixingAutomorphisms k, ∃ u, IsGaloisTwistLift σ.1 τ u ∧ ∀ i, intMatrixCast4 ProfiniteIntegers (φ i) * u = L.ρ σ * intMatrixCast4 ProfiniteIntegers (φ i)
def IsComplexStructureRetract {h : ℕ} (j : Matrix ι ι ℝ) (τ : CoordinateFamily h) : Prop := ∃ (a : Matrix (SymplecticIndex h) ι ℤ) (b : Matrix ι (SymplecticIndex h) ℤ),
  b * a = 1 ∧ intMatrixCast4 ℝ a * j = -hcLe2 τ * intMatrixCast4 ℝ a ∧ intMatrixCast4 ℝ b * -hcLe2 τ = j * intMatrixCast4 ℝ b
def Over {h : ℕ} (k : ComplexSubfield) (τ : CoordinateFamily h) : Prop := τ ∈ siegelProof h ∧
  ∀ σ, Siegel2.ThetaAndLieBounds.Invariant2 k σ → ∃ (τ' : CoordinateFamily h) (u : _) (γ : Siegel2.SubFamily h), GaloisCompatibleData σ τ τ' u ∧ Siegel2.act2 γ.1 τ' = τ
def Core {h : ℕ} (τ : CoordinateFamily h) (X : ℕ) : Prop := Siegel2.IsReduced3 (1 / Siegel2.N.reduce2 h) τ ∧ ThetaMatrixArithmetic.Small2 (Siegel2.ThetaAndLieBounds.intStep (Siegel2.partner τ)) X
def IsComplexConjugation {k : ComplexSubfield} (c : FixingAutomorphisms k →* FixingAutomorphisms k) : Prop := ∀ σ z, (c σ).1 z = starRingEnd ℂ (σ.1 (starRingEnd ℂ z))
def Sc (h R : ℕ) : Prop := ScaleAtLeast65536 R ∧ ∀ h' ≤ h, GrowthBounds.ackermannBound2 (GrowthBounds.level2 h') ≤ R ∧ Siegel2.N.reduce2 h' ≤ R ∧ 4 * h' ≤ R

structure Good (k : ComplexSubfield) (r : FixingAutomorphisms k →* Γ) (χ : Γ → ProfiniteIntegers) (L : LatticeRepresentationData Γ ι) : Prop where
  right_base_of_compatible_forms : ArithmeticCompatibleForms χ L
  left_combined_of_linear_input : TorsionMatrixCompatibility L L
  final_consequence_of_base : HasSiegelModel k (L.comap2 r)
structure PairBoundConclusions {k : ComplexSubfield} (r : FixingAutomorphisms k →* Γ) (c : FixingAutomorphisms k →* FixingAutomorphisms k) (X : ℕ) : Prop where
  ord : ∀ Δ, EndomorphismOrders L Δ X
  third_joint_of_generation_and_bounds : BoundedGeneratorsAndForms L.j X
  iso : ∀ Δ, EquivariantBasisChanges L L' Δ X
  polynomial_map_height_bound : HomLiftBound L L' X
  sub : Sub L X
  paired_common_condition_proof : PairedBlockConstruction L X
  commutant_bound_of_pow_sub : CommutantGeneratedBound L X
  tor : DiagonalTorsion (L.comap2 r) c X

def One (P : ∀ {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι], LatticeRepresentationData Γ ι → Prop) : Prop :=
  ∀ (Γ ι : Type) [Group Γ] [Fintype ι] [DecidableEq ι] (L : LatticeRepresentationData Γ ι), P L
def ForallSchemePairs (P : ∀ {Γ ι κ : Type} [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ],
    LatticeRepresentationData Γ ι → LatticeRepresentationData Γ κ → Prop) : Prop :=
  ∀ (Γ ι κ : Type) [Group Γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (L : LatticeRepresentationData Γ ι) (L' : LatticeRepresentationData Γ κ), P L L'

end TorsionPoints2
