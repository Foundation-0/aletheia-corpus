/- Reading edition
Defines arithmetic theta systems, invariant sections, and compatible projections, and
formulates reduction and counting principles for bounding fixed classes and rational
torsion.
-/

import P.Periods.C.ConditionalUniformTorsionBounds
import P.Periods.T.ThetaNullHeightStatements
import P.AdditionalResults.R.RationalThetaAxiomsAndCoords

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField

section
variable {g : ℕ} (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (RatCharSpace (Fin g)))

def IsLatticeSection (q : ℕ) (F : V (Fin g) → ℂ) : Prop := IsHolomorphicAtIdentity Ω q F ∧ ∀ l ∈ L, translateWitt q (withTensor l) F = F

noncomputable def scaledTranslatedTheta (r : ℕ) (t : RatCharSpace (Fin g)) (a : V (Fin g)) : ℂ := translateWitt 1 (withTensor t) (thetaChar Ω) ((r : ℝ) • a)

variable {L}

def HasLabelSymmetry (u : AddMonoid.End (RatCharSpace (Fin g) ⧸ L)) (n : ℕ) (a a' : RatCharSpace (Fin g)) : Prop :=
  u ((n : ℚ)⁻¹ • a : RatCharSpace (Fin g)) = ((n : ℚ)⁻¹ • a' : RatCharSpace (Fin g))

def ConjugateOnRationalClasses (σ : RingAut ℂ) (u : AddMonoid.End (RatCharSpace (Fin g) ⧸ L)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ a, ∃ n ≠ 0, ∀ a', HasLabelSymmetry u n a a' → σ (F (withTensor a)) = F' (withTensor a')

end

structure ArithmeticThetaSystem (g k : ℕ) (Γ : Subgroup (RingAut ℂ)) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  lattice : AddSubgroup (RatCharSpace (Fin g))
  action : Γ →* AddMonoid.End (RatCharSpace (Fin g) ⧸ lattice)
  siegelProof : CellAssignment Ω
  ne_zero : k ≠ 0
  le : lattice ≤ intLattice _
  exponent : ∀ l ∈ intLattice _, k • l ∈ lattice
  pairing : ∀ (σ : Γ) a b, ∃ n ≠ 0, ∀ a' b', HasLabelSymmetry (action σ) n a a' → HasLabelSymmetry (action σ) n b b' →
    σ.1 (ex (hyPolar a b : ℚ)) = ex (hyPolar a' b' : ℚ)
  conjugate : ∀ σ : Γ, ∃ r ≠ 0, ∃ F ≠ 0, ∃ F', IsLatticeSection Ω lattice (r ^ 2) F ∧ IsLatticeSection Ω lattice (r ^ 2) F' ∧
    ConjugateOnRationalClasses σ.1 (action σ) F F'

namespace ArithmeticThetaSystem
variable {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ArithmeticThetaSystem g k Γ)

def fix_target_keys : Set (RatCharSpace (Fin g) ⧸ X.lattice) := {y | ∀ σ, X.action σ y = y}

def VanishingOnFixedImpliesZero (r : ℕ) : Prop := ∀ F, IsLatticeSection X.Ω X.lattice (r ^ 2) F →
  (∀ a : RatCharSpace (Fin g), (a : RatCharSpace (Fin g) ⧸ X.lattice) ∈ X.fix_target_keys → F (withTensor a) = 0) → F = 0

structure CompatibleProjection (p : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g)) (c : ℕ) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, remaining_condition X.Ω (withTensor (p a)) = N *ᵥ remaining_condition X.Ω (withTensor a)
  adjoint : ∀ a b, hyPolar (p a) b = hyPolar a (p b)
  idempotent : ∀ a, p (p a) = p a
  proper : p ≠ LinearMap.id
  denominator : ∀ l ∈ X.lattice, c • p l ∈ X.lattice
  bounded_images_form_sublattice : ∀ σ a, ∃ a', X.action σ (p a) = p a'

end ArithmeticThetaSystem

def TorsionReductionToThetaSystems : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (t : ℕ) (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K),
  dim A + Module.finrank ℚ K ≤ t → ∃ (Γ : _) (X : ArithmeticThetaSystem (8 * dim A) 1 Γ), Γ.index ≠ 0 ∧ Γ.index ≤ D t ∧
    {P : GeometricPoint2 A | IsOfFinAddOrder P ∧ ∀ s : absoluteGaloisGroup K, s • P = P}.encard ≤ X.fix_target_keys.encard

def FullGroupFixedClassReduction : Prop := ∀ g Γ (X : ArithmeticThetaSystem g 1 Γ), Γ.index ≠ 0 →
  ∃ Y : ArithmeticThetaSystem (g * Γ.index) 1 ⊤, X.fix_target_keys.encard ≤ Y.fix_target_keys.encard

def IsogenyTorsionBound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ g k r t Γ (X : ArithmeticThetaSystem g k Γ), g + k + r ≤ t → r ≠ 0 →
  Even r → ¬ X.VanishingOnFixedImpliesZero r → ∃ p, X.CompatibleProjection p (H t).factorial ∧
    ∀ y ∈ X.fix_target_keys, ∃ a, (H t).factorial • y = (p a : RatCharSpace (Fin g))

def ProjectionDimensionReduction : Prop := ∀ g k c Γ (X : ArithmeticThetaSystem g k Γ) p, c ≠ 0 → X.CompatibleProjection p c →
  ∃ g' < g, ∃ Y : ArithmeticThetaSystem g' (k * k * c) Γ,
    {y ∈ X.fix_target_keys | ∃ a, y = (p a : RatCharSpace (Fin g))}.encard ≤ Y.fix_target_keys.encard

def SeparatedFixedClassBound : Prop := ∀ e C, HeightFunctions.EliminationBound e C → ∃ r B : ℕ → ℕ,
  (Computable e → Computable₂ C → Computable r ∧ Computable B) ∧ ∀ t, r t ≠ 0 ∧ Even (r t) ∧
    ∀ g k (X : ArithmeticThetaSystem g k ⊤), g + k ≤ t → X.VanishingOnFixedImpliesZero (r t) → X.fix_target_keys.encard ≤ B t

end PeriodLatticeRealization
