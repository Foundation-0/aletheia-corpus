import Motives.Weights.Statement

noncomputable section
namespace ShtukaTheory.Statement
open Weights.Statement NumberField Filter Polynomial TensorProduct WeierstrassCurve
open scoped Quaternion

variable (K : Type) [Field K] [NumberField K]

structure RationalSystem where
  ρ (q : ℕ) [Fact q.Prime] : Representation (PadicAlgCl q) (NumberFieldGaloisGroup K) (Fin 2 → PadicAlgCl q)
  continuous (q) [Fact q.Prime] : IsContinuous (ρ q)
  irreducible (q) [Fact q.Prime] : (ρ q).IsIrreducible
  det (q) [Fact q.Prime] (σ) : LinearMap.det (ρ q σ) = algebraMap ℚ_[q] _ (χ q σ)
  bad : Finset (Place K)
  a : Place K → ℤ
  bound : ∃ C : ℕ, ∀ v ∉ bad, |a v| ≤ ResidueFieldSize v ^ C
  unramified (q) [Fact q.Prime] : ∀ v ∉ bad, ↑q ∉ v.asIdeal → ∀ σ, IsInertiaAt v σ → ρ q σ = 1
  trace (q) [Fact q.Prime] : ∀ v ∉ bad, ↑q ∉ v.asIdeal → ∀ σ, IsFrobeniusAt v σ → LinearMap.trace _ _ (ρ q σ) = a v

variable {K}

open Classical in
def IsTateModule (E : WeierstrassCurve K) {q : ℕ} [Fact q.Prime]
    (ρ : Representation (PadicAlgCl q) (NumberFieldGaloisGroup K) (Fin 2 → PadicAlgCl q)) : Prop :=
  ∃ (point : (Fin 2 → ℚ_[q]) →+ (E.baseChange (AlgebraicClosure K)).toAffine.Point)
    (g : (Fin 2 → PadicAlgCl q) ≃ₗ[PadicAlgCl q] (Fin 2 → PadicAlgCl q)),
    (∀ P, P ∈ point.range ↔ ∃ n : ℕ, q ^ n • P = 0) ∧ (∀ x, point x = 0 ↔ ∀ i, ‖x i‖ ≤ 1) ∧
    ∀ (σ : NumberFieldGaloisGroup K) x, ∃ y, ρ σ (g (algebraMap _ _ ∘ x)) = g (algebraMap _ _ ∘ y) ∧
      point y = Affine.Point.map (W' := E) σ.toAlgHom (point x)

namespace RationalSystem
variable (S : RationalSystem K)

def D (q : ℕ) [Fact q.Prime] : Subalgebra ℚ_[q] (Module.End (PadicAlgCl q) (Fin 2 → PadicAlgCl q)) :=
  Algebra.adjoin ℚ_[q] (Set.range (S.ρ q))

def IsElliptic : Prop := ∃ E : WeierstrassCurve (𝓞 K), E.Δ ≠ 0 ∧
  (∀ (q) [Fact q.Prime], IsTateModule (E.baseChange K) (S.ρ q)) ∧
  ∀ᶠ v : Place K in cofinite, (Nat.card (E.map (Ideal.Quotient.mk v.asIdeal)).toAffine.Point : ℤ) = ResidueFieldSize v + 1 - S.a v

end RationalSystem

def SingleQuaternionAlgebraOverRat : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : RationalSystem K),
  ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ ∀ (q) [Fact q.Prime], Nonempty (ℍ[ℚ_[q], a, b] ≃ₐ[ℚ_[q]] S.D q)

def SplitSystemsComeFromEllipticCurves : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : RationalSystem K),
  (∀ (q) [Fact q.Prime], Nonempty (S.D q ≃ₐ[ℚ_[q]] Matrix (Fin 2) (Fin 2) ℚ_[q])) → S.IsElliptic

def RealEmbeddingEllipticRealization : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : RationalSystem K),
  Nonempty (K →+* ℝ) → S.IsElliptic

def SteinbergEllipticRealization : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : RationalSystem K),
  (∀ (q) [Fact q.Prime], ∃ (σ : NumberFieldGaloisGroup K) (x y : ℚ_[q]), x ≠ y ∧
    (S.ρ q σ).charpoly = (X - C (algebraMap _ _ x)) * (X - C (algebraMap _ _ y))) → S.IsElliptic

end ShtukaTheory.Statement
