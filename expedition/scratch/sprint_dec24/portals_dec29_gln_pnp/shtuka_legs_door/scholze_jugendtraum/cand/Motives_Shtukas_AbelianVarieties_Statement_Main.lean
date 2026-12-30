import Motives.Shtukas.AbelianVarieties.Statement.TateModule
import Motives.Shtukas.Statement.RankTwoEllipticCurves

noncomputable section
namespace ShtukaTheory.Abelian
open CategoryTheory Filter Weights.Statement ShtukaTheory.Statement
open scoped Quaternion

def TheoremB (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (K V : Type) [Field K] [NumberField K] [AddCommGroup V] [Module ℚ_[ℓ] V] [FiniteDimensional ℚ_[ℓ] V]
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V), IsNumberFieldGaloisRepresentation ρ → ρ.IsSemisimpleRepresentation → MostlySmallOverNumberField ρ (1 / 2) →
    ∃ V₀ V₁ : Subrepresentation ρ, IsCompl V₀ V₁ ∧ (Set.range V₀.toRepresentation).Finite ∧
      ∃ (n : ℕ) (A : AbelianVariety K), 0 < n ∧
        Nonempty (TateModule A (Representation.directSum fun _ : Fin n => V₁.toRepresentation))

def AbelianVariety.HasAction {K : Type} [Field K] (A : AbelianVariety K) (D : Type) [Ring D] : Prop :=
  ∃ (n : ℕ) (ρ : Representation ℚ_[2] (NumberFieldGaloisGroup K) (Fin n → ℚ_[2])) (S : TateModule A ρ)
    (r : D →+* Module.End ℚ_[2] (Fin n → ℚ_[2])), ∀ x, ∃ (m : ℕ) (φ : A.X ⟶ A.X),
      m ≠ 0 ∧ IsMonHom φ ∧ S.Induces S φ (m • r x)

def AbelianVariety.HasModule {K I : Type} [Field K] (A : AbelianVariety K) {q d : ℕ} [Fact q.Prime]
    (ρ : I → Representation (PadicAlgCl q) (NumberFieldGaloisGroup K) (Fin d → PadicAlgCl q)) : Prop :=
  ∃ (n : ℕ) (τ : Representation ℚ_[q] (NumberFieldGaloisGroup K) (Fin n → ℚ_[q])),
    Nonempty (TateModule A τ) ∧ Nonempty ((overClosure τ).Equiv (Representation.directSum ρ))

def RationalSystemQuaternionicRealization : Prop := ∀ (K : Type) [Field K] [NumberField K] (S : RationalSystem K),
  ∃ (a b : ℚ) (A : AbelianVariety K), 0 < a ∧ b ≠ 0 ∧ topologicalKrullDim A.X.left = 2 ∧ A.HasAction ℍ[ℚ, a, b] ∧
    ∀ (q) [Fact q.Prime], Nonempty (ℍ[ℚ_[q], a, b] ≃ₐ[ℚ_[q]] S.D q) ∧ A.HasModule fun _ : Fin 2 => S.ρ q

structure Newform (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] where
  Q : Place K → Polynomial M
  ρ (q : ℕ) [Fact q.Prime] : Reps q K M 2
  system (q) [Fact q.Prime] : IsSystem Q (ρ q)
  cuspidal (e : M →+* ℂ) : ∃ Λ, IsCuspidal 2 1 (fun v => rootsIn e (Q v)) Λ

def NewformOccurs : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (f : Newform K M),
  ∃ (n : ℕ) (A : AbelianVariety K), 0 < n ∧
    ∀ (q) [Fact q.Prime], A.HasModule fun i : (M →+* PadicAlgCl q) × Fin n => f.ρ q i.1

def NewformQuaternion : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] (f : Newform K M),
  (∀ N : Subfield M, (∀ᶠ v in cofinite, (f.Q v).nextCoeff ∈ N) → N = ⊤) →
  ∃ (a b : M) (A : AbelianVariety K), a ≠ 0 ∧ b ≠ 0 ∧ topologicalKrullDim A.X.left = (2 * Module.finrank ℚ M : ℕ) ∧
    A.HasAction ℍ[M, a, b] ∧ ∀ (q) [Fact q.Prime], A.HasModule fun i : (M →+* PadicAlgCl q) × Fin 2 => f.ρ q i.1

end ShtukaTheory.Abelian
