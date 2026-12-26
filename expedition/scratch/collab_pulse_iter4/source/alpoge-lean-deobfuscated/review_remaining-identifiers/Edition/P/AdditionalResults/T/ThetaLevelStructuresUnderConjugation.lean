/- Reading edition
Defines the data of a lattice, torsion subgroup and graph subgroup compatible with
conjugated level-four theta functions, plus the local holomorphy condition on conjugated
theta values and its torsion-compatible strengthening.
-/

import P.AdditionalResults.T.ThetaTorsionActionCompatibility
import P.AdditionalResults.T.ThetaDataAndBihomogeneousAddition
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

namespace Jacobian2.J

open Matrix AbelianVarietyArithmetic ThetaArithmetic ThetaArithmetic.T Torsion5 Transcendence.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : ComplexSubfield}
  {e : AlgNumbers →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

structure ConjugateThetaData (Ω : Matrix (Fin g) (Fin g) ℂ) (σ : RingAut ℂ) (Λ : AddSubgroup (Fin g → ℂ))
    (K : AddSubgroup (V (Fin g))) (G : AddSubgroup ((Fin g → ℂ) × V (Fin g))) : Prop where
  sg : CellAssignment Ω
  localShiftPoint : IsFullLattice2 Λ
  le : K ≤ standardLattice2 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ standardLattice2 g, m • l ∈ K
  left : ∀ z, ∃ a, (z, a) ∈ G
  right : ∀ a, ∃ z, (z, a) ∈ G
  fst : ∀ z, (z, 0) ∈ G ↔ z ∈ Λ
  snd : ∀ a, (0, a) ∈ G ↔ a ∈ K
  holomorphic : ∀ x, ∃ q : (Fin g → ℂ) → LayeredIndex (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (scaledTranslatedThetaChar 4 Ω a b)) = c • q z

def degreeClosure2 (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A) (σ : RingAut ℂ) (φ : A → A) : Prop :=
  ∀ x, ∃ q : (Fin g → ℂ) → LayeredIndex (Fin g) 4 → ℂ, ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ q z ∧
    ∀ a a', φ (j a) = j a' → remaining_condition Ω a' = z → ∃ c : ℂ, (fun b => σ (scaledTranslatedThetaChar 4 Ω a b)) = c • q z

structure GaloisUniformization (Ω : Matrix (Fin g) (Fin g) ℂ) (j : V (Fin g) →+ A)
    (φ : AbelianVarietyArithmetic.Invariant2 (e '' M) →* Module.End ℤ A) : Prop where
  sg : CellAssignment Ω
  ker : j.ker ≤ standardLattice2 g ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ standardLattice2 g, j (m • l) = 0
  mem : ∀ σ a, φ σ (j a) ∈ j.range
  tor : ∀ (n : ℕ) y, n ≠ 0 → n • y = 0 → ∃ S : Finset AlgNumbers, ∀ σ : AbelianVarietyArithmetic.Invariant2 (e '' M),
    (∀ z ∈ S, σ.1 (e z) = e z) → φ σ y = y
  holomorphic : ∀ σ, degreeClosure2 Ω j σ.1 (φ σ)

structure ContinuousTorsionAction {n : Type} [Fintype n] [DecidableEq n] (E : ℚ → AlgNumbers) (θ : RatCharSpace n → AlgNumbers)
    (Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)) : Prop where
  law : ∀ g (N : ℕ), N ≠ 0 → ∃ U, IsCompatibleTorsionAction E θ g.1 N U ∧ ∀ a : RatCharSpace n, N • a ∈ intLattice n → Φ g a = U a
  cont : ∀ N : ℕ, N ≠ 0 → ∃ S : Finset AlgNumbers, ∀ g : absoluteGaloisGroup M, (∀ z ∈ S, g.1 z = z) →
    ∀ y, N • y = 0 → Φ g y = y

end Jacobian2.J
