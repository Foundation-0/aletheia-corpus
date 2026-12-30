module
public import Mathlib

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Filter Topology

def RootsNearby : Prop :=
  ∀ q : Polynomial ℂ, q.Monic → ∀ z : ℂ, q.IsRoot z → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ q' : Polynomial ℂ, q'.Monic → q'.natDegree = q.natDegree →
      (∀ i, ‖q'.coeff i - q.coeff i‖ < δ) → ∃ z' : ℂ, q'.IsRoot z' ∧ ‖z' - z‖ < ε

def FiniteLiftNear : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (d : ℕ)
    (t : Fin d → A), AlgebraicIndependent ℂ t →
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range t)) A →
    ∀ (x₀ : A →ₐ[ℂ] ℂ) (s : ℕ → Fin d → ℂ), Tendsto s atTop (𝓝 fun i => x₀ (t i)) →
      ∃ x : ℕ → (A →ₐ[ℂ] ℂ), (∀ n i, x n (t i) = s n i) ∧
        ∀ a : A, Tendsto (fun n => x n a) atTop (𝓝 (x₀ a))

def ImagePrincipalOpen : Prop :=
  ∀ (B A : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (ι : B →ₐ[ℂ] A),
    Function.Injective ι → ∀ h : A, h ≠ 0 → ∃ u : B, u ≠ 0 ∧
      ∀ y : B →ₐ[ℂ] ℂ, y u ≠ 0 → ∃ x : A →ₐ[ℂ] ℂ, x h ≠ 0 ∧ x.comp ι = y

def PointsNearNonzero : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] (u : B), u ≠ 0 →
    ∀ y₀ : B →ₐ[ℂ] ℂ, ∃ y : ℕ → (B →ₐ[ℂ] ℂ), (∀ n, y n u ≠ 0) ∧
      ∀ b : B, Tendsto (fun n => y n b) atTop (𝓝 (y₀ b))

def ImageNear : Prop :=
  ∀ (B A : Type) [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra.FiniteType ℂ B]
    [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (ι : B →ₐ[ℂ] A),
    Function.Injective ι → ∀ h : A, h ≠ 0 → ∀ y₀ : B →ₐ[ℂ] ℂ,
      ∃ x : ℕ → (A →ₐ[ℂ] ℂ), (∀ n, x n h ≠ 0) ∧
        ∀ b : B, Tendsto (fun n => x n (ι b)) atTop (𝓝 (y₀ b))

def InvNotUnitOfNotIntegral : Prop :=
  ∀ (R K : Type) [CommRing R] [Field K] [Algebra R K] (r : K), r ≠ 0 → ¬ IsIntegral R r →
    ¬ IsUnit (⟨r⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
      Algebra.adjoin R ({r⁻¹} : Set K))

def IntegralOverIdealOfUnit : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] (m : ℕ) (s : Fin m → A) (r : A), r ≠ 0 →
    Ideal.span (Set.range fun j => (⟨algebraMap A (FractionRing A) (s j) /
        algebraMap A (FractionRing A) r, Algebra.subset_adjoin ⟨j, rfl⟩⟩ :
          Algebra.adjoin A (Set.range fun j => algebraMap A (FractionRing A) (s j) /
            algebraMap A (FractionRing A) r))) = ⊤ →
      ∃ p : Polynomial A, p.Monic ∧
        (∀ i, p.coeff i ∈ Ideal.span (Set.range s) ^ (p.natDegree - i)) ∧ p.eval r = 0

def BoundedIntegral : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (m k : ℕ)
    (s : Fin m → A) (r h : A) (C : ℝ), h ≠ 0 →
    (∀ φ : A →ₐ[ℂ] ℂ, φ h ≠ 0 → ‖φ r‖ ≤ C * (1 + ∑ j, ‖φ (s j)‖) ^ k) →
      IsIntegral (Algebra.adjoin ℂ (Set.range s)) r

def BoundedIntegralIdeal : Prop :=
  ∀ (A : Type) [CommRing A] [IsDomain A] [Algebra ℂ A] [Algebra.FiniteType ℂ A] (m : ℕ)
    (s : Fin m → A) (r h : A) (C : ℝ), h ≠ 0 →
    (∀ φ : A →ₐ[ℂ] ℂ, φ h ≠ 0 → ‖φ r‖ ≤ C * ∑ j, ‖φ (s j)‖) →
      ∃ p : Polynomial A, p.Monic ∧
        (∀ i, p.coeff i ∈ Ideal.span (Set.range s) ^ (p.natDegree - i)) ∧ p.eval r = 0

def FiniteLiftNearOf : Prop := RootsNearby → FiniteLiftNear

def PointsNearNonzeroOf : Prop := FiniteLiftNear → PointsNearNonzero

def ImageNearOf : Prop := ImagePrincipalOpen → PointsNearNonzero → ImageNear

def BoundedIntegralOf : Prop := ImageNear → InvNotUnitOfNotIntegral → BoundedIntegral

def BoundedIntegralIdealOf : Prop := ImageNear → IntegralOverIdealOfUnit → BoundedIntegralIdeal

end AbcNumberFields.ThetaHeights
