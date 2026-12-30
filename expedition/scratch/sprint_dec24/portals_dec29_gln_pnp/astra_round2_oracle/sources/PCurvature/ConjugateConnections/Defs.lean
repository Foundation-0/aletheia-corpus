import PCurvature.Basic.Operations
import PCurvature.Hull.Use.Defs

noncomputable section
namespace PCurvatureTheory
open Polynomial Matrix Filter NumberField
open scoped PowerSeries

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

namespace Conjugate

def pair {R : Type*} [CommRing R] (h : Matrix ι ι R[X]) (Y : Matrix ι ι R⟦X⟧) : R⟦X⟧ := (h.map (fun a : R[X] => (a : R⟦X⟧)) * Y).trace

def flatAt (S : Sys F ι) (α : F) (hα : IsUnit (S.q.eval α)) (h : Matrix ι ι F[X]) : Matrix ι ι F⟦X⟧ :=
  h.map (fun a => ((taylor α a : F[X]) : F⟦X⟧)) * (S.shift α hα).fund

def pairs (κ : Type) (S T : Sys F ι) (α : F) (N W : ℕ) : Submodule F ((κ ⊕ κ) × Fin W → F) :=
  .span F {v | ∃ (hS : _) (hT : _), ∀ l, ∃ h h' : Matrix ι ι F[X],
    (∀ i j, (h i j).degree < N ∧ (h' i j).degree < N ∧ PowerSeries.X ^ N ∣ flatAt S α hS h i j - flatAt T α hT h' i j) ∧
    ∀ k, v (.inl l, k) = PowerSeries.coeff k (pair h S.fund) ∧ v (.inr l, k) = PowerSeries.coeff k (pair h' T.fund)}

end Conjugate

open Conjugate Hull in
structure Conjugates (S : (F ≃ₐ[ℚ] F) → Sys F ι) : Prop where
  isG (σ) : (S σ).IsG
  irred (σ) : (S σ).Irred
  tame (σ) : (S σ).Tame
  q_eq (σ) : (S σ).q = (S 1).q
  lucas (w : ℕ) (hw : 1 ≤ w) : ∃ h > (0 : ℝ), ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, ∀ 𝔭 : Ideal (𝓞 F), 𝔭.IsPrime → ↑p ∈ 𝔭 →
    ∀ φ : F ≃ₐ[ℚ] F, (∀ x : 𝓞 F, φ • x - x ^ p ∈ 𝔭) → ∀ σ, ∃ᶠ n : ℕ in atTop,
    ∃ (P : F[X]) (H : ι → ι → Matrix ι ι F[X]) (u v : ι → ι → Fin (w * (p * n)) → 𝓞 F),
      P.degree < (p * n : ℕ) ∧ (∀ i j a b, (H i j a b).degree < (p * n : ℕ)) ∧ (∃ i j k, u i j k ∉ 𝔭) ∧ ∀ i j k,
        u i j k = PowerSeries.coeff k ((P : F⟦X⟧) * (S (φ * σ)).fund i j) ∧
        v i j k = PowerSeries.coeff k (pair (H i j) (((S σ).map (φ : F →+* F)).expand p hp.ne_zero).fund) ∧ u i j k - v i j k ∈ 𝔭 ^ ⌊h * n⌋₊
  lengths (F' : Type) [Field F'] [NumberField F'] [IsGalois ℚ F'] (j : F →+* F') (α : F') (Q : ℕ) (hQ : Q ≠ 0) (fix : α ^ Q = α)
    (hα : ((S 1).q.map j).eval α ≠ 0) (σ : F ≃ₐ[ℚ] F) (τ : F' ≃ₐ[ℚ] F') : ∃ σ' : F ≃ₐ[ℚ] F, (∀ x, j (σ' x) = τ (j (σ x))) ∧
    ∀ (w : ℕ) (κ Λ : Type) [Fintype κ] [Fintype Λ] (f : Matrix Λ (κ ⊕ κ) (𝓞 F')) (𝔞 : Ideal (𝓞 F')), 𝔞 ≠ ⊥ → ∀ c : ℝ, ∀ ε > 0, ∀ᶠ N : ℕ in atTop,
      let Z σ := pairs κ ((S σ).map j) (((S σ).map j).expand Q hQ) α N (w * N)
      length (𝔞 ^ ⌊c * N⌋₊) (onJets₁ f _) (Z σ) ≤ length (𝔞 ^ ⌊c * N⌋₊) (onJets₁ (f.map (τ • ·)) _) (Z σ') + ε * (N : ℝ) ^ 2

end PCurvatureTheory
