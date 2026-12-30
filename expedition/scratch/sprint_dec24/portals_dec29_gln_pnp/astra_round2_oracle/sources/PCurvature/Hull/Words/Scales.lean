import PCurvature.Hull.Words.Defs

noncomputable section
namespace PCurvatureTheory.Hull
open Filter Topology NumberField Module
open Fintype (card)

variable {F : Type} [Field F] [NumberField F] (m σ : Type) [Fintype m] [Fintype σ] [DecidableEq σ]

def Scales (ι : F →+* ℂ) : Prop :=
  ∀ (B : Bool → Box m σ) (A : ∀ b, (B b).I → (B b).J → F) (w : ℕ) (L a a' : Bool → ℝ), (∀ b, a b < a' b) → ∀ t > (0 : ℝ), ∀ t' > (0 : ℝ), ∀ ε > 0,
    let rank (a : Bool → ℝ) (n : ℕ) : ℝ := finrank F ↥(⨆ b, (B b).hull ι (A b) w (L b) (a b) n) / n ^ card σ
    ∀ᶠ N : ℕ in atTop, rank a ⌊t * N⌋₊ ≤ rank a' ⌊t' * N⌋₊ + ε

variable (F) in
def WordsScales (𝒰 : Ultrafilter ℕ) : Prop :=
  ∀ (γ α : Type) (share : γ → ℝ) (k : α → 𝓞 F) (M M' cut cut'), Fits 𝒰 share M cut → Fits 𝒰 share M' cut' →
  ∀ (B : Bool → Recipe F m σ γ α) (a a' : Bool → ℝ), (∀ b, a b < a' b) → ∀ ε > 0,
    let rank (a : Bool → ℝ) cut (n : ℕ) : ℝ := finrank F ↥(⨆ b, (B b).hull ⟨1, cut, k⟩ n (a b)) / n ^ card σ
    ∀ᶠ N : ℕ in 𝒰, rank a (cut N) (M N) ≤ rank a' (cut' N) (M' N) + ε

end PCurvatureTheory.Hull
