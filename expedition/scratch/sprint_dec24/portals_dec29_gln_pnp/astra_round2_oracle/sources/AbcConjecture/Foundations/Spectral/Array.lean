module

public import AbcConjecture.Foundations.Spectral.ArrayDefs
public import AbcConjecture.Foundations.Spectral.PlacedFunctional
import AbcConjecture.Foundations.Spectral.Array.Expansion

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

namespace SpectralArray
variable {g k : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q]

theorem array_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : Site g → ι → (Leg → Q) → ℚ) :
    arr (fun s => ∑ i, B s i) = ∑ i : Site g → ι, arr fun s => B s (i s) :=
  ArrayContraction.array_sum_eq_sum B
theorem abs_array_le (B : Site g → (Leg → Q) → ℚ) (x) : |(arr B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| :=
  ArrayContraction.abs_array_le_prod B x
theorem val_array_le {P : Type} (F : PFun P) (B : Site g → (Leg → Q) → ℚ) (Φ : Joint g → P) :
    F.val (at' (arr B) (Φ ∘ port)) ≤ ∑ s, F.val (at' (B s) (Φ ∘ arm s)) :=
  ArrayContraction.val_array_le_sum F B Φ

variable (L : Fin 3 → (Leg → Q) → ℚ)

theorem lanes_eq_sum_rest (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    lanes L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * rest L k τ M z :=
  ArrayContraction.lanes_eq_sum_rest L τ hμ z
theorem rest_congr (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : Leg → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : rest L k τ M z = rest L k τ M z' :=
  ArrayContraction.rest_congr L τ M h

theorem expand {e b : ℝ} (h : Split L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (End g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * pw j (lines g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ kept g k j A A', (tensorProdFamily (X := fun _ _ => Fin k → Q) (fun i => block L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') :=
  ArrayContraction.expand h g k j A A' θ

theorem exists_coarse_subst [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ e : End (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : End a → Fin n → Q,
      pw n (lines a Q) x = pw j (lines (a * h) (Fin k → Q)) fun e => r e (x (coarse e)) :=
  ArrayContraction.exists_coarse_subst hn

end SpectralArray

end AbcFoundations
