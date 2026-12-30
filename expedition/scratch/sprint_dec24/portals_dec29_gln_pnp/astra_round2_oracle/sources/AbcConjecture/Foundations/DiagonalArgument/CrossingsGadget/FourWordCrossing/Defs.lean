module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.BlockWords
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit nv vn nv_vn_of_lt_two_pow nv_lt_two_pow binaryValue_injective binaryValue_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

abbrev Ln (x w : ℕ) := Fin x × Fin w
def sdOf (v : Fin 4) (b : Bool) : Fin 4 := cond b (![2, 3, 3, 2] v) (![0, 0, 1, 1] v)

def fourWordCrossingParts {x w : ℕ} (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ Ln x w ⊕ Bool × Ln (x + 1) w → F) → WeightRing)
    (G : Bool → (Fin 4 × Ln x w → F) → WeightRing) (X : Fin 4 × Ln x w → F) (s : UseState) : WeightRing :=
  s.elim (∑ c, ∑ θ : Fin w → F, ∑ u : Fin 4 → Ln (x + 1) w → F,
    ∏ v, A c v (Sum.elim θ (Sum.elim (fun j => X (v, j)) fun p => u (sdOf v p.1) p.2))) fun b => G b X

def Quad [Val] (D i : ℕ) (p : UseSizes) (x w s : ℕ) : Prop :=
  ∃ (A : Fin (x + 1) → Fin 4 → (Fin w ⊕ Ln x w ⊕ Bool × Ln (x + 1) w → F) → WeightRing)
    (G : Bool → (Fin 4 × Ln x w → F) → WeightRing), (∀ c v, IsPlainNet s (A c v)) ∧ (∀ b, IsPlainNet s (G b)) ∧
    (∀ c v y, VariablesInRange i (i + 1) (A c v y) ∧ nrm D (A c v y) ≤ 2 ^ (2 * s)) ∧
    (∀ b y, nrm D (G b y) ≤ 2 ^ (2 * s)) ∧
    (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → (∀ k, y (.inl k) = y' (.inl k)) → c = c') ∧
    (∀ c v y, A c v y ≠ 0 → ∀ b j, (j.1.1 < c.1 ↔ b = true) → y (.inr (.inr (b, j))) = 0) ∧
    ∀ X, Tri D i p ((∀ j, X (0, j) = X (2, j)) ∧ ∀ j, X (1, j) = X (3, j)) (fourWordCrossingParts A G X)

def fourWordCrossingSizes (K x C C' β w : ℕ) : UseSizes := ⟨C * w / 32, (C + β) * x * w, C' * w / 32, K * w * lg w⟩

def IsUniversalCrossingTable (x K C C' β n : ℕ) (φ : (Fin (8 * n + 8) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + β) * n : ℕ)) ∧ ∀ (V : Val) (D i w x' : ℕ), V.Has i φ → (C + C' + β) * n ≤ D →
    n ∣ w → 48 * n ≤ w → x' ≤ x → Quad D i (fourWordCrossingSizes K x C C' β w) x' w (K * w * lg w)

end
end AbcFoundations.Diagonal
