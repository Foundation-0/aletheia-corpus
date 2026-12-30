module

public import AbcConjecture.Foundations.DiagonalArgument.CrossingsGadget.FourWordCrossing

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
variable [Val]

def StOf {R : Type} (a : Bool ⊕ R → F) (s : UseState) : Prop := ∀ c, a (.inl c) = ind (s = some c)
def hv {R : Type} (a : Bool ⊕ R → F) : ℕ := wt fun c => a (.inl c)

def Swap (D i : ℕ) (p : UseSizes) (x x' w s : ℕ) : Prop :=
  ∃ A : Bool → (((Bool ⊕ Fin (2 * x + 1)) ⊕ (Bool ⊕ Fin (2 * x + 1)) × Fin w) ⊕ Bool × Ln x' w → F) → WeightRing,
  (∀ b, IsPlainNet s (A b)) ∧ (∀ b y, VariablesInRange i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ b a θ y, A b (Sum.elim (Sum.elim a θ) y) ≠ 0 → (∀ j k, a j = 0 → θ (j, k) = 0) ∧ hv a ≤ 1) ∧
  (∀ y : Bool × Bool × Ln x' w → F, Tri D i p (∀ b k, y (b, false, k) = y (!b, true, k)) fun t =>
    ∑ a, ind (StOf a t) * ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))) ∧
  ∀ a, Cut (fun q : Bool × Bool × Ln x' w => q.2.1) (2 * (x' * w) + 4 * w - wt a * w + (2 * x + 2) * w * hv a)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim a θ) fun q => y (b, q))

abbrev HalfAxisShareIndex (x w : ℕ) := Bool × Σ c : Fin (x + 2), Ln c w
def WireRemoval (D i : ℕ) (p : UseSizes) (x w s : ℕ) : Prop :=
  ∃ A : Bool → ((((Bool ⊕ Fin (x + 1)) ⊕ Bool × Fin (x + 2)) ⊕ (Bool ⊕ Fin (x + 1)) × Fin w) ⊕
    (Ln x w ⊕ HalfAxisShareIndex x w) ⊕ Bool × Ln x w → F) → WeightRing,
  (∀ b, IsPlainNet s (A b)) ∧ (∀ b y, VariablesInRange i (i + 1) (A b y) ∧ nrm D (A b y) ≤ 2 ^ (2 * s)) ∧
  (∀ u y t t', A true (Sum.elim u (Sum.elim y t)) = A true (Sum.elim u (Sum.elim y t'))) ∧
  (∀ b a m θ y σ t, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim y σ) t)) ≠ 0 →
    (∀ j k, a j = 0 → θ (j, k) = 0) ∧ (∀ h c k, m (h, c) = 0 → σ (h, ⟨c, k⟩) = 0) ∧
    (∀ h, wt (fun c => m (h, c)) ≤ 1) ∧ hv a ≤ 1 ∧ wt a ≤ 1 + (x + 1) * hv a) ∧
  (∀ (y : Bool → Ln x w → F) t, Tri D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, ind (StOf a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))) ∧
  ∀ h a m, Cut (Sum.elim (fun q : Bool × (Ln x w ⊕ HalfAxisShareIndex x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
      fun q : Bool × Ln x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))

end
end AbcFoundations.Diagonal
