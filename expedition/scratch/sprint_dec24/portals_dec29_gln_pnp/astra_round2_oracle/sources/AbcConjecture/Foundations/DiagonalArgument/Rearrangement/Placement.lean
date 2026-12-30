module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Dealing
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Cycles
import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Placement.Words
import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Placement.GreedyMatching
import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Placement.Gathering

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
attribute [local instance] Val.nil

theorem match_keys : ∃ c, ∀ (J Kk Kv : Type) [Fintype J] [Fintype Kk] [Fintype Kv] (q : ℕ), 0 < q →
    ∃ μ : (Bool × J × Option Kk → F) → J → Option J,
      (∀ k a b s, μ k a = some s → μ k b = some s → a = b) ∧
      (∀ k a s, μ k a = some s → k (false, a, none) = 1 ∧ k (true, s, none) = 1 ∧
        ∀ t, k (false, a, some t) = k (true, s, some t)) ∧
      (∀ k (γ : Kk → F), q * #{a | k (false, a, none) = 1 ∧ (∀ t, k (false, a, some t) = γ t) ∧ μ k a = none} ≤ card J ∨
        q * #{s | k (true, s, none) = 1 ∧ (∀ t, k (true, s, some t) = γ t) ∧ ∀ a, μ k a ≠ some s} ≤ card J) ∧
      IsPlainNet (c * q ^ 2 * card J * (card Kk + card Kv + 1)) fun x : Bool × J × Option Kk ⊕ J ⊕ Bool × J × Kv → F =>
        ind ((∀ a, x (.inr (.inl a)) = ind (μ (fun p => x (.inl p)) a ≠ none)) ∧
          ∀ s v, x (.inr (.inr (true, s, v))) = moved (fun _ => 1) (μ fun p => x (.inl p))
            (fun a => x (.inr (.inr (false, a, v)))) (some s)) := match_keys'

theorem place_words : ∃ c, ∀ (T B π q b R : ℕ), 0 < q → 0 < B → B ≤ 2 ^ b → b ≤ T →
    q * B * 2 ^ (T / 2 + 3) ≤ B * π → B * π ≤ 2 ^ T → c * (Nat.log 2 q + 1) * B * (B * π) ≤ q * R → R ≤ B * π →
    ∃ ψ : (Bits T × Fin B × Fin π → Fin b → F) → Bits T × Fin B × Fin π → Bits T × (Fin B × Fin π ⊕ Fin R),
      (∀ k, (∀ γ : Fin B, #{o | nv (k o) = γ} ≤ (π + 1) * 2 ^ T) → (∀ o, nv (k o) < B) →
        (ψ k).Injective ∧ ∀ o g p, ψ k o = (g, .inl p) → nv (k o) = p.1) ∧
      ∀ (Kv : Type) [Fintype Kv], ∃ Θ : (Bits T → (Fin B × Fin π) × Fin b ⊕ (Fin B × Fin π ⊕ Fin B × Fin π ⊕ Fin R) × Kv → F) → WeightRing,
        HasCoverNet (c * q ^ 2 * (B * π) * (card Kv + (T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin B,
          #{o : Bits T × Fin B × Fin π | nv (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (π + 1) * 2 ^ T) →
          (∀ o : Bits T × Fin B × Fin π, nv (fun t => x o.1 (.inl (o.2, t))) < B) →
          Θ x = ind (∀ g p v, x g (.inr (.inr p, v)) = moved (fun _ => 1) (ψ fun o t => x o.1 (.inl (o.2, t)))
            (fun o => x o.1 (.inr (.inl o.2, v))) (g, p)) :=
  let ⟨_, h⟩ := match_keys
  Place.place_words_of h

theorem gather {T' l T : ℕ} (ε : Bits T' × Bits l ≃+ Bits T) (Q : Type) [Fintype Q] (S : Bits l → Prop) :
    IsSingleAdviceNet (1000 * (l + 1) * 2 ^ l * card Q) T fun x : Bits T → Bits l × Q ⊕ Q × {j // S j} → F =>
      ind (∀ g' a q j, x (ε (g', a)) (.inr (q, j)) = x (ε (g', j.1)) (.inl (a, q))) := gather' ε Q S

end
end AbcFoundations.Diagonal
