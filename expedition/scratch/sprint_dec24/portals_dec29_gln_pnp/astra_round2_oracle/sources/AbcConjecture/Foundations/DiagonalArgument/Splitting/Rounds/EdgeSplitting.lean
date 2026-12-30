module

public import AbcConjecture.Foundations.DiagonalArgument.Splitting.Rounds.SideConditions

@[expose] public section

namespace AbcFoundations.Diagonal.Splitting
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {hyp : FilteredAlphabet → UseSizes → ℕ → Prop}

private lemma splitting_potential_le {x d r c t : ℕ} {Ψ Φ nX : ℝ} (hr : 0 < r) (hx : x ≤ nX) (hΦ : x * d * Ψ ≤ Φ)
    (ht : d * r * c ≤ t) : x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) ≤ 2 * Φ + t * nX ^ 2 := by
  have hr' : (r : ℝ) ≠ 0 := by positivity
  have ht' : (d * r * c : ℝ) ≤ t := by exact_mod_cast ht
  calc x * (d * r : ℕ) * ((1 + 1) * (Ψ / r) + c * x) = 2 * (x * d * Ψ) + d * r * c * x ^ 2 := by
        push_cast; field_simp; ring
    _ ≤ 2 * Φ + t * nX ^ 2 := by gcongr

lemma split_kinds (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) : ∃ c', ∀ (𝒜 : SplittingSetting) (X : Type) [Fintype X]
    (π : D → Equiv.Perm X) (nR N K B : ℕ) (Ψ : ℝ), NormalizedState 𝒜 c nR N (pe π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → NormalizedState 𝒜 c' nR (N + 6 * B) (pe fun k : Σ _ : D, Fin r => π k.1) (c' * (K + 1))
      ((1 + 1) * (Ψ / r) + c' * card X) := by
  obtain ⟨c', hn⟩ := norm D Unit (fun _ => r) (fun _ => hr) c one_pos
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ h hK hB => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, lab, V, cardR, ref, state, obs, load, sq⟩ := h
  refine (hn 𝒜 X X R Λ (pe π) (fun k _ o ω => (n k o ω, (false, true), cl k)) K N B (Ψ / r) lab V ref (pe_injective _)
    (fun k _ o => (obs k o).map (·, (false, true), cl k)) (state.congr (by simp)) (fun k _ => load k) hK
    (fun ω hω => ?_) fun ω hω => ?_).mono le_rfl cardR le_rfl le_rfl le_rfl
  · simpa using l1 (sq ω hω) hB
  · simp only [← sum_div]
    gcongr
    simpa [Bd.w] using sq ω hω

lemma mvStep_split (D : Type) [Fintype D] {r : ℕ} (hr : 0 < r) (c : ℕ) :
    ∃ t, MvStep hyp D (Σ _ : D, Fin r) 0 2 1 c t 0 := by
  obtain ⟨c', hn⟩ := split_kinds D hr c
  obtain ⟨t, h1, h6, hd⟩ : ∃ t, c' ≤ t ∧ 6 ≤ t ∧ card D * r * c' ≤ t :=
    ⟨c' + 6 + card D * r * c', by omega, by omega, by omega⟩
  refine ⟨t, fun 𝒜 nR N K nY s B nX Φ _ _ _ sd hΦ H => ?_⟩
  obtain ⟨X, _, _, π, Ψ, cardX, ⟨Y, _, e, cardY, comm⟩, state, pot⟩ := H
  refine ⟨X, _, ‹_›, fun k => π k.1, _, by rwa [one_mul],
    ⟨Y, _, e, cardY.trans (Nat.le_mul_of_pos_left _ (by omega)), fun k => comm _⟩,
    (hn 𝒜 X π nR N K B Ψ state (sd.load_of_le h1) (pot.trans hΦ)).mono h1 (Nat.le_add_right _ _) (by gcongr)
      (by gcongr) le_rfl, ?_⟩
  have cardD : card (Σ _ : D, Fin r) = card D * r := by simp
  rw [cardD]
  exact splitting_potential_le hr cardX pot hd

end
end AbcFoundations.Diagonal.Splitting
