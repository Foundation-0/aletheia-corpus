module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.SurvivingTerms

@[expose] public section

namespace AbcFoundations.Diagonal.Step
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Comp (Lit)
open Fintype (card)
noncomputable section

theorem surviving_box_of_bins : ∃ l, 1 ≤ l ∧ ∀ [Val] {Fr : Frame} {T h i W W' N j k τ τ' w : ℕ} {p : BoxParameters} (Q J : Type) [Fintype Q]
    [Fintype J], card Q ≤ W → card J ≤ 2 ^ j * 64 * N → N ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ N * w → τ + 1 ≤ w → k + 6 ≤ w → j + τ ≤ τ' → 64 * l ^ 2 * (j + 1) ^ 5 * W ≤ l * (j + 1) * 2 ^ j * 64 * W' →
    PairCheckBoxes Fr T h i p W' (l * (j + 1) * 2 ^ j * 64 * N) τ' w →
    ∃ Good : (Bits T × Q × J → F) → Prop, (∀ S, wt S ≤ 64 * N * W * 2 ^ T → Good S) ∧
      Box Fr h i (p + ⟨0, l * 8 ^ j * 64 * (W * N) * (2 * w),
          l * 8 ^ j * 64 * (W * N) * (3 * w) + l * 8 ^ j * 64 * (W * N) * (2 * w), 0, 0⟩)
        fun y : Bits T → Q × J × ((Bool ⊕ Fin τ) ⊕ Fin w) → F =>
          ind (Good fun r => y r.1 (r.2.1, r.2.2, .inl (.inl true))) * PrT y := by
  obtain ⟨l₀, live⟩ := surviving_batch_reduction
  refine ⟨l₀ + 1, by omega, fun {_ Fr T h i W W' N j k τ τ' w p} Q J _ _ hQ hJ hN hW hWT hj hT hτ hk hτ' hc pb => ?_⟩
  have hl : l₀ ≤ l₀ + 1 := by omega
  have l0 : 0 < l₀ + 1 := by omega
  generalize l₀ + 1 = l at *
  obtain ⟨Q', J', _, _, Good, a1, a2, a3, a4⟩ := live T W (64 * N) j (k + 6) Q J (Fin τ) (Fin w) hQ
    (hJ.trans_eq (mul_assoc ..)) (by rw [pow_add]; omega) hW hWT hj
    (hT.trans (Nat.mul_le_mul (by omega) (by simp; omega)))
  have vol : l₀ * 8 ^ j * W * (64 * N) ≤ l * 8 ^ j * 64 * (W * N) :=
    le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right (8 ^ j * 64 * (W * N)) hl) |>.trans_eq (by ring)
  refine ⟨Good, a3, Box.use (a4.mono (Nat.mul_le_mul vol (by simp; omega)) le_rfl
    (Nat.mul_le_mul vol (by simp; omega))) (pb Q' J' _ _ ?_ ?_ (by simpa using hτ') (by simp))⟩
  · refine Nat.le_of_mul_le_mul_left (le_trans ?_ hc) (by positivity)
    calc _ = 64 * l * (j + 1) * (2 ^ j * card Q') := by ring
      _ ≤ 64 * l * (j + 1) * (l * (j + 1) ^ 4 * W) := Nat.mul_le_mul_left _ (a2.trans (by gcongr))
      _ = _ := by ring
  · rw [mul_assoc _ 64]
    exact a1.trans (by gcongr)

end
end AbcFoundations.Diagonal.Step
