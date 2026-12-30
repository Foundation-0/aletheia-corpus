module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.InstanceStep
public import AbcConjecture.Foundations.DiagonalArgument.Boxes.SurvivingTerms
public import AbcConjecture.Foundations.DiagonalArgument.Nets.Size
import AbcConjecture.Foundations.DiagonalArgument.Boxes.InductiveStep.Sizes
import AbcConjecture.Foundations.DiagonalArgument.Boxes.InductiveStep.Bins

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

def stepP (x C K v w : ℕ) : BoxParameters := ⟨3, C * K * v * lg w, C * K * v * lg w, 0, x * v⟩

def BatchInductiveStep (x c c₂ C : ℕ) : Prop := ∀ (V : Val) (Fr : Frame) (T h i₀ i₁ v₀ K n : ℕ), BoxEnv V Fr x C T h i₀ i₁ v₀ K n →
  ∀ (i W W' N k τ w : ℕ) (p : BoxParameters), i₀ ≤ i → i + 3 ≤ i₁ → N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + 1) ≤ w → n ∣ w →
    48 * n ≤ w → 2 ^ (T / 2 + C) ≤ W → C * (W * N) ≤ 2 ^ T → T ≤ N * w → v₀ ≤ W * N * w → c * W ≤ c₂ * W' →
    PairCheckBoxes Fr T h (i + 3) p W' (c₂ * N) (τ + C) w → PairCheckBoxes Fr T h i (stepP x C K (W * N * w) w + p) W N τ (x * w)

private lemma add_add_swap (a b c : ℕ) : a + (b + c) = a + c + b := by omega

theorem shrink (e : ℕ) : ∃ x c c₂ C : ℕ, 2 ≤ c ∧ c ^ e ≤ x ∧ 2 ≤ c₂ ∧ c₂ ^ 2 ≤ 2 ^ C ∧ x ≤ C ∧ BatchInductiveStep x c c₂ C := by
  obtain ⟨l, l0, live⟩ := Step.surviving_box_of_bins
  obtain ⟨x, j, hj, hx⟩ := Step.exists_x e l
  obtain ⟨C₁, tr⟩ := @transfer Val.nil (x + 1) (2 * (x + 2)) (by omega)
  obtain ⟨C₂, ins⟩ := @inst_of Val.nil x C₁
  obtain ⟨E, hE⟩ : ∃ E, C₂ + 1 = E := ⟨_, rfl⟩
  obtain ⟨C, c1, c2, c3⟩ : ∃ C, (l * (j + 1) * 2 ^ j * 64) ^ 2 ≤ C ∧ 8 * (x + 2) + j + E ≤ C ∧
      400000 * (E + 2) + E * (2 * (1000 * (x + 1 + 2) ^ 2) + 6) + 5 * (l * 8 ^ j * 64) ≤ C :=
    ⟨_, le_max_left _ _, by rw [← max_le_iff]; exact le_max_right _ _⟩
  have p1 : 0 < l ^ 2 * (j + 1) ^ 5 := by positivity
  have p2 : 0 < l * (j + 1) * 2 ^ j := by positivity
  refine ⟨x, _, l * (j + 1) * 2 ^ j * 64, C, by rw [mul_assoc]; omega, hx, by omega, c1.trans Nat.lt_two_pow_self.le,
    by omega, ?_⟩
  rintro V Fr T h i₀ i₁ v₀ K n ⟨hF, hΔ, hT, -, -, hK, C₀, C₀', β, φ, ⟨-, hφ⟩, has, e1, e2, e3, e4⟩ i W W' N k τ w p
    i0 i1 hN hk hw nw n48 hW hWN hTw hv hc pb Q J Kt Kv _ _ _ _ hQ hJ hKt hKv
  have hEC : E ≤ C := by omega
  have hEw : E * (τ + 1) ≤ w := (Nat.mul_le_mul_right _ hEC).trans hw
  have w1 : τ + C₂ + 1 ≤ w := by
    rw [← hE, add_mul, mul_add] at hEw; omega
  have w2 : k + 6 ≤ w := le_trans (by omega) ((Nat.mul_le_mul_right _ (show 6 ≤ C by omega)).trans hw)
  have N1 : 1 ≤ N := Nat.pos_of_ne_zero fun o => by rw [o] at hTw; omega
  have hCW : C ≤ W := (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))).trans hW
  have hWT : W ≤ 2 ^ T :=
    (Nat.le_mul_of_pos_right _ N1).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hWN)
  have hCT : T / 2 + C ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hWT)
  have hNt : C ≤ 2 ^ T * W * N :=
    hCW.trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_mul_of_pos_right _ N1))
  have hv' : v₀ * 2 ^ T ≤ 2 ^ T * W * N * w := (Nat.mul_le_mul_right _ hv).trans_eq (by ring)
  have ws : w ≤ K * w * lg w :=
    (Nat.le_mul_of_pos_left _ hK).trans (Nat.le_mul_of_pos_right _ (by unfold lg; positivity))
  have quad := fun i' x' a b c => hφ V Fr.D i' w x' (has i' a b) e4 nw n48 c
  have HI := ins V Fr.D i _ w _ (Step.remG_mono (rem_of (quad i x i0 (by omega) (by omega)) ws)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))) fun x' a =>
      tr V Fr.D (i + 1) _ x' w _ a (swap_of (quad (i + 1) x' (by omega) (by omega) a) a ws)
  have fits := Step.fourWordCrossingSizes_fits (K := K) (by omega) (show 1 ≤ w by omega) hNt
    (e1.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hv')) e2 e3
  have step := Step.batch HI (hF.sub i0 (by omega) i1) Q J Kt hQ hJ hN hKt hk (by omega) (by omega) hEw
    (le_trans (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ hEC) hWN)
    (Step.fits_mono fits (by rw [mul_left_comm]; exact Nat.mul_le_mul_right _ hEC)) (Nat.mul_div_le _ _)
    (hΔ.trans hv') le_rfl fun J' _ hJ' => live Q J' hQ (hJ'.trans (Nat.mul_le_mul_right _ hj)) hN
      ((Nat.pow_le_pow_right two_pos (by omega)).trans hW) hWT (by omega) hTw w1 w2 (by omega) hc pb
  obtain ⟨b1, b2⟩ := Step.books (U := C * K * (W * N * w) * lg w) c3 (by omega) ws
    (Step.sq_le (by omega) hW (by omega) hTw) (by ring)
  refine Step.box_le (Step.box_payload (by simpa using hKv) step) rfl ?_ ?_ le_rfl (Nat.add_le_add_right ?_ _)
  · exact le_trans (le_of_eq (add_add_swap ..)) (Nat.add_le_add_right b1 p.cm)
  · exact le_trans (le_of_eq (add_add_swap ..)) (Nat.add_le_add_right b2 p.s)
  · exact le_of_eq (show W * (N * (x * w)) = x * (W * N * w) by ring)

end
end AbcFoundations.Diagonal
