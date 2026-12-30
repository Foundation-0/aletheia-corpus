module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.ThinConsistency.OneLevel

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ThinAux

variable {V : Val} {Fr : Frame} {T h i₀ i₁ K : ℕ}

lemma levels {b μ e A E D k₀ W₀ v₁ : ℕ} (H : Level V Fr T h i₀ i₁ K b μ e A E D k₀ W₀ v₁) (hF : Fr.Flat i₀ i₁ h)
    (K1 : 1 ≤ K) (μ0 : 0 < μ) (eE : e ≤ E) (A2 : 2 ≤ A) (hD : 4000 * (b + 1) ≤ D) (j : ℕ) : ∀ i W k, i₀ ≤ i →
    i + j * E ≤ i₁ → k < μ ^ j → k ≤ T → W₀ ≤ W → v₁ ≤ vol W k → A ^ j * D * vol W k ≤ 2 ^ T →
    ConsistencyCheckBoxes Fr T h i ⟨j * E, K * (A ^ j * D * vol W k), K * (A ^ j * D * vol W k) * (k₀ + 1) ^ 2, 0, A ^ j * D * vol W k⟩
      W (2 ^ (2 * k)) (b * k) := by
  have plain : ∀ j i W k, i₀ ≤ i → i + j * E ≤ i₁ → k ≤ k₀ →
      ConsistencyCheckBoxes Fr T h i ⟨j * E, K * (A ^ j * D * vol W k), K * (A ^ j * D * vol W k) * (k₀ + 1) ^ 2, 0, A ^ j * D * vol W k⟩
        W (2 ^ (2 * k)) (b * k) := fun j i W k hi hi' hk => by
    refine ThinConsistencyBoxes.mono (ThinConsistencyBoxes.plain le_rfl) ⟨Nat.zero_le _, Nat.zero_le _, ?_, le_rfl, Nat.zero_le _⟩ (flat_sub hF hi hi')
      le_rfl le_rfl le_rfl
    calc W * (1000 * 2 ^ (2 * k) * (b * k + 1) * (2 * k + 1) ^ 2)
        ≤ W * (1000 * 2 ^ (2 * k) * ((b + 1) * (k + 1)) * (2 * (k₀ + 1)) ^ 2) := by
          gcongr
          · linarith [b.zero_le, k.zero_le]
          · omega
      _ = 1 * (1 * (4000 * (b + 1)) * vol W k) * (k₀ + 1) ^ 2 := by rw [vol]; ring
      _ ≤ K * (A ^ j * D * vol W k) * (k₀ + 1) ^ 2 := by gcongr; exact Nat.one_le_pow _ _ (by omega)
  induction j with
  | zero => exact fun i W k hi hi' hk _ _ _ _ => plain 0 i W k hi hi' (by simp at hk; omega)
  | succ j ih =>
    intro i W k hi hi' hk hT hW hv hvol
    rcases le_or_gt k k₀ with hk₀ | hk₀
    · exact plain _ i W k hi hi' hk₀
    have A1 : 1 ≤ A ^ j := Nat.one_le_pow _ _ (by omega)
    have a1 : 2 * (D * vol W k) ≤ A ^ (j + 1) * D * vol W k :=
      calc 2 * (D * vol W k) = 1 * 2 * D * vol W k := by ring
        _ ≤ A ^ j * A * D * vol W k := by gcongr
    obtain ⟨W', w1, w2, w3, B⟩ := H i W k hi hk₀ hT hW hv (by omega)
    have a2 : 2 * (A ^ j * D * vol W' (k / μ)) ≤ A ^ (j + 1) * D * vol W k :=
      calc 2 * (A ^ j * D * vol W' (k / μ)) = A ^ j * D * (2 * vol W' (k / μ)) := by ring
        _ ≤ A ^ j * D * (A * vol W k) := by gcongr
        _ = _ := by ring
    rw [add_one_mul] at hi'
    have B' := B _ (by simpa only [add_assoc] using hi') (ih (i + e) W' (k / μ) (by omega) (by omega)
      ((Nat.div_lt_iff_lt_mul μ0).2 hk) ((Nat.div_le_self _ _).trans hT) (hW.trans w1) (hv.trans w2) (by omega))
    refine ThinConsistencyBoxes.mono B' ?_ (flat_sub hF hi (by simpa only [add_one_mul] using hi')) le_rfl le_rfl le_rfl
    generalize A ^ (j + 1) * D * vol W k = y, A ^ j * D * vol W' (k / μ) = y', D * vol W k = y'' at *
    have a3 : y' + y'' ≤ y := by omega
    have a4 := Nat.mul_le_mul_left K a3
    have a5 := Nat.mul_le_mul_right ((k₀ + 1) ^ 2) a4
    have a6 : K * y'' ≤ K * y'' * (k₀ + 1) ^ 2 := Nat.le_mul_of_pos_right _ (by positivity)
    simp only [BoxParameters.EntrywiseLe, epochs_add, add_cm, add_s, add_α, add_S, bk, add_one_mul]
    rw [mul_add] at a4 a5
    rw [add_mul] at a5
    omega

lemma exists_ratio {e x c : ℕ} (a d : ℕ) (a0 : 0 < a) (d0 : 0 < d) (x2 : 2 ≤ x) (h : c ^ e ≤ x) :
    ∃ r μ, 0 < r ∧ 2 ≤ μ ∧ d * μ ≤ x ^ r ∧ (a * c ^ r) ^ e ≤ μ ^ 2 := by
  have a1 : 1 ≤ a ^ e := Nat.one_le_pow _ _ a0
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * a ^ e * d * d := ⟨_, rfl⟩
  have h1 : r ≤ x ^ r := (Nat.lt_pow_self x2).le
  have h2 : 2 * a ^ e * d ≤ x ^ r / d := (Nat.le_div_iff_mul_le d0).2 (hr ▸ h1)
  have h3 := Nat.lt_mul_div_succ (x ^ r) d0
  have h4 : 2 ≤ x ^ r / d := le_trans (by nlinarith) h2
  refine ⟨r, x ^ r / d, by rw [hr]; positivity, h4, Nat.mul_div_le _ _, ?_⟩
  generalize x ^ r / d = μ at *
  calc (a * c ^ r) ^ e = a ^ e * (c ^ e) ^ r := by rw [mul_pow, pow_right_comm]
    _ ≤ a ^ e * x ^ r := by gcongr
    _ ≤ a ^ e * (d * (2 * μ)) := Nat.mul_le_mul_left _ (h3.le.trans (by gcongr; omega))
    _ = 2 * a ^ e * d * μ := by ring
    _ ≤ μ * μ := by gcongr
    _ = μ ^ 2 := (sq μ).symm

lemma growth_le {e A μ k z : ℕ} (e1 : 1 ≤ e) (hA : A ^ e ≤ μ ^ 2) (hk : k ^ 2 ≤ z ^ e) (z1 : 1 ≤ z) (hz : A ≤ z) :
    A ^ (Nat.log μ k + 1) ≤ z ^ 2 := by
  rw [pow_succ, sq]
  refine Nat.mul_le_mul ?_ hz
  rcases k.eq_zero_or_pos with rfl | k0
  · simpa using z1
  refine (Nat.pow_le_pow_iff_left (by omega : e ≠ 0)).1 (le_trans ?_ hk)
  calc (A ^ Nat.log μ k) ^ e = (A ^ e) ^ Nat.log μ k := pow_right_comm ..
    _ ≤ (μ ^ 2) ^ Nat.log μ k := by gcongr
    _ = (μ ^ Nat.log μ k) ^ 2 := pow_right_comm ..
    _ ≤ k ^ 2 := by gcongr; exact Nat.pow_log_le_self μ k0.ne'

lemma const_le {l : ℕ} (l2 : 2 ≤ l) (a : ℕ) : a ≤ l ^ a := (Nat.lt_pow_self l2).le

lemma const_le_two {l : ℕ} (l1 : 1 ≤ l) (a : ℕ) : a ≤ 2 ^ (a * l) :=
  (const_le le_rfl a).trans (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right _ l1))

lemma bundle_le {x a n T l : ℕ} (l3 : 3 ≤ l) (hT : T ≤ 2 ^ l) (hn : n ≤ T) :
    x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ 2 ^ ((2 * x + a + 11) * l) :=
  calc x ^ (l + 1) * (n * (a * (7 * T) ^ 5)) ≤ (2 ^ x) ^ (2 * l) * (2 ^ l * (2 ^ (a * l) * (2 ^ l * 2 ^ l) ^ 5)) := by
        gcongr ?_ * (?_ * (?_ * (?_ * ?_) ^ 5))
        · exact (Nat.pow_le_pow_left (const_le le_rfl x) _).trans (Nat.pow_le_pow_right (by positivity) (by omega))
        · exact hn.trans hT
        · exact const_le_two (by omega) a
        · exact le_trans (by norm_num) (Nat.pow_le_pow_right two_pos l3)
    _ = _ := by simp only [← pow_mul, ← pow_add]; congr 1; ring

lemma lg_le_of_le_two_pow {y g l : ℕ} (l1 : 1 ≤ l) (h : y ≤ 2 ^ (g * l)) : lg y ≤ (g + 1) ^ 3 * l ^ 3 := by
  have h1 := (Nat.log_mono_right (b := 2) h).trans_eq (Nat.log_pow one_lt_two _)
  rw [lg, ← mul_pow]
  exact Nat.pow_le_pow_left (by rw [add_one_mul]; omega) 3

end ThinAux
end
end AbcFoundations.Diagonal
