module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.ThinConsistency.RadixSortReductionsCost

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

variable {V : Val} {Fr : Frame} {x c c₂ C C' T h i₀ i₁ v₀ K n : ℕ}

lemma iter (H : BatchInductiveStep x c c₂ C) (E : BoxEnv V Fr x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (cx : c ≤ x) (c₂1 : 1 ≤ c₂)
    {k w Λ R : ℕ} {p : BoxParameters} (hn : n ∣ w) (hn' : 48 * n ≤ w) (r : ℕ) : ∀ i U N τ, i₀ ≤ i → i + (3 * r + p.ep) ≤ i₁ →
    c₂ ^ r * N ≤ 2 ^ k → 2 * k ≤ τ → C * (τ + r * C + 1) ≤ w → 2 ^ (T / 2 + C) ≤ U →
    C * (c ^ r * (c₂ ^ r * U * N)) ≤ 2 ^ T → T ≤ N → v₀ ≤ c₂ ^ r * U * N * w → c₂ ^ r * U * N * (x ^ r * w) ≤ R →
    lg (x ^ r * w) ≤ Λ → PairCheckBoxes Fr T h (i + 3 * r) p (c ^ r * U) (c₂ ^ r * N) (τ + r * C) w →
    PairCheckBoxes Fr T h i (⟨3 * r, r * (C * K * R * Λ), r * (C * K * R * Λ), 0, r * (x * R)⟩ + p) (c₂ ^ r * U) N τ
      (x ^ r * w) := by
  have x1 : 1 ≤ x := c1.trans cx
  have w1 : 1 ≤ w := le_trans (by have := E.2.2.2.1; omega) hn'
  induction r with
  | zero =>
    intro i U N τ hi hi' _ _ _ _ _ _ _ _ _ B
    exact ThinPairCheckBoxes.mono B (by simp [BoxParameters.EntrywiseLe]) (flat_sub E.1 hi (by simpa using hi')) (by simp) (by simp) (by simp) (by simp)
  | succ r ih =>
    intro i U N τ hi hi' hN hτ hw hU hT hTN hv hR hΛ B
    have wx : w ≤ x ^ r * w := Nat.le_mul_of_pos_left _ (by positivity)
    have wx' : x ^ r * w ≤ x ^ (r + 1) * w := by gcongr; omega
    have NN : N ≤ c₂ * N := Nat.le_mul_of_pos_left _ c₂1
    have e1 : c₂ ^ r * (c₂ * N) = c₂ ^ (r + 1) * N := by ring
    have e2 : c₂ ^ r * (c * U) * (c₂ * N) = c * (c₂ ^ (r + 1) * U * N) := by ring
    have hΛ' := (log_mono_radixBounds wx').trans hΛ
    have B' := ih (i + 3) (c * U) (c₂ * N) (τ + C) (by omega) (by omega) (e1 ▸ hN) (by omega)
      (le_of_eq_of_le (by ring) hw) (hU.trans (Nat.le_mul_of_pos_left _ c1)) (le_of_eq_of_le (by ring) hT)
      (hTN.trans NN) (by rw [e2, mul_assoc c]; exact hv.trans (Nat.le_mul_of_pos_left _ c1))
      (by
        calc c₂ ^ r * (c * U) * (c₂ * N) * (x ^ r * w) = c * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) := by ring
          _ ≤ x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) := by gcongr
          _ = c₂ ^ (r + 1) * U * N * (x ^ (r + 1) * w) := by ring
          _ ≤ R := hR)
      hΛ' (by convert B using 1 <;> ring)
    have hR' : c₂ ^ (r + 1) * U * N * (x ^ r * w) ≤ R := le_trans (by gcongr) hR
    have S := H V Fr T h i₀ i₁ v₀ K n E i (c₂ ^ (r + 1) * U) (c₂ ^ r * (c * U)) N k τ (x ^ r * w) _ hi (by omega)
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hN) hτ
      (le_trans (Nat.mul_le_mul_left C (by omega)) (hw.trans wx)) (hn.mul_left _) (hn'.trans wx)
      (hU.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (le_trans (Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left _ (by positivity))) hT)
      (hTN.trans (Nat.le_mul_of_pos_right _ (w1.trans wx))) (hv.trans (by gcongr)) (le_of_eq (by ring)) B'
    have a1 : C * K * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) * lg (x ^ r * w) ≤ C * K * R * Λ := by gcongr
    have a2 : x * (c₂ ^ (r + 1) * U * N * (x ^ r * w)) ≤ x * R := by gcongr
    refine ThinPairCheckBoxes.mono S ?_ (flat_sub E.1 hi (by simpa using hi')) le_rfl le_rfl le_rfl (le_of_eq (by ring))
    simp only [BoxParameters.EntrywiseLe, epochs_add, add_cm, add_s, add_α, add_S, stepP, add_one_mul]
    omega

def c5 (C : ℕ) : ℕ := 5 * C + 60

lemma exists_payload {k r : ℕ} (n0 : 0 < n) (hn : n ≤ k) (hr : r * C + 1 ≤ k) :
    ∃ w, n ∣ w ∧ 48 * n ≤ w ∧ C * (4 * k + r * C + 1) ≤ w ∧ k ≤ w ∧ 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ c5 C * k := by
  have h1 := Nat.lt_mul_div_succ ((5 * C + 48) * k) n0
  have h2 := Nat.mul_div_le ((5 * C + 48) * k) n
  have h3 : C * (4 * k + r * C + 1) ≤ C * (5 * k) := Nat.mul_le_mul_left _ (by omega)
  refine ⟨n * ((5 * C + 48) * k / n + 1), dvd_mul_right _ _, ?_, ?_, ?_, ?_⟩
  · nlinarith [(C * k).zero_le]
  · nlinarith [(C * k).zero_le]
  · nlinarith [(C * k).zero_le]
  · rw [c5]; nlinarith [(C * k).zero_le]

lemma small_box (H : BatchInductiveStep x c c₂ C) (E : BoxEnv V Fr x C T h i₀ i₁ v₀ K n) (c1 : 1 ≤ c) (cx : c ≤ x) (xC : x ≤ C)
    (c₂1 : 1 ≤ c₂) {i U N k r w Λ R : ℕ} {p : BoxParameters} (hn : n ∣ w) (hn' : 48 * n ≤ w)
    (hw : C * (4 * k + r * C + 1) ≤ w) (hw' : 4 * k + r * C + w + 2 * (2 * k) + 3 ≤ c5 C * k) (hi : i₀ ≤ i)
    (hi' : i + (3 * r + p.ep) ≤ i₁) (hN : c₂ ^ r * N ≤ 2 ^ (2 * k)) (hU : 2 ^ (T / 2 + C) ≤ U) (hTN : T ≤ N)
    (hv : v₀ ≤ c₂ ^ r * U * N * w) (hR : c₂ ^ r * U * N * (x ^ r * w) ≤ R)
    (hR' : c ^ r * U * 2 ^ (2 * k) * (c5 C * k) ≤ R) (hT : C * R ≤ 2 ^ T) (hΛ : lg (x ^ r * w) ≤ Λ)
    (B : ConsistencyCheckBoxes Fr T h (i + 3 * r) p (c ^ r * U) (2 ^ (2 * k)) (c5 C * k)) :
    PairCheckBoxes Fr T h i (p + bk K (3 * r) ((r * C + 2) * Λ * R)) (c₂ ^ r * U) N (4 * k) (x ^ r * w) := by
  have w1 : 1 ≤ w := le_trans (by have := E.2.2.2.1; omega) hn'
  have K1 : 1 ≤ K := E.2.2.2.2.2.1
  have Λ1 : 1 ≤ Λ := (one_le_logBound _).trans hΛ
  have B1 := ThinConsistencyBoxes.pb B le_rfl hw'
  have B2 := ThinPairCheckBoxes.mono B1 (q := p + ⟨0, R, R + R, 0, 0⟩)
    (by simp only [BoxParameters.EntrywiseLe, epochs_add, add_cm, add_s, add_α, add_S]; omega)
    (flat_sub E.1 (by omega) (by simp only [epochs_add]; omega)) le_rfl hN le_rfl le_rfl
  have a0 : c ^ r * (c₂ ^ r * U * N) ≤ R :=
    calc c ^ r * (c₂ ^ r * U * N) = c₂ ^ r * U * N * (c ^ r * 1) := by ring
      _ ≤ c₂ ^ r * U * N * (x ^ r * w) := by gcongr
      _ ≤ R := hR
  have B3 := iter H E c1 cx c₂1 hn hn' r i U N (4 * k) hi (by simp only [epochs_add]; omega) hN (by omega) hw hU
    ((Nat.mul_le_mul_left C a0).trans hT) hTN hv hR hΛ B2
  have a1 : R ≤ Λ * R := Nat.le_mul_of_pos_left _ Λ1
  have a2 : Λ * R ≤ K * (Λ * R) := Nat.le_mul_of_pos_left _ K1
  have a3 : r * (x * R) ≤ r * (C * (Λ * R)) := by gcongr
  have e1 : K * ((r * C + 2) * Λ * R) = r * (C * K * R * Λ) + 2 * (K * (Λ * R)) := by ring
  have e2 : (r * C + 2) * Λ * R = r * (C * (Λ * R)) + 2 * (Λ * R) := by ring
  refine ThinPairCheckBoxes.mono B3 ?_ (flat_sub E.1 hi (by simp only [epochs_add, bk]; omega)) le_rfl le_rfl le_rfl le_rfl
  simp only [BoxParameters.EntrywiseLe, epochs_add, add_cm, add_s, add_α, add_S, bk]
  omega

lemma bundle_box (H : Thick x C C') (E : BoxEnv V Fr x C T h i₀ i₁ v₀ K n) {i W N τ w l Λ R : ℕ} (hi : i₀ ≤ i)
    (hi' : i + 3 * l ≤ i₁) (hl : Nat.log 2 T + 3 ≤ l) (N0 : 0 < N) (hN : N ≤ 2 ^ (3 * T)) (hτ : τ ≤ 3 * T)
    (x1 : 1 ≤ x) (hn : n ∣ w) (hw : C' * (7 * T) ^ 5 ≤ w) (hW : 2 ^ (T / 2 + C') ≤ W)
    (hv : C' * v₀ ≤ W * N * (x ^ l * w)) (hR : W * N * (x ^ l * w) ≤ R) (hT : C' * (2 * R) ≤ 2 ^ T)
    (hΛ : lg (x ^ l * w) ≤ Λ) : PairCheckBoxes Fr T h i (bk K (3 * l) (2 * C' * l * Λ * R)) W N τ (x ^ l * w) := by
  obtain ⟨k, k1, k2, k3⟩ : ∃ k, N ≤ 2 ^ k ∧ 2 ^ k ≤ 2 * N ∧ k ≤ 3 * T := by
    refine ⟨Nat.clog 2 N, Nat.le_pow_clog one_lt_two N, ?_, (Nat.clog_le_iff_le_pow one_lt_two).2 hN⟩
    rcases Nat.eq_or_lt_of_le (show 1 ≤ N from N0) with rfl | N1
    · simp
    · have := Nat.pow_pred_clog_lt_self one_lt_two N1
      have e : Nat.clog 2 N = (Nat.clog 2 N).pred + 1 := (Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two N1)).symm
      rw [e, pow_succ]; omega
  have T0 : T ≠ 0 := by have := E.2.2.1; omega
  have Ll : Nat.log 2 k + 1 ≤ l := by
    have h1 : Nat.log 2 k ≤ Nat.log 2 (T * 2 * 2) := Nat.log_mono_right (by omega)
    rw [Nat.log_mul_base one_lt_two (by omega), Nat.log_mul_base one_lt_two T0] at h1
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le Ll
  have eu : x ^ (Nat.log 2 k + 1) * (x ^ d * w) = x ^ l * w := by rw [hd]; ring
  have B := H V Fr T h i₀ i₁ v₀ K n E i W N k τ (x ^ d * w) _ (W * 2 ^ k * (x ^ l * w)) hi (by omega) rfl k1
    (le_trans (by gcongr; omega) (hw.trans (Nat.le_mul_of_pos_left _ (by positivity)))) (hn.mul_left _) (by rw [eu])
    (by rw [eu]; gcongr) (hv.trans (by gcongr))
  have a0 : W * 2 ^ k * (x ^ l * w) ≤ 2 * R :=
    calc W * 2 ^ k * (x ^ l * w) ≤ W * (2 * N) * (x ^ l * w) := by gcongr
      _ = 2 * (W * N * (x ^ l * w)) := by ring
      _ ≤ 2 * R := by gcongr
  have B' := B ((Nat.mul_le_mul_left _ a0).trans hT)
  rw [eu] at B'
  have Λ1 : 1 ≤ Λ := (one_le_logBound _).trans hΛ
  have a1 : C' * K * (Nat.log 2 k + 1) * (W * 2 ^ k * (x ^ l * w)) * lg (x ^ l * w) ≤ K * (2 * C' * l * Λ * R) :=
    calc _ ≤ C' * K * l * (2 * R) * Λ := by gcongr
      _ = _ := by ring
  have a2 : C' * (Nat.log 2 k + 1) * (W * 2 ^ k * (x ^ l * w)) ≤ 2 * C' * l * Λ * R :=
    calc _ ≤ C' * l * (2 * R) := by gcongr
      _ = 2 * C' * l * 1 * R := by ring
      _ ≤ _ := by gcongr
  exact ThinPairCheckBoxes.mono B' ⟨Nat.mul_le_mul_left 3 Ll, a1, a1, le_rfl, a2⟩ (flat_sub E.1 hi hi') le_rfl le_rfl le_rfl le_rfl

end ThinAux
end
end AbcFoundations.Diagonal
