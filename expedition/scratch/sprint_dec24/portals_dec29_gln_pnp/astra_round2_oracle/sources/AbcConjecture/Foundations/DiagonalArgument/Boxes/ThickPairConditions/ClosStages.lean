module

public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.ClosStages

@[expose] public section

namespace AbcFoundations.Diagonal.ThickCheck
open Finset SortingNetworks Classical
open SpectralPoints (Bits)
open W (F)
open Fintype (card)
noncomputable section

lemma log_pos_closStages (w : ℕ) : 0 < lg w := pow_pos (Nat.succ_pos _) 3

lemma log_mono_closStages {w w' : ℕ} (e : w ≤ w') : lg w ≤ lg w' :=
  Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.log_mono_right e)) 3

lemma lg_two_mul_le (w : ℕ) : lg (2 * w) ≤ 8 * lg w := by
  have : Nat.log 2 (2 * w) ≤ Nat.log 2 w + 1 := by
    rcases w.eq_zero_or_pos with rfl | hw
    · simp
    · rw [mul_comm, Nat.log_mul_base one_lt_two hw.ne']
  calc lg (2 * w) ≤ (2 * (Nat.log 2 w + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    _ = 8 * lg w := by rw [mul_pow, lg]; norm_num

lemma two_pow_clog_le {a : ℕ} (h : 0 < a) : 2 ^ Nat.clog 2 a ≤ 2 * a := by
  rcases Nat.eq_or_lt_of_le h with e | e
  · simp [← e]
  · have := Nat.pow_pred_clog_lt_self one_lt_two e
    rw [← Nat.succ_pred_eq_of_pos (Nat.clog_pos one_lt_two e), pow_succ]; omega

variable [V : Val] {Fr : Frame} {T h i : ℕ} {p q : BoxParameters} {W N τ u W' N' τ' u' k b η m : ℕ}

lemma pairCheckBoxes_mono (H : PairCheckBoxes Fr T h i p W N τ u) (e : p.EntrywiseLe q) (hF : Fr.Flat i (i + q.ep) h) : PairCheckBoxes Fr T h i q W N τ u :=
  fun Q J Kt Kv _ _ _ _ a b c d => (H Q J Kt Kv a b c d).mono e hF

lemma crossCopyPairCheckBoxes_mono (H : CrossCopyPairCheckBoxes Fr T h i p N τ u) (e : p.EntrywiseLe q) (hF : Fr.Flat i (i + q.ep) h) : CrossCopyPairCheckBoxes Fr T h i q N τ u :=
  fun J Kt Kv _ _ _ b c d => (H J Kt Kv b c d).mono e hF

lemma pairCheckBoxes_of_le (H : PairCheckBoxes Fr T h i p W N τ u) (a : W' ≤ W) (b : N' ≤ N) (c : τ' ≤ τ) (d : u' ≤ u) :
    PairCheckBoxes Fr T h i p W' N' τ' u' :=
  fun Q J Kt Kv _ _ _ _ a' b' c' d' => H Q J Kt Kv (a'.trans a) (b'.trans b) (c'.trans c) (d'.trans d)

lemma pairCheckBoxes_plain (hN : N ≤ 2 ^ k) (hb : τ + u + 2 * k + 4 ≤ b) :
    PairCheckBoxes Fr T h i ⟨0, 0, W * (1002 * (N * b * (k + 1) ^ 2)), 0, 0⟩ W N τ u := by
  intro Q J Kt Kv _ _ _ _ hQ hJ hτ hu
  refine Box.of ?_ fun x => IsSignOrZero.prod fun g => IsSignOrZero.prod fun q => IsSignOrZero.ind _
  let := Val.nil
  have one : IsPlainNet (1002 * (N * b * (k + 1) ^ 2)) (PairCheckIndicator (J := J) (Kt := Kt) (Kv := Kv)) := isPlainNet_pairCheckIndicator hJ hN (by omega)
  exact HasAdviceCoverNet.loc (isPlainNet_mono (isPlainNet_prod fun q : Q => plainNet_rename one (q, ·)) (Nat.mul_le_mul_right _ hQ))

lemma pb_closStage (hN : N ≤ 2 ^ (2 * η)) (hu : (τ + η + 1) ^ 5 ≤ u) (hm : W * 2 ^ (2 * η) * u ≤ m)
    (H : PairCheckBoxes Fr T h i p (W * (2 * 2 ^ η)) (3 * 2 ^ η) η u) :
    PairCheckBoxes Fr T h i (p + ⟨0, 40 * m, 2 * 10 ^ 15 * m + 40 * m, 0, 0⟩) W N τ u := by
  intro Q J Kt Kv _ _ _ _ hQ hJ hτ hv
  have h5 : (card Kt + η + 1) ^ 5 ≤ u := (Nat.pow_le_pow_left (by omega) 5).trans hu
  have h1 : card Kt + η + 1 ≤ u := (Nat.le_self_pow (by norm_num) _).trans h5
  have hQm : card Q * 2 ^ (2 * η) * u ≤ m := le_trans (by gcongr) hm
  refine Box.use ((closStage_reduction T η Q J Kt Kv (hJ.trans hN)).mono ?_ le_rfl ?_) (H _ _ _ _ ?_ ?_ ?_ hv)
  · calc 10 ^ 15 * card Q * 2 ^ (2 * η) * (card Kv + (card Kt + η + 1) ^ 5)
        ≤ 10 ^ 15 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * 10 ^ 15 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 2 * 10 ^ 15 * m := Nat.mul_le_mul_left _ hQm
  · calc 20 * card Q * 2 ^ (2 * η) * (card Kv + card Kt + η + 1)
        ≤ 20 * card Q * 2 ^ (2 * η) * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 40 * (card Q * 2 ^ (2 * η) * u) := by ring
      _ ≤ 40 * m := Nat.mul_le_mul_left _ hQm
  · simpa [Bits] using hQ
  · simp [Bits]
  · simp

lemma xb_closStage (hT : 10 ^ 8 ≤ T) (hN : N ≤ N') (h1 : 2 ^ (T / 2 + 1) ≤ N') (hu : (τ + T) ^ 12 ≤ u) (hm : N' * u ≤ m)
    (hm' : m ≤ 2 ^ T) (H : PairCheckBoxes Fr T h i p 3 (16 * N') T u) :
    CrossCopyPairCheckBoxes Fr T h i (p + ⟨0, 200 * m, 200 * m + 200 * m, N' * (τ + T) ^ 11, 0⟩) N τ u := by
  intro J Kt Kv _ _ _ hJ hτ hv
  have pw : ∀ e ≤ 12, (card Kt + T) ^ e ≤ u := fun e he =>
    (Nat.pow_le_pow_right (by omega) he).trans ((Nat.pow_le_pow_left (by omega) 12).trans hu)
  have cost : ∀ r ≤ u, 100 * N' * (card Kv + r) ≤ 200 * m := fun r hr =>
    calc 100 * N' * (card Kv + r) ≤ 100 * N' * (2 * u) := Nat.mul_le_mul_left _ (by omega)
      _ = 200 * (N' * u) := by ring
      _ ≤ 200 * m := Nat.mul_le_mul_left _ hm
  refine Box.use ((clos_across_copies_reduction T N' J Kt Kv hT (hJ.trans hN) h1 ?_).mono (cost _ (pw 12 le_rfl)) ?_ ?_)
    (H _ _ _ _ (by simp) (by simp) (by simp) hv)
  · exact (Nat.mul_le_mul_left _ (pw 8 (by norm_num))).trans (hm.trans hm')
  · exact Nat.mul_le_mul_left _
      ((Nat.pow_le_pow_left (by omega) 10).trans (Nat.pow_le_pow_right (by omega) (by norm_num)))
  · rw [add_assoc]; exact cost _ (by simpa using pw 1 (by norm_num))

end
end AbcFoundations.Diagonal.ThickCheck
