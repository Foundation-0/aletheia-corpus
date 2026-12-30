module

public import AbcConjecture.Foundations.DiagonalArgument.Boxes.Defs
public import AbcConjecture.Foundations.DiagonalArgument.Rearrangement.Dealing
import AbcConjecture.Foundations.DiagonalArgument.Boxes.SurvivingTerms.Bins
import AbcConjecture.Foundations.DiagonalArgument.Boxes.SurvivingTerms.Batches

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

private lemma pow_six_le (j : ℕ) : (j + 1) ^ 6 * 2 ^ j ≤ 64 * 8 ^ j := by
  have h3 : (j + 1) ^ 3 ≤ 8 * 2 ^ j := by
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · induction j, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
        rw [pow_succ 2]; nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
  calc (j + 1) ^ 6 * 2 ^ j = (j + 1) ^ 3 * (j + 1) ^ 3 * 2 ^ j := by ring
    _ ≤ (8 * 2 ^ j) * (8 * 2 ^ j) * 2 ^ j := by gcongr
    _ = 64 * 8 ^ j := by rw [show 8 ^ j = 2 ^ j * 2 ^ j * 2 ^ j by rw [← mul_pow, ← mul_pow]; rfl]; ring

private lemma prod_cls {a j n : ℕ} (h : n ≤ 2 ^ j * a) {J Kt Kv : Type} (y : J × SurvivingTermBatches.Fld Kt Kv → F) :
    (∏ κ : Fin (j + 1), if SurvivingTermBatches.Cls a κ n then PairCheckIndicator y else 1) = PairCheckIndicator y := by
  obtain ⟨κ, hκ⟩ := SurvivingTermBatches.cls_exists h
  unfold PairCheckIndicator
  generalize (_ ∧ _ : Prop) = p
  by_cases q : p
  · simp [q]
  · rw [ind_neg q]
    exact prod_eq_zero (mem_univ κ) (by simp [hκ])

theorem surviving_batch_reduction : ∃ c, ∀ (T W a j k : ℕ) (Q J Kt Kv : Type) [Fintype Q] [Fintype J] [Fintype Kt] [Fintype Kv],
    card Q ≤ W → card J ≤ 2 ^ j * a → a ≤ 2 ^ k → 2 ^ (T / 2 + 1 + j) ≤ W → W ≤ 2 ^ T → 2 * j ≤ T →
    T ≤ a * (card Kt + card Kv + 1) →
    ∃ (Q' J' : Type) (_ : Fintype Q') (_ : Fintype J') (Good : (Bits T × Q × J → F) → Prop),
      card J' ≤ c * (j + 1) * 2 ^ j * a ∧ 2 ^ j * card Q' ≤ c * (j + 1) ^ 4 * W ∧
      (∀ S, wt S ≤ a * W * 2 ^ T → Good S) ∧
      CRed (c * 8 ^ j * W * a * (card Kt + card Kv + k + 1)) 0 (c * 8 ^ j * W * a * (card Kt + card Kv + 1))
        (fun x : Bits T → Q × J × ((Bool ⊕ Kt) ⊕ Kv) → F =>
          ind (Good fun p => x p.1 (p.2.1, p.2.2, .inl (.inl true))) * PrT x)
        (PrT (Q := Q') (J := J') (Kt := Fin j ⊕ Kt) (Kv := Kv)) := by
  obtain ⟨c, H⟩ := SurvivingTermBatches.batch
  refine ⟨128 * (c + 1) ^ 2, fun T W a j k Q J Kt Kv _ _ _ _ hQ hJ hk hW hW' _ hT => ?_⟩
  rcases isEmpty_or_nonempty (Q × J × SurvivingTermBatches.Fld Kt Kv) with hE | hE
  ·
    refine ⟨Empty, Empty, inferInstance, inferInstance, fun _ => True, by simp, by simp, fun _ _ => trivial, ?_⟩
    convert (CRed.comp (g := PrT (Q := Empty) (J := Empty)) (fun _ p => p.1.elim) fun p => p.1.elim).mono
      (Nat.zero_le _) le_rfl (Nat.zero_le _) using 2 with x
    simp only [PrT, ind_true, one_mul, univ_eq_empty (α := Empty), prod_empty, prod_const_one]
    exact prod_eq_one fun g _ => prod_eq_one fun q _ => SurvivingTermBatches.pairCheckIndicator_eq_one_of_inactive fun i => hE.elim (q, i, SurvivingTermBatches.act)
  have hj : T / 2 + 1 + j ≤ T := (Nat.pow_le_pow_iff_right one_lt_two).1 (hW.trans hW')
  have a0 : 0 < a := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (by omega) hT)
  have hjW : 2 ^ j ≤ W := (Nat.pow_le_pow_right two_pos (by omega)).trans hW
  have hκ : ∀ κ : Fin (j + 1), κ.1 ≤ j := fun κ => Nat.le_of_lt_succ κ.2
  choose Q₁ J₁ _ _ Good Z b1 b2 b3 b4 b5 using fun κ : Fin (j + 1) =>
    H T W a j k κ Q J Kt Kv hQ hJ hk a0 (hκ κ) hW hW' hT
  choose m ρ r1 r2 using fun κ : Fin (j + 1) => SurvivingTermBatches.exists_rewiring_bins (Q := Q₁ κ) (J := J₁ κ) (Kt := Kt) (Kv := Kv)
    (N := c * (j + 1) * 2 ^ j * a) (hκ κ) ((Nat.mul_le_mul_left _ (b2 κ)).trans_eq (by
      rw [← pow_sub_mul_pow 2 (hκ κ)]; ring))
  have c1 : c ≤ 128 * (c + 1) ^ 2 := by nlinarith
  refine ⟨Σ κ, Fin (m κ), Fin (c * (j + 1) * 2 ^ j * a), inferInstance, inferInstance, fun S => ∀ κ, Good κ S,
    by rw [Fintype.card_fin]; gcongr, ?_, fun S h κ => b3 κ S h, ?_⟩
  · have : ∀ κ, 2 ^ j * m κ ≤ (c + 1) * (j + 1) ^ 3 * W := fun κ => by
      have := r1 κ; have := b1 κ
      have : W ≤ (j + 1) ^ 3 * W := Nat.le_mul_of_pos_left _ (by positivity)
      linarith
    simp only [Fintype.card_sigma, Fintype.card_fin, mul_sum]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul,
      show (j + 1) * ((c + 1) * (j + 1) ^ 3 * W) = (c + 1) * (j + 1) ^ 4 * W by ring]
    gcongr; nlinarith
  refine SurvivingTermBatches.cred_graph (A := Σ κ, Q₁ κ × J₁ κ × SurvivingTermBatches.Fld Kt Kv) (fun x g p => Z p.1 x g p.2) ?_
    ((HasAdviceCoverNet.prod fun κ => (HasAdviceCoverNet.of (b5 κ)).adviceCoverNet_rename (Sum.map id fun p => ⟨κ, p⟩)).mono ?_ (by simp) fun _ x => ?_)
    (fun x p => (ρ p.1.1 (p.1.2, p.2)).elim id fun s => x (.inr ⟨p.1.1, s⟩)) (fun p => ?_) fun x h => ?_
  · have : ∀ κ, card (Q₁ κ × J₁ κ × SurvivingTermBatches.Fld Kt Kv) ≤
        c * (j + 1) ^ 4 * W * (c * (j + 1) * 2 ^ j * a * (2 * (card Kt + card Kv + 1))) := fun κ => by
      rw [Fintype.card_prod, Fintype.card_prod]
      refine Nat.mul_le_mul (((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (b1 κ)).trans (by gcongr; omega))
        (Nat.mul_le_mul ((b2 κ).trans (by gcongr; exact hκ κ)) (by simp; omega))
    rw [Fintype.card_sigma]
    refine (sum_le_card_nsmul _ _ _ fun κ _ => this κ).trans ?_
    rw [card_univ, Fintype.card_fin, smul_eq_mul]
    calc _ = 2 * c ^ 2 * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card Kt + card Kv + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card Kt + card Kv + 1) := by
        gcongr 2 * ?_ ^ 2 * ?_ * _ * _ * _; exacts [by omega, pow_six_le j]
      _ = _ := by ring
  · rw [Fintype.card_fin]
    calc _ = c * ((j + 1) ^ 6 * 2 ^ j) * W * a * (card Kt + card Kv + k + 1) := by ring
      _ ≤ 2 * (c + 1) ^ 2 * (64 * 8 ^ j) * W * a * (card Kt + card Kv + k + 1) := by
        gcongr ?_ * ?_ * _ * _ * _; exacts [by nlinarith, pow_six_le j]
      _ = _ := by ring
  · rw [prod_ind]
    exact ind_congr ⟨fun h => ⟨fun κ => (h κ).1, funext₂ fun g p => congrFun₂ (h p.1).2 g p.2⟩,
      fun h κ => ⟨h.1 κ, funext₂ fun g p => congrFun₂ h.2 g ⟨κ, p⟩⟩⟩
  · cases ρ p.1.1 (p.1.2, p.2)
    exacts [.const _, .var _]
  · have e : ∀ κ, PrT (Z κ x) = _ := fun κ => b4 κ x (h κ)
    simp only [PrT, Fintype.prod_sigma, Sum.elim_inr, r2] at e ⊢
    rw [prod_comm (t := univ (α := Fin (j + 1)))]
    simp only [e]
    rw [prod_comm (s := univ (α := Fin (j + 1)))]
    refine prod_congr rfl fun g _ => ?_
    rw [prod_comm]
    exact prod_congr rfl fun q _ => (prod_cls ((card_le_univ _).trans hJ) _).symm

end
end AbcFoundations.Diagonal
