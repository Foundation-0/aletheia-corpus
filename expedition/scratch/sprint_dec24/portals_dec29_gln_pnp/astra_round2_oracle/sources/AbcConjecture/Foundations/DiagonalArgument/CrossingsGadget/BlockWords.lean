module

public import AbcConjecture.Foundations.DiagonalArgument.ExpansionStep
import AbcConjecture.Foundations.DiagonalArgument.ExpansionStep.DroppedParts

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical ExpansionStep
open Fintype (card)
noncomputable section

structure Blk (X : Type) (J z : ℕ) where
  t : Fin J → X → ℤ
  h : Fin J → ℤ
  dg : Bool → Fin (z + 1) → X → SignType

abbrev BlockWordState (J z : ℕ) := Fin J ⊕ Option (Fin 3 × Fin (z + 1))

variable {X Bl : Type} {J z : ℕ}
def Blk.digit (B : Blk X J z) (lo hi : ℕ) (c : Fin 3) (k : Fin (z + 1)) (x : X) : SignType × ℤ :=
  ![(B.dg false k x, (lo : ℤ) - k.1), (B.dg true k x, -((hi : ℤ) + k.1)), (-B.dg false k x, (lo : ℤ) - k.1)] c
def Blk.term (B : Blk X J z) (lo hi i : ℕ) (I : X → Prop) (x : X) : BlockWordState J z → WeightRing :=
  Sum.elim (fun j => (B.t j x : WeightRing) * mono i (1, -B.h j)) fun o =>
    o.elim (ind (I x)) fun d => mono i (B.digit lo hi d.1 d.2 x)
def Blk.Spec (B : Blk X J z) (lo hi acc : ℕ) (I : X → Prop) : Prop :=
  (∀ j, -(lo : ℤ) ≤ B.h j ∧ B.h j < hi) ∧ ∀ x, (ind (I x) : ℚ) = ∑ j, (2 : ℚ) ^ B.h j * B.t j x +
      ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) + ∑ k, ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) ∧
    |∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)| ≤ 1 / 2 ^ acc

private lemma abs_le_of_small {E : ℤ} {lo acc : ℕ} (h : |(E : ℚ) / 2 ^ lo| ≤ 1 / 2 ^ acc) (hz : lo ≤ acc + z) :
    |E| ≤ 2 ^ z := by
  rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < 2 ^ lo), div_le_div_iff₀ (by positivity) (by positivity),
    one_mul] at h
  have h' : |(E : ℚ)| * 2 ^ acc ≤ 2 ^ z * 2 ^ acc :=
    h.trans (by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega))
  exact_mod_cast le_of_mul_le_mul_right h' (by positivity)

theorem blk_of {I : X → Prop} {_ : DecidablePred I} {Good : (X → ℤ) → Prop} {lo hi acc : ℕ}
    (h : NormalForm (fun x => if I x then 1 else 0) Good J lo hi acc z) (hz : lo ≤ acc + z) :
    ∃ B : Blk X J z, (∀ j, Good (B.t j)) ∧ B.Spec lo hi acc I := by
  obtain ⟨t, h, E, Z, ht, hx⟩ := h
  choose dE hE using fun x => exists_digits (abs_le_of_small (hx x).2.1 hz)
  choose dZ hZ using fun x => exists_digits (hx x).2.2
  have hE' : ∀ x, ∑ k, ((dE x k : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) = E x / 2 ^ lo := fun x => by
    rw [hE x, Int.cast_sum, sum_div]
    refine sum_congr rfl fun k _ => ?_
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_div_assoc]
  have hZ' : ∀ x, ∑ k, ((dZ x k : ℤ) : ℚ) * 2 ^ (hi + k.1) = 2 ^ hi * Z x := fun x => by
    rw [hZ x, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_left_comm]
  refine ⟨⟨t, h, fun c k x => cond c (dZ x k) (dE x k)⟩, fun j => (ht j).1, fun j => (ht j).2, fun x => ?_⟩
  simp only [Bool.cond_true, Bool.cond_false, hE', hZ']
  refine ⟨?_, (hx x).2.1⟩
  rw [← (hx x).1, ind_eq]
  split_ifs with hI <;> simp [hI]

def nd [Fintype Bl] (st : Bl → BlockWordState J z) (c : Fin 3) : ℕ := #{b | ∃ k, st b = .inr (some (c, k))}
def Allowed [Fintype Bl] (κ : ℕ) (s : UseState) (st : Bl → BlockWordState J z) : Prop :=
  s.elim ((∀ b, st b ≠ .inr none) ∧ nd st 2 = 0 ∧ nd st 0 ≤ κ ∧ nd st 1 ≤ κ) fun c =>
    cond c ((∀ b, st b ≠ .inr none) ∧ nd st 2 = 0 ∧ nd st 0 ≤ κ ∧ κ < nd st 1)
      ((∀ b j, st b ≠ .inl j) ∧ nd st 1 = 0 ∧ κ < nd st 0)
def Blk.word [Fintype Bl] (B : Blk X J z) (lo hi i κ : ℕ) (I : X → Prop) (x : Bl → X) (s : UseState) : WeightRing :=
  ∑ st : Bl → BlockWordState J z, ind (Allowed κ s st) * ∏ b, B.term lo hi i I (x b) (st b)

private def IsDigitOfKind (c : Fin 3) (s : BlockWordState J z) : Prop := ∃ k, s = .inr (some (c, k))
private def IsLetterE (s : BlockWordState J z) : Prop := (∀ j, s ≠ .inl j) ∧ ¬ IsDigitOfKind 1 s
private def IsLetterXZ (s : BlockWordState J z) : Prop := s ≠ .inr none ∧ ¬ IsDigitOfKind 2 s

section values
variable {B : Blk X J z} {lo hi acc i : ℕ} {I : X → Prop}

private def Blk.err (B : Blk X J z) (lo : ℕ) (x : X) : ℚ := ∑ k, ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)

private lemma ev_good (x : X) (j : Fin J) : ev (B.term lo hi i I x (.inl j)) = 2 ^ B.h j * B.t j x := by
  simp [Blk.term, ev_mul, ev_mono, ev_intCast, mul_comm]
private lemma ev_test (x : X) : ev (B.term lo hi i I x (.inr none)) = ind (I x) := ev_ind _
private lemma ev_term_digit_zero (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (0, k)))) = ((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo) := by
  simp [Blk.term, Blk.digit, ev_mono]
private lemma ev_term_digit_one (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (1, k)))) = ((B.dg true k x : ℤ) : ℚ) * 2 ^ (hi + k.1) := by
  rw [← zpow_natCast, Nat.cast_add, ← neg_neg ((hi : ℤ) + k.1)]
  exact ev_mono _
private lemma ev_term_digit_two (x : X) (k : Fin (z + 1)) :
    ev (B.term lo hi i I x (.inr (some (2, k)))) = -(((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := by
  simp [Blk.term, Blk.digit, ev_mono]

private lemma sum_blockWordState (f : BlockWordState J z → ℚ) : ∑ s, f s = ∑ j, f (.inl j) + (f (.inr none) +
    (∑ k, f (.inr (some (0, k))) + ∑ k, f (.inr (some (1, k))) + ∑ k, f (.inr (some (2, k))))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three]

private lemma sum_isLetterE (x : X) (v : Bool) :
    ∑ s, ind (v = decide (IsDigitOfKind 0 s)) * (ind (IsLetterE s) * ev (B.term lo hi i I x s)) =
      cond v (B.err lo x) (ind (I x) - B.err lo x) := by
  rw [sum_blockWordState]
  simp only [ev_good, ev_test, ev_term_digit_zero, ev_term_digit_one, ev_term_digit_two]
  cases v <;> simp [IsDigitOfKind, IsLetterE, Blk.err, sub_eq_add_neg]

private lemma sum_isLetterXZ (h : B.Spec lo hi acc I) (x : X) (v : Bool) :
    ∑ s, ind (v = decide (IsDigitOfKind 0 s)) * (ind (IsLetterXZ s) * ev (B.term lo hi i I x s)) =
      cond v (B.err lo x) (ind (I x) - B.err lo x) := by
  rw [sum_blockWordState, (h.2 x).1, add_right_comm (∑ j, (2 : ℚ) ^ B.h j * B.t j x)]
  simp only [ev_good, ev_test, ev_term_digit_zero, ev_term_digit_one, ev_term_digit_two]
  cases v <;> simp [IsDigitOfKind, IsLetterXZ, Blk.err]

private lemma twoPowDvd_ev_term_of_isDigitOfKind_one (x : X) {s : BlockWordState J z} (hs : IsDigitOfKind 1 s) : TwoPowDvd hi (ev (B.term lo hi i I x s)) := by
  obtain ⟨k, rfl⟩ := hs
  exact ⟨B.dg true k x * 2 ^ k.1, by rw [ev_term_digit_one, zpow_natCast, pow_add]; push_cast; ring⟩

private lemma dvd2_term (h : B.Spec lo hi acc I) (x : X) (s : BlockWordState J z) :
    TwoPowDvd (-lo) (ev (B.term lo hi i I x s)) := by
  have hE : ∀ k : Fin (z + 1), TwoPowDvd (-lo) (((B.dg false k x : ℤ) : ℚ) * 2 ^ ((k.1 : ℤ) - lo)) := fun k =>
    dvd2_mono ⟨B.dg false k x, mul_comm _ _⟩ (by omega)
  rcases s with j | _ | ⟨c, k⟩
  · exact dvd2_mono ⟨_, ev_good x j⟩ (h.1 j).1
  · exact ev_test (B := B) x ▸ dvd2_mono (dvd2_ind _) (by omega)
  · fin_cases c
    · exact ev_term_digit_zero (B := B) x k ▸ hE k
    · exact dvd2_mono (twoPowDvd_ev_term_of_isDigitOfKind_one x ⟨k, rfl⟩) (by omega)
    · simpa [ev_term_digit_two] using dvd2_sub dvd2_zero (hE k)

private lemma epochs_block_term (x : X) (s : BlockWordState J z) : VariablesInRange i (i + 1) (B.term lo hi i I x s) := by
  rcases s with j | _ | d
  · exact (VariablesInRange.intCast _).mul (epochs_mono _ le_rfl i.lt_succ_self)
  · exact (IsSignOrZero.ind _).ep
  · exact epochs_mono _ le_rfl i.lt_succ_self

variable [Fintype Bl] {κ : ℕ}

private lemma ev_word (x : Bl → X) (s : UseState) : ev (B.word lo hi i κ I x s) =
    ∑ st : Bl → BlockWordState J z, ind (Allowed κ s st) * ∏ b, ev (B.term lo hi i I (x b) (st b)) :=
  (keptValueOn_sum _ _).trans (sum_congr rfl fun st _ => by rw [← ev, ev_mul, ev_ind, ev_prod])

private lemma nd_eq_card_isDigitOfKind (st : Bl → BlockWordState J z) (c : Fin 3) : nd st c = #{b | IsDigitOfKind c (st b)} := by
  unfold nd IsDigitOfKind
  congr

private lemma sum_by_places (w : ℕ → Prop) (L : BlockWordState J z → Prop) (g : Bl → BlockWordState J z → ℚ) :
    ∑ st : Bl → BlockWordState J z, ind ((∀ b, L (st b)) ∧ w (nd st 0)) * ∏ b, g b (st b) =
      ∑ S : Bl → Bool, ind (w #{b | S b = true}) *
        ∏ b, ∑ s, ind (S b = decide (IsDigitOfKind 0 s)) * (ind (L s) * g b s) := by
  simp only [← sum_pi_prod, prod_mul_distrib, prod_ind, ← funext_iff, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun st _ => ?_
  simp only [mul_left_comm (ind (w _) : ℚ), sum_ind', decide_eq_true_eq]
  rw [← ind_mul, mul_assoc, nd_eq_card_isDigitOfKind]

private lemma nd_eq_zero_iff_forall_not_isDg {st : Bl → BlockWordState J z} {c : Fin 3} : nd st c = 0 ↔ ∀ b, ¬ IsDigitOfKind c (st b) := by
  simp [nd, IsDigitOfKind]

private lemma ev_word_false (x : Bl → X) : ev (B.word lo hi i κ I x (some false)) =
    ∑ S : Bl → Bool, ind (κ < #{b | S b = true}) *
      ∏ b, cond (S b) (B.err lo (x b)) (ind (I (x b)) - B.err lo (x b)) := by
  simp only [← sum_isLetterE (hi := hi) (i := i)]
  rw [ev_word, ← sum_by_places (κ < ·) IsLetterE fun b => fun s => ev (B.term lo hi i I (x b) s)]
  refine sum_congr rfl fun st _ => congrArg (· * _) (ind_congr ?_)
  simp only [Allowed, Option.elim, Bool.cond_false, nd_eq_zero_iff_forall_not_isDg, IsLetterE, forall_and, and_assoc]

private lemma ev_wordXZ_eq_sum_prod (h : B.Spec lo hi acc I) (x : Bl → X) :
    ev (B.word lo hi i κ I x none) + ev (B.word lo hi i κ I x (some true)) =
    ∑ S : Bl → Bool, ind (#{b | S b = true} ≤ κ) *
      ∏ b, cond (S b) (B.err lo (x b)) (ind (I (x b)) - B.err lo (x b)) := by
  simp only [← sum_isLetterXZ (i := i) h]
  rw [ev_word, ev_word, ← sum_by_places (· ≤ κ) IsLetterXZ fun b => fun s => ev (B.term lo hi i I (x b) s),
    ← sum_add_distrib]
  refine sum_congr rfl fun st _ => ?_
  rw [← add_mul]
  congr 1
  simp only [Allowed, Option.elim, Bool.cond_true, nd_eq_zero_iff_forall_not_isDg, IsLetterXZ, forall_and, and_assoc, ← not_le]
  by_cases h1 : nd st 1 ≤ κ <;> simp [h1, -not_le]

private lemma sum_ev_word (h : B.Spec lo hi acc I) (x : Bl → X) :
    ∑ s, ev (B.word lo hi i κ I x s) = ind (∀ b, I (x b)) := by
  rw [sum_useState, ← add_assoc, ev_wordXZ_eq_sum_prod h, ev_word_false, ← sum_add_distrib]
  have hone : ∀ n : ℕ, (ind (n ≤ κ) + ind (κ < n) : ℚ) = 1 := fun n => by
    by_cases hn : n ≤ κ <;> simp [hn, ← not_le]
  simp only [← add_mul, hone, one_mul]
  rw [sum_pi_prod fun b v => cond v (B.err lo (x b)) (ind (I (x b)) - B.err lo (x b)), ← prod_ind]
  simp

private lemma abs_ev_word_false_le (h : B.Spec lo hi acc I) (x : Bl → X) :
    |ev (B.word lo hi i κ I x (some false))| ≤ 2 ^ (2 * card Bl) / 2 ^ (acc * κ) := by
  let g : Bl → UseState → ℚ := fun b s => s.elim (ind (I (x b)) - B.err lo (x b)) fun c => cond c 0 (B.err lo (x b))
  have hg : ∀ b, ∑ t, g b t = ind (I (x b)) := fun b => by simp [g]
  have hS := sum_by_E (fun S => ind (κ < #{b | S b = true})) g
  simp only [decide_eq_true_eq, hg] at hS
  rw [ev_word_false]
  refine (hS.symm ▸ abs_sum_many_false_le g (fun b => ?_) fun b => (h.2 (x b)).2 :)
  rw [hg]
  by_cases hI : I (x b) <;> simp [hI]

private lemma dvd2_word (h : B.Spec lo hi acc I) (x : Bl → X) (s : UseState) {n : ℕ}
    (hn : ∀ st : Bl → BlockWordState J z, Allowed κ s st → n ≤ nd st 1) :
    TwoPowDvd (hi * n - lo * card Bl) (ev (B.word lo hi i κ I x s)) := by
  rw [ev_word]
  refine dvd2_sum fun st _ => ?_
  by_cases hst : Allowed κ s st
  swap
  · rw [ind_neg hst, zero_mul]
    exact dvd2_zero
  have hfac : ∀ b, TwoPowDvd ((if IsDigitOfKind 1 (st b) then (hi : ℤ) else 0) - lo) (ev (B.term lo hi i I (x b) (st b))) := by
    intro b
    split_ifs with hb
    · exact dvd2_mono (twoPowDvd_ev_term_of_isDigitOfKind_one _ hb) (by omega)
    · exact zero_sub (lo : ℤ) ▸ dvd2_term h _ _
  rw [ind_pos hst, one_mul]
  refine dvd2_mono (dvd2_prod univ hfac) ?_
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul,
    mul_comm _ (lo : ℤ), mul_comm _ (hi : ℤ)]
  gcongr
  exact nd_eq_card_isDigitOfKind st 1 ▸ hn st hst
end values

theorem word_tri [Fintype Bl] {B : Blk X J z} {lo hi acc D i κ : ℕ} {I : X → Prop} (h : B.Spec lo hi acc I)
    {p : UseSizes} (h1 : p.e + 2 * card Bl ≤ acc * κ) (h2 : lo * card Bl ≤ p.b) (h3 : p.ζ + lo * card Bl ≤ hi * κ)
    (x : Bl → X) (h4 : ∀ s, nrm D (B.word lo hi i κ I x s) ≤ 2 ^ p.m) :
    Tri D i p (∀ b, I (x b)) (B.word lo hi i κ I x) where
  ep _ := VariablesInRange.sum fun _ _ => (IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun _ _ => epochs_block_term _ _)
  sum := sum_ev_word h x
  small := (abs_ev_word_false_le h x).trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
    exact pow_le_pow_right₀ one_le_two h1)
  pole := by
    have : (lo : ℤ) * card Bl ≤ p.b := by exact_mod_cast h2
    exact dvd2_mono (dvd2_word h x _ fun _ _ => Nat.zero_le _) (by push_cast; linarith)
  div := by
    have : (p.ζ : ℤ) + lo * card Bl ≤ hi * κ := by exact_mod_cast h3
    exact dvd2_mono (dvd2_word h x _ fun _ hst => hst.2.2.2.le) (by linarith)
  norm := h4

end
end AbcFoundations.Diagonal
