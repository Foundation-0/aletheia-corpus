import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

/-!
# Signed involutions: definitions and the two-step recurrence

The definitions are those of the mission goal for Dukes, Conjecture 4.1(iv),(v).
`gf n p x` is the sum of `x ^ lenD w` over the signed involutions of rank `n` whose
number of negative entries is congruent to `p` modulo two.  `gf_rec` is the
recurrence obtained by looking at the image of the last letter.
-/

namespace DukesSignedInvolutions

open Finset

/-- A permutation with a set of negative positions. -/
abbrev Window (n : ℕ) := Equiv.Perm (Fin n) × (Fin n → Bool)

/-- The window squares to the identity. -/
def invol {n : ℕ} (w : Window n) : Prop :=
  ∀ i, w.1 (w.1 i) = i ∧ w.2 (w.1 i) = w.2 i

/-- The signed entry in position `i`. -/
def entry {n : ℕ} (w : Window n) (i : Fin n) : ℤ :=
  let v : ℤ := ((w.1 i).val : ℤ) + 1
  if w.2 i then -v else v

/-- The number of negative entries. -/
def negatives {n : ℕ} (w : Window n) : ℕ :=
  (univ.filter fun i => w.2 i = true).card

/-- Inversions plus pairs with negative sum. -/
def lenD {n : ℕ} (w : Window n) : ℕ :=
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ entry w p.2 < entry w p.1).card +
  (univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ entry w p.1 + entry w p.2 < 0).card

/-- Weak unimodality. -/
def oneMode (a : ℕ → ℕ) : Prop :=
  ∃ m, (∀ j < m, a j ≤ a (j+1)) ∧ ∀ j ≥ m, a (j+1) ≤ a j

open Classical in
/-- The number of signed involutions with sign parity `p` and length `k`. -/
noncomputable def freq (n p k : ℕ) : ℕ :=
  (univ.filter fun w : Window n =>
    invol w ∧ negatives w % 2 = p ∧ lenD w = k).card

open Classical in
/-- The signed involutions whose number of negative entries is `p` modulo two. -/
noncomputable def sect (n p : ℕ) : Finset (Window n) :=
  univ.filter fun w => invol w ∧ negatives w % 2 = p

lemma mem_sect {n p : ℕ} {w : Window n} :
    w ∈ sect n p ↔ invol w ∧ negatives w % 2 = p := by
  simp [sect]

/-- Generating function of one sign sector. -/
noncomputable def gf {R : Type*} [CommSemiring R] (n p : ℕ) (x : R) : R :=
  ∑ w ∈ sect n p, x ^ lenD w

/-! ### The length as a sum over pairs -/

/-- Contribution of the pair of positions `i < j`. -/
def pairW {n : ℕ} (w : Window n) (i j : Fin n) : ℕ :=
  if i < j then (if w.1 j < w.1 i then 1 else if w.2 j then 2 else 0) else 0

lemma lenD_eq_sum {n : ℕ} (w : Window n) : lenD w = ∑ i, ∑ j, pairW w i j := by
  unfold lenD
  rw [card_filter, card_filter, ← sum_add_distrib, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold pairW
  by_cases hij : i < j
  swap
  · simp [hij]
  have hne : (w.1 i).val ≠ (w.1 j).val := fun h =>
    hij.ne (w.1.injective (Fin.ext h))
  simp only [hij, true_and, ite_true, entry, Fin.lt_def]
  generalize (w.1 i).val = A at hne ⊢
  generalize (w.1 j).val = B at hne ⊢
  rcases lt_or_gt_of_ne hne with h | h <;> cases w.2 i <;> cases w.2 j <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    split_ifs <;> omega

/-! ### Extending by a fixed last letter -/

def fixFun {n : ℕ} (f : Fin n → Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.lastCases (Fin.last n) (fun i => (f i).castSucc)

def fixSign {n : ℕ} (s : Fin n → Bool) (b : Bool) : Fin (n+1) → Bool :=
  Fin.lastCases b s

@[simp] lemma fixFun_last {n : ℕ} (f : Fin n → Fin n) : fixFun f (Fin.last n) = Fin.last n := by
  simp [fixFun]
@[simp] lemma fixFun_cast {n : ℕ} (f : Fin n → Fin n) (i : Fin n) :
    fixFun f i.castSucc = (f i).castSucc := by simp [fixFun]
@[simp] lemma fixSign_last {n : ℕ} (s : Fin n → Bool) (b) : fixSign s b (Fin.last n) = b := by
  simp [fixSign]
@[simp] lemma fixSign_cast {n : ℕ} (s : Fin n → Bool) (b) (i : Fin n) :
    fixSign s b i.castSucc = s i := by simp [fixSign]

lemma fixFun_invol {n : ℕ} {f : Fin n → Fin n} (hf : Function.Involutive f) :
    Function.Involutive (fixFun f) := by
  intro i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [hf i]

/-! ### Extending by a transposition with the last letter -/

def swapFun {n : ℕ} (r : Fin (n+1)) (f : Fin n → Fin n) : Fin (n+2) → Fin (n+2) :=
  Fin.lastCases r.castSucc
    (Fin.succAboveCases r (Fin.last (n+1)) (fun i => (r.succAbove (f i)).castSucc))

def swapSign {n : ℕ} (r : Fin (n+1)) (s : Fin n → Bool) (b : Bool) : Fin (n+2) → Bool :=
  Fin.lastCases b (Fin.succAboveCases r b s)

@[simp] lemma swapFun_last {n : ℕ} (r : Fin (n+1)) (f : Fin n → Fin n) :
    swapFun r f (Fin.last (n+1)) = r.castSucc := by simp [swapFun]
@[simp] lemma swapFun_r {n : ℕ} (r : Fin (n+1)) (f : Fin n → Fin n) :
    swapFun r f r.castSucc = Fin.last (n+1) := by simp [swapFun]
@[simp] lemma swapFun_other {n : ℕ} (r : Fin (n+1)) (f : Fin n → Fin n) (i : Fin n) :
    swapFun r f (r.succAbove i).castSucc = (r.succAbove (f i)).castSucc := by simp [swapFun]
@[simp] lemma swapSign_last {n : ℕ} (r : Fin (n+1)) (s : Fin n → Bool) (b) :
    swapSign r s b (Fin.last (n+1)) = b := by simp [swapSign]
@[simp] lemma swapSign_r {n : ℕ} (r : Fin (n+1)) (s : Fin n → Bool) (b) :
    swapSign r s b r.castSucc = b := by simp [swapSign]
@[simp] lemma swapSign_other {n : ℕ} (r : Fin (n+1)) (s : Fin n → Bool) (b) (i : Fin n) :
    swapSign r s b (r.succAbove i).castSucc = s i := by simp [swapSign]

/-- Every letter of rank `n+2` is the last one, the partner `r`, or one of the others. -/
lemma cases3 {n : ℕ} (r : Fin (n+1)) {P : Fin (n+2) → Prop} (hl : P (Fin.last (n+1)))
    (hr : P r.castSucc) (ho : ∀ i : Fin n, P (r.succAbove i).castSucc) : ∀ x, P x := by
  intro x
  induction x using Fin.lastCases with
  | last => exact hl
  | cast x =>
    induction x using Fin.succAboveCases r with
    | x => exact hr
    | p i => exact ho i

lemma sum3 {n : ℕ} (r : Fin (n+1)) (g : Fin (n+2) → ℕ) :
    ∑ x, g x = g (Fin.last (n+1)) + g r.castSucc + ∑ i : Fin n, g (r.succAbove i).castSucc := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succAbove _ r]; ring

lemma swapFun_invol {n : ℕ} (r : Fin (n+1)) {f : Fin n → Fin n} (hf : Function.Involutive f) :
    Function.Involutive (swapFun r f) := by
  intro x
  induction x using cases3 r with
  | hl => simp
  | hr => simp
  | ho i => simp [hf i]

/-! ### Windows built from involutive maps -/

def fixW {n : ℕ} (w : Window n) (h : invol w) (b : Bool) : Window (n+1) :=
  (Function.Involutive.toPerm (fixFun w.1) (fixFun_invol fun i => (h i).1), fixSign w.2 b)

def swapW {n : ℕ} (r : Fin (n+1)) (b : Bool) (w : Window n) (h : invol w) : Window (n+2) :=
  (Function.Involutive.toPerm (swapFun r w.1) (swapFun_invol r fun i => (h i).1),
    swapSign r w.2 b)

@[simp] lemma fixW_perm {n : ℕ} (w : Window n) (h b i) : (fixW w h b).1 i = fixFun w.1 i := rfl
@[simp] lemma fixW_sign {n : ℕ} (w : Window n) (h b) : (fixW w h b).2 = fixSign w.2 b := rfl
@[simp] lemma swapW_perm {n : ℕ} (r : Fin (n+1)) (b) (w : Window n) (h i) :
    (swapW r b w h).1 i = swapFun r w.1 i := rfl
@[simp] lemma swapW_sign {n : ℕ} (r : Fin (n+1)) (b) (w : Window n) (h) :
    (swapW r b w h).2 = swapSign r w.2 b := rfl

lemma fixW_invol {n : ℕ} (w : Window n) (h : invol w) (b) : invol (fixW w h b) := by
  intro i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [h i]

lemma swapW_invol {n : ℕ} (r : Fin (n+1)) (b) (w : Window n) (h : invol w) :
    invol (swapW r b w h) := by
  intro x
  induction x using cases3 r with
  | hl => simp
  | hr => simp
  | ho i => simp [h i]

lemma negatives_eq_sum {n : ℕ} (w : Window n) :
    negatives w = ∑ i, if w.2 i then 1 else 0 := by
  rw [negatives, card_filter]

lemma negatives_fixW {n : ℕ} (w : Window n) (h b) :
    negatives (fixW w h b) = negatives w + if b then 1 else 0 := by
  simp [negatives_eq_sum, Fin.sum_univ_castSucc]

lemma negatives_swapW {n : ℕ} (r : Fin (n+1)) (b) (w : Window n) (h) :
    negatives (swapW r b w h) = negatives w + if b then 2 else 0 := by
  simp only [negatives_eq_sum, sum3 r, swapW_sign, swapSign_last, swapSign_r, swapSign_other]
  cases b <;> simp; omega

lemma lenD_fixW {n : ℕ} (w : Window n) (h b) :
    lenD (fixW w h b) = lenD w + if b then 2 * n else 0 := by
  have key : ∀ i j : Fin n, pairW (fixW w h b) i.castSucc j.castSucc = pairW w i j := by
    intro i j
    simp [pairW]
  have hl : ∀ j : Fin (n+1), pairW (fixW w h b) (Fin.last n) j = 0 := by
    intro j
    simp [pairW, not_lt.mpr (Fin.le_last j)]
  have hr : ∀ i : Fin n, pairW (fixW w h b) i.castSucc (Fin.last n) = if b then 2 else 0 := by
    intro i
    simp [pairW, Fin.castSucc_lt_last, not_lt.mpr (Fin.le_last _)]
  rw [lenD_eq_sum, lenD_eq_sum]
  simp only [Fin.sum_univ_castSucc (n := n), hl, key, hr, sum_const_zero, add_zero,
    sum_add_distrib]
  cases b <;> simp [mul_comm]

lemma card_below {n : ℕ} (r : Fin (n+1)) :
    (∑ i : Fin n, if i.castSucc < r then 1 else 0) = r.val := by
  rw [← card_filter]
  have : (univ.filter fun i : Fin n => i.castSucc < r).map Fin.valEmbedding = range r.val := by
    ext x
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range,
      Fin.lt_def, Fin.val_castSucc]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hx; exact ⟨⟨x, by have := r.isLt; omega⟩, hx, rfl⟩
  simpa using congrArg card this

lemma lenD_swapW {n : ℕ} (r : Fin (n+1)) (b) (w : Window n) (h : invol w) :
    lenD (swapW r b w h) =
      lenD w + (2 * (n - r.val) + 1 + if b then 4 * r.val else 0) := by
  set v := swapW r b w h with hv
  set c : ℕ := if b then 2 else 0 with hc
  have key : ∀ i j : Fin n,
      pairW v (r.succAbove i).castSucc (r.succAbove j).castSucc = pairW w i j := by
    intro i j
    simp [hv, pairW, Fin.succAbove_lt_succAbove_iff]
  have hll : ∀ x, pairW v (Fin.last (n+1)) x = 0 := by
    intro x; simp [pairW, not_lt.mpr (Fin.le_last x)]
  have hrr : pairW v r.castSucc r.castSucc = 0 := by simp [pairW]
  have hrl : pairW v r.castSucc (Fin.last (n+1)) = 1 := by
    simp [hv, pairW, Fin.castSucc_lt_last]
  have hro : ∀ j : Fin n, pairW v r.castSucc (r.succAbove j).castSucc =
      if j.castSucc < r then 0 else 1 := by
    intro j
    rcases lt_or_ge j.castSucc r with hj | hj
    · have : ¬ r < j.castSucc := not_lt.mpr hj.le
      simp [pairW, Fin.succAbove_of_castSucc_lt _ _ hj, hj, this]
    · have h2 : r.castSucc < (r.succAbove j).castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succAbove_of_le_castSucc _ _ hj]
        exact lt_of_le_of_lt hj Fin.castSucc_lt_succ
      simp only [pairW, h2, ite_true, hv, swapW_perm, swapFun_r, swapFun_other,
        Fin.castSucc_lt_last, ite_eq_right (not_lt.mpr hj)]
  have hor : ∀ i : Fin n, pairW v (r.succAbove i).castSucc r.castSucc =
      if i.castSucc < r then c else 0 := by
    intro i
    rcases lt_or_ge i.castSucc r with hi | hi
    · have : ¬ Fin.last (n+1) < (r.succAbove (w.1 i)).castSucc := not_lt.mpr (Fin.le_last _)
      have h2 : (r.succAbove i).castSucc < r.castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succAbove_of_castSucc_lt _ _ hi]; exact hi
      simp only [pairW, h2, ite_true, hv, swapW_perm, swapFun_r, swapFun_other, swapW_sign,
        swapSign_r, this, ite_false, hi, hc]
    · have h2 : ¬ (r.succAbove i).castSucc < r.castSucc := by
        rw [Fin.castSucc_lt_castSucc_iff, Fin.succAbove_of_le_castSucc _ _ hi, not_lt]
        exact (lt_of_le_of_lt hi Fin.castSucc_lt_succ).le
      simp only [pairW, h2, ite_false, ite_eq_right (not_lt.mpr hi)]
  have hol : ∀ i : Fin n, pairW v (r.succAbove i).castSucc (Fin.last (n+1)) =
      if (w.1 i).castSucc < r then c else 1 := by
    intro i
    have h0 : (r.succAbove i).castSucc < Fin.last (n+1) := Fin.castSucc_lt_last _
    have hiff : r.castSucc < (r.succAbove (w.1 i)).castSucc ↔ ¬ (w.1 i).castSucc < r := by
      rw [Fin.castSucc_lt_castSucc_iff]
      rcases lt_or_ge (w.1 i).castSucc r with hi | hi
      · rw [Fin.succAbove_of_castSucc_lt _ _ hi]
        exact ⟨fun h => absurd (h.trans hi) (lt_irrefl _), fun h => absurd hi h⟩
      · rw [Fin.succAbove_of_le_castSucc _ _ hi]
        exact ⟨fun _ => not_lt.mpr hi, fun _ => lt_of_le_of_lt hi Fin.castSucc_lt_succ⟩
    simp only [pairW, h0, ite_true, hv, swapW_perm, swapFun_last, swapFun_other, swapW_sign,
      swapSign_last, hiff, hc]
    by_cases hi : (w.1 i).castSucc < r <;> simp [hi]
  have hperm : (∑ i : Fin n, if (w.1 i).castSucc < r then c else 1) =
      ∑ i : Fin n, if i.castSucc < r then c else 1 :=
    Equiv.sum_comp w.1 (fun i : Fin n => if i.castSucc < r then c else 1)
  have htot : (∑ i : Fin n, if i.castSucc < r then c else 0) +
      (∑ i : Fin n, if i.castSucc < r then 0 else 1) +
      (∑ i : Fin n, if i.castSucc < r then c else 1) = 2 * (n - r.val) + 2 * c * r.val := by
    have hr : r.val ≤ n := by have := r.isLt; omega
    have e : ∀ a d : ℕ, (∑ i : Fin n, if i.castSucc < r then a else d) =
        a * r.val + d * (n - r.val) := by
      intro a d
      have h1 : ∀ i : Fin n, (if i.castSucc < r then a else d) =
          a * (if i.castSucc < r then 1 else 0) + d * (if i.castSucc < r then 0 else 1) := by
        intro i; split_ifs <;> simp
      have h2 : (∑ i : Fin n, if i.castSucc < r then 0 else 1) = n - r.val := by
        have : (∑ i : Fin n, if i.castSucc < r then 1 else 0) +
            (∑ i : Fin n, if i.castSucc < r then 0 else 1) = n := by
          rw [← sum_add_distrib]
          have : ∀ i : Fin n, ((if i.castSucc < r then 1 else 0) +
              (if i.castSucc < r then 0 else 1) : ℕ) = 1 := by
            intro i; split_ifs <;> rfl
          simp [this]
        rw [card_below] at this
        omega
      simp only [h1, sum_add_distrib, ← mul_sum, card_below, h2]
    rw [e, e, e]; ring
  have inner_o : ∀ i : Fin n, ∑ x, pairW v (r.succAbove i).castSucc x =
      (if (w.1 i).castSucc < r then c else 1) + (if i.castSucc < r then c else 0) +
        ∑ j, pairW w i j := by
    intro i
    rw [sum3 r, hol, hor]
    simp only [key]
  have inner_r : ∑ x, pairW v r.castSucc x = 1 + ∑ j : Fin n, if j.castSucc < r then 0 else 1 := by
    rw [sum3 r, hrl, hrr]
    simp only [hro, add_zero]
  rw [lenD_eq_sum, lenD_eq_sum, sum3 r]
  simp only [hll, sum_const_zero, zero_add, inner_r, inner_o, sum_add_distrib, hperm]
  have : (if b then 4 * r.val else 0) = 2 * c * r.val := by
    cases b <;> simp [hc]
  rw [this]
  omega

/-! ### The decomposition is a bijection -/

lemma invol_fun {n : ℕ} {w : Window n} (h : invol w) : Function.Involutive w.1 :=
  fun i => (h i).1

lemma window_ext {n : ℕ} {v w : Window n} (h1 : ∀ i, v.1 i = w.1 i) (h2 : ∀ i, v.2 i = w.2 i) :
    v = w :=
  Prod.ext (Equiv.ext h1) (funext h2)

lemma fixW_inj {n : ℕ} {w w' : Window n} {h h' b b'} (e : fixW w h b = fixW w' h' b') :
    w = w' ∧ b = b' := by
  have e1 : ∀ i, fixFun w.1 i = fixFun w'.1 i := fun i => by
    rw [← fixW_perm w h b, ← fixW_perm w' h' b', e]
  have e2 : fixSign w.2 b = fixSign w'.2 b' := by
    rw [← fixW_sign w h b, ← fixW_sign w' h' b', e]
  refine ⟨window_ext (fun i => ?_) (fun i => ?_), ?_⟩
  · simpa using e1 i.castSucc
  · simpa using congrFun e2 i.castSucc
  · simpa using congrFun e2 (Fin.last n)

lemma swapW_inj {n : ℕ} {r r' : Fin (n+1)} {b b'} {w w' : Window n} {h h'}
    (e : swapW r b w h = swapW r' b' w' h') : r = r' ∧ b = b' ∧ w = w' := by
  have e1 : ∀ i, swapFun r w.1 i = swapFun r' w'.1 i := fun i => by
    rw [← swapW_perm r b w h, ← swapW_perm r' b' w' h', e]
  have e2 : swapSign r w.2 b = swapSign r' w'.2 b' := by
    rw [← swapW_sign r b w h, ← swapW_sign r' b' w' h', e]
  have hr : r = r' := by
    have := e1 (Fin.last (n+1))
    simpa using this
  subst hr
  refine ⟨rfl, ?_, window_ext (fun i => ?_) (fun i => ?_)⟩
  · simpa using congrFun e2 (Fin.last (n+1))
  · have := e1 (r.succAbove i).castSucc
    simp only [swapFun_other, Fin.castSucc_inj] at this
    exact Fin.succAbove_right_injective this
  · simpa using congrFun e2 (r.succAbove i).castSucc

lemma fix_surj {n : ℕ} (v : Window (n+1)) (hv : invol v) (hl : v.1 (Fin.last n) = Fin.last n) :
    ∃ (w : Window n) (h : invol w) (b : Bool), fixW w h b = v := by
  have hne : ∀ i : Fin n, v.1 i.castSucc ≠ Fin.last n := by
    intro i hi
    have := v.1.injective (hi.trans hl.symm)
    exact (Fin.castSucc_lt_last i).ne this
  let f : Fin n → Fin n := fun i => (v.1 i.castSucc).castPred (hne i)
  have hf : ∀ i, (f i).castSucc = v.1 i.castSucc := fun i => Fin.castSucc_castPred _ _
  have hinv : Function.Involutive f := by
    intro i
    apply Fin.castSucc_injective
    rw [hf, hf]
    exact (hv _).1
  let w : Window n := (hinv.toPerm f, fun i => v.2 i.castSucc)
  have hw : invol w := by
    intro i
    refine ⟨hinv i, ?_⟩
    change v.2 (f i).castSucc = v.2 i.castSucc
    rw [hf]
    exact (hv _).2
  refine ⟨w, hw, v.2 (Fin.last n), window_ext (fun i => ?_) (fun i => ?_)⟩
  · induction i using Fin.lastCases with
    | last => simp [hl]
    | cast i => simpa [w] using hf i
  · induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [w]

lemma swap_surj {n : ℕ} (v : Window (n+2)) (hv : invol v) (r : Fin (n+1))
    (hl : v.1 (Fin.last (n+1)) = r.castSucc) :
    ∃ (b : Bool) (w : Window n) (h : invol w), swapW r b w h = v := by
  have hr : v.1 r.castSucc = Fin.last (n+1) := by rw [← hl]; exact (hv _).1
  have hne : ∀ i : Fin n, ∃ k : Fin n, (r.succAbove k).castSucc = v.1 (r.succAbove i).castSucc := by
    intro i
    have key : ∀ x, x = v.1 (r.succAbove i).castSucc → ∃ k : Fin n, (r.succAbove k).castSucc = x := by
      intro x
      induction x using cases3 r with
      | hl =>
        intro hx
        have := v.1.injective (hr.trans hx)
        rw [Fin.castSucc_inj] at this
        exact absurd this.symm (Fin.succAbove_ne r i)
      | hr =>
        intro hx
        have := v.1.injective (hl.trans hx)
        exact absurd this (Fin.castSucc_lt_last _).ne'
      | ho k => exact fun _ => ⟨k, rfl⟩
    exact key _ rfl
  choose f hf using hne
  have hinv : Function.Involutive f := by
    intro i
    apply Fin.succAbove_right_injective (p := r)
    apply Fin.castSucc_injective
    rw [hf, hf]
    exact (hv _).1
  let w : Window n := (hinv.toPerm f, fun i => v.2 (r.succAbove i).castSucc)
  have hw : invol w := by
    intro i
    refine ⟨hinv i, ?_⟩
    change v.2 (r.succAbove (f i)).castSucc = v.2 (r.succAbove i).castSucc
    rw [hf]
    exact (hv _).2
  have hs : v.2 r.castSucc = v.2 (Fin.last (n+1)) := by
    rw [← hl]; exact (hv _).2
  refine ⟨v.2 (Fin.last (n+1)), w, hw, window_ext (fun x => ?_) (fun x => ?_)⟩
  · induction x using cases3 r with
    | hl => simp [hl]
    | hr => simp [hr]
    | ho i => simpa [w] using hf i
  · induction x using cases3 r with
    | hl => simp
    | hr => simp [hs]
    | ho i => simp [w]

/-! ### The recurrence -/

lemma parity_add_one {a p : ℕ} (hp : p < 2) : (a + 1) % 2 = p ↔ a % 2 = 1 - p := by omega

open Classical in
lemma gf_rec {R : Type*} [CommSemiring R] (n p : ℕ) (hp : p < 2) (x : R) :
    gf (n+2) p x = gf (n+1) p x + x ^ (2*n+2) * gf (n+1) (1-p) x +
      (∑ r : Fin (n+1), (x ^ (2*(n - r.val)+1) + x ^ (2*(n - r.val)+1 + 4*r.val))) * gf n p x := by
  have hsplit : gf (n+2) p x =
      (∑ w ∈ (sect (n+2) p).filter (fun v => v.1 (Fin.last (n+1)) = Fin.last (n+1)), x ^ lenD w) +
      ∑ r : Fin (n+1),
        ∑ w ∈ (sect (n+2) p).filter (fun v => v.1 (Fin.last (n+1)) = r.castSucc), x ^ lenD w := by
    unfold gf
    rw [← sum_fiberwise (sect (n+2) p) (fun v => v.1 (Fin.last (n+1))), Fin.sum_univ_castSucc,
      add_comm]
  have hfix : ∀ (b : Bool) (q : ℕ), (∀ a, (a + if b then 1 else 0) % 2 = p ↔ a % 2 = q) →
      (∑ w ∈ (sect (n+2) p).filter (fun v => v.1 (Fin.last (n+1)) = Fin.last (n+1) ∧
          v.2 (Fin.last (n+1)) = b), x ^ lenD w) =
        x ^ (if b then 2*n+2 else 0) * gf (n+1) q x := by
    intro b q hq
    rw [gf, mul_sum]
    symm
    refine sum_bij (fun w hw => fixW w (mem_sect.mp hw).1 b) ?_ ?_ ?_ ?_
    · intro w hw
      have h := mem_sect.mp hw
      simp only [mem_filter, mem_sect]
      refine ⟨⟨fixW_invol _ _ _, ?_⟩, by simp, by simp⟩
      rw [negatives_fixW, hq]; exact h.2
    · intro w hw w' hw' e
      exact (fixW_inj e).1
    · intro v hv
      simp only [mem_filter, mem_sect] at hv
      obtain ⟨⟨hv, hpar⟩, hl, hs⟩ := hv
      obtain ⟨w, h, b', rfl⟩ := fix_surj v hv hl
      have : b' = b := by simpa using hs
      subst this
      refine ⟨w, mem_sect.mpr ⟨h, ?_⟩, rfl⟩
      rw [negatives_fixW, hq] at hpar; exact hpar
    · intro w hw
      rw [lenD_fixW, ← pow_add, add_comm]
      cases b <;> simp [mul_add]
  have hswap : ∀ (r : Fin (n+1)) (b : Bool),
      (∑ w ∈ (sect (n+2) p).filter (fun v => v.1 (Fin.last (n+1)) = r.castSucc ∧
          v.2 (Fin.last (n+1)) = b), x ^ lenD w) =
        x ^ (2*(n - r.val)+1 + if b then 4*r.val else 0) * gf n p x := by
    intro r b
    have hq : ∀ a, (a + if b then 2 else 0) % 2 = a % 2 := by
      intro a; cases b <;> simp
    rw [gf, mul_sum]
    symm
    refine sum_bij (fun w hw => swapW r b w (mem_sect.mp hw).1) ?_ ?_ ?_ ?_
    · intro w hw
      have h := mem_sect.mp hw
      simp only [mem_filter, mem_sect]
      refine ⟨⟨swapW_invol _ _ _ _, ?_⟩, by simp, by simp⟩
      rw [negatives_swapW, hq]; exact h.2
    · intro w hw w' hw' e
      exact (swapW_inj e).2.2
    · intro v hv
      simp only [mem_filter, mem_sect] at hv
      obtain ⟨⟨hv, hpar⟩, hl, hs⟩ := hv
      obtain ⟨b', w, h, rfl⟩ := swap_surj v hv r hl
      have : b' = b := by simpa using hs
      subst this
      refine ⟨w, mem_sect.mpr ⟨h, ?_⟩, rfl⟩
      rw [negatives_swapW, hq] at hpar; exact hpar
    · intro w hw
      rw [lenD_swapW, ← pow_add, add_comm]
  have hb : ∀ (S : Finset (Window (n+2))) (P : Window (n+2) → Prop) [DecidablePred P],
      ∑ w ∈ S.filter P, x ^ lenD w =
        (∑ w ∈ S.filter (fun v => P v ∧ v.2 (Fin.last (n+1)) = false), x ^ lenD w) +
        ∑ w ∈ S.filter (fun v => P v ∧ v.2 (Fin.last (n+1)) = true), x ^ lenD w := by
    intro S P _
    rw [← sum_filter_add_sum_filter_not (S.filter P) (fun v => v.2 (Fin.last (n+1)) = false),
      filter_filter, filter_filter]
    simp only [Bool.not_eq_false]
  rw [hsplit, hb, hfix false p (by simp), hfix true (1-p) (fun a => by
    simpa using parity_add_one hp), sum_mul]
  congr 1
  · simp
  · refine sum_congr rfl fun r _ => ?_
    rw [hb, hswap, hswap, add_mul]
    simp

/-! ### Initial ranks -/

lemma sect_zero_one : sect 0 1 = ∅ := by
  ext w; simp [mem_sect, negatives]

lemma gf_zero {R : Type*} [CommSemiring R] (p : ℕ) (hp : p < 2) (x : R) :
    gf 0 p x = if p = 0 then 1 else 0 := by
  interval_cases p
  · have : sect 0 0 = univ := by
      ext w; simp [mem_sect, negatives, invol]
    simp [gf, this, lenD]
  · simp [gf, sect_zero_one]

lemma gf_one {R : Type*} [CommSemiring R] (p : ℕ) (hp : p < 2) (x : R) : gf 1 p x = 1 := by
  have hi : ∀ w : Window 1, invol w := by
    intro w i
    refine ⟨Subsingleton.elim _ _, ?_⟩
    rw [Subsingleton.elim (w.1 i) i]
  have hs : sect 1 p = {(1, fun _ => decide (p = 1))} := by
    ext w
    have hw1 : w.1 = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
    have hn : negatives w = if w.2 0 then 1 else 0 := by
      rw [negatives_eq_sum, Fin.sum_univ_one]
    rw [mem_sect, mem_singleton, Prod.ext_iff]
    simp only [hi w, true_and, hw1, hn]
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      cases h0 : w.2 0 <;> simp [h0] at h ⊢ <;> omega
    · intro h
      rw [h]; interval_cases p <;> simp
  have hl : ∀ w : Window 1, lenD w = 0 := by
    intro w
    rw [lenD_eq_sum]; simp [pairW]
  simp [gf, hs, hl]

end DukesSignedInvolutions
