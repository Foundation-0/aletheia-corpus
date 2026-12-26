import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Plagne's Conjecture 28 for `h ≥ 48` (Plagne, AIF 2004)

This module proves Conjecture 28 of Plagne (Ann. Inst. Fourier 54 (2004)) for every
order `h ≥ 48` (`conjecture28_of_ge_48`), unconditionally: Kneser's addition theorem is
proved here (`kneser_general`, `kneserHypothesis_holds`). It does not cover Conjecture 28
for `h ≤ 47`, and it neither states nor proves Plagne's Conjecture 2.
-/

universe u

namespace PlagneExactOrder

open Finset Pointwise

variable {n : ℕ}

/-- The number of ordered representations of `x` as a sum of exactly `k` elements of `A`
(ordered `k`-tuples of elements of `A` summing to `x`). -/
def reps (A : Finset (ZMod n)) (k : ℕ) (x : ZMod n) : ℕ :=
  ((Fintype.piFinset fun _ : Fin k => A).filter fun f => ∑ i, f i = x).card

theorem mem_nsmul_iff (A : Finset (ZMod n)) (k : ℕ) (x : ZMod n) :
    x ∈ k • A ↔ ∃ f : Fin k → ZMod n, (∀ i, f i ∈ A) ∧ ∑ i, f i = x := by
  induction k generalizing x with
  | zero =>
    simp only [zero_nsmul, Finset.mem_zero, Finset.univ_eq_empty, Finset.sum_empty]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, fun i => i.elim0, rfl⟩
    · rintro ⟨_, _, h⟩; exact h.symm
  | succ k ih =>
    rw [succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨y, hy, a, ha, rfl⟩
      obtain ⟨f, hf, rfl⟩ := (ih y).1 hy
      refine ⟨Fin.snoc f a, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa using ha
        · simpa using hf j
      · simp [Fin.sum_univ_castSucc]
    · rintro ⟨f, hf, rfl⟩
      refine ⟨∑ i : Fin k, f i.castSucc, (ih _).2 ⟨_, fun i => hf _, rfl⟩,
        f (Fin.last k), hf _, ?_⟩
      simp [Fin.sum_univ_castSucc]

theorem mem_reps_filter {A : Finset (ZMod n)} {k : ℕ} {x : ZMod n} {f : Fin k → ZMod n} :
    f ∈ (Fintype.piFinset fun _ : Fin k => A).filter (fun f => ∑ i, f i = x) ↔
      (∀ i, f i ∈ A) ∧ ∑ i, f i = x := by
  simp [Fintype.mem_piFinset]

/-- A chosen representation of an element of `k • A`. -/
noncomputable def rep (A : Finset (ZMod n)) (k : ℕ) (y : ZMod n) : Fin k → ZMod n :=
  if hy : y ∈ k • A then Classical.choose ((mem_nsmul_iff A k y).1 hy) else fun _ => 0

theorem rep_spec {A : Finset (ZMod n)} {k : ℕ} {y : ZMod n} (hy : y ∈ k • A) :
    (∀ i, rep A k y i ∈ A) ∧ ∑ i, rep A k y i = y := by
  unfold rep
  simp only [hy, dite_true]
  exact Classical.choose_spec ((mem_nsmul_iff A k y).1 hy)

theorem card_pairs_le_reps (A : Finset (ZMod n)) (k l : ℕ) (x : ZMod n) :
    ((k • A).filter (fun y => x - y ∈ l • A)).card ≤ reps A (k + l) x := by
  unfold reps
  refine Finset.card_le_card_of_injOn
    (fun y => Fin.append (rep A k y) (rep A l (x - y))) ?_ ?_
  · intro y hy
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy
    obtain ⟨hy1, hy2⟩ := hy
    have h1 := rep_spec hy1
    have h2 := rep_spec hy2
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Fintype.mem_piFinset]
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using h1.1 j
      · simpa using h2.1 j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [h1.2, h2.2]
      exact add_sub_cancel y x
  · intro y hy y' hy' heq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hy hy'
    have h1 := rep_spec hy.1
    have h1' := rep_spec hy'.1
    have : ∀ j : Fin k, rep A k y j = rep A k y' j := by
      intro j
      have := congrFun heq (Fin.castAdd l j)
      simpa using this
    rw [← h1.2, ← h1'.2]
    exact Finset.sum_congr rfl (fun j _ => this j)

theorem one_le_reps {A : Finset (ZMod n)} {k : ℕ} {x : ZMod n} (hx : x ∈ k • A) :
    1 ≤ reps A k x := by
  unfold reps
  rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero, ← Ne, ← Finset.nonempty_iff_ne_empty]
  exact ⟨rep A k x, mem_reps_filter.2 (rep_spec hx)⟩

theorem reps_le_reps_add {A : Finset (ZMod n)} (k l : ℕ) (y w : ZMod n) (hw : w ∈ l • A) :
    reps A k y ≤ reps A (k + l) (y + w) := by
  unfold reps
  have hw' := rep_spec hw
  refine Finset.card_le_card_of_injOn (fun f => Fin.append f (rep A l w)) ?_ ?_
  · intro f hf
    rw [Finset.mem_coe, mem_reps_filter] at hf
    rw [Finset.mem_coe, mem_reps_filter]
    refine ⟨?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa using hf.1 j
      · simpa using hw'.1 j
    · rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
      rw [hf.2, hw'.2]
  · intro f _ f' _ heq
    funext j
    have := congrFun heq (Fin.castAdd l j)
    simpa using this


/-! ## The fiber lemma -/

/-- A finite set `H` closed under `0`, addition and negation (a finite subgroup). -/
structure IsFinSub (H : Finset (ZMod n)) : Prop where
  zero_mem : (0 : ZMod n) ∈ H
  add_mem : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H
  neg_mem : ∀ a ∈ H, -a ∈ H

theorem IsFinSub.card_image_add {H : Finset (ZMod n)} (c : ZMod n) :
    (H.image (c + ·)).card = H.card :=
  Finset.card_image_of_injective _ (add_right_injective c)

theorem subset_add_of_zero_mem {H X : Finset (ZMod n)} (h0 : (0 : ZMod n) ∈ H) : X ⊆ X + H := by
  intro x hx
  exact Finset.mem_add.2 ⟨x, hx, 0, h0, add_zero x⟩

/-- Inside an occupied coset, a large fiber pair fills the sum coset twice. -/
theorem fiber_two {H X Y : Finset (ZMod n)} (hH : IsFinSub H)
    (hcard : (X + H).card + (Y + H).card + 2 ≤ X.card + Y.card + H.card) :
    ∀ x0 ∈ X, ∀ y0 ∈ Y, ∀ g ∈ H, 2 ≤ (X.filter (fun x => x0 + y0 + g - x ∈ Y)).card := by
  intro x0 hx0 y0 hy0 g hg
  set C := H.image (x0 + ·) with hC
  set D := H.image (y0 + ·) with hD
  have hCc : C.card = H.card := IsFinSub.card_image_add (H := H) x0
  have hDc : D.card = H.card := IsFinSub.card_image_add (H := H) y0
  have hXC : X.card + C.card ≤ (X + H).card + (X ∩ C).card := by
    have hsub : X ∪ C ⊆ X + H := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact subset_add_of_zero_mem hH.zero_mem hz
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
        exact Finset.mem_add.2 ⟨x0, hx0, a, ha, rfl⟩
    have := Finset.card_union_add_card_inter X C
    have := Finset.card_le_card hsub
    omega
  have hYD : Y.card + D.card ≤ (Y + H).card + (Y ∩ D).card := by
    have hsub : Y ∪ D ⊆ Y + H := by
      intro z hz
      rcases Finset.mem_union.1 hz with hz | hz
      · exact subset_add_of_zero_mem hH.zero_mem hz
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hz
        exact Finset.mem_add.2 ⟨y0, hy0, a, ha, rfl⟩
    have := Finset.card_union_add_card_inter Y D
    have := Finset.card_le_card hsub
    omega
  set z := x0 + y0 + g with hz
  set Q := C.filter (fun x => z - x ∈ Y) with hQ
  have hQc : (Y ∩ D).card ≤ Q.card := by
    have hsub : (Y ∩ D).image (fun y => z - y) ⊆ Q := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hw
      obtain ⟨hyY, hyD⟩ := Finset.mem_inter.1 hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hyD
      rw [hQ, Finset.mem_filter]
      refine ⟨?_, ?_⟩
      · rw [hC, Finset.mem_image]
        refine ⟨g + -a, hH.add_mem _ hg _ (hH.neg_mem _ ha), ?_⟩
        rw [hz]; abel
      · have : z - (z - (y0 + a)) = y0 + a := sub_sub_cancel z _
        rw [this]; exact hyY
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (sub_right_injective)] at this
    exact this
  have hunion : ((X ∩ C) ∪ Q).card ≤ C.card := by
    apply Finset.card_le_card
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · exact (Finset.mem_inter.1 hw).2
    · exact (Finset.mem_filter.1 hw).1
  have hui := Finset.card_union_add_card_inter (X ∩ C) Q
  have hfin : (X ∩ C) ∩ Q ⊆ X.filter (fun x => z - x ∈ Y) := by
    intro w hw
    rw [Finset.mem_filter]
    exact ⟨(Finset.mem_inter.1 (Finset.mem_inter.1 hw).1).1,
      (Finset.mem_filter.1 (Finset.mem_inter.1 hw).2).2⟩
  have := Finset.card_le_card hfin
  omega

/-! ## Kneser's theorem in `ZMod n` (statement; proved below as `kneserHypothesis_holds`) -/

/-- The stabilizer (period) of a subset of `ZMod n`. -/
def stab [NeZero n] (E : Finset (ZMod n)) : Finset (ZMod n) :=
  Finset.univ.filter (fun g => E.image (g + ·) = E)

/-- **Kneser's addition theorem** in the finite cyclic groups `ZMod n`:
if `H` is the stabilizer of `A + B`, then `|A + H| + |B + H| ≤ |A + B| + |H|`.
This classical theorem (Kneser 1953; Plagne's Theorem 7) is not in Mathlib. It is stated
here as a `Prop` so that the reduction `conjecture28_of_ge_48_of_kneser` can be read on its
own; the module proves it as `kneserHypothesis_holds` (via `kneser_general`), so the final
theorem `conjecture28_of_ge_48` is unconditional. -/
def KneserHypothesis : Prop :=
  ∀ (n : ℕ) [NeZero n] (A B : Finset (ZMod n)), A.Nonempty → B.Nonempty →
    (A + stab (A + B)).card + (B + stab (A + B)).card ≤ (A + B).card + (stab (A + B)).card

theorem stab_isFinSub [NeZero n] (E : Finset (ZMod n)) : IsFinSub (stab E) where
  zero_mem := by
    simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and, zero_add]
    exact Finset.image_id'
  add_mem a ha b hb := by
    simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    have : E.image (fun x => a + b + x) = (E.image (fun x => b + x)).image (fun x => a + x) := by
      rw [Finset.image_image]
      congr 1
      funext x
      simp [Function.comp, add_assoc]
    rw [this, hb, ha]
  neg_mem a ha := by
    simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    conv_lhs => rw [← ha]
    rw [Finset.image_image]
    have : ((fun x => -a + x) ∘ fun x => a + x) = id := by
      funext x; simp
    rw [this, Finset.image_id]

theorem add_stab_subset [NeZero n] (E : Finset (ZMod n)) {z g : ZMod n} (hz : z ∈ E)
    (hg : g ∈ stab E) : z + g ∈ E := by
  simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and] at hg
  rw [← hg]
  exact Finset.mem_image.2 ⟨z, hz, add_comm g z⟩

/-- Consequence of Kneser used in the proof: if `|X + Y| ≤ |X| + |Y| - 2`, or
`|X - Y| ≤ |X| + |Y| - 2`, then there is a finite subgroup `H` with at least two elements such
that every element of `(X + Y) + H` has at least two representations `x + y`. -/
theorem kneser_step (hK : KneserHypothesis) [NeZero n] {X Y : Finset (ZMod n)}
    (hX : X.Nonempty) (hY : Y.Nonempty)
    (hsmall : (X + Y).card + 2 ≤ X.card + Y.card ∨ (X - Y).card + 2 ≤ X.card + Y.card) :
    ∃ H : Finset (ZMod n), IsFinSub H ∧ 2 ≤ H.card ∧
      ∀ x0 ∈ X, ∀ y0 ∈ Y, ∀ g ∈ H, 2 ≤ (X.filter (fun x => x0 + y0 + g - x ∈ Y)).card := by
  rcases hsmall with hs | hs
  · have hk := hK n X Y hX hY
    have hH := stab_isFinSub (X + Y)
    have h1 := Finset.card_le_card (subset_add_of_zero_mem (X := X) hH.zero_mem)
    have h2 := Finset.card_le_card (subset_add_of_zero_mem (X := Y) hH.zero_mem)
    refine ⟨stab (X + Y), hH, by omega, fiber_two hH (by omega)⟩
  · have hY' : (-Y).Nonempty := hY.neg
    have hk := hK n X (-Y) hX hY'
    rw [← sub_eq_add_neg] at hk
    have hH := stab_isFinSub (X - Y)
    have hnegH : -stab (X - Y) = stab (X - Y) := by
      ext x
      simp only [Finset.mem_neg]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hH.neg_mem y hy
      · intro hx
        exact ⟨-x, hH.neg_mem x hx, neg_neg x⟩
    have hYH : (-Y + stab (X - Y)).card = (Y + stab (X - Y)).card := by
      rw [← Finset.card_neg (-Y + stab (X - Y)), neg_add, neg_neg, hnegH]
    rw [hYH] at hk
    have h1 := Finset.card_le_card (subset_add_of_zero_mem (X := X) hH.zero_mem)
    have h2 := Finset.card_le_card (subset_add_of_zero_mem (X := Y) hH.zero_mem)
    refine ⟨stab (X - Y), hH, by omega, fiber_two hH (by omega)⟩


/-! ## The numerical contradiction for `h ≥ 48` -/

theorem two_mul_tri (h : ℕ) : 2 * (h * (h + 1) / 2) = h * (h + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self h).two_dvd

theorem sum_range_id_int (m : ℕ) : (∑ i ∈ range (m + 1), (i : ℤ)) * 2 = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring

theorem sum_Icc_id_int (m : ℕ) : (∑ i ∈ Icc 1 m, (i : ℤ)) * 2 = m * (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_Icc_succ_top (by omega), add_mul, ih]; push_cast; ring

/-- Subadditive deficits: averaging over splittings `w = i + (w - i)`. -/
theorem deficit_split (d : ℕ → ℤ) (w t : ℕ) (K : ℤ) (hw3 : 3 ≤ w) (hdw : 0 ≤ d w)
    (hsub : ∀ i, 1 ≤ i → i < w → d w ≤ d i + d (w - i))
    (hnn : ∀ i, 1 ≤ i → i < w → 0 ≤ d i)
    (hK : ∑ i ∈ (Ico 1 w).filter (fun i => i ≠ t), d i ≤ K) :
    ((w : ℤ) - 3) * d w ≤ 2 * K := by
  set f : ℕ → ℤ := fun i => if i = t then 0 else d i with hf
  set good : ℕ → Prop := fun i => i ≠ t ∧ w - i ≠ t with hgood
  have hfsum : ∑ i ∈ Ico 1 w, f i = ∑ i ∈ (Ico 1 w).filter (fun i => i ≠ t), d i := by
    rw [sum_filter]
    refine sum_congr rfl (fun i _ => ?_)
    simp only [hf]
    by_cases hit : i = t <;> simp [hit]
  have hfrefl : ∑ i ∈ Ico 1 w, f (w - i) = ∑ i ∈ Ico 1 w, f i := by
    rw [sum_Ico_reflect f 1 (Nat.le_succ w), show w + 1 - w = 1 by omega,
      show w + 1 - 1 = w by omega]
  have hg : ∑ i ∈ Ico 1 w, (if good i then d w else 0) ≤
      ∑ i ∈ Ico 1 w, f i + ∑ i ∈ Ico 1 w, f (w - i) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [mem_Ico] at hi
    have h1 := hnn i hi.1 hi.2
    have h2 := hnn (w - i) (by omega) (by omega)
    have hfi : 0 ≤ f i := by simp only [hf]; split_ifs <;> linarith
    have hfw : 0 ≤ f (w - i) := by simp only [hf]; split_ifs <;> linarith
    by_cases hgi : good i
    · simp only [hgi, ↓reduceIte]
      have e1 : f i = d i := by simp only [hf, hgi.1, ↓reduceIte]
      have e2 : f (w - i) = d (w - i) := by simp only [hf, hgi.2, ↓reduceIte]
      rw [e1, e2]
      exact hsub i hi.1 hi.2
    · simp only [hgi, ↓reduceIte]
      linarith
  have hcount : ∑ i ∈ Ico 1 w, (if good i then d w else 0) =
      ((Ico 1 w).filter good).card * d w := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcard : (w : ℤ) - 3 ≤ ((Ico 1 w).filter good).card := by
    have h1 := card_filter_add_card_filter_not (s := Ico 1 w) good
    have h2 : ((Ico 1 w).filter fun i => ¬ good i) ⊆ {t, w - t} := by
      intro i hi
      rw [mem_filter, mem_Ico] at hi
      simp only [hgood, not_and_or, ne_eq, not_not] at hi
      rcases hi.2 with h | h
      · simp [h]
      · simp only [mem_insert, mem_singleton]; right; omega
    have h3 := card_le_card h2
    have h4 : ({t, w - t} : Finset ℕ).card ≤ 2 := card_le_two
    rw [Nat.card_Ico] at h1
    have : (w - 1 : ℕ) ≤ ((Ico 1 w).filter good).card + 2 := by omega
    have : ((w - 1 : ℕ) : ℤ) = (w : ℤ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ w)]; ring
    omega
  have : ((w : ℤ) - 3) * d w ≤ ((Ico 1 w).filter good).card * d w :=
    mul_le_mul_of_nonneg_right hcard hdw
  linarith


/-- Final polynomial inequality (pure arithmetic in `h`, `r`, `p`, `q`). -/
theorem final_poly (h r p q : ℤ) (hh : 48 ≤ h) (_hr0 : 0 ≤ r) (h8 : 8 * r ≤ h)
    (hpq : p + q = h - r) (hqp : p ≤ q) (hqp1 : q ≤ p + 1) :
    140 * h - 438 + 18 * r < 54 * ((p * (p + 1) + q * (q + 1) + 4 * p * q - h * (h + 1)) / 2) := by
  have h4 : (p + q) ^ 2 - 1 ≤ 4 * p * q := by
    rcases (show q = p ∨ q = p + 1 by omega) with rfl | rfl <;> nlinarith
  have hW2 : 2 ∣ (p * (p + 1) + q * (q + 1) + 4 * p * q - h * (h + 1)) := by
    have e1 : 2 ∣ p * (p + 1) := (Int.even_mul_succ_self p).two_dvd
    have e2 : 2 ∣ q * (q + 1) := (Int.even_mul_succ_self q).two_dvd
    have e3 : 2 ∣ h * (h + 1) := (Int.even_mul_succ_self h).two_dvd
    have e4 : 2 ∣ 4 * p * q := ⟨2 * p * q, by ring⟩
    exact ((e1.add e2).add e4).sub e3
  obtain ⟨W, hW⟩ := hW2
  rw [hW, Int.mul_ediv_cancel_left _ (by norm_num)]
  have hm : p + q = h - r := hpq
  have : 4 * W ≥ 3 * (h - r) ^ 2 + 2 * (h - r) - 1 - 2 * h ^ 2 - 2 * h := by
    have : 2 * (2 * W) = 2 * (p + q) ^ 2 + 4 * p * q + 2 * (p + q) - 2 * h ^ 2 - 2 * h := by
      rw [← hW]; ring
    rw [hm] at this h4
    nlinarith
  nlinarith [mul_nonneg (show (0:ℤ) ≤ h - 8 * r by linarith) (show (0:ℤ) ≤ h by linarith),
    mul_nonneg (show (0:ℤ) ≤ h - 48 by linarith) (show (0:ℤ) ≤ h by linarith),
    mul_nonneg _hr0 _hr0]


theorem iter_deficit (d : ℕ → ℤ) (S k : ℕ) (hdk : d k = 0)
    (hdsub : ∀ i j, i + j ≤ S → d (i + j) ≤ d i + d j) :
    ∀ Q j, Q * k + j ≤ S → d (Q * k + j) ≤ d j := by
  intro Q
  induction Q with
  | zero => intro j _; simp
  | succ Q ih =>
    intro j hQ
    have e : (Q + 1) * k + j = k + (Q * k + j) := by ring
    have hle : Q * k + j ≤ S := by
      have : Q * k ≤ (Q + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ Q)
      omega
    rw [e]
    have h1 := hdsub k (Q * k + j) (by rw [← e]; exact hQ)
    have h2 := ih j hle
    rw [hdk] at h1
    linarith

/-- Case analysis on the remainder `t = S mod k`: the total deficit is at most `3K`. -/
theorem deficit_total (d : ℕ → ℤ) (S h k t : ℕ) (K E : ℤ) (hk : 1 ≤ k) (hkh : k ≤ h)
    (h3 : 3 ≤ h) (hhS : h + 1 ≤ S) (htdef : t = S % k) (hd0 : d 0 = 0) (hdk : d k = 0)
    (hdsub : ∀ i j, i + j ≤ S → d (i + j) ≤ d i + d j)
    (hED : E ≤ K + d S) (hkey : E - d t ≤ K)
    (hsingle : ∀ i, i ≤ h → i ≠ t → d i ≤ K)
    (hpair : ∀ i j, i ≤ h → j ≤ h → i ≠ t → j ≠ t → i ≠ j → d i + d j ≤ K) (hK0 : 0 ≤ K) :
    E ≤ 3 * K := by
  have hditer := iter_deficit d S k hdk hdsub
  have htk : t < k := by rw [htdef]; exact Nat.mod_lt _ (by omega)
  have hSdiv : S / k * k + t = S := by rw [htdef, mul_comm]; exact Nat.div_add_mod S k
  rcases Nat.lt_trichotomy t 1 with ht0 | ht1 | ht2
  · have : t = 0 := by omega
    rw [this, hd0] at hkey
    linarith
  · subst ht1
    have hk2 : 2 ≤ k := by omega
    have hQ : 1 ≤ S / k := by
      rcases Nat.eq_zero_or_pos (S / k) with h0 | h0
      · rw [h0] at hSdiv; omega
      · exact h0
    have hQk : k ≤ S / k * k := by
      have := Nat.mul_le_mul_right k hQ
      omega
    have hsplit : S / k * k = (S / k - 1) * k + k := by
      rw [Nat.sub_mul, one_mul]; omega
    rcases Nat.eq_or_lt_of_le hk2 with hk2' | hk3
    · -- k = 2
      have e : S = (S / k - 1) * k + 3 := by rw [← hk2'] at hsplit hSdiv ⊢; omega
      have h1 := hditer (S / k - 1) 3 (by rw [← e])
      rw [← e] at h1
      have h2 := hsingle 3 (by omega) (by omega)
      linarith
    · -- k ≥ 3
      have e : S = (S / k - 1) * k + (2 + (k - 1)) := by omega
      have h1 := hditer (S / k - 1) (2 + (k - 1)) (by rw [← e])
      rw [← e] at h1
      have h2 := hdsub 2 (k - 1) (by omega)
      by_cases hk3' : k - 1 = 2
      · rw [hk3'] at h1 h2
        have := hsingle 2 (by omega) (by omega)
        linarith
      · have := hpair 2 (k - 1) (by omega) (by omega) (by omega) (by omega)
          (fun e => hk3' e.symm)
        linarith
  · have h1 := hdsub 1 (t - 1) (by omega)
    rw [show 1 + (t - 1) = t by omega] at h1
    by_cases ht2' : t = 2
    · subst ht2'
      have := hsingle 1 (by omega) (by omega)
      simp only [show 2 - 1 = 1 from rfl] at h1
      linarith
    · have := hpair 1 (t - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      linarith

/-- The final combination of the packing inequality with the deficit bounds. -/
theorem final_combine (k W c r T D u dp dq Δp Δq E p q : ℤ) (hk : 0 < k) (hW0 : 0 ≤ W)
    (hu : k * c ≤ u)
    (hmain : W * u + k * (1 - r + T) ≤ Δp + Δq - E + q * dp + p * dq)
    (hΔpE : Δp ≤ E) (hΔqE : Δq ≤ E) (hE3 : E ≤ 3 * (k * D))
    (hdp : (p - 3) * dp ≤ 2 * (k * D)) (hdq : (q - 3) * dq ≤ 2 * (k * D))
    (hdp0 : 0 ≤ dp) (hdq0 : 0 ≤ dq) (hp : 21 ≤ p) (hqp : p ≤ q) (hqp1 : q ≤ p + 1) :
    18 * (W * c + 1 - r + T) ≤ 140 * D := by
  have hWu : W * (k * c) ≤ W * u := mul_le_mul_of_nonneg_left hu hW0
  have hA1 : 18 * (q * dp) ≤ 22 * ((p - 3) * dp) := by
    have h1 : 18 * q ≤ 22 * (p - 3) := by linarith
    have := mul_le_mul_of_nonneg_right h1 hdp0
    linarith
  have hA2 : 18 * (p * dq) ≤ 21 * ((q - 3) * dq) := by
    have h1 : 18 * p ≤ 21 * (q - 3) := by linarith
    have := mul_le_mul_of_nonneg_right h1 hdq0
    linarith
  have hcomb : k * (18 * (W * c + 1 - r + T)) ≤ k * (140 * D) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hk

set_option maxHeartbeats 4000000 in
/-- **The numerical core of the proof for `h ≥ 48`.** Here `b i` stands for `|iA| - 1`,
`c = |A|`, `n` is the group order, `T` the excess of the cover, and `r = h - m` where layers
`0A, …, mA` are pairwise disjoint. The hypotheses are exactly the inequalities proved
combinatorially under failure of Conjecture 28; they are contradictory. -/
theorem numeric_contra (h r : ℕ) (c n T : ℤ) (b : ℕ → ℤ)
    (hh : 48 ≤ h) (hc : 3 ≤ c) (hr1 : 1 ≤ r) (hrh : r ≤ h)
    (hb0 : b 0 = 0) (hb1 : b 1 = c - 1)
    (hsup : ∀ i j, i + j ≤ h * (h + 1) / 2 → b i + b j ≤ b (i + j))
    (hgrow : ∀ i, 1 ≤ i → i < h * (h + 1) / 2 → b i + c ≤ b (i + 1))
    (hbS : b (h * (h + 1) / 2) + c ≤ n)
    (hnT : n + T = ∑ i ∈ range (h + 1), b i + h)
    (hT : ∑ j ∈ Icc 1 (r - 1), (b j + 1) ≤ T)
    (hpack : ∀ p q, 1 ≤ p → 1 ≤ q → p + q = h - r →
      ∑ i ∈ range (p + 1), (b i + b q + 1) + ∑ j ∈ range q, (b p + b j + 1) ≤ n) :
    False := by
  obtain ⟨S, hSdef⟩ : ∃ S, S = h * (h + 1) / 2 := ⟨_, rfl⟩
  rw [← hSdef] at hsup hgrow hbS
  have hS2 : 2 * S = h * (h + 1) := hSdef ▸ two_mul_tri h
  have hhS : h + 1 ≤ S := by nlinarith
  have hlow : ∀ i, 1 ≤ i → i ≤ S → (i : ℤ) * c - 1 ≤ b i := by
    intro i
    induction i with
    | zero => intro h0; omega
    | succ i ih =>
      intro _ hiS
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp [hb1]
      · have := ih hi (by omega)
        have := hgrow i hi (by omega)
        push_cast; linarith
  have hr1' : (1 : ℤ) ≤ r := by exact_mod_cast hr1
  have hT2 : c * ((r : ℤ) * (r - 1)) ≤ 2 * T := by
    have h1 : ∑ j ∈ Icc 1 (r - 1), ((j : ℤ) * c) ≤ ∑ j ∈ Icc 1 (r - 1), (b j + 1) := by
      apply sum_le_sum; intro j hj; rw [mem_Icc] at hj
      have := hlow j hj.1 (by omega); linarith
    have h2 : (∑ j ∈ Icc 1 (r - 1), ((j : ℤ) * c)) * 2 = c * ((r : ℤ) * (r - 1)) := by
      rw [← sum_mul, mul_comm _ c, mul_assoc, sum_Icc_id_int]
      push_cast [Nat.cast_sub hr1]; ring
    linarith
  have hT0 : 0 ≤ T := by
    have : 0 ≤ c * ((r : ℤ) * (r - 1)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    linarith
  -- Gauss sums
  have hgs : ∑ i ∈ range (h + 1), (i : ℤ) = S := by
    have := sum_range_id_int h
    have hS2' : (2 : ℤ) * S = h * (h + 1) := by exact_mod_cast hS2
    linarith
  have hsumB : ∑ i ∈ range (h + 1), b i = ∑ i ∈ range h, b (i + 1) := by
    rw [sum_range_succ']; simp [hb0]
  -- some index has slope at least c
  have hex : ∃ i ∈ Icc 1 h, (i : ℤ) * c ≤ b i := by
    by_contra hne
    simp only [not_exists, not_and, not_le] at hne
    have h1 : ∑ i ∈ range h, (b (i + 1) + 1) ≤ ∑ i ∈ range h, (((i + 1 : ℕ) : ℤ) * c) := by
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
      have := hne (i + 1) (mem_Icc.2 ⟨by omega, by omega⟩)
      linarith
    have h2 : ∑ i ∈ range h, (((i + 1 : ℕ) : ℤ) * c) = S * c := by
      rw [← sum_mul, ← hgs, sum_range_succ' (fun i => (i : ℤ))]
      simp
    have h3 : ∑ i ∈ range h, (b (i + 1) + 1) = ∑ i ∈ range h, b (i + 1) + h := by
      rw [sum_add_distrib]; simp
    have := hlow S (by omega) le_rfl
    linarith
  -- the maximal slope
  obtain ⟨k, hk, hkmax⟩ := exists_max_image (Icc 1 h) (fun i => (b i : ℚ) / (i : ℚ))
    ⟨1, mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  rw [mem_Icc] at hk
  have hkpos : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  have hkb : ∀ i, 1 ≤ i → i ≤ h → (k : ℤ) * b i ≤ i * b k := by
    intro i hi1 hih
    have := hkmax i (mem_Icc.2 ⟨hi1, hih⟩)
    rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < i by omega))
      (by exact_mod_cast (show 0 < k by omega))] at this
    have : (((k : ℤ) * b i : ℤ) : ℚ) ≤ (((i : ℤ) * b k : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨u, hudef⟩ : ∃ u, u = b k := ⟨_, rfl⟩
  have hu : (k : ℤ) * c ≤ u := by
    obtain ⟨i0, hi0, hb⟩ := hex
    rw [mem_Icc] at hi0
    have h1 := hkb i0 hi0.1 hi0.2
    have hi0pos : (0 : ℤ) < i0 := by exact_mod_cast (show 0 < i0 by omega)
    have h2 : (k : ℤ) * (i0 * c) ≤ k * b i0 := mul_le_mul_of_nonneg_left hb hkpos.le
    have h3 : (i0 : ℤ) * (k * c) ≤ i0 * u := by rw [hudef]; linarith
    exact le_of_mul_le_mul_left h3 hi0pos
  -- deficits
  obtain ⟨d, hddef⟩ : ∃ d : ℕ → ℤ, d = fun i : ℕ => (i : ℤ) * u - k * b i := ⟨_, rfl⟩
  have hdv : ∀ i, d i = (i : ℤ) * u - k * b i := fun i => by rw [hddef]
  have hd0 : d 0 = 0 := by rw [hdv, hb0]; ring
  have hdk : d k = 0 := by rw [hdv, ← hudef]; ring
  have hdnn : ∀ i, 1 ≤ i → i ≤ h → 0 ≤ d i := fun i h1 h2 => by
    have := hkb i h1 h2; rw [hdv, ← hudef] at *; linarith
  have hdnn' : ∀ i ∈ range (h + 1), 0 ≤ d i := by
    intro i hi
    rw [mem_range] at hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [hd0]
    · exact hdnn i hi0 (by omega)
  have hdsub : ∀ i j, i + j ≤ S → d (i + j) ≤ d i + d j := by
    intro i j hij
    have h1 := mul_le_mul_of_nonneg_left (hsup i j hij) hkpos.le
    rw [hdv, hdv, hdv]; push_cast; linarith
  have hditer := iter_deficit d S k hdk hdsub
  -- total deficit
  obtain ⟨E, hEdef⟩ : ∃ E, E = ∑ i ∈ range (h + 1), d i := ⟨_, rfl⟩
  have hE : E = (S : ℤ) * u - k * ∑ i ∈ range (h + 1), b i := by
    rw [hEdef]
    simp only [hdv]
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum, hgs]
  obtain ⟨D, hDdef⟩ : ∃ D, D = (h : ℤ) - c - T := ⟨_, rfl⟩
  have hED : E ≤ k * D + d S := by
    have h1 : (k : ℤ) * b S ≤ k * (n - c) := mul_le_mul_of_nonneg_left (by linarith) hkpos.le
    have h2 : (k : ℤ) * (n + T) = k * (∑ i ∈ range (h + 1), b i + h) := by rw [hnT]
    rw [hE, hDdef, hdv]
    linarith
  -- remainder
  obtain ⟨t, htdef⟩ : ∃ t, t = S % k := ⟨_, rfl⟩
  have htk : t < k := by rw [htdef]; exact Nat.mod_lt _ (by omega)
  have hSdiv : S / k * k + t = S := by rw [htdef, mul_comm]; exact Nat.div_add_mod S k
  have hdt : d S ≤ d t := by
    have := hditer (S / k) t (by rw [hSdiv])
    rwa [hSdiv] at this
  have hkey : E - d t ≤ k * D := by linarith
  have hsubset : ∀ I ⊆ range (h + 1), t ∉ I → ∑ i ∈ I, d i ≤ E - d t := by
    intro I hI htI
    have htm : t ∈ range (h + 1) := mem_range.2 (by omega)
    have h1 : E = d t + ∑ i ∈ (range (h + 1)).erase t, d i := by
      rw [hEdef, add_sum_erase _ _ htm]
    have h2 : ∑ i ∈ I, d i ≤ ∑ i ∈ (range (h + 1)).erase t, d i := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        exact mem_erase.2 ⟨fun hit => htI (hit ▸ hi), hI hi⟩
      · intro i hi _
        exact hdnn' i (mem_of_mem_erase hi)
    linarith
  have hsingle : ∀ i, i ≤ h → i ≠ t → d i ≤ k * D := by
    intro i hih hit
    have := hsubset {i} (by simp; omega) (by simpa using fun h' => hit h'.symm)
    simp at this
    linarith
  have hpair : ∀ i j, i ≤ h → j ≤ h → i ≠ t → j ≠ t → i ≠ j → d i + d j ≤ k * D := by
    intro i j hih hjh hit hjt hij
    have := hsubset {i, j} (by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_range]; omega)
      (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨fun e => hit e.symm, fun e => hjt e.symm⟩)
    rw [sum_pair hij] at this
    linarith
  have hD0 : 0 ≤ D := by
    have := hsubset ∅ (empty_subset _) (Finset.notMem_empty t)
    rw [sum_empty] at this
    have h1 : (k : ℤ) * 0 ≤ k * D := by linarith
    exact le_of_mul_le_mul_left h1 hkpos
  have hkD0 : 0 ≤ (k : ℤ) * D := mul_nonneg hkpos.le hD0
  have hE3 : E ≤ 3 * (k * D) :=
    deficit_total d S h k t (k * D) E hk.1 hk.2 (by omega) hhS htdef hd0 hdk hdsub
      (by linarith) hkey hsingle hpair hkD0
  have hdw : ∀ w, 4 ≤ w → w ≤ h → ((w : ℤ) - 3) * d w ≤ 2 * (k * D) := by
    intro w hw4 hwh
    refine deficit_split d w t (k * D) (by omega) (hdnn w (by omega) hwh) ?_ ?_ ?_
    · intro i h1 h2
      have := hdsub i (w - i) (by omega)
      rwa [Nat.add_sub_cancel' h2.le] at this
    · intro i h1 h2; exact hdnn i h1 (by omega)
    · refine le_trans (hsubset _ ?_ ?_) hkey
      · intro i hi; rw [mem_filter, mem_Ico] at hi; rw [mem_range]; omega
      · intro hti; rw [mem_filter] at hti; exact hti.2 rfl
  -- the cut
  have hT2' : (3 : ℤ) * ((r : ℤ) * (r - 1)) ≤ 2 * T := by
    have : 0 ≤ (r : ℤ) * (r - 1) := mul_nonneg (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_right hc this
    linarith
  have hTh : T + c ≤ h := by rw [hDdef] at hD0; linarith
  have h8 : 8 * r ≤ h := by
    by_cases hr6 : r ≤ 6
    · omega
    · have hr7 : (7 : ℤ) ≤ r := by exact_mod_cast (show 7 ≤ r by omega)
      have : (8 : ℤ) * r ≤ h := by nlinarith
      exact_mod_cast this
  obtain ⟨p, hpdef⟩ : ∃ p, p = (h - r) / 2 := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q, q = h - r - p := ⟨_, rfl⟩
  have hp21 : 21 ≤ p := by omega
  have hpq : p + q = h - r := by omega
  have hqp : p ≤ q := by omega
  have hqp1 : q ≤ p + 1 := by omega
  have hqh : q ≤ h := by omega
  have hpS : p + q ≤ S := by omega
  have hP := hpack p q (by omega) (by omega) hpq
  -- partial sums
  have hΔ : ∀ j, ∑ i ∈ range (j + 1), d i =
      (∑ i ∈ range (j + 1), (i : ℤ)) * u - k * ∑ i ∈ range (j + 1), b i := by
    intro j
    simp only [hdv]
    rw [sum_sub_distrib, ← sum_mul, ← mul_sum]
  have hΔle : ∀ j, j ≤ h → ∑ i ∈ range (j + 1), d i ≤ E := by
    intro j hj
    rw [hEdef]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi; rw [mem_range] at hi ⊢; omega
    · intro i hi _; exact hdnn' i hi
  have hΔnn : ∀ j, j ≤ h → 0 ≤ ∑ i ∈ range (j + 1), d i := by
    intro j hj
    apply sum_nonneg
    intro i hi; rw [mem_range] at hi; exact hdnn' i (mem_range.2 (by omega))
  set Bp := ∑ i ∈ range (p + 1), b i with hBp
  set Bq := ∑ i ∈ range (q + 1), b i with hBq
  set Δp := ∑ i ∈ range (p + 1), d i with hΔp
  set Δq := ∑ i ∈ range (q + 1), d i with hΔq
  have hsp := sum_range_id_int p
  have hsq := sum_range_id_int q
  set sp := ∑ i ∈ range (p + 1), (i : ℤ) with hspdef
  set sq := ∑ i ∈ range (q + 1), (i : ℤ) with hsqdef
  have hP1 : ∑ i ∈ range (p + 1), (b i + b q + 1) = Bp + (p + 1) * (b q + 1) := by
    rw [sum_add_distrib, sum_add_distrib]; simp; ring
  have hP2 : ∑ j ∈ range q, (b p + b j + 1) = q * (b p + 1) + (Bq - b q) := by
    rw [hBq, sum_range_succ, sum_add_distrib, sum_add_distrib]; simp; ring
  rw [hP1, hP2] at hP
  have F1 : (k : ℤ) * Bp = sp * u - Δp := by have := hΔ p; linarith
  have F2 : (k : ℤ) * Bq = sq * u - Δq := by have := hΔ q; linarith
  have F3 : (k : ℤ) * b p = p * u - d p := by rw [hdv]; ring
  have F4 : (k : ℤ) * b q = q * u - d q := by rw [hdv]; ring
  have F5 : (k : ℤ) * n = S * u - E + k * h - k * T := by
    have h2 : (k : ℤ) * (n + T) = k * (∑ i ∈ range (h + 1), b i + h) := by rw [hnT]
    rw [hE]; linarith
  have hX : (k : ℤ) * (Bp + (p + 1) * (b q + 1) + (q * (b p + 1) + (Bq - b q))) =
      (sp + sq + 2 * p * q) * u - Δp - Δq - q * d p - p * d q + k * (p + q + 1) := by
    linear_combination F1 + F2 + (p : ℤ) * F4 + (q : ℤ) * F3
  have hPk := mul_le_mul_of_nonneg_left hP hkpos.le
  have hpq' : (p : ℤ) + q = h - r := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hpq
    push_cast [Nat.cast_sub hrh] at this
    linarith
  have hkpq : (k : ℤ) * (p + q) = k * (h - r) := by rw [hpq']
  set W := sp + sq + 2 * p * q - S with hWdef
  have hmain : W * u + k * (1 - r + T) ≤ Δp + Δq - E + q * d p + p * d q := by
    rw [hWdef]; linarith
  -- W is positive
  have hWv : W = ((p : ℤ) * (p + 1) + q * (q + 1) + 4 * p * q - h * (h + 1)) / 2 := by
    have hS2' : (2 : ℤ) * S = h * (h + 1) := by exact_mod_cast hS2
    have : (2 : ℤ) * W = (p : ℤ) * (p + 1) + q * (q + 1) + 4 * p * q - h * (h + 1) := by
      rw [hWdef]; linarith
    rw [← this]; simp
  have hfin := final_poly h r p q (by exact_mod_cast hh) (by positivity) (by exact_mod_cast h8) hpq'
    (by exact_mod_cast hqp) (by exact_mod_cast hqp1)
  rw [← hWv] at hfin
  have hW0 : 0 ≤ W := by
    have : (0 : ℤ) ≤ h := by positivity
    have : (0 : ℤ) ≤ r := by positivity
    linarith
  have hdp := hdw p (by omega) (by omega)
  have hdq := hdw q (by omega) hqh
  have hdp0 := hdnn p (by omega) (by omega)
  have hdq0 := hdnn q (by omega) hqh
  have hfc := final_combine k W c r T D u (d p) (d q) Δp Δq E p q hkpos hW0 hu hmain
    (hΔle p (by omega)) (hΔle q hqh) hE3 hdp hdq hdp0 hdq0 (by exact_mod_cast hp21)
    (by exact_mod_cast hqp) (by exact_mod_cast hqp1)
  have hWc : 3 * W ≤ W * c := by
    have := mul_le_mul_of_nonneg_left hc hW0
    linarith
  rw [hDdef] at hfc
  linarith


/-! ## Conjecture 28: definitions and statement -/

/-- A subset of `ZMod n` is *degenerate* (periodic): it is invariant under translation by a
nonzero subgroup, i.e. it is a union of cosets of a nonzero subgroup. -/
def IsPeriodic (E : Finset (ZMod n)) : Prop :=
  ∃ H : AddSubgroup (ZMod n), H ≠ ⊥ ∧ ∀ x ∈ E, ∀ y ∈ H, x + y ∈ E

/-- Plagne's *Vosperian* sets: `|A + X| ≥ min(|G| - 1, |A| + |X|)` whenever `|X| ≥ 2`. -/
def IsVosperian (A : Finset (ZMod n)) : Prop :=
  ∀ X : Finset (ZMod n), 2 ≤ X.card → min (n - 1) (A.card + X.card) ≤ (A + X).card

/-- *Foncièrement générateur* (exact generation): some positive multiple `iA` is the whole group. -/
def ExactlyGenerates (A : Finset (ZMod n)) : Prop :=
  ∃ i, 1 ≤ i ∧ ∀ x : ZMod n, x ∈ i • A

/-- `A ∪ 2A ∪ ⋯ ∪ hA = ZMod n`. -/
def CoveredUpTo (A : Finset (ZMod n)) (h : ℕ) : Prop :=
  ∀ x : ZMod n, ∃ i, 1 ≤ i ∧ i ≤ h ∧ x ∈ i • A

/-- The conclusion of Conjecture 28 at length `N`: `N • A` is periodic and every element of
`N • A` has at least two ordered representations as a sum of `N` elements of `A`. -/
def DegenerateTwice (A : Finset (ZMod n)) (N : ℕ) : Prop :=
  IsPeriodic (N • A) ∧ ∀ x ∈ N • A, 2 ≤ reps A N x

/-- **Plagne's Conjecture 28** (Ann. Inst. Fourier 54 (2004), pp. 1762–1763) for a given `h`:
for every `n ≥ 3` and every exactly generating Vosperian `A ⊆ ℤ/nℤ` with `|A| ≥ 3` and
`A ∪ 2A ∪ ⋯ ∪ hA = ℤ/nℤ`, the set `(h(h+1)/2 + 1)A` is degenerate and each of its elements has
at least two representations. -/
def Conjecture28 (h : ℕ) : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ A : Finset (ZMod n), 3 ≤ A.card → ExactlyGenerates A →
    CoveredUpTo A h → IsVosperian A → DegenerateTwice A (h * (h + 1) / 2 + 1)

/-! ## From a periodic layer with double representations to the conclusion -/

/-- The additive subgroup with carrier a finite subgroup `H`. -/
def IsFinSub.toAddSubgroup {H : Finset (ZMod n)} (hH : IsFinSub H) : AddSubgroup (ZMod n) where
  carrier := ↑H
  add_mem' := fun {a b} ha hb => hH.add_mem a ha b hb
  zero_mem' := hH.zero_mem
  neg_mem' := fun {a} ha => hH.neg_mem a ha

theorem mem_of_one_le_reps {A : Finset (ZMod n)} {k : ℕ} {x : ZMod n} (h : 1 ≤ reps A k x) :
    x ∈ k • A := by
  unfold reps at h
  obtain ⟨f, hf⟩ := Finset.card_pos.1 h
  rw [mem_reps_filter] at hf
  exact (mem_nsmul_iff A k x).2 ⟨f, hf⟩

theorem degenerate_of_good {A H : Finset (ZMod n)} (hH : IsFinSub H) (hH2 : 2 ≤ H.card)
    {k N : ℕ} (hkN : k ≤ N)
    (hgood : ∀ z ∈ k • A, ∀ g ∈ H, z + g ∈ k • A ∧ 2 ≤ reps A k (z + g)) :
    DegenerateTwice A N := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkN
  refine ⟨⟨hH.toAddSubgroup, ?_, ?_⟩, ?_⟩
  · obtain ⟨g, hg, hg0⟩ := Finset.exists_mem_ne (show 1 < H.card by omega) 0
    intro hbot
    have : g ∈ hH.toAddSubgroup := hg
    rw [hbot, AddSubgroup.mem_bot] at this
    exact hg0 this
  · intro x hx y hy
    rw [add_nsmul, Finset.mem_add] at hx ⊢
    obtain ⟨z, hz, w, hw, rfl⟩ := hx
    exact ⟨z + y, (hgood z hz y hy).1, w, hw, by abel⟩
  · intro x hx
    rw [add_nsmul, Finset.mem_add] at hx
    obtain ⟨z, hz, w, hw, rfl⟩ := hx
    have h1 := (hgood z hz 0 hH.zero_mem).2
    rw [add_zero] at h1
    exact le_trans h1 (reps_le_reps_add k l z w hw)

theorem good_of_small (hK : KneserHypothesis) [NeZero n] {A : Finset (ZMod n)}
    (hA : A.Nonempty) (i j : ℕ)
    (hsmall : (i • A + j • A).card + 2 ≤ (i • A).card + (j • A).card ∨
      (i • A - j • A).card + 2 ≤ (i • A).card + (j • A).card) :
    ∃ H, IsFinSub H ∧ 2 ≤ H.card ∧
      ∀ z ∈ (i + j) • A, ∀ g ∈ H, z + g ∈ (i + j) • A ∧ 2 ≤ reps A (i + j) (z + g) := by
  obtain ⟨H, hH, hH2, hfib⟩ := kneser_step hK (hA.nsmul) (hA.nsmul) hsmall
  refine ⟨H, hH, hH2, ?_⟩
  intro z hz g hg
  rw [add_nsmul, Finset.mem_add] at hz
  obtain ⟨x0, hx0, y0, hy0, rfl⟩ := hz
  have h2 := hfib x0 hx0 y0 hy0 g hg
  have h3 := card_pairs_le_reps A i j (x0 + y0 + g)
  refine ⟨?_, le_trans h2 h3⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.1 (show 0 < _ by omega : 0 < ((i • A).filter
    (fun x => x0 + y0 + g - x ∈ j • A)).card)
  rw [Finset.mem_filter] at hx
  rw [add_nsmul, Finset.mem_add]
  exact ⟨x, hx.1, _, hx.2, by abel⟩

theorem card_le_add_right {s t : Finset (ZMod n)} (ht : t.Nonempty) : s.card ≤ (s + t).card := by
  obtain ⟨a, ha⟩ := ht
  calc s.card = (s.image (· + a)).card := (card_image_of_injective _ (add_left_injective a)).symm
    _ ≤ (s + t).card := card_le_card (fun x hx => by
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        exact mem_add.2 ⟨y, hy, a, ha, rfl⟩)

theorem card_nsmul_mono {A : Finset (ZMod n)} (hA : A.Nonempty) {i j : ℕ} (hij : i ≤ j) :
    (i • A).card ≤ (j • A).card := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_nsmul]
  exact card_le_add_right hA.nsmul

theorem sum_range_succ_eq_add_Icc (f : ℕ → ℤ) (h : ℕ) :
    ∑ i ∈ range (h + 1), f i = f 0 + ∑ i ∈ Icc 1 h, f i := by
  induction h with
  | zero => simp
  | succ h ih => rw [sum_range_succ, ih, sum_Icc_succ_top (by omega)]; ring


/-! ## Counting the excess of the cover -/

/-- Union of the layers `1A, …, (i-1)A`. -/
def lowerUnion (A : Finset (ZMod n)) (i : ℕ) : Finset (ZMod n) :=
  (Ico 1 i).biUnion (fun j => j • A)

/-- Overlap of layer `i` with the earlier positive layers. -/
def overlap (A : Finset (ZMod n)) (i : ℕ) : ℕ :=
  ((i • A) ∩ lowerUnion A i).card

theorem overlap_sum (A : Finset (ZMod n)) :
    ∀ j, (lowerUnion A (j + 1)).card + ∑ i ∈ Icc 1 j, overlap A i = ∑ i ∈ Icc 1 j, (i • A).card := by
  intro j
  induction j with
  | zero => simp [lowerUnion]
  | succ j ih =>
    have hU : lowerUnion A (j + 1 + 1) = lowerUnion A (j + 1) ∪ (j + 1) • A := by
      unfold lowerUnion
      rw [Nat.Ico_succ_right_eq_insert_Ico (by omega), biUnion_insert, union_comm]
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), hU]
    have := card_union_add_card_inter (lowerUnion A (j + 1)) ((j + 1) • A)
    have hov : overlap A (j + 1) = (lowerUnion A (j + 1) ∩ (j + 1) • A).card := by
      unfold overlap; rw [inter_comm]
    omega

theorem overlap_total [NeZero n] (A : Finset (ZMod n)) (h : ℕ) (hcov : CoveredUpTo A h) :
    n + ∑ i ∈ Icc 1 h, overlap A i = ∑ i ∈ Icc 1 h, (i • A).card := by
  have h1 := overlap_sum A h
  have h2 : lowerUnion A (h + 1) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i, hi1, hih, hx⟩ := hcov x
    unfold lowerUnion
    exact mem_biUnion.2 ⟨i, mem_Ico.2 ⟨hi1, by omega⟩, hx⟩
  rw [h2, card_univ, ZMod.card] at h1
  exact h1

theorem overlap_lower {A : Finset (ZMod n)} {l M j : ℕ} {x : ZMod n} (hlM : l < M)
    (hxl : x ∈ l • A) (hxM : x ∈ M • A) (hj : 1 ≤ j) :
    (j • A).card ≤ overlap A (M + j) := by
  unfold overlap
  calc (j • A).card = ((j • A).image (x + ·)).card :=
        (card_image_of_injective _ (add_right_injective x)).symm
    _ ≤ _ := by
      apply card_le_card
      intro w hw
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hw
      refine mem_inter.2 ⟨?_, ?_⟩
      · rw [add_nsmul]; exact mem_add.2 ⟨x, hxM, y, hy, rfl⟩
      · unfold lowerUnion
        refine mem_biUnion.2 ⟨l + j, mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
        rw [add_nsmul]; exact mem_add.2 ⟨x, hxl, y, hy, rfl⟩

/-! ## Packing mixed difference sets -/

theorem cell_disjoint {A : Finset (ZMod n)} {M : ℕ}
    (hdisj : ∀ l l', l < M → l' < M → l ≠ l' → Disjoint (l • A) (l' • A))
    {u v u' v' : ℕ} (h1 : u + v' < M) (h2 : u' + v < M) (h3 : u + v' ≠ u' + v) :
    Disjoint (u • A - v • A) (u' • A - v' • A) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨α, hα, β, hβ, rfl⟩ := mem_sub.1 hx
  obtain ⟨α', hα', β', hβ', he⟩ := mem_sub.1 hx'
  have hm1 : α + β' ∈ (u + v') • A := by rw [add_nsmul]; exact mem_add.2 ⟨α, hα, β', hβ', rfl⟩
  have hm2 : α + β' ∈ (u' + v) • A := by
    rw [add_nsmul]
    refine mem_add.2 ⟨α', hα', β, hβ, ?_⟩
    have : α' = α - β + β' := by rw [← he]; abel
    rw [this]; abel
  exact Finset.disjoint_left.1 (hdisj _ _ h1 h2 h3) hm1 hm2

theorem packing [NeZero n] {A : Finset (ZMod n)} {M : ℕ}
    (hdisj : ∀ l l', l < M → l' < M → l ≠ l' → Disjoint (l • A) (l' • A))
    (p q : ℕ) (hpq : p + q < M) :
    ∑ i ∈ range (p + 1), (i • A - q • A).card + ∑ j ∈ range q, (p • A - j • A).card ≤ n := by
  have hF : (∑ i ∈ range (p + 1), (i • A - q • A).card) =
      ((range (p + 1)).biUnion (fun i => i • A - q • A)).card := by
    rw [card_biUnion]
    intro i hi i' hi' hii'
    rw [coe_range, Set.mem_Iio] at hi hi'
    exact cell_disjoint hdisj (by omega) (by omega) (by omega)
  have hG : (∑ j ∈ range q, (p • A - j • A).card) =
      ((range q).biUnion (fun j => p • A - j • A)).card := by
    rw [card_biUnion]
    intro j hj j' hj' hjj'
    rw [coe_range, Set.mem_Iio] at hj hj'
    exact cell_disjoint hdisj (by omega) (by omega) (by omega)
  have hFG : Disjoint ((range (p + 1)).biUnion (fun i => i • A - q • A))
      ((range q).biUnion (fun j => p • A - j • A)) := by
    rw [disjoint_biUnion_left]
    intro i hi
    rw [disjoint_biUnion_right]
    intro j hj
    rw [mem_range] at hi hj
    exact cell_disjoint hdisj (by omega) (by omega) (by omega)
  rw [hF, hG, ← card_union_of_disjoint hFG]
  calc _ ≤ (univ : Finset (ZMod n)).card := card_le_univ _
    _ = n := by rw [card_univ, ZMod.card]


/-! ## Proof of Kneser's theorem (DeVos's argument) -/

section KneserProof

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A finite set closed under `0`, addition and negation. -/
structure IsSubgrp (H : Finset G) : Prop where
  zero_mem : (0 : G) ∈ H
  add_mem : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H
  neg_mem : ∀ a ∈ H, -a ∈ H

omit [DecidableEq G] in
theorem IsSubgrp.sub_mem {H : Finset G} (hH : IsSubgrp H) {a b : G} (ha : a ∈ H) (hb : b ∈ H) :
    a - b ∈ H := by
  rw [sub_eq_add_neg]; exact hH.add_mem _ ha _ (hH.neg_mem _ hb)

/-- The stabilizer (period) of a finite set, as a finite set. -/
def stabG (E : Finset G) : Finset G := (E - E).filter (fun g => E.image (g + ·) = E)

theorem image_add_eq_of_forall {E : Finset G} {g : G} (h : ∀ x ∈ E, g + x ∈ E) :
    E.image (g + ·) = E :=
  eq_of_subset_of_card_le (image_subset_iff.2 h)
    (card_image_of_injective _ (add_right_injective g)).ge

theorem mem_stabG {E : Finset G} (hE : E.Nonempty) {g : G} :
    g ∈ stabG E ↔ ∀ x ∈ E, g + x ∈ E := by
  unfold stabG
  rw [mem_filter]
  constructor
  · rintro ⟨_, h⟩ x hx
    rw [← h]; exact mem_image_of_mem _ hx
  · intro h
    refine ⟨?_, image_add_eq_of_forall h⟩
    obtain ⟨e, he⟩ := hE
    exact mem_sub.2 ⟨g + e, h e he, e, he, by abel⟩

theorem stabG_isSubgrp {E : Finset G} (hE : E.Nonempty) : IsSubgrp (stabG E) where
  zero_mem := (mem_stabG hE).2 (fun x hx => by simpa using hx)
  add_mem a ha b hb := by
    rw [mem_stabG hE] at ha hb ⊢
    intro x hx
    rw [add_assoc]; exact ha _ (hb x hx)
  neg_mem a ha := by
    rw [mem_stabG hE] at ha ⊢
    have himg := image_add_eq_of_forall ha
    intro x hx
    rw [← himg] at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    simpa using hy

theorem stabG_add_mem {E : Finset G} (hE : E.Nonempty) {g x : G} (hg : g ∈ stabG E)
    (hx : x ∈ E) : x + g ∈ E := by
  rw [add_comm]; exact (mem_stabG hE).1 hg x hx

/-- Cosets. -/
def coset (c : G) (H : Finset G) : Finset G := H.image (c + ·)

theorem card_coset (c : G) (H : Finset G) : (coset c H).card = H.card :=
  card_image_of_injective _ (add_right_injective c)

theorem mem_coset {H : Finset G} (_hH : IsSubgrp H) {c x : G} : x ∈ coset c H ↔ x - c ∈ H := by
  unfold coset
  rw [mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩; simpa using hh
  · intro hx; exact ⟨x - c, hx, by abel⟩

theorem self_mem_coset {H : Finset G} (hH : IsSubgrp H) (c : G) : c ∈ coset c H := by
  rw [mem_coset hH, sub_self]; exact hH.zero_mem

theorem coset_eq_of_mem {H : Finset G} (hH : IsSubgrp H) {c x : G} (hx : x ∈ coset c H) :
    coset x H = coset c H := by
  ext y
  rw [mem_coset hH, mem_coset hH] at *
  constructor
  · intro hy
    have := hH.add_mem _ hy _ hx
    simpa using this
  · intro hy
    have := hH.sub_mem hy hx
    simpa using this

theorem coset_subset_of_periodic {H S : Finset G} (hS : ∀ x ∈ S, ∀ h ∈ H, x + h ∈ S) {c : G}
    (hc : c ∈ S) : coset c H ⊆ S := by
  intro y hy
  obtain ⟨h, hh, rfl⟩ := mem_image.1 hy
  exact hS c hc h hh

theorem add_subgrp_periodic {H : Finset G} (hH : IsSubgrp H) (U : Finset G) :
    ∀ x ∈ U + H, ∀ h ∈ H, x + h ∈ U + H := by
  intro x hx h hh
  obtain ⟨u, hu, h', hh', rfl⟩ := mem_add.1 hx
  exact mem_add.2 ⟨u, hu, h' + h, hH.add_mem _ hh' _ hh, by abel⟩

theorem subset_add_subgrp {H : Finset G} (hH : IsSubgrp H) (U : Finset G) : U ⊆ U + H :=
  fun x hx => mem_add.2 ⟨x, hx, 0, hH.zero_mem, add_zero x⟩

theorem add_subgrp_mono {H H' : Finset G} (hsub : H' ⊆ H) (U : Finset G) : U + H' ⊆ U + H :=
  add_subset_add_left hsub

/-- The additive subgroup with carrier a finite subgroup. -/
def IsSubgrp.toAddSubgroup {H : Finset G} (hH : IsSubgrp H) : AddSubgroup G where
  carrier := ↑H
  add_mem' := fun {a b} ha hb => hH.add_mem a ha b hb
  zero_mem' := hH.zero_mem
  neg_mem' := fun {a} ha => hH.neg_mem a ha

/-- A set periodic under a finite subgroup `H` has cardinality `|H|` times the number of
cosets it meets. -/
theorem periodic_card {H : Finset G} (hH : IsSubgrp H) {S : Finset G}
    (hS : ∀ x ∈ S, ∀ h ∈ H, x + h ∈ S) [DecidableEq (G ⧸ hH.toAddSubgroup)] :
    S.card = (S.image (QuotientAddGroup.mk' hH.toAddSubgroup)).card * H.card := by
  rw [card_eq_sum_card_image (QuotientAddGroup.mk' hH.toAddSubgroup) S]
  apply sum_const_nat
  intro c hc
  obtain ⟨s0, hs0, rfl⟩ := mem_image.1 hc
  have : S.filter (fun x => QuotientAddGroup.mk' hH.toAddSubgroup x =
      QuotientAddGroup.mk' hH.toAddSubgroup s0) = coset s0 H := by
    ext x
    rw [mem_filter, mem_coset hH, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
      QuotientAddGroup.eq]
    constructor
    · rintro ⟨_, hx⟩
      have := hH.neg_mem _ hx
      have e : -(-x + s0) = x - s0 := by abel
      rw [e] at this; exact this
    · intro hx
      refine ⟨?_, ?_⟩
      · have := hS s0 hs0 _ hx
        simpa using this
      · have := hH.neg_mem _ hx
        have e : -(x - s0) = -x + s0 := by abel
        rw [e] at this; exact this
  rw [this, card_coset]

theorem dvd_card_of_periodic {H : Finset G} (hH : IsSubgrp H) {S : Finset G}
    (hS : ∀ x ∈ S, ∀ h ∈ H, x + h ∈ S) : H.card ∣ S.card := by
  classical
  rw [periodic_card hH hS]
  exact Dvd.intro_left _ rfl

/-- The coset inequality: `|U + H| - |U + H'| ≥ |H| - |(U ∩ (c + H)) + H'|` when `H' ⊆ H` and
`U` meets `c + H`. -/
theorem coset_ineq {H H' U : Finset G} (hH : IsSubgrp H) (hsub : H' ⊆ H) {c : G}
    (hc : (U ∩ coset c H).Nonempty) :
    H.card + (U + H').card ≤ (U + H).card + ((U ∩ coset c H) + H').card := by
  have h1 : (U + H') ∪ coset c H ⊆ U + H := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact add_subgrp_mono hsub U hx
    · obtain ⟨v, hv⟩ := hc
      rw [mem_inter] at hv
      rw [mem_coset hH] at hx
      have hv2 := (mem_coset hH).1 hv.2
      refine mem_add.2 ⟨v, hv.1, x - v, ?_, by abel⟩
      have := hH.sub_mem hx hv2
      have e : x - c - (v - c) = x - v := by abel
      rwa [e] at this
  have h2 : (U + H') ∩ coset c H ⊆ (U ∩ coset c H) + H' := by
    intro x hx
    rw [mem_inter] at hx
    obtain ⟨u, hu, h', hh', rfl⟩ := mem_add.1 hx.1
    refine mem_add.2 ⟨u, mem_inter.2 ⟨hu, ?_⟩, h', hh', rfl⟩
    rw [mem_coset hH] at hx ⊢
    have := hH.sub_mem hx.2 (hsub hh')
    have e : u + h' - c - h' = u - c := by abel
    rwa [e] at this
  have h3 := card_union_add_card_inter (U + H') (coset c H)
  have h4 := card_le_card h1
  have h5 := card_le_card h2
  rw [card_coset] at h3
  omega



/-- The Kneser inequality `|X + K| + |Y + K| ≤ |X + Y| + |K|` for `K = stab(X + Y)`. -/
def KneserIneq (X Y : Finset G) : Prop :=
  (X + stabG (X + Y)).card + (Y + stabG (X + Y)).card ≤ (X + Y).card + (stabG (X + Y)).card

theorem inter_add_union_subset (X Y : Finset G) : (X ∩ Y) + (X ∪ Y) ⊆ X + Y := by
  intro z hz
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
  rw [mem_inter] at hu
  rcases mem_union.1 hv with hv | hv
  · exact mem_add.2 ⟨v, hv, u, hu.2, add_comm v u⟩
  · exact mem_add.2 ⟨u, hu.1, v, hv, rfl⟩

omit [DecidableEq G] in
theorem add_dvd_le {a b c d : ℕ} (ha : d ∣ a) (hb : d ∣ b) (hc : d ∣ c)
    (h : a + b < c) : a + b + d ≤ c := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  obtain ⟨c', rfl⟩ := hc
  have : a' + b' < c' := by
    by_contra hne
    have : d * c' ≤ d * a' + d * b' := by rw [← mul_add]; exact Nat.mul_le_mul_left d (by omega)
    omega
  have : d * a' + d * b' + d = d * (a' + b' + 1) := by ring
  rw [this]
  exact Nat.mul_le_mul_left d (by omega)

theorem mem_coset_add {H : Finset G} (hH : IsSubgrp H) {p q x y : G} (hx : x ∈ coset p H)
    (hy : y ∈ coset q H) : x + y ∈ coset (p + q) H := by
  rw [mem_coset hH] at *
  have := hH.add_mem _ hx _ hy
  have e : x - p + (y - q) = x + y - (p + q) := by abel
  rwa [e] at this

/-- DeVos's argument when `stab(X + Y)` is trivial and `∅ ≠ X ∩ Y ≠ X`. -/
theorem devos_main (X Y : Finset G)
    (IH : ∀ X' Y' : Finset G, X'.Nonempty → Y'.Nonempty →
      (X' + Y').card + X'.card < (X + Y).card + X.card → KneserIneq X' Y')
    (hstab : ∀ g, (∀ z ∈ X + Y, g + z ∈ X + Y) → g = 0)
    (hXY : (X ∩ Y).Nonempty) (hXY' : X ∩ Y ≠ X) :
    X.card + Y.card ≤ (X + Y).card + 1 := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  have hX : X.Nonempty := hXY.mono Finset.inter_subset_left
  have hU : (X ∪ Y).Nonempty := hX.mono Finset.subset_union_left
  have hcardIU := card_union_add_card_inter X Y
  -- portions
  set IsPortion : Finset G → Prop := fun Z => Z ⊆ X + Y ∧ Z.Nonempty ∧
    (X ∩ Y).card + ((X ∪ Y) + stabG Z).card ≤ Z.card + (stabG Z).card with hIsPortion
  have hZ0 : IsPortion ((X ∩ Y) + (X ∪ Y)) := by
    refine ⟨inter_add_union_subset X Y, hXY.add hU, ?_⟩
    have hm : ((X ∩ Y) + (X ∪ Y)).card + (X ∩ Y).card < (X + Y).card + X.card := by
      have h1 := card_le_card (inter_add_union_subset X Y)
      have h2 : (X ∩ Y).card < X.card :=
        card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.inter_subset_left, hXY'⟩)
      omega
    have hk := IH _ _ hXY hU hm
    unfold KneserIneq at hk
    have := card_le_card (subset_add_subgrp (stabG_isSubgrp (hXY.add hU)) (X ∩ Y))
    omega
  obtain ⟨Z, hZP, hZmin⟩ := exists_min_image ((X + Y).powerset.filter IsPortion)
    (fun Z => (stabG Z).card) ⟨_, mem_filter.2 ⟨mem_powerset.2 hZ0.1, hZ0⟩⟩
  rw [mem_filter] at hZP
  obtain ⟨_, hZsub, hZne, hZpor⟩ := hZP
  have hmin : ∀ Z', IsPortion Z' → (stabG Z).card ≤ (stabG Z').card := fun Z' hZ' =>
    hZmin Z' (mem_filter.2 ⟨mem_powerset.2 hZ'.1, hZ'⟩)
  set H := stabG Z with hHdef
  have hH : IsSubgrp H := stabG_isSubgrp hZne
  have hZper : ∀ x ∈ Z, ∀ h ∈ H, x + h ∈ Z := fun x hx h hh => stabG_add_mem hZne hh hx
  -- H is nontrivial
  have hH2 : 2 ≤ H.card := by
    by_contra hH1
    have h1 := card_le_card (subset_add_subgrp hH (X ∪ Y))
    have h2 := card_le_card hZsub
    omega
  -- a coset of H not contained in X + Y
  obtain ⟨a, ha, b, hb, hC⟩ : ∃ a ∈ X, ∃ b ∈ Y, ¬ coset (a + b) H ⊆ X + Y := by
    by_contra hall
    simp only [not_exists, not_and, not_not] at hall
    have : H ⊆ {0} := by
      intro g hg
      rw [mem_singleton]
      apply hstab
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
      apply hall x hx y hy
      rw [mem_coset hH]; simpa using hg
    have := card_le_card this
    rw [card_singleton] at this
    omega
  set C := coset (a + b) H with hCdef
  have hZC : ∀ z ∈ Z, z ∉ C := by
    intro z hz hzC
    apply hC
    rw [hCdef, ← coset_eq_of_mem hH hzC]
    exact (coset_subset_of_periodic hZper hz).trans hZsub
  have hZcard : 1 ≤ Z.card := card_pos.2 hZne
  -- the key claim for a pair of fibers
  have key : ∀ P Q : Finset G, P ⊆ X → Q ⊆ Y → P.Nonempty → Q.Nonempty → P + Q ⊆ C →
      stabG (P + Q) ⊆ H ∧ IsSubgrp (stabG (P + Q)) ∧
      ((X ∪ Y) + H).card + (P + stabG (P + Q)).card + (Q + stabG (P + Q)).card <
        H.card + ((X ∪ Y) + stabG (P + Q)).card ∧
      (P + stabG (P + Q)).card + (Q + stabG (P + Q)).card ≤ (P + Q).card + (stabG (P + Q)).card ∧
      Z.card + (P + Q).card ≤ (X + Y).card := by
    intro P Q hPX hQY hP hQ hWC
    have hWne : (P + Q).Nonempty := hP.add hQ
    have hWXY : P + Q ⊆ X + Y := add_subset_add hPX hQY
    have hWneC : ¬ C ⊆ P + Q := fun h => hC (h.trans hWXY)
    have hHw : IsSubgrp (stabG (P + Q)) := stabG_isSubgrp hWne
    have inH : ∀ g w, w ∈ C → g + w ∈ C → g ∈ H := by
      intro g w hw hgw
      rw [hCdef, mem_coset hH] at hw hgw
      have := hH.sub_mem hgw hw
      have e : g + w - (a + b) - (w - (a + b)) = g := by abel
      rwa [e] at this
    have c1 : stabG (P + Q) ⊆ H := by
      intro g hg
      obtain ⟨w, hw⟩ := id hWne
      exact inH g w (hWC hw) (hWC ((mem_stabG hWne).1 hg w hw))
    have c2 : (stabG (P + Q)).card < H.card := by
      rcases lt_or_eq_of_le (card_le_card c1) with h | h
      · exact h
      · exfalso
        have heq : stabG (P + Q) = H := eq_of_subset_of_card_le c1 h.ge
        obtain ⟨w, hw⟩ := id hWne
        apply hWneC
        rw [hCdef, ← coset_eq_of_mem hH (hWC hw)]
        apply coset_subset_of_periodic _ hw
        intro x hx h hh
        rw [← heq] at hh
        exact stabG_add_mem hWne hh hx
    have hZWne : (Z ∪ (P + Q)).Nonempty := hZne.mono Finset.subset_union_left
    have hdisj : Disjoint Z (P + Q) := by
      rw [Finset.disjoint_left]
      intro x hxZ hxW
      exact hZC x hxZ (hWC hxW)
    have c3 : stabG (Z ∪ (P + Q)) = stabG (P + Q) := by
      ext g
      constructor
      · intro hg
        have hgZW := (mem_stabG hZWne).1 hg
        have hng := (mem_stabG hZWne).1 ((stabG_isSubgrp hZWne).neg_mem _ hg)
        obtain ⟨w0, hw0⟩ := id hWne
        have hgH : g ∈ H := by
          rcases mem_union.1 (hgZW w0 (mem_union_right _ hw0)) with h1 | h1
          · exfalso
            apply hWneC
            rw [hCdef, ← coset_eq_of_mem hH (hWC hw0)]
            intro y hy
            obtain ⟨h, hh, rfl⟩ := mem_image.1 hy
            have h2 : g + w0 + h ∈ Z := hZper _ h1 h hh
            have h3 := hng _ (mem_union_left _ h2)
            have e : -g + (g + w0 + h) = w0 + h := by abel
            rw [e] at h3
            rcases mem_union.1 h3 with h4 | h4
            · exfalso
              apply hZC _ h4
              rw [hCdef, ← coset_eq_of_mem hH (hWC hw0)]
              exact mem_image_of_mem _ hh
            · exact h4
          · exact inH g w0 (hWC hw0) (hWC h1)
        rw [mem_stabG hWne]
        intro w hw
        rcases mem_union.1 (hgZW w (mem_union_right _ hw)) with h1 | h1
        · exfalso
          apply hZC _ h1
          rw [hCdef, mem_coset hH]
          have := hH.add_mem _ hgH _ ((mem_coset hH).1 (hWC hw))
          have e : g + (w - (a + b)) = g + w - (a + b) := by abel
          rwa [e] at this
        · exact h1
      · intro hg
        have hgH := c1 hg
        rw [mem_stabG hZWne]
        intro x hx
        rcases mem_union.1 hx with h1 | h1
        · exact mem_union_left _ (by rw [add_comm]; exact hZper x h1 g hgH)
        · exact mem_union_right _ ((mem_stabG hWne).1 hg x h1)
    have c5 : Z.card + (P + Q).card ≤ (X + Y).card := by
      rw [← card_union_of_disjoint hdisj]
      exact card_le_card (union_subset hZsub hWXY)
    have c4 : (P + stabG (P + Q)).card + (Q + stabG (P + Q)).card ≤
        (P + Q).card + (stabG (P + Q)).card := by
      have hm : (P + Q).card + P.card < (X + Y).card + X.card := by
        have := card_le_card hPX
        omega
      exact IH P Q hP hQ hm
    have hnotpor : ¬ IsPortion (Z ∪ (P + Q)) := by
      intro hpor
      have := hmin _ hpor
      rw [c3] at this
      omega
    have c6 : (Z ∪ (P + Q)).card + (stabG (P + Q)).card <
        (X ∩ Y).card + ((X ∪ Y) + stabG (P + Q)).card := by
      by_contra hne
      apply hnotpor
      refine ⟨union_subset hZsub hWXY, hZWne, ?_⟩
      rw [c3]
      omega
    rw [card_union_of_disjoint hdisj] at c6
    refine ⟨c1, hHw, ?_, c4, c5⟩
    omega
  -- the four fibers
  have haC : a ∈ coset a H := self_mem_coset hH a
  have hbC : b ∈ coset b H := self_mem_coset hH b
  have hX1ne : (X ∩ coset a H).Nonempty := ⟨a, mem_inter.2 ⟨ha, haC⟩⟩
  have hY1ne : (Y ∩ coset b H).Nonempty := ⟨b, mem_inter.2 ⟨hb, hbC⟩⟩
  have hW1C : (X ∩ coset a H) + (Y ∩ coset b H) ⊆ C := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    exact mem_coset_add hH (mem_inter.1 hx).2 (mem_inter.1 hy).2
  have hW2C : (X ∩ coset b H) + (Y ∩ coset a H) ⊆ C := by
    intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.1 hz
    have := mem_coset_add hH (mem_inter.1 hx).2 (mem_inter.1 hy).2
    rwa [add_comm b a] at this
  obtain ⟨k1a, k1b, k1c, k1d, k1e⟩ := key _ _ Finset.inter_subset_left Finset.inter_subset_left
    hX1ne hY1ne hW1C
  have hUa : ((X ∪ Y) ∩ coset a H).Nonempty := ⟨a, mem_inter.2 ⟨mem_union_left _ ha, haC⟩⟩
  have hUb : ((X ∪ Y) ∩ coset b H).Nonempty := ⟨b, mem_inter.2 ⟨mem_union_right _ hb, hbC⟩⟩
  have hinterA : (X ∪ Y) ∩ coset a H = (X ∩ coset a H) ∪ (Y ∩ coset a H) :=
    union_inter_distrib_right X Y _
  have hinterB : (X ∪ Y) ∩ coset b H = (X ∩ coset b H) ∪ (Y ∩ coset b H) :=
    union_inter_distrib_right X Y _
  have hY2ne : (Y ∩ coset a H).Nonempty := by
    by_contra hY2e
    rw [not_nonempty_iff_eq_empty] at hY2e
    have := coset_ineq hH k1a hUa
    rw [hinterA, hY2e, union_empty] at this
    omega
  have hX2ne : (X ∩ coset b H).Nonempty := by
    by_contra hX2e
    rw [not_nonempty_iff_eq_empty] at hX2e
    have := coset_ineq hH k1a hUb
    rw [hinterB, hX2e, empty_union] at this
    omega
  have hab : coset a H ≠ coset b H := by
    intro hab
    have h1 := coset_ineq hH k1a hUa
    set H1 := stabG ((X ∩ coset a H) + (Y ∩ coset b H)) with hH1
    have hsub : ((X ∪ Y) ∩ coset a H) + H1 ⊆ ((X ∩ coset a H) + H1) ∪ ((Y ∩ coset b H) + H1) := by
      intro z hz
      obtain ⟨u, hu, h, hh, rfl⟩ := mem_add.1 hz
      rw [mem_inter] at hu
      rcases mem_union.1 hu.1 with hu1 | hu1
      · exact mem_union_left _ (mem_add.2 ⟨u, mem_inter.2 ⟨hu1, hu.2⟩, h, hh, rfl⟩)
      · refine mem_union_right _ (mem_add.2 ⟨u, mem_inter.2 ⟨hu1, ?_⟩, h, hh, rfl⟩)
        rw [← hab]; exact hu.2
    have h2 := card_le_card hsub
    have h3 := card_union_le ((X ∩ coset a H) + H1) ((Y ∩ coset b H) + H1)
    omega
  have habdisj : Disjoint (coset a H) (coset b H) := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    exact hab ((coset_eq_of_mem hH hxa).symm.trans (coset_eq_of_mem hH hxb))
  obtain ⟨k2a, k2b, k2c, k2d, k2e⟩ := key _ _ Finset.inter_subset_left Finset.inter_subset_left
    hX2ne hY2ne hW2C
  -- inequality (2)
  have two : ∀ (P Q K : Finset G), IsSubgrp K → K ⊆ H →
      ((X ∪ Y) + H).card + (P + K).card + (Q + K).card < H.card + ((X ∪ Y) + K).card →
      P.card + Q.card + K.card ≤ H.card := by
    intro P Q K hK hKH h1
    have h2 := card_le_card (add_subgrp_mono hKH (X ∪ Y))
    have h3 : (P + K).card + (Q + K).card < H.card := by omega
    have h4 := add_dvd_le (dvd_card_of_periodic hK (add_subgrp_periodic hK P))
      (dvd_card_of_periodic hK (add_subgrp_periodic hK Q))
      (dvd_card_of_periodic hK (fun x hx h hh => hH.add_mem _ hx _ (hKH hh))) h3
    have h5 := card_le_card (subset_add_subgrp hK P)
    have h6 := card_le_card (subset_add_subgrp hK Q)
    omega
  have two1 := two _ _ _ k1b k1a k1c
  have two2 := two _ _ _ k2b k2a k2c
  -- the uncovered parts of the two cosets
  have hcosU : ∀ c ∈ X ∪ Y, coset c H ⊆ (X ∪ Y) + H := by
    intro c hc x hx
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hx
    exact mem_add.2 ⟨c, hc, h, hh, rfl⟩
  have hAB : (X ∪ Y).card + (coset a H \ (X ∪ Y)).card + (coset b H \ (X ∪ Y)).card ≤
      ((X ∪ Y) + H).card := by
    have hd1 : Disjoint (X ∪ Y) (coset a H \ (X ∪ Y)) := disjoint_sdiff
    have hd2 : Disjoint ((X ∪ Y) ∪ (coset a H \ (X ∪ Y))) (coset b H \ (X ∪ Y)) := by
      rw [disjoint_union_left]
      exact ⟨disjoint_sdiff, habdisj.mono sdiff_subset sdiff_subset⟩
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2]
    apply card_le_card
    refine union_subset (union_subset (subset_add_subgrp hH _) ?_) ?_
    · exact sdiff_subset.trans (hcosU a (mem_union_left _ ha))
    · exact sdiff_subset.trans (hcosU b (mem_union_right _ hb))
  have hcovA : H.card ≤ (coset a H \ (X ∪ Y)).card + (X ∩ coset a H).card +
      (Y ∩ coset a H).card := by
    have : coset a H ⊆ (coset a H \ (X ∪ Y)) ∪ (X ∩ coset a H) ∪ (Y ∩ coset a H) := by
      intro x hx
      by_cases hxU : x ∈ X ∪ Y
      · rcases mem_union.1 hxU with h | h
        · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨h, hx⟩))
        · exact mem_union_right _ (mem_inter.2 ⟨h, hx⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hx, hxU⟩))
    have h1 := card_le_card this
    have h2 := card_union_le ((coset a H \ (X ∪ Y)) ∪ (X ∩ coset a H)) (Y ∩ coset a H)
    have h3 := card_union_le (coset a H \ (X ∪ Y)) (X ∩ coset a H)
    rw [card_coset] at h1
    omega
  have hcovB : H.card ≤ (coset b H \ (X ∪ Y)).card + (X ∩ coset b H).card +
      (Y ∩ coset b H).card := by
    have : coset b H ⊆ (coset b H \ (X ∪ Y)) ∪ (X ∩ coset b H) ∪ (Y ∩ coset b H) := by
      intro x hx
      by_cases hxU : x ∈ X ∪ Y
      · rcases mem_union.1 hxU with h | h
        · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨h, hx⟩))
        · exact mem_union_right _ (mem_inter.2 ⟨h, hx⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hx, hxU⟩))
    have h1 := card_le_card this
    have h2 := card_union_le ((coset b H \ (X ∪ Y)) ∪ (X ∩ coset b H)) (Y ∩ coset b H)
    have h3 := card_union_le (coset b H \ (X ∪ Y)) (X ∩ coset b H)
    rw [card_coset] at h1
    omega
  have e1 := card_le_card (subset_add_subgrp k1b (X ∩ coset a H))
  have e2 := card_le_card (subset_add_subgrp k1b (Y ∩ coset b H))
  have e3 := card_le_card (subset_add_subgrp k2b (X ∩ coset b H))
  have e4 := card_le_card (subset_add_subgrp k2b (Y ∩ coset a H))
  omega



theorem add_singleton_zero' (X : Finset G) : X + {0} = X := by
  ext x; simp [mem_add]

theorem add_image_add_right (X Y : Finset G) (t : G) :
    X + Y.image (· + t) = (X + Y).image (· + t) := by
  ext z
  simp only [mem_add, mem_image]
  constructor
  · rintro ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x + y, ⟨x, hx, y, hy, rfl⟩, by abel⟩
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y + t, ⟨y, hy, rfl⟩, by abel⟩

end KneserProof

/-- **Kneser's addition theorem** (abelian groups), following DeVos's proof:
for finite nonempty `X, Y` with `K = stab(X + Y)`, `|X + K| + |Y + K| ≤ |X + Y| + |K|`. -/
theorem kneser_general : ∀ (m : ℕ) (G : Type u) [AddCommGroup G] [DecidableEq G]
    (X Y : Finset G), X.Nonempty → Y.Nonempty → (X + Y).card + X.card = m → KneserIneq X Y := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IHm =>
  intro G _ _ X Y hX hY hm
  have IH : ∀ X' Y' : Finset G, X'.Nonempty → Y'.Nonempty →
      (X' + Y').card + X'.card < (X + Y).card + X.card → KneserIneq X' Y' :=
    fun X' Y' h1 h2 h3 => IHm _ (by omega) G X' Y' h1 h2 rfl
  have hXYne := hX.add hY
  have hK := stabG_isSubgrp hXYne
  have hper : ∀ x ∈ X + Y, ∀ h ∈ stabG (X + Y), x + h ∈ X + Y :=
    fun x hx h hh => stabG_add_mem hXYne hh hx
  by_cases hK2 : 2 ≤ (stabG (X + Y)).card
  · -- pass to the quotient by the stabilizer
    classical
    set φ := QuotientAddGroup.mk' hK.toAddSubgroup with hφ
    have hsum : X.image φ + Y.image φ = (X + Y).image φ := (image_add (f := φ)).symm
    have hcXY := periodic_card hK hper
    have himgX : (X + stabG (X + Y)).image φ = X.image φ := by
      ext c
      simp only [mem_image, mem_add]
      constructor
      · rintro ⟨_, ⟨x, hx, h, hh, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        have h0 : φ h = 0 := by
          rw [hφ, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; exact hh
        rw [map_add, h0, add_zero]
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x, hx, 0, hK.zero_mem, add_zero x⟩, rfl⟩
    have himgY : (Y + stabG (X + Y)).image φ = Y.image φ := by
      ext c
      simp only [mem_image, mem_add]
      constructor
      · rintro ⟨_, ⟨x, hx, h, hh, rfl⟩, rfl⟩
        refine ⟨x, hx, ?_⟩
        have h0 : φ h = 0 := by
          rw [hφ, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]; exact hh
        rw [map_add, h0, add_zero]
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, ⟨x, hx, 0, hK.zero_mem, add_zero x⟩, rfl⟩
    have hcX := periodic_card hK (add_subgrp_periodic hK X)
    have hcY := periodic_card hK (add_subgrp_periodic hK Y)
    rw [himgX] at hcX
    rw [himgY] at hcY
    -- the stabilizer of the image is trivial
    have hst : stabG (X.image φ + Y.image φ) = {0} := by
      rw [hsum]
      have hne : ((X + Y).image φ).Nonempty := hXYne.image φ
      ext γ
      rw [mem_singleton]
      constructor
      · intro hγ
        obtain ⟨g, rfl⟩ := QuotientAddGroup.mk'_surjective hK.toAddSubgroup γ
        have hg : g ∈ stabG (X + Y) := by
          rw [mem_stabG hXYne]
          intro z hz
          have h1 := (mem_stabG hne).1 hγ (φ z) (mem_image_of_mem _ hz)
          rw [← map_add] at h1
          obtain ⟨w, hw, hwe⟩ := mem_image.1 h1
          rw [hφ, QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply,
            QuotientAddGroup.eq] at hwe
          have := hper w hw _ hwe
          simpa using this
        rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
        exact hg
      · rintro rfl
        exact (stabG_isSubgrp (hne)).zero_mem
    have hmeas : (X.image φ + Y.image φ).card + (X.image φ).card < m := by
      rw [hsum]
      have h1 : 1 ≤ ((X + Y).image φ).card := card_pos.2 (hXYne.image φ)
      have h2 := card_image_le (s := X) (f := φ)
      have h3 : ((X + Y).image φ).card * 2 ≤ (X + Y).card := by
        rw [hcXY]; exact Nat.mul_le_mul_left _ hK2
      omega
    have hq := IHm _ hmeas (G ⧸ hK.toAddSubgroup) (X.image φ) (Y.image φ) (hX.image φ)
      (hY.image φ) rfl
    unfold KneserIneq at hq
    rw [hst, add_singleton_zero', add_singleton_zero', card_singleton, hsum] at hq
    unfold KneserIneq
    rw [hcX, hcY, hcXY, ← add_mul]
    calc ((X.image φ).card + (Y.image φ).card) * (stabG (X + Y)).card
        ≤ (((X + Y).image φ).card + 1) * (stabG (X + Y)).card := Nat.mul_le_mul_right _ hq
      _ = _ := by ring
  · -- trivial stabilizer
    have hK1 : stabG (X + Y) = {0} := by
      apply eq_singleton_iff_unique_mem.2
      refine ⟨hK.zero_mem, fun g hg => ?_⟩
      have := card_le_one.1 (by omega) g hg 0 hK.zero_mem
      exact this
    unfold KneserIneq
    rw [hK1, add_singleton_zero', add_singleton_zero', card_singleton]
    have hstab : ∀ g, (∀ z ∈ X + Y, g + z ∈ X + Y) → g = 0 := by
      intro g hg
      have := (mem_stabG hXYne).2 hg
      rw [hK1, mem_singleton] at this
      exact this
    by_cases hX1 : X.card = 1
    · obtain ⟨x, rfl⟩ := card_eq_one.1 hX1
      have hsx : {x} + Y = Y.image (x + ·) := by
        ext z; simp only [mem_add, mem_singleton, mem_image, exists_eq_left]
      rw [hsx, card_image_of_injective _ (add_right_injective x), card_singleton]
      omega
    · have hX1' : 1 < X.card := by
        have := card_pos.2 hX; omega
      obtain ⟨x, hx, x', hx', hxx'⟩ := one_lt_card.1 hX1'
      obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Y, y + (x' - x) ∉ Y := by
        by_contra hall
        simp only [not_exists, not_and, not_not] at hall
        have : x' - x = 0 := by
          apply hstab
          intro z hz
          obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.1 hz
          exact mem_add.2 ⟨u, hu, v + (x' - x), hall v hv, by abel⟩
        exact hxx' (sub_eq_zero.1 this).symm
      set Y' := Y.image (· + (x - y)) with hY'
      have hXY' : X + Y' = (X + Y).image (· + (x - y)) := add_image_add_right X Y _
      have hcY' : Y'.card = Y.card := card_image_of_injective _ (add_left_injective _)
      have hcXY' : (X + Y').card = (X + Y).card := by
        rw [hXY']; exact card_image_of_injective _ (add_left_injective _)
      have hstab' : ∀ g, (∀ z ∈ X + Y', g + z ∈ X + Y') → g = 0 := by
        intro g hg
        apply hstab
        intro z hz
        have h1 := hg (z + (x - y)) (by rw [hXY']; exact mem_image_of_mem _ hz)
        rw [hXY'] at h1
        obtain ⟨w, hw, hwe⟩ := mem_image.1 h1
        have : g + z = w := by
          calc g + z = g + (z + (x - y)) - (x - y) := by abel
            _ = w + (x - y) - (x - y) := by rw [← hwe]
            _ = w := by abel
        rw [this]; exact hw
      have hxY' : x ∈ Y' := mem_image.2 ⟨y, hy, by abel⟩
      have hx'Y' : x' ∉ Y' := by
        intro h
        obtain ⟨w, hw, hwe⟩ := mem_image.1 h
        apply hy'
        have : y + (x' - x) = w := by rw [← hwe]; abel
        rw [this]; exact hw
      have hmain := devos_main X Y'
        (fun X'' Y'' h1 h2 h3 => IH X'' Y'' h1 h2 (by rw [hcXY'] at h3; exact h3))
        hstab' ⟨x, mem_inter.2 ⟨hx, hxY'⟩⟩
        (fun h => hx'Y' (mem_inter.1 (h.symm ▸ hx')).2)
      rw [hcY', hcXY'] at hmain
      exact hmain

theorem stab_eq_stabG [NeZero n] {E : Finset (ZMod n)} (hE : E.Nonempty) : stab E = stabG E := by
  ext g
  rw [mem_stabG hE]
  simp only [stab, mem_filter, mem_univ, true_and]
  constructor
  · intro h x hx
    rw [← h]; exact mem_image_of_mem _ hx
  · exact image_add_eq_of_forall

/-- Kneser's theorem holds; so the hypothesis `KneserHypothesis` is discharged. -/
theorem kneserHypothesis_holds : KneserHypothesis := by
  intro n _ A B hA hB
  have hE : (A + B).Nonempty := hA.add hB
  have := kneser_general _ (ZMod n) A B hA hB rfl
  unfold KneserIneq at this
  rw [stab_eq_stabG hE]
  exact this

/-! ## Conjecture 28 for `h ≥ 48` -/

/-- **Plagne's Conjecture 28 for every `h ≥ 48`**, assuming only Kneser's theorem.
This is the analytic part of the written proof (`PROOF.md`, sections "Growth under failure",
"A packing using both signs" and "How close the growth is to linear"). The hypothesis of
exact generation is not needed for this range. -/
theorem conjecture28_of_ge_48_of_kneser (hK : KneserHypothesis) (h : ℕ) (hh : 48 ≤ h) :
    Conjecture28 h := by
  intro n hn A hc _hgen hcov hV
  have : NeZero n := ⟨by omega⟩
  by_contra hfail
  obtain ⟨S, hSdef⟩ : ∃ S, S = h * (h + 1) / 2 := ⟨_, rfl⟩
  rw [← hSdef] at hfail
  have hS2 : 2 * S = h * (h + 1) := hSdef ▸ two_mul_tri h
  have hhS : h + 1 ≤ S := by nlinarith
  have hA : A.Nonempty := card_pos.1 (by omega)
  -- consequences of Kneser under failure
  have hnogood : ∀ H : Finset (ZMod n), IsFinSub H → 2 ≤ H.card → ∀ k, k ≤ S + 1 →
      ¬ (∀ z ∈ k • A, ∀ g ∈ H, z + g ∈ k • A ∧ 2 ≤ reps A k (z + g)) :=
    fun H hH hH2 k hk hg => hfail (degenerate_of_good hH hH2 hk hg)
  have hsum : ∀ i j, i + j ≤ S + 1 → (i • A).card + (j • A).card ≤ ((i + j) • A).card + 1 := by
    intro i j hij
    by_contra hlt
    have hs : (i • A + j • A).card + 2 ≤ (i • A).card + (j • A).card := by
      rw [← add_nsmul]; omega
    obtain ⟨H, hH, hH2, hg⟩ := good_of_small hK hA i j (Or.inl hs)
    exact hnogood H hH hH2 (i + j) hij hg
  have hdiff : ∀ i j, i + j ≤ S + 1 → (i • A).card + (j • A).card ≤ (i • A - j • A).card + 1 := by
    intro i j hij
    by_contra hlt
    obtain ⟨H, hH, hH2, hg⟩ := good_of_small hK hA i j (Or.inr (by omega))
    exact hnogood H hH hH2 (i + j) hij hg
  have hmono : ∀ i j, i ≤ j → (i • A).card ≤ (j • A).card := fun i j hij => card_nsmul_mono hA hij
  -- the S-th layer is not too large
  have haS : (S • A).card + A.card ≤ n + 1 := by
    by_contra hlt
    apply hfail
    have hall : ∀ x : ZMod n, 2 ≤ reps A (S + 1) x := by
      intro x
      have hcx : (A.image (fun y => x - y)).card = A.card :=
        card_image_of_injective _ (sub_right_injective)
      have hun : ((S • A) ∪ A.image (fun y => x - y)).card ≤ n := by
        have := card_le_univ ((S • A) ∪ A.image (fun y => x - y))
        rwa [ZMod.card] at this
      have hint := card_union_add_card_inter (S • A) (A.image (fun y => x - y))
      have hsub : (S • A) ∩ A.image (fun y => x - y) ⊆ (S • A).filter (fun y => x - y ∈ 1 • A) := by
        intro y hy
        rw [mem_inter, mem_image] at hy
        obtain ⟨hy1, a', ha', rfl⟩ := hy
        rw [mem_filter, one_nsmul]
        refine ⟨hy1, ?_⟩
        rw [sub_sub_cancel]; exact ha'
      have h1 := card_le_card hsub
      have h2 := card_pairs_le_reps A S 1 x
      omega
    have hmem : ∀ x : ZMod n, x ∈ (S + 1) • A := fun x =>
      mem_of_one_le_reps (le_trans (by norm_num) (hall x))
    have htop : (⊤ : AddSubgroup (ZMod n)) ≠ ⊥ := by
      obtain ⟨g, hg⟩ := Fintype.exists_ne_of_one_lt_card (by rw [ZMod.card]; omega) (0 : ZMod n)
      intro hbot
      have : g ∈ (⊤ : AddSubgroup (ZMod n)) := AddSubgroup.mem_top g
      rw [hbot, AddSubgroup.mem_bot] at this
      exact hg this
    exact ⟨⟨⊤, htop, fun x _ y _ => hmem _⟩, fun x _ => hall x⟩
  -- Vosper growth
  have hgrow : ∀ i, 1 ≤ i → i < S → (i • A).card + A.card ≤ ((i + 1) • A).card := by
    intro i hi hiS
    have h1 := hmono 1 i hi
    rw [one_nsmul] at h1
    have hv := hV (i • A) (by omega)
    have heq : A + i • A = (i + 1) • A := by rw [succ_nsmul, add_comm]
    rw [heq] at hv
    have hle := hmono (i + 1) S hiS
    omega
  -- the first collision
  obtain ⟨i0, hi01, hi0h, hi00⟩ := hcov 0
  have hzero : ∃ M, ∃ l < M, ((l • A) ∩ (M • A)).Nonempty :=
    ⟨i0, 0, by omega, ⟨0, mem_inter.2 ⟨by simp, hi00⟩⟩⟩
  classical
  obtain ⟨M, hMdef⟩ : ∃ M, M = Nat.find hzero := ⟨_, rfl⟩
  have hMspec : ∃ l < M, ((l • A) ∩ (M • A)).Nonempty := hMdef ▸ Nat.find_spec hzero
  have hMmin : ∀ M' < M, ¬ ∃ l < M', ((l • A) ∩ (M' • A)).Nonempty := by
    intro M' hM'; rw [hMdef] at hM'; exact Nat.find_min hzero hM'
  have hMh : M ≤ h := by
    rw [hMdef]; exact le_trans (Nat.find_min' hzero ⟨0, by omega, ⟨0, mem_inter.2 ⟨by simp, hi00⟩⟩⟩) hi0h
  obtain ⟨l, hlM, x, hx⟩ := hMspec
  rw [mem_inter] at hx
  have hM1 : 1 ≤ M := by omega
  have hdisj : ∀ l l', l < M → l' < M → l ≠ l' → Disjoint (l • A) (l' • A) := by
    have key : ∀ l l', l < l' → l' < M → Disjoint (l • A) (l' • A) := by
      intro l l' hll' hl'
      rw [Finset.disjoint_iff_inter_eq_empty]
      by_contra hne
      exact hMmin l' hl' ⟨l, hll', nonempty_iff_ne_empty.2 hne⟩
    intro l l' hl hl' hne
    rcases Nat.lt_or_gt_of_ne hne with h1 | h1
    · exact key l l' h1 hl'
    · exact (key l' l h1 hl).symm
  -- the excess of the cover
  have hov := overlap_total A h hcov
  obtain ⟨r, hrdef⟩ : ∃ r, r = h + 1 - M := ⟨_, rfl⟩
  have hTlow : ∑ j ∈ Icc 1 (r - 1), (j • A).card ≤ ∑ i ∈ Icc 1 h, overlap A i := by
    calc ∑ j ∈ Icc 1 (r - 1), (j • A).card ≤ ∑ j ∈ Icc 1 (r - 1), overlap A (M + j) :=
          sum_le_sum (fun j hj => overlap_lower hlM hx.1 hx.2 (mem_Icc.1 hj).1)
      _ = ∑ i ∈ (Icc 1 (r - 1)).image (M + ·), overlap A i :=
          (sum_image (fun a _ b _ hab => by simpa using hab)).symm
      _ ≤ ∑ i ∈ Icc 1 h, overlap A i := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro i hi
            obtain ⟨j, hj, rfl⟩ := mem_image.1 hi
            rw [mem_Icc] at hj ⊢; omega
          · intros; positivity
  -- assemble the numerical data
  refine numeric_contra h r (A.card : ℤ) (n : ℤ) (∑ i ∈ Icc 1 h, (overlap A i : ℤ))
    (fun i => ((i • A).card : ℤ) - 1) hh (by exact_mod_cast hc) (by omega) (by omega)
    (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j hij
    rw [← hSdef] at hij
    have := hsum i j (by omega)
    omega
  · intro i hi hiS
    rw [← hSdef] at hiS
    have := hgrow i hi hiS
    omega
  · rw [← hSdef]
    omega
  · rw [sum_range_succ_eq_add_Icc]
    simp only [zero_nsmul, card_zero, Nat.cast_one, sub_self, zero_add]
    have : ∑ i ∈ Icc 1 h, (((i • A).card : ℤ) - 1) = ∑ i ∈ Icc 1 h, ((i • A).card : ℤ) - h := by
      rw [sum_sub_distrib]; simp
    rw [this]
    have := congrArg (fun x : ℕ => (x : ℤ)) hov
    push_cast at this
    linarith
  · have : ∑ j ∈ Icc 1 (r - 1), (((j • A).card : ℤ) - 1 + 1) = ∑ j ∈ Icc 1 (r - 1), ((j • A).card : ℤ) := by
      simp
    rw [this]
    exact_mod_cast hTlow
  · intro p q hp hq hpq
    have hP := packing hdisj p q (by omega)
    have e1 : ∑ i ∈ range (p + 1), (((i • A).card : ℤ) - 1 + (((q • A).card : ℤ) - 1) + 1) ≤
        ∑ i ∈ range (p + 1), ((i • A - q • A).card : ℤ) := by
      apply sum_le_sum; intro i hi
      have := hdiff i q (by rw [mem_range] at hi; omega)
      omega
    have e2 : ∑ j ∈ range q, (((p • A).card : ℤ) - 1 + (((j • A).card : ℤ) - 1) + 1) ≤
        ∑ j ∈ range q, ((p • A - j • A).card : ℤ) := by
      apply sum_le_sum; intro j hj
      have := hdiff p j (by rw [mem_range] at hj; omega)
      omega
    have e3 : ∑ i ∈ range (p + 1), ((i • A - q • A).card : ℤ) +
        ∑ j ∈ range q, ((p • A - j • A).card : ℤ) ≤ n := by exact_mod_cast hP
    linarith

/-- **Plagne's Conjecture 28 holds for every `h ≥ 48`** (unconditional: Kneser's theorem is
proved above). -/
theorem conjecture28_of_ge_48 (h : ℕ) (hh : 48 ≤ h) : Conjecture28 h :=
  conjecture28_of_ge_48_of_kneser kneserHypothesis_holds h hh


end PlagneExactOrder
