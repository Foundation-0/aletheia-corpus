import Mathlib.Data.Finset.SymmDiff
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Walks on the cube which flip distinct coordinates

A vertex of the `n`-cube is the set of its coordinates equal to one, and a walk
is the list of coordinates it flips.  `av A m f` is the average of `f` over the
uniformly random lists of `m` distinct elements of `A`.
-/

namespace SzymanskiRouting

open Finset
open scoped symmDiff

variable {n : ℕ}

/-- Flip one coordinate. -/
def flip1 (v : Finset (Fin n)) (j : Fin n) : Finset (Fin n) := v ∆ {j}

/-- The endpoint of the walk from `v`. -/
def endpt (v : Finset (Fin n)) : List (Fin n) → Finset (Fin n)
  | [] => v
  | j :: l => endpt (flip1 v j) l

/-- The arcs (tail and direction) of the walk from `v`. -/
def arcs (v : Finset (Fin n)) : List (Fin n) → List (Finset (Fin n) × Fin n)
  | [] => []
  | j :: l => (v, j) :: arcs (flip1 v j) l

/-- The reversed arc. -/
def arev (a : Finset (Fin n) × Fin n) : Finset (Fin n) × Fin n := (flip1 a.1 a.2, a.2)

@[simp] theorem flip1_flip1 (v : Finset (Fin n)) (j : Fin n) : flip1 (flip1 v j) j = v := by
  simp [flip1]

@[simp] theorem arev_arev (a : Finset (Fin n) × Fin n) : arev (arev a) = a := by
  obtain ⟨v, j⟩ := a
  simp [arev]

theorem arev_injective : Function.Injective (arev (n := n)) :=
  Function.LeftInverse.injective arev_arev

@[simp] theorem length_arcs (v : Finset (Fin n)) (l : List (Fin n)) :
    (arcs v l).length = l.length := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih => simp [arcs, ih]

theorem endpt_append (v : Finset (Fin n)) (l l' : List (Fin n)) :
    endpt v (l ++ l') = endpt (endpt v l) l' := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih => exact ih _

theorem arcs_append (v : Finset (Fin n)) (l l' : List (Fin n)) :
    arcs v (l ++ l') = arcs v l ++ arcs (endpt v l) l' := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih => simp [arcs, endpt, ih]

theorem endpt_eq_symmDiff (v : Finset (Fin n)) {l : List (Fin n)} (hl : l.Nodup) :
    endpt v l = v ∆ l.toFinset := by
  induction l generalizing v with
  | nil => simp [endpt, ← bot_eq_empty]
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    rw [endpt, ih _ hl, flip1, symmDiff_assoc, List.toFinset_cons, insert_eq]
    congr 1
    exact Disjoint.symmDiff_eq_sup (disjoint_singleton_left.2 (by simpa using hj))

theorem endpt_reverse (v : Finset (Fin n)) (l : List (Fin n)) :
    endpt (endpt v l) l.reverse = v := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    rw [List.reverse_cons, endpt_append, show endpt v (j :: l) = endpt (flip1 v j) l from rfl, ih]
    simp [endpt]

/-- Reversing a walk reverses its arcs. -/
theorem arcs_reverse (v : Finset (Fin n)) (l : List (Fin n)) :
    arcs (endpt v l) l.reverse = ((arcs v l).map arev).reverse := by
  induction l generalizing v with
  | nil => rfl
  | cons j l ih =>
    rw [List.reverse_cons, arcs_append, endpt, ih, endpt_reverse]
    simp [arcs, arev]

theorem mem_arcs_reverse (v : Finset (Fin n)) (l : List (Fin n)) (a : Finset (Fin n) × Fin n) :
    a ∈ arcs (endpt v l) l.reverse ↔ arev a ∈ arcs v l := by
  rw [arcs_reverse, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rwa [arev_arev]
  · intro h
    exact ⟨_, h, arev_arev a⟩

theorem arcs_getElem (v : Finset (Fin n)) (l : List (Fin n)) (k : ℕ) (hk : k < l.length) :
    (arcs v l)[k]'(by simpa using hk) = (endpt v (l.take k), l[k]) := by
  induction l generalizing v k with
  | nil => simp at hk
  | cons j l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih _ k (by simpa using hk)

/-! ### Averages over lists of distinct elements -/

/-- The average of `f` over the lists of `m` distinct elements of `A`. -/
noncomputable def av (A : Finset (Fin n)) : ℕ → (List (Fin n) → ℝ) → ℝ
  | 0, f => f []
  | m + 1, f => (∑ j ∈ A, av (A.erase j) m fun l => f (j :: l)) / A.card

/-- A list of `m` distinct elements of `A`. -/
def Seq (A : Finset (Fin n)) (m : ℕ) (l : List (Fin n)) : Prop :=
  l.length = m ∧ l.Nodup ∧ ∀ j ∈ l, j ∈ A

theorem Seq.cons {A : Finset (Fin n)} {m : ℕ} {l : List (Fin n)} {j : Fin n} (hj : j ∈ A)
    (h : Seq (A.erase j) m l) : Seq A (m + 1) (j :: l) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], List.nodup_cons.2 ⟨fun hm => ?_, h2⟩, ?_⟩
  · exact (mem_erase.1 (h3 j hm)).1 rfl
  · intro k hk
    rcases List.mem_cons.1 hk with rfl | hk
    · exact hj
    · exact (mem_erase.1 (h3 k hk)).2

theorem av_mono {A : Finset (Fin n)} {m : ℕ} {f g : List (Fin n) → ℝ}
    (h : ∀ l, Seq A m l → f l ≤ g l) : av A m f ≤ av A m g := by
  induction m generalizing A f g with
  | zero => exact h [] ⟨rfl, List.nodup_nil, by simp⟩
  | succ m ih =>
    refine div_le_div_of_nonneg_right (sum_le_sum fun j hj => ih fun l hl => ?_)
      (Nat.cast_nonneg _)
    exact h _ (hl.cons hj)

theorem av_congr {A : Finset (Fin n)} {m : ℕ} {f g : List (Fin n) → ℝ}
    (h : ∀ l, Seq A m l → f l = g l) : av A m f = av A m g :=
  le_antisymm (av_mono fun l hl => (h l hl).le) (av_mono fun l hl => (h l hl).ge)

theorem av_nonneg {A : Finset (Fin n)} {m : ℕ} {f : List (Fin n) → ℝ} (h : ∀ l, 0 ≤ f l) :
    0 ≤ av A m f := by
  induction m generalizing A f with
  | zero => exact h []
  | succ m ih =>
    exact div_nonneg (sum_nonneg fun j _ => ih fun l => h _) (Nat.cast_nonneg _)

theorem av_const {A : Finset (Fin n)} {m : ℕ} (hm : m ≤ A.card) (c : ℝ) :
    av A m (fun _ => c) = c := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    have hA : (A.card : ℝ) ≠ 0 := by
      have : 0 < A.card := by omega
      positivity
    have h1 : ∀ j ∈ A, av (A.erase j) m (fun _ => c) = c := by
      intro j hj
      exact ih (by rw [card_erase_of_mem hj]; omega)
    rw [av, sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hA]

theorem av_le_const {A : Finset (Fin n)} {m : ℕ} (hm : m ≤ A.card) {f : List (Fin n) → ℝ}
    {c : ℝ} (h : ∀ l, Seq A m l → f l ≤ c) : av A m f ≤ c :=
  (av_mono h).trans (av_const hm c).le

theorem av_add (A : Finset (Fin n)) (m : ℕ) (f g : List (Fin n) → ℝ) :
    av A m (fun l => f l + g l) = av A m f + av A m g := by
  induction m generalizing A f g with
  | zero => rfl
  | succ m ih => simp only [av, ih, sum_add_distrib, add_div]

theorem av_mul (A : Finset (Fin n)) (m : ℕ) (c : ℝ) (f : List (Fin n) → ℝ) :
    av A m (fun l => c * f l) = c * av A m f := by
  induction m generalizing A f with
  | zero => rfl
  | succ m ih => simp only [av, ih, ← mul_sum, mul_div_assoc]

theorem av_sum {ι : Type*} (t : Finset ι) (A : Finset (Fin n)) (m : ℕ)
    (f : ι → List (Fin n) → ℝ) :
    av A m (fun l => ∑ i ∈ t, f i l) = ∑ i ∈ t, av A m (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    have := av_mul A m 0 (fun _ => 0)
    simpa using this
  | insert i t hi ih => simp only [sum_insert hi, av_add, ih]

/-- The average splits into a prefix and the remainder. -/
theorem av_split (A : Finset (Fin n)) (a b : ℕ) (f : List (Fin n) → ℝ) :
    av A (a + b) f = av A a fun l1 => av (A \ l1.toFinset) b fun l2 => f (l1 ++ l2) := by
  induction a generalizing A f with
  | zero => simp [av]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [av]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [ih]
    refine av_congr fun l1 _ => ?_
    have : A.erase j \ l1.toFinset = A \ (j :: l1).toFinset := by
      rw [List.toFinset_cons, sdiff_insert, erase_sdiff_comm]
    rw [this]
    simp

theorem av_take {A : Finset (Fin n)} {a b : ℕ} (h : a + b ≤ A.card) (g : List (Fin n) → ℝ) :
    av A (a + b) (fun l => g (l.take a)) = av A a g := by
  rw [av_split]
  refine av_congr fun l1 hl1 => ?_
  have h1 : ∀ l2 : List (Fin n), (l1 ++ l2).take a = l1 := fun l2 => List.take_left' hl1.1
  simp only [h1]
  refine av_const ?_ _
  have h2 : l1.toFinset.card = a := by
    rw [List.toFinset_card_of_nodup hl1.2.1, hl1.1]
  have h3 : l1.toFinset ⊆ A := fun j hj => hl1.2.2 j (List.mem_toFinset.1 hj)
  rw [card_sdiff_of_subset h3, h2]
  omega

/-- The lists of `m` distinct elements of `A`, as a finite set. -/
def seqs (A : Finset (Fin n)) : ℕ → Finset (List (Fin n))
  | 0 => {[]}
  | m + 1 => A.biUnion fun j => (seqs (A.erase j) m).image (List.cons j)

theorem mem_seqs {A : Finset (Fin n)} {m : ℕ} {l : List (Fin n)} : l ∈ seqs A m ↔ Seq A m l := by
  induction m generalizing A l with
  | zero =>
    simp only [seqs, mem_singleton, Seq, List.length_eq_zero_iff]
    constructor
    · rintro rfl
      simp
    · exact fun h => h.1
  | succ m ih =>
    simp only [seqs, mem_biUnion, mem_image, ih]
    constructor
    · rintro ⟨j, hj, l', hl', rfl⟩
      exact hl'.cons hj
    · rintro ⟨h1, h2, h3⟩
      match l, h1 with
      | j :: l', h1 =>
        obtain ⟨hj, hl'⟩ := List.nodup_cons.1 h2
        refine ⟨j, h3 j List.mem_cons_self, l', ⟨by simpa using h1, hl', fun k hk => ?_⟩, rfl⟩
        exact mem_erase.2 ⟨fun hkj => hj (hkj ▸ hk), h3 k (List.mem_cons_of_mem _ hk)⟩

theorem sum_seqs_succ (A : Finset (Fin n)) (m : ℕ) (f : List (Fin n) → ℝ) :
    ∑ l ∈ seqs A (m + 1), f l = ∑ j ∈ A, ∑ l ∈ seqs (A.erase j) m, f (j :: l) := by
  rw [seqs, sum_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_image]
    exact fun _ _ _ _ h => (List.cons.inj h).2
  · intro i _ j _ hij
    refine disjoint_left.2 fun l hi hj => hij ?_
    obtain ⟨_, _, rfl⟩ := mem_image.1 hi
    obtain ⟨_, _, h⟩ := mem_image.1 hj
    exact (List.cons.inj h).1.symm

theorem av_eq_sum {A : Finset (Fin n)} {m : ℕ} (hm : m ≤ A.card) (f : List (Fin n) → ℝ) :
    av A m f = (∑ l ∈ seqs A m, f l) / (A.card.descFactorial m : ℝ) := by
  induction m generalizing A f with
  | zero => simp [av, seqs]
  | succ m ih =>
    obtain ⟨c, hc⟩ : ∃ c, A.card = c + 1 := ⟨A.card - 1, by omega⟩
    have h1 : ∀ j ∈ A, av (A.erase j) m (fun l => f (j :: l))
        = (∑ l ∈ seqs (A.erase j) m, f (j :: l)) / (c.descFactorial m : ℝ) := by
      intro j hj
      have h2 : (A.erase j).card = c := by rw [card_erase_of_mem hj]; omega
      rw [ih (by omega), h2]
    rw [av, sum_congr rfl h1, sum_seqs_succ, ← sum_div, hc, Nat.succ_descFactorial_succ,
      div_div, Nat.cast_mul, mul_comm]

theorem sum_seqs_reverse (A : Finset (Fin n)) (m : ℕ) (f : List (Fin n) → ℝ) :
    ∑ l ∈ seqs A m, f l.reverse = ∑ l ∈ seqs A m, f l := by
  have h : ∀ l ∈ seqs A m, l.reverse ∈ seqs A m := by
    intro l hl
    rw [mem_seqs] at hl ⊢
    exact ⟨by simpa using hl.1, List.nodup_reverse.2 hl.2.1, fun j hj => hl.2.2 j (by simpa using hj)⟩
  exact sum_nbij' List.reverse List.reverse h h (by simp) (by simp) (by simp)

theorem av_reverse {A : Finset (Fin n)} {m : ℕ} (hm : m ≤ A.card) (f : List (Fin n) → ℝ) :
    av A m (fun l => f l.reverse) = av A m f := by
  rw [av_eq_sum hm, av_eq_sum hm, sum_seqs_reverse]

/-- The reversed remainder of a uniform list is a uniform list. -/
theorem av_drop {A : Finset (Fin n)} {m k : ℕ} (hm : m ≤ A.card) (hk : k ≤ m)
    (g : List (Fin n) → ℝ) : av A m (fun l => g (l.drop k).reverse) = av A (m - k) g := by
  have h1 : av A m (fun l => g (l.drop k).reverse) = av A m (fun l => g (l.take (m - k))) := by
    rw [← av_reverse hm (fun l => g (l.take (m - k)))]
    refine av_congr fun l hl => ?_
    rw [List.take_reverse, hl.1]
    congr 3
    omega
  have h2 : av A m (fun l => g (l.take (m - k))) = av A (m - k + k) (fun l => g (l.take (m - k))) := by
    rw [Nat.sub_add_cancel hk]
  rw [h1, h2, av_take (by omega)]

/-! ### One step of a random walk -/

theorem endpt_symmDiff_subset {A : Finset (Fin n)} {v : Finset (Fin n)} {l : List (Fin n)}
    (hl : ∀ j ∈ l, j ∈ A) : endpt v l ∆ v ⊆ A := by
  induction l generalizing v with
  | nil => simp [endpt]
  | cons j l ih =>
    have h1 : endpt v (j :: l) ∆ v = (endpt (flip1 v j) l ∆ flip1 v j) ∆ {j} := by
      simp only [endpt, flip1]
      rw [symmDiff_assoc, symmDiff_symmDiff_cancel_right]
    rw [h1]
    refine (symmDiff_le_sup (a := endpt (flip1 v j) l ∆ flip1 v j) (b := {j})).trans
      (union_subset (ih fun k hk => hl k (List.mem_cons_of_mem _ hk))
        (singleton_subset_iff.2 (hl j List.mem_cons_self)))

theorem card_symmDiff_flip {S : Finset (Fin n)} {i : Fin n} (hi : i ∈ S) :
    (S ∆ {i}).card = S.card - 1 := by
  have : S ∆ {i} = S.erase i := by
    ext k
    by_cases hk : k = i
    · subst hk; simp [mem_symmDiff, hi]
    · simp [mem_symmDiff, hk]
  rw [this, card_erase_of_mem hi]

/-- The bound on the chance of one particular arc at step `t`. -/
noncomputable def pstep (a t : ℕ) : ℝ := 1 / ((a.choose t : ℝ) * ((a - t : ℕ) : ℝ))

theorem pstep_nonneg (a t : ℕ) : 0 ≤ pstep a t := by
  unfold pstep; positivity

theorem av_arc_le (t : ℕ) : ∀ (A : Finset (Fin n)) (m : ℕ) (v u : Finset (Fin n)) (j : Fin n),
    t < m → m ≤ A.card →
    av A m (fun l => if (arcs v l)[t]? = some (u, j) then 1 else 0)
      ≤ if (u ∆ v).card = t then pstep A.card t else 0 := by
  induction t with
  | zero =>
    intro A m v u j ht hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 : ∀ i ∈ A, av (A.erase i) m
        (fun l => if (arcs v (i :: l))[0]? = some (u, j) then (1 : ℝ) else 0)
        = if i = j then (if u = v then 1 else 0) else 0 := by
      intro i hi
      have h2 : (fun l : List (Fin n) => if (arcs v (i :: l))[0]? = some (u, j) then (1 : ℝ) else 0)
          = fun _ => if i = j then (if u = v then 1 else 0) else 0 := by
        funext l
        simp only [arcs, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq]
        by_cases h1 : i = j <;> by_cases h2 : u = v <;> simp [h1, h2, eq_comm]
        all_goals exact fun h => h2 h.symm
      rw [h2]
      exact av_const (by rw [card_erase_of_mem hi]; omega) _
    rw [av, sum_congr rfl h1, sum_ite_eq']
    have h3 : (u ∆ v).card = 0 ↔ u = v := by
      rw [card_eq_zero, ← bot_eq_empty, symmDiff_eq_bot]
    simp only [h3]
    by_cases huv : u = v
    · simp only [huv, ite_true]
      have h4 : pstep A.card 0 = 1 / (A.card : ℝ) := by simp [pstep]
      rw [h4]
      split
      · exact le_rfl
      · rw [zero_div]; positivity
    · simp [huv]
  | succ t ih =>
    intro A m v u j ht hm
    obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨c, hc⟩ : ∃ c, A.card = c + 1 := ⟨A.card - 1, by omega⟩
    have h1 : ∀ i ∈ A, av (A.erase i) m
        (fun l => if (arcs v (i :: l))[t + 1]? = some (u, j) then (1 : ℝ) else 0)
        ≤ if i ∈ u ∆ v then (if (u ∆ v).card = t + 1 then pstep c t else 0) else 0 := by
      intro i hi
      have hcard : (A.erase i).card = c := by rw [card_erase_of_mem hi]; omega
      have h2 : (fun l : List (Fin n) => if (arcs v (i :: l))[t + 1]? = some (u, j)
          then (1 : ℝ) else 0)
          = fun l => if (arcs (flip1 v i) l)[t]? = some (u, j) then 1 else 0 := by
        funext l
        simp only [arcs, List.getElem?_cons_succ]
        congr
      rw [h2]
      by_cases hiu : i ∈ u ∆ v
      · rw [ite_eq_left hiu]
        refine (ih (A.erase i) m (flip1 v i) u j (by omega) (by omega)).trans (le_of_eq ?_)
        have h3 : u ∆ flip1 v i = (u ∆ v) ∆ {i} := by rw [flip1, symmDiff_assoc]
        have h4 : 0 < (u ∆ v).card := card_pos.2 ⟨i, hiu⟩
        rw [hcard, h3, card_symmDiff_flip hiu]
        have h5 : ((u ∆ v).card - 1 = t) = ((u ∆ v).card = t + 1) := propext (by omega)
        simp only [h5]
      · rw [ite_eq_right hiu]
        refine av_le_const (by omega) fun l hl => ?_
        split
        swap
        · exact le_rfl
        rename_i h
        exfalso
        obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.1 h
        rw [length_arcs] at hlt
        rw [arcs_getElem _ _ _ hlt, Prod.mk.injEq] at hget
        have h6 : u ∆ flip1 v i ⊆ A.erase i := by
          rw [← hget.1]
          exact endpt_symmDiff_subset fun k hk => hl.2.2 k (List.mem_of_mem_take hk)
        have h7 : i ∈ u ∆ flip1 v i := by
          have h8 : u ∆ flip1 v i = (u ∆ v) ∆ {i} := by rw [flip1, symmDiff_assoc]
          rw [h8, mem_symmDiff]
          exact Or.inr ⟨mem_singleton_self _, hiu⟩
        exact (mem_erase.1 (h6 h7)).1 rfl
    rw [av]
    refine (div_le_div_of_nonneg_right (sum_le_sum h1) (Nat.cast_nonneg _)).trans ?_
    rw [sum_ite_mem, sum_const, nsmul_eq_mul]
    by_cases hcard : (u ∆ v).card = t + 1
    swap
    · simp [hcard]
    rw [ite_eq_left hcard, ite_eq_left hcard]
    have hinter : ((A ∩ (u ∆ v)).card : ℝ) ≤ (t + 1 : ℕ) := by
      exact_mod_cast hcard ▸ card_le_card inter_subset_right
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hinter (pstep_nonneg _ _))
      (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    have htc : t < c := by omega
    have h3 : ((c + 1 : ℕ) : ℝ) * (c.choose t : ℝ)
        = ((c + 1).choose (t + 1) : ℝ) * ((t + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq c t
    have h4 : c + 1 - (t + 1) = c - t := by omega
    have h5 : (c.choose t : ℝ) ≠ 0 := by
      have := Nat.choose_pos htc.le
      positivity
    have h6 : ((c - t : ℕ) : ℝ) ≠ 0 := by
      have : 0 < c - t := by omega
      positivity
    have h7 : (((c + 1).choose (t + 1) : ℕ) : ℝ) ≠ 0 := by
      have := Nat.choose_pos (show t + 1 ≤ c + 1 by omega)
      positivity
    rw [hc, pstep, pstep, h4]
    field_simp
    linear_combination -h3

/-! ### Expected visits to a route -/

/-- On a walk which flips distinct coordinates, few arcs start at a given distance. -/
theorem card_arcs_at_dist_le (y v : Finset (Fin n)) {l : List (Fin n)} (hl : l.Nodup) (t : ℕ) :
    ((arcs y l).toFinset.filter fun a => (a.1 ∆ v).card = t).card ≤ 2 * t + 1 := by
  set K := (range l.length).filter fun k => (endpt y (l.take k) ∆ v).card = t with hK
  have h1 : ((arcs y l).toFinset.filter fun a => (a.1 ∆ v).card = t).card ≤ K.card := by
    have h2 : (arcs y l).toFinset.filter (fun a => (a.1 ∆ v).card = t)
        ⊆ K.biUnion fun k => ((arcs y l)[k]?).toFinset := by
      intro a ha
      obtain ⟨ha1, ha2⟩ := mem_filter.1 ha
      obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.1 (List.mem_toFinset.1 ha1)
      have hkl : k < l.length := by simpa using hk
      refine mem_biUnion.2 ⟨k, mem_filter.2 ⟨mem_range.2 hkl, ?_⟩, ?_⟩
      · rw [arcs_getElem y l k hkl] at hka
        rw [← hka] at ha2
        exact ha2
      · rw [List.getElem?_eq_getElem hk, hka]
        simp
    refine (card_le_card h2).trans (card_biUnion_le.trans ?_)
    refine (sum_le_sum (g := fun _ => 1) fun k _ => ?_).trans (by simp)
    cases (arcs y l)[k]? <;> simp
  refine h1.trans ?_
  rcases K.eq_empty_or_nonempty with h | h
  · simp [h]
  have h3 : K ⊆ Finset.Icc (K.min' h) (K.min' h + 2 * t) := by
    intro k hk
    refine Finset.mem_Icc.2 ⟨K.min'_le k hk, ?_⟩
    have h4 := (mem_filter.1 (K.min'_mem h))
    have h5 := (mem_filter.1 hk)
    have h6 := K.min'_le k hk
    set k0 := K.min' h
    have h7 : k < l.length := mem_range.1 h5.1
    have h8 : (endpt y (l.take k) ∆ endpt y (l.take k0)).card = k - k0 := by
      have e1 : l.take k = l.take k0 ++ (l.drop k0).take (k - k0) := by
        rw [← List.take_add]
        congr 1
        omega
      have e2 : ((l.drop k0).take (k - k0)).Nodup :=
        (hl.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
      have e3 : endpt y (l.take k)
          = endpt y (l.take k0) ∆ ((l.drop k0).take (k - k0)).toFinset := by
        rw [e1, endpt_append, endpt_eq_symmDiff _ e2]
      rw [e3, symmDiff_comm (endpt y (l.take k0)), symmDiff_symmDiff_cancel_right,
        List.toFinset_card_of_nodup e2, List.length_take, List.length_drop]
      omega
    have h9 : (endpt y (l.take k) ∆ endpt y (l.take k0)).card
        ≤ (endpt y (l.take k) ∆ v).card + (endpt y (l.take k0) ∆ v).card := by
      have := card_le_card (symmDiff_triangle (endpt y (l.take k)) v (endpt y (l.take k0)))
      rw [symmDiff_comm v] at this
      exact this.trans (card_union_le _ _)
    rw [h5.2, h4.2, h8] at h9
    omega
  refine (card_le_card h3).trans ?_
  rw [Nat.card_Icc]
  omega

end SzymanskiRouting
