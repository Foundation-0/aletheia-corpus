import Mathlib.Tactic
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite thinning lemma (first-moment method by counting subsets)

Abstract form of the "elementary selection estimate" and the thinning lemma of
`results/grekos-typical-order/pairs.md`, for a *finite* vertex set.

Let `V` be a finite set with a symmetric irreflexive neighbour relation of degree at most `Δ`
(`Nb : V → Finset V`).  For each target `i` in a finite index type we are given a family
`P i` of pairwise vertex-disjoint pairs of non-adjacent vertices.  If
`∑ i, (1 - 2^{-(2Δ+2)})^{⌊|P i| / (2(Δ+1)²)⌋} < 1`, there is an independent set `I` that
contains both endpoints of at least one pair of `P i` for every `i`.

The proof counts subsets `X ⊆ V`: `I` is the set of vertices of `X` with no neighbour in `X`.
Greedy extraction gives a subfamily of pairs with pairwise disjoint closed neighbourhoods;
the failure counts multiply exactly (an injection argument), and a union bound finishes.
-/

namespace GrekosTypicalOrder

namespace Thinning

open Finset Classical

noncomputable section

variable {V : Type*}

/-- Closed neighbourhood of a pair. -/
def cl (Nb : V → Finset V) (q : V × V) : Finset V := {q.1, q.2} ∪ Nb q.1 ∪ Nb q.2

/-- The pair `q` survives in `X`: both endpoints are in `X` and no neighbour of either is. -/
def Succ (Nb : V → Finset V) (X : Finset V) (q : V × V) : Prop :=
  q.1 ∈ X ∧ q.2 ∈ X ∧ Disjoint X (Nb q.1 ∪ Nb q.2)

lemma succ_congr {Nb : V → Finset V} {X Y : Finset V} {q : V × V}
    (h : ∀ x ∈ cl Nb q, (x ∈ X ↔ x ∈ Y)) : Succ Nb X q ↔ Succ Nb Y q := by
  have h1 : q.1 ∈ cl Nb q := by simp [cl]
  have h2 : q.2 ∈ cl Nb q := by simp [cl]
  have h3 : ∀ x, x ∈ Nb q.1 ∪ Nb q.2 → x ∈ cl Nb q := by
    intro x hx; simp only [cl, mem_union, mem_insert, mem_singleton]
    simp only [mem_union] at hx; tauto
  unfold Succ
  rw [h q.1 h1, h q.2 h2]
  have : Disjoint X (Nb q.1 ∪ Nb q.2) ↔ Disjoint Y (Nb q.1 ∪ Nb q.2) := by
    rw [Finset.disjoint_left, Finset.disjoint_left]
    constructor
    · intro hd a ha hs; exact hd ((h a (h3 a hs)).2 ha) hs
    · intro hd a ha hs; exact hd ((h a (h3 a hs)).1 ha) hs
  rw [this]

variable [Fintype V]

/-- Good sets for a family: all pairs fail. -/
def Good (Nb : V → Finset V) (Q : Finset (V × V)) : Finset (Finset V) :=
  univ.filter (fun X => ∀ q ∈ Q, ¬ Succ Nb X q)

lemma card_good_insert {Nb : V → Finset V} {Δ : ℕ} (hΔ : ∀ v, (Nb v).card ≤ Δ)
    (hirr : ∀ v, v ∉ Nb v) (hsymm : ∀ u v, v ∈ Nb u → u ∈ Nb v)
    {Q : Finset (V × V)} {q : V × V} (hq2 : q.2 ∉ Nb q.1)
    (hdisj : ∀ q' ∈ Q, Disjoint (cl Nb q) (cl Nb q')) :
    ((Good Nb (insert q Q)).card : ℝ) ≤
      (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) * (Good Nb Q).card := by
  set C := cl Nb q with hC
  have hCcard : C.card ≤ 2 * Δ + 2 := by
    calc C.card ≤ ({q.1, q.2} ∪ Nb q.1 ∪ Nb q.2 : Finset V).card := le_rfl
      _ ≤ ({q.1, q.2} ∪ Nb q.1).card + (Nb q.2).card := card_union_le _ _
      _ ≤ ({q.1, q.2} : Finset V).card + (Nb q.1).card + (Nb q.2).card := by
          have := card_union_le ({q.1, q.2} : Finset V) (Nb q.1); omega
      _ ≤ 2 + Δ + Δ := by
          have := card_le_two (a := q.1) (b := q.2); have := hΔ q.1; have := hΔ q.2; omega
      _ = 2 * Δ + 2 := by ring
  have hq1' : q.1 ∈ C := by simp [hC, cl]
  have hq2' : q.2 ∈ C := by simp [hC, cl]
  have hNbC1 : ∀ x ∈ Nb q.1, x ∈ C := by intro x hx; simp [hC, cl, hx]
  have hNbC2 : ∀ x ∈ Nb q.2, x ∈ C := by intro x hx; simp [hC, cl, hx]
  have hq2sym : q.1 ∉ Nb q.2 := fun h => hq2 (hsymm _ _ h)
  -- the good sets of `insert q Q` split
  have hsplit : (Good Nb (insert q Q)) =
      (Good Nb Q).filter (fun X => ¬ Succ Nb X q) := by
    ext X; simp [Good, Finset.mem_filter, Finset.mem_insert]
    tauto
  have hle : (Good Nb Q).card ≤
      2 ^ C.card * ((Good Nb Q).filter (fun X => Succ Nb X q)).card := by
    have : (Good Nb Q).card ≤ (C.powerset ×ˢ ((Good Nb Q).filter (fun X => Succ Nb X q))).card := by
      refine card_le_card_of_injOn (fun X => (X ∩ C, (X \ C) ∪ {q.1, q.2})) ?_ ?_
      · intro X hX
        rw [Finset.mem_coe] at hX ⊢
        simp only [Good, mem_filter, mem_univ, true_and] at hX
        simp only [mem_product, mem_powerset, mem_filter, Good, mem_univ, true_and]
        refine ⟨inter_subset_right, ?_, ?_⟩
        · intro q' hq'
          have hQ : ∀ x ∈ cl Nb q', (x ∈ (X \ C) ∪ {q.1, q.2} ↔ x ∈ X) := by
            intro x hx
            have hxC : x ∉ C := fun h => Finset.disjoint_left.1 (hdisj q' hq') h hx
            have : x ≠ q.1 ∧ x ≠ q.2 := ⟨fun h => hxC (h ▸ hq1'), fun h => hxC (h ▸ hq2')⟩
            simp [hxC, this.1, this.2]
          rw [succ_congr hQ]; exact hX q' hq'
        · refine ⟨by simp, by simp, ?_⟩
          rw [Finset.disjoint_left]
          intro a ha hs
          have haC : a ∈ C := by
            simp only [mem_union] at hs; rcases hs with h | h
            · exact hNbC1 a h
            · exact hNbC2 a h
          simp only [mem_union, mem_sdiff, mem_insert, mem_singleton] at ha
          rcases ha with ⟨_, h⟩ | h | h
          · exact h haC
          · subst h; simp only [mem_union] at hs
            rcases hs with h | h
            · exact hirr _ h
            · exact hq2sym h
          · subst h; simp only [mem_union] at hs
            rcases hs with h | h
            · exact hq2 h
            · exact hirr _ h
      · intro X _ Y _ hXY
        simp only [Prod.mk.injEq] at hXY
        obtain ⟨h1, h2⟩ := hXY
        have h3 : X \ C = Y \ C := by
          ext x
          have := congrArg (fun S => x ∈ S) h2
          simp only [mem_union, mem_sdiff, mem_insert, mem_singleton, eq_iff_iff] at this
          by_cases hx : x ∈ C
          · simp [hx]
          · have : x ≠ q.1 ∧ x ≠ q.2 := ⟨fun h => hx (h ▸ hq1'), fun h => hx (h ▸ hq2')⟩
            simp_all
        ext x
        by_cases hx : x ∈ C
        · have := congrArg (fun S => x ∈ S) h1
          simpa [hx] using this
        · have := congrArg (fun S => x ∈ S) h3
          simpa [hx] using this
    simpa [card_product, card_powerset] using this
  have hpos : (1 / 2 : ℝ) ^ (2 * Δ + 2) ≤ (1 / 2 : ℝ) ^ C.card :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hCcard
  have hGsplit : ((Good Nb Q).filter (fun X => ¬ Succ Nb X q)).card +
      ((Good Nb Q).filter (fun X => Succ Nb X q)).card = (Good Nb Q).card :=
    by rw [add_comm]; exact card_filter_add_card_filter_not (s := Good Nb Q) (fun X => Succ Nb X q)
  rw [hsplit]
  have hle' : ((Good Nb Q).card : ℝ) ≤
      2 ^ C.card * (((Good Nb Q).filter (fun X => Succ Nb X q)).card : ℝ) := by
    exact_mod_cast hle
  have hgs : (((Good Nb Q).filter (fun X => ¬ Succ Nb X q)).card : ℝ) +
      (((Good Nb Q).filter (fun X => Succ Nb X q)).card : ℝ) = (Good Nb Q).card := by
    exact_mod_cast hGsplit
  have h2C : (0:ℝ) < 2 ^ C.card := by positivity
  have hinv : (1 / 2 : ℝ) ^ C.card * 2 ^ C.card = 1 := by
    rw [← mul_pow]; norm_num
  set a : ℝ := (((Good Nb Q).filter (fun X => Succ Nb X q)).card : ℝ)
  set g : ℝ := ((Good Nb Q).card : ℝ)
  have : (1 / 2 : ℝ) ^ C.card * g ≤ a := by
    calc (1 / 2 : ℝ) ^ C.card * g ≤ (1 / 2 : ℝ) ^ C.card * (2 ^ C.card * a) :=
          mul_le_mul_of_nonneg_left hle' (by positivity)
      _ = a := by rw [← mul_assoc, hinv, one_mul]
  have hg0 : 0 ≤ g := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hpos hg0]

/-- Failure count for a family with pairwise disjoint closed neighbourhoods. -/
lemma card_good_le {Nb : V → Finset V} {Δ : ℕ} (hΔ : ∀ v, (Nb v).card ≤ Δ)
    (hirr : ∀ v, v ∉ Nb v) (hsymm : ∀ u v, v ∈ Nb u → u ∈ Nb v) (Q : Finset (V × V))
    (hQ : ∀ q ∈ Q, q.2 ∉ Nb q.1)
    (hdisj : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → Disjoint (cl Nb q) (cl Nb q')) :
    ((Good Nb Q).card : ℝ) ≤
      (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ Q.card * 2 ^ Fintype.card V := by
  induction Q using Finset.induction_on with
  | empty =>
    have : Good Nb (∅ : Finset (V × V)) = univ := by ext X; simp [Good]
    rw [this]; simp [Fintype.card_finset]
  | insert q Q hqQ ih =>
    have h1 := card_good_insert (Nb := Nb) hΔ hirr hsymm (Q := Q) (q := q)
      (hQ q (mem_insert_self _ _))
      (fun q' hq' => hdisj q (mem_insert_self _ _) q' (mem_insert_of_mem hq')
        (fun h => hqQ (h ▸ hq')))
    have h2 := ih (fun q hq => hQ q (mem_insert_of_mem hq))
      (fun q hq q' hq' hne => hdisj q (mem_insert_of_mem hq) q' (mem_insert_of_mem hq') hne)
    have hp : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (2 * Δ + 2) := by
      have : (1 / 2 : ℝ) ^ (2 * Δ + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [card_insert_of_notMem hqQ, pow_succ]
    calc ((Good Nb (insert q Q)).card : ℝ)
        ≤ (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) * (Good Nb Q).card := h1
      _ ≤ (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) *
          ((1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ Q.card * 2 ^ Fintype.card V) :=
          mul_le_mul_of_nonneg_left h2 hp
      _ = _ := by ring

omit [Fintype V] in
/-- Few pairs of a vertex-disjoint family have closed neighbourhood meeting a given one. -/
lemma card_bad_le {Nb : V → Finset V} {Δ : ℕ} (hΔ : ∀ v, (Nb v).card ≤ Δ)
    (hsymm : ∀ u v, v ∈ Nb u → u ∈ Nb v) (P : Finset (V × V))
    (hvd : ∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → Disjoint ({q.1, q.2} : Finset V) {q'.1, q'.2})
    (q : V × V) :
    (P.filter (fun q' => ¬ Disjoint (cl Nb q) (cl Nb q'))).card ≤ 2 * (Δ + 1) ^ 2 := by
  set W : Finset V := (cl Nb q).biUnion (fun w => insert w (Nb w)) with hW
  have hCcard : (cl Nb q).card ≤ 2 * Δ + 2 := by
    calc (cl Nb q).card ≤ ({q.1, q.2} ∪ Nb q.1 ∪ Nb q.2 : Finset V).card := le_rfl
      _ ≤ ({q.1, q.2} ∪ Nb q.1).card + (Nb q.2).card := card_union_le _ _
      _ ≤ ({q.1, q.2} : Finset V).card + (Nb q.1).card + (Nb q.2).card := by
          have := card_union_le ({q.1, q.2} : Finset V) (Nb q.1); omega
      _ ≤ 2 + Δ + Δ := by
          have := card_le_two (a := q.1) (b := q.2); have := hΔ q.1; have := hΔ q.2; omega
      _ = 2 * Δ + 2 := by ring
  have hWcard : W.card ≤ 2 * (Δ + 1) ^ 2 := by
    calc W.card ≤ ∑ w ∈ cl Nb q, (insert w (Nb w)).card := card_biUnion_le
      _ ≤ ∑ _w ∈ cl Nb q, (Δ + 1) := by
          apply sum_le_sum; intro w _
          exact (card_insert_le _ _).trans (by have := hΔ w; omega)
      _ = (cl Nb q).card * (Δ + 1) := by simp
      _ ≤ (2 * Δ + 2) * (Δ + 1) := Nat.mul_le_mul_right _ hCcard
      _ = 2 * (Δ + 1) ^ 2 := by ring
  have hmem : ∀ q' ∈ P.filter (fun q' => ¬ Disjoint (cl Nb q) (cl Nb q')),
      q'.1 ∈ W ∨ q'.2 ∈ W := by
    intro q' hq'
    rw [mem_filter, Finset.not_disjoint_iff] at hq'
    obtain ⟨_, w, hw1, hw2⟩ := hq'
    simp only [cl, mem_union, mem_insert, mem_singleton] at hw2
    rcases hw2 with ((h | h) | h) | h
    · left; subst h; exact mem_biUnion.2 ⟨_, hw1, mem_insert_self _ _⟩
    · right; subst h; exact mem_biUnion.2 ⟨_, hw1, mem_insert_self _ _⟩
    · left; exact mem_biUnion.2 ⟨w, hw1, mem_insert_of_mem (hsymm _ _ h)⟩
    · right; exact mem_biUnion.2 ⟨w, hw1, mem_insert_of_mem (hsymm _ _ h)⟩
  refine (card_le_card_of_injOn (fun q' => if q'.1 ∈ W then q'.1 else q'.2) ?_ ?_).trans hWcard
  · intro q' hq'
    rw [Finset.mem_coe] at hq' ⊢
    by_cases h : q'.1 ∈ W
    · simp [h]
    · simp only [h, ite_false]
      exact (hmem q' hq').resolve_left h
  · intro q' hq' q'' hq'' hf
    rw [Finset.mem_coe, mem_filter] at hq' hq''
    by_contra hne
    have hd := hvd q' hq'.1 q'' hq''.1 hne
    simp only at hf
    rw [Finset.disjoint_left] at hd
    have a1 : (if q'.1 ∈ W then q'.1 else q'.2) ∈ ({q'.1, q'.2} : Finset V) := by
      split_ifs <;> simp
    have a2 : (if q''.1 ∈ W then q''.1 else q''.2) ∈ ({q''.1, q''.2} : Finset V) := by
      split_ifs <;> simp
    exact hd a1 (hf ▸ a2)

omit [Fintype V] in
/-- Greedy extraction of pairs with pairwise disjoint closed neighbourhoods. -/
lemma exists_sparse {Nb : V → Finset V} {Δ : ℕ} (hΔ : ∀ v, (Nb v).card ≤ Δ)
    (hsymm : ∀ u v, v ∈ Nb u → u ∈ Nb v) :
    ∀ (n : ℕ) (P : Finset (V × V)), P.card = n →
    (∀ q ∈ P, ∀ q' ∈ P, q ≠ q' → Disjoint ({q.1, q.2} : Finset V) {q'.1, q'.2}) →
    ∃ Q ⊆ P, (∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → Disjoint (cl Nb q) (cl Nb q')) ∧
      P.card ≤ 2 * (Δ + 1) ^ 2 * Q.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro P hPn hvd
    rcases P.eq_empty_or_nonempty with rfl | ⟨q, hqP⟩
    · exact ⟨∅, by simp, by simp, by simp⟩
    · set P' := P.filter (fun q' => Disjoint (cl Nb q) (cl Nb q')) with hP'
      have hbad := card_bad_le hΔ hsymm P hvd q
      have hsplit := card_filter_add_card_filter_not (s := P)
        (fun q' => Disjoint (cl Nb q) (cl Nb q'))
      rw [← hP'] at hsplit
      have hqP' : q ∉ P' := by
        intro h
        rw [hP', mem_filter] at h
        have hne : (cl Nb q).Nonempty := ⟨q.1, by simp [cl]⟩
        exact hne.ne_empty ((Finset.disjoint_self_iff_empty _).1 h.2)
      have hlt : P'.card < n := by
        rw [← hPn]
        apply card_lt_card
        refine ⟨filter_subset _ _, fun h => hqP' (h hqP)⟩
      obtain ⟨Q', hQ'P', hQ'd, hQ'c⟩ := ih P'.card hlt P' rfl
        (fun a ha b hb hab => hvd a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 hab)
      have hqQ' : q ∉ Q' := fun h => hqP' (hQ'P' h)
      refine ⟨insert q Q', ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.1 hx with rfl | hx
        · exact hqP
        · exact (mem_filter.1 (hQ'P' hx)).1
      · intro a ha b hb hab
        rcases mem_insert.1 ha with h1 | h1 <;> rcases mem_insert.1 hb with h2 | h2
        · exact absurd (h1.trans h2.symm) hab
        · subst h1; exact (mem_filter.1 (hQ'P' h2)).2
        · subst h2; exact ((mem_filter.1 (hQ'P' h1)).2).symm
        · exact hQ'd a h1 b h2 hab
      · rw [card_insert_of_notMem hqQ']
        have : P.card ≤ 2 * (Δ + 1) ^ 2 + P'.card := by omega
        calc P.card ≤ 2 * (Δ + 1) ^ 2 + P'.card := this
          _ ≤ 2 * (Δ + 1) ^ 2 + 2 * (Δ + 1) ^ 2 * Q'.card := by omega
          _ = 2 * (Δ + 1) ^ 2 * (Q'.card + 1) := by ring

/-- **Finite thinning lemma.**  Let `V` be finite with neighbour sets `Nb` of size at most `Δ`
(symmetric, irreflexive).  Let `P i` be a family of pairwise vertex-disjoint pairs of
non-adjacent vertices, for each target `i`.  If
`∑ i, (1 - 2^{-(2Δ+2)})^{⌊|P i| / (2(Δ+1)²)⌋} < 1`, then some independent set `I` contains
both endpoints of a pair of `P i`, for every `i`. -/
theorem exists_independent_covering {ι : Type*} [Fintype ι] {Nb : V → Finset V} {Δ : ℕ}
    (hΔ : ∀ v, (Nb v).card ≤ Δ) (hirr : ∀ v, v ∉ Nb v)
    (hsymm : ∀ u v, v ∈ Nb u → u ∈ Nb v) (P : ι → Finset (V × V))
    (hnadj : ∀ i, ∀ q ∈ P i, q.2 ∉ Nb q.1)
    (hvd : ∀ i, ∀ q ∈ P i, ∀ q' ∈ P i, q ≠ q' →
      Disjoint ({q.1, q.2} : Finset V) {q'.1, q'.2})
    (hsum : ∑ i, (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ ((P i).card / (2 * (Δ + 1) ^ 2)) < 1) :
    ∃ I : Finset V, (∀ u ∈ I, ∀ v ∈ I, v ∉ Nb u) ∧
      ∀ i, ∃ q ∈ P i, q.1 ∈ I ∧ q.2 ∈ I := by
  have hsp := fun i => exists_sparse hΔ hsymm _ (P i) rfl (hvd i)
  choose Q hQP hQd hQc using hsp
  have hp0 : (0 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (2 * Δ + 2) := by
    have : (1 / 2 : ℝ) ^ (2 * Δ + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hp1 : 1 - (1 / 2 : ℝ) ^ (2 * Δ + 2) ≤ 1 := by
    have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * Δ + 2) := by positivity
    linarith
  have hbad : ∀ i, ((Good Nb (Q i)).card : ℝ) ≤
      (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ ((P i).card / (2 * (Δ + 1) ^ 2)) *
        2 ^ Fintype.card V := by
    intro i
    refine (card_good_le hΔ hirr hsymm (Q i) (fun q hq => hnadj i q (hQP i hq)) (hQd i)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply pow_le_pow_of_le_one hp0 hp1
    exact Nat.div_le_of_le_mul (hQc i)
  have hex : ∃ X : Finset V, ∀ i, X ∉ Good Nb (Q i) := by
    by_contra hcon
    push Not at hcon
    have hsub : (univ : Finset (Finset V)) ⊆ univ.biUnion (fun i => Good Nb (Q i)) := by
      intro X _; exact mem_biUnion.2 (by obtain ⟨i, hi⟩ := hcon X; exact ⟨i, mem_univ _, hi⟩)
    have h1 : ((univ : Finset (Finset V)).card : ℝ) ≤
        ∑ i, ((Good Nb (Q i)).card : ℝ) := by
      have := card_le_card hsub
      have h2 := card_biUnion_le (s := (univ : Finset ι)) (t := fun i => Good Nb (Q i))
      exact_mod_cast this.trans h2
    have h3 : ∑ i, ((Good Nb (Q i)).card : ℝ) ≤
        ∑ i, (1 - (1 / 2 : ℝ) ^ (2 * Δ + 2)) ^ ((P i).card / (2 * (Δ + 1) ^ 2)) *
          2 ^ Fintype.card V := sum_le_sum fun i _ => hbad i
    rw [← sum_mul] at h3
    have hcard : ((univ : Finset (Finset V)).card : ℝ) = 2 ^ Fintype.card V := by
      simp [Fintype.card_finset]
    have hpos : (0 : ℝ) < 2 ^ Fintype.card V := by positivity
    rw [hcard] at h1
    nlinarith
  obtain ⟨X, hX⟩ := hex
  refine ⟨X.filter (fun x => Disjoint (Nb x) X), ?_, ?_⟩
  · intro u hu v hv hvu
    rw [mem_filter] at hu hv
    exact Finset.disjoint_left.1 hu.2 hvu hv.1
  · intro i
    have := hX i
    simp only [Good, mem_filter, mem_univ, true_and, not_forall, not_not] at this
    obtain ⟨q, hq, hs⟩ := this
    obtain ⟨h1, h2, h3⟩ := hs
    refine ⟨q, hQP i hq, ?_, ?_⟩
    · rw [mem_filter]
      exact ⟨h1, Finset.disjoint_left.2 fun a ha hax =>
        Finset.disjoint_left.1 h3 hax (mem_union_left _ ha)⟩
    · rw [mem_filter]
      exact ⟨h2, Finset.disjoint_left.2 fun a ha hax =>
        Finset.disjoint_left.1 h3 hax (mem_union_right _ ha)⟩

/-- Numerical glue for `exists_independent_covering`: if the exponents `g i` are at least `k₀`
and each value is taken at most `mult` times, the sum of `r ^ g i` is at most
`mult * r ^ k₀ / (1 - r)`. -/
lemma sum_pow_le {ι : Type*} [Fintype ι] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (g : ι → ℕ)
    (k₀ mult : ℕ) (hg : ∀ i, k₀ ≤ g i)
    (hmult : ∀ k, (univ.filter (fun i => g i = k)).card ≤ mult) :
    ∑ i, r ^ g i ≤ mult * (r ^ k₀ / (1 - r)) := by
  classical
  set N := (univ.image g).sup id + 1 with hN
  have himg : univ.image g ⊆ Ico k₀ N := by
    intro k hk
    obtain ⟨i, _, rfl⟩ := mem_image.1 hk
    rw [mem_Ico]
    refine ⟨hg i, ?_⟩
    have : g i ≤ (univ.image g).sup id := le_sup (f := id) (mem_image_of_mem g (mem_univ i))
    omega
  have hfib : ∑ i, r ^ g i = ∑ k ∈ univ.image g,
      ∑ i ∈ univ.filter (fun i => g i = k), r ^ g i :=
    (sum_fiberwise_of_maps_to (fun i _ => mem_image_of_mem g (mem_univ i)) _).symm
  rw [hfib]
  calc ∑ k ∈ univ.image g, ∑ i ∈ univ.filter (fun i => g i = k), r ^ g i
      ≤ ∑ k ∈ univ.image g, (mult : ℝ) * r ^ k := by
        apply sum_le_sum; intro k _
        have : ∑ i ∈ univ.filter (fun i => g i = k), r ^ g i =
            (univ.filter (fun i => g i = k)).card * r ^ k := by
          rw [sum_congr rfl (fun i hi => by rw [(mem_filter.1 hi).2]), sum_const, nsmul_eq_mul]
        rw [this]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmult k) (by positivity)
    _ ≤ ∑ k ∈ Ico k₀ N, (mult : ℝ) * r ^ k :=
        sum_le_sum_of_subset_of_nonneg himg (fun k _ _ => by positivity)
    _ = mult * ∑ k ∈ Ico k₀ N, r ^ k := by rw [mul_sum]
    _ ≤ mult * (r ^ k₀ / (1 - r)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hr0 hr1) (by positivity)

end

end Thinning

end GrekosTypicalOrder
