import Mathlib.Combinatorics.Additive.Corner.Roth
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Matijasevick's odd-target conjecture (Erdős problem 361, Conjecture 9.4)

**Conditional formalization.** Every statement for `0 < c < 1` takes the hypothesis
`hF : FreimanSparseLemma` (Freiman's `3k - 3` lemma, sparse case), which is not proved here;
the theorem names carry the suffix `_of_freimanSparse` to say so. Only `F_self_of_odd`
(the case `c = 1`) is unconditional.

Assuming that hypothesis: for fixed `0 < c < 1` and all sufficiently large odd `t`, the
even numbers in `{1, …, ⌊ct⌋}` form the unique largest set of distinct positive integers up to `⌊ct⌋`
with no subset summing to `t`; hence `F(⌊ct⌋, t) = ⌊⌊ct⌋/2⌋`. At `c = 1` the size formula
holds for every odd `t` (`F_self_of_odd`, unconditional).

The proof follows the `q = 2` case of `results/erdos-361/PROOF.md`:
* popular midpoints and Roth's theorem (`roth_3ap_theorem_nat`, from Mathlib) control the
  elements that cannot be used repeatedly (`greedy`, `card_unpopular_le`);
* midpoint replacement turns sums with repetition into subset sums (`replacement`);
* an additive core (`core`) shows that a set of popular elements containing an odd number
  represents `t`.  Here, in place of Lev's interval theorem used in the written proof, we use
  Freiman's lemma `|A + A| ≥ 3|A| - 3` (sparse case), which is **not** in Mathlib and enters
  as the explicit hypothesis `FreimanSparseLemma`; the dense case is proved
  (`card_add_dense`);
* complementary pairs of nearly all even numbers then exclude every odd element (`rep`).
-/
open Finset Pointwise

namespace Erdos361OddTarget


/-- `A` has no subset (with distinct elements) whose sum is `t`. -/
def AvoidsSum (t : ℕ) (A : Finset ℕ) : Prop := ∀ B ⊆ A, ∑ b ∈ B, b ≠ t

open Classical in
/-- `F N t`: the largest size of a set `A ⊆ {1, …, N}` none of whose subsets sums to `t`. -/
noncomputable def F (N t : ℕ) : ℕ :=
  ((Icc 1 N).powerset.filter (fun A => AvoidsSum t A)).sup card

lemma card_le_F {N t : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (hav : AvoidsSum t A) :
    A.card ≤ F N t := by
  classical
  unfold F
  exact le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hA, hav⟩)

lemma F_le {N t k : ℕ} (h : ∀ A : Finset ℕ, A ⊆ Icc 1 N → AvoidsSum t A → A.card ≤ k) :
    F N t ≤ k := by
  classical
  unfold F
  refine Finset.sup_le (fun A hA => ?_)
  rw [mem_filter, mem_powerset] at hA
  exact h A hA.1 hA.2

/-- The even numbers in `{1, …, N}`. -/
def evens (N : ℕ) : Finset ℕ := (Icc 1 N).filter Even

lemma evens_eq_image (N : ℕ) : evens N = (Icc 1 (N / 2)).image (fun j => 2 * j) := by
  ext x
  simp only [evens, mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
    exact ⟨j, ⟨by omega, by omega⟩, by ring⟩
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩

lemma card_evens (N : ℕ) : (evens N).card = N / 2 := by
  rw [evens_eq_image, card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Icc]
  omega

lemma evens_subset (N : ℕ) : evens N ⊆ Icc 1 N := filter_subset _ _

lemma avoids_evens {t : ℕ} (ht : Odd t) (N : ℕ) : AvoidsSum t (evens N) := by
  intro B hB hsum
  have : Even (∑ b ∈ B, b) := Finset.even_sum _ (fun b hb => (mem_filter.1 (hB hb)).2)
  rw [hsum] at this
  exact (Nat.not_even_iff_odd.2 ht) this

/-- **The complementary-pair bound at `c = 1`** (known): for odd `t`, `F(t, t) = ⌊t/2⌋`. -/
theorem F_self_of_odd {t : ℕ} (ht : Odd t) : F t t = t / 2 := by
  apply le_antisymm
  · apply F_le
    intro A hA hav
    have htA : t ∉ A := fun h => hav {t} (singleton_subset_iff.2 h) (by simp)
    refine (card_le_card_of_injOn (t := Icc 1 (t / 2)) (fun a => min a (t - a)) ?_ ?_).trans
      (by rw [Nat.card_Icc]; omega)
    · intro a ha
      have := hA ha
      simp only [mem_coe, mem_Icc] at this ⊢
      have hat : a ≠ t := fun h => htA (h ▸ ha)
      obtain ⟨k, rfl⟩ := ht
      constructor <;> omega
    · intro a ha b hb hab
      simp only [mem_coe] at ha hb
      simp only at hab
      by_contra hne
      have hA' := hA ha; have hB' := hA hb
      simp only [mem_Icc] at hA' hB'
      have hab' : a + b = t := by
        have hat : a ≠ t := fun h => htA (h ▸ ha)
        have hbt : b ≠ t := fun h => htA (h ▸ hb)
        omega
      exact hav {a, b} (by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact ha
        · exact hb) (by rw [sum_pair hne]; exact hab')
  · have := card_le_F (evens_subset t) (avoids_evens ht t)
    rwa [card_evens] at this



/-- Pigeonhole for complementary pairs: two subsets of `range n` with total size
exceeding `n` intersect. -/
lemma exists_mem_inter_of_card {S T : Finset ℕ} {n : ℕ} (hS : S ⊆ range n) (hT : T ⊆ range n)
    (h : n < S.card + T.card) : ∃ z, z ∈ S ∧ z ∈ T := by
  by_contra hne
  push Not at hne
  have hdis : Disjoint S T := Finset.disjoint_left.2 (fun a ha hb => hne a ha hb)
  have := card_le_card (union_subset hS hT)
  rw [card_union_of_disjoint hdis, card_range] at this
  omega

/-- **Dense doubling lemma.** If `X ⊆ [0, M]` contains `0` and `M` and more than half of the
residues modulo `M`, then `|X + X| ≥ |X| + M`. -/
lemma card_add_dense (X : Finset ℕ) (M : ℕ) (hX : ∀ x ∈ X, x ≤ M) (h0 : 0 ∈ X) (hM : M ∈ X)
    (hd : M + 2 < 2 * X.card) : X.card + M ≤ (X + X).card := by
  classical
  set X' := X.filter (· < M) with hX'
  have hXcard : X'.card + 1 = X.card := by
    have : X = insert M X' := by
      ext x; simp only [hX', mem_insert, mem_filter]
      constructor
      · intro hx; rcases lt_or_eq_of_le (hX x hx) with h | h
        · exact Or.inr ⟨hx, h⟩
        · exact Or.inl h
      · rintro (h | h)
        · exact h ▸ hM
        · exact h.1
    rw [this, card_insert_of_notMem (by simp [hX'])]
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · exfalso
      have : X ⊆ {0} := fun x hx => by have := hX x hx; simp; omega
      have := card_le_card this; rw [card_singleton] at this; omega
    · exact h
  have hX'r : X' ⊆ range M := fun x hx => by simp [hX'] at hx; simp; exact hx.2
  -- every residue is hit
  have hres : ∀ r < M, r ∈ X + X ∨ r + M ∈ X + X := by
    intro r hr
    let f : ℕ → ℕ := fun x => if x ≤ r then r - x else r + M - x
    have hfinj : Set.InjOn f X' := by
      intro x hx y hy hxy
      simp only [hX', coe_filter, Set.mem_ofPred_eq] at hx hy
      simp only [f] at hxy
      split_ifs at hxy <;> omega
    have himg : X'.image f ⊆ range M := by
      intro z hz
      simp only [mem_image] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      simp [hX'] at hx
      simp only [mem_range, f]; split_ifs <;> omega
    have hcard : (X'.image f).card = X'.card := card_image_of_injOn hfinj
    obtain ⟨z, hz1, hz2⟩ := exists_mem_inter_of_card hX'r himg (by omega)
    simp only [mem_image] at hz2
    obtain ⟨x, hx, hxz⟩ := hz2
    have hxX : x ∈ X := (mem_filter.1 hx).1
    have hzX : z ∈ X := (mem_filter.1 hz1).1
    have hxM : x < M := (mem_filter.1 hx).2
    simp only [f] at hxz
    by_cases hxr : x ≤ r
    · left; simp only [hxr, ↓reduceIte] at hxz
      exact mem_add.2 ⟨x, hxX, z, hzX, by omega⟩
    · right; simp only [hxr, ↓reduceIte] at hxz
      exact mem_add.2 ⟨x, hxX, z, hzX, by omega⟩
  set P := (range M).filter (· ∈ X + X)
  set Q := (range M).filter (fun r => r + M ∈ X + X)
  have hPQ : P ∪ Q = range M := by
    ext r; simp only [P, Q, mem_union, mem_filter, mem_range]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hr; rcases hres r hr with h | h
      · exact Or.inl ⟨hr, h⟩
      · exact Or.inr ⟨hr, h⟩
  have hX'PQ : X' ⊆ P ∩ Q := by
    intro x hx
    have hxX : x ∈ X := (mem_filter.1 hx).1
    have hxM : x < M := (mem_filter.1 hx).2
    simp only [P, Q, mem_inter, mem_filter, mem_range]
    exact ⟨⟨hxM, mem_add.2 ⟨x, hxX, 0, h0, by simp⟩⟩,
      ⟨hxM, mem_add.2 ⟨x, hxX, M, hM, rfl⟩⟩⟩
  have h1 : M + X'.card ≤ P.card + Q.card := by
    have := card_union_add_card_inter P Q
    rw [hPQ, card_range] at this
    have := card_le_card hX'PQ
    omega
  -- assemble disjoint pieces inside `X + X`
  have hsub : P ∪ (Q.image (· + M) ∪ {2 * M}) ⊆ X + X := by
    intro y hy
    simp only [mem_union, mem_image, mem_singleton] at hy
    rcases hy with hy | ⟨r, hr, rfl⟩ | rfl
    · exact (mem_filter.1 hy).2
    · exact (mem_filter.1 hr).2
    · exact mem_add.2 ⟨M, hM, M, hM, (two_mul M).symm⟩
  have hd1 : Disjoint (Q.image (· + M)) {2 * M} := by
    rw [disjoint_singleton_right]; simp only [mem_image, not_exists, not_and]
    intro r hr; have := (mem_filter.1 hr).1; rw [mem_range] at this; omega
  have hd2 : Disjoint P (Q.image (· + M) ∪ {2 * M}) := by
    rw [disjoint_union_right]; constructor
    · rw [disjoint_left]; intro a ha hb
      simp only [mem_image] at hb; obtain ⟨r, _, rfl⟩ := hb
      have := (mem_filter.1 ha).1; rw [mem_range] at this; omega
    · rw [disjoint_singleton_right]; intro ha
      have := (mem_filter.1 ha).1; rw [mem_range] at this; omega
  have := card_le_card hsub
  rw [card_union_of_disjoint hd2, card_union_of_disjoint hd1,
    card_image_of_injective _ (add_left_injective M), card_singleton] at this
  omega


lemma mem_add_le {X : Finset ℕ} {M : ℕ} (hX : ∀ x ∈ X, x ≤ M) : ∀ y ∈ X + X, y ≤ 2 * M := by
  intro y hy
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.1 hy
  have := hX a ha; have := hX b hb; omega

lemma two_pow_nsmul_succ (X : Finset ℕ) (J : ℕ) : 2 ^ (J + 1) • X = 2 ^ J • X + 2 ^ J • X := by
  rw [pow_succ, mul_two, add_nsmul]

/-- Iterated dense doubling: the number of missing elements does not grow. -/
lemma dense_iter (X : Finset ℕ) (M : ℕ) (hX : ∀ x ∈ X, x ≤ M) (h0 : 0 ∈ X) (hM : M ∈ X)
    (hd : M + 2 < 2 * X.card) : ∀ J : ℕ,
    (∀ y ∈ 2 ^ J • X, y ≤ 2 ^ J * M) ∧ 0 ∈ 2 ^ J • X ∧ 2 ^ J * M ∈ 2 ^ J • X ∧
      2 ^ J * M + 2 < 2 * (2 ^ J • X).card ∧ X.card + 2 ^ J * M ≤ (2 ^ J • X).card + M := by
  intro J
  induction J with
  | zero => simp only [pow_zero, one_nsmul, one_mul]; exact ⟨hX, h0, hM, hd, le_refl _⟩
  | succ J ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    rw [two_pow_nsmul_succ]
    have hc := card_add_dense _ _ h1 h2 h3 h4
    refine ⟨?_, mem_add.2 ⟨0, h2, 0, h2, rfl⟩, mem_add.2 ⟨_, h3, _, h3, by ring⟩, ?_, ?_⟩
    · intro y hy; have := mem_add_le h1 y hy; rw [pow_succ]; linarith
    · have e : 2 ^ (J + 1) * M = 2 * (2 ^ J * M) := by ring
      rw [e]; omega
    · have e : 2 ^ (J + 1) * M = 2 * (2 ^ J * M) := by ring
      rw [e]; omega

/-- Final pigeonhole step. -/
lemma mem_add_of_few_missing (Y : Finset ℕ) (M t μ : ℕ) (hY : ∀ y ∈ Y, y ≤ M) (htM : t ≤ M)
    (hμ : M + 1 ≤ Y.card + μ) (ht : 2 * μ ≤ t) : t ∈ Y + Y := by
  classical
  set Y1 := Y.filter (· ≤ t)
  have hY1 : t + 1 ≤ Y1.card + μ := by
    have hsplit : Y1.card + (Y.filter (fun y => ¬ y ≤ t)).card = Y.card :=
      card_filter_add_card_filter_not _
    have hneg : (Y.filter (fun y => ¬ y ≤ t)).card ≤ M - t := by
      have : Y.filter (fun y => ¬ y ≤ t) ⊆ Ioc t M := by
        intro y hy; simp only [mem_filter] at hy; simp only [mem_Ioc]; exact ⟨by omega, hY y hy.1⟩
      have h3 := card_le_card this; rw [Nat.card_Ioc] at h3; exact h3
    omega
  have hr1 : Y1 ⊆ range (t + 1) := by
    intro y hy; simp only [Y1, mem_filter] at hy; simp only [mem_range]; omega
  have hinj : Set.InjOn (fun y => t - y) Y1 := by
    intro a ha b hb hab
    simp only [Y1, coe_filter, Set.mem_ofPred_eq] at ha hb
    simp only at hab; omega
  have hr2 : Y1.image (fun y => t - y) ⊆ range (t + 1) := by
    intro y hy; simp only [mem_image] at hy; obtain ⟨a, _, rfl⟩ := hy; simp only [mem_range]; omega
  have hc2 := card_image_of_injOn hinj
  obtain ⟨z, hz1, hz2⟩ := exists_mem_inter_of_card hr1 hr2 (by omega)
  simp only [mem_image] at hz2
  obtain ⟨a, ha, hza⟩ := hz2
  simp only [Y1, mem_filter] at ha hz1
  exact mem_add.2 ⟨a, ha.1, z, hz1.1, by omega⟩

lemma nsmul_mono_of_zero_mem {B : Finset ℕ} (h0 : 0 ∈ B) {a b : ℕ} (hab : a ≤ b) :
    a • B ⊆ b • B := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [add_nsmul]
  intro x hx
  refine mem_add.2 ⟨x, hx, 0, ?_, add_zero x⟩
  clear hx hab
  induction k with
  | zero => rw [zero_nsmul]; exact zero_mem_zero
  | succ k ih => rw [succ_nsmul]; exact mem_add.2 ⟨0, ih, 0, h0, rfl⟩


/-- **Freiman's lemma, sparse case** (Freiman 1959): if `A ⊆ [0, l]` contains `0` and `l`, the
elements of `A` have no common divisor other than `1`, and `l ≥ 2|A| - 2`, then
`|A + A| ≥ 3|A| - 3`. This published theorem is not in Mathlib and is not proved in this
file; it is used as an explicit hypothesis. -/
def FreimanSparseLemma : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 0 ∈ A → l ∈ A → (∀ a ∈ A, a ≤ l) →
    (∀ d : ℕ, (∀ a ∈ A, d ∣ a) → d = 1) → 2 * A.card ≤ l + 2 → 3 * A.card ≤ (A + A).card + 3

lemma card_le_of_bound {X : Finset ℕ} {M : ℕ} (hX : ∀ x ∈ X, x ≤ M) : X.card ≤ M + 1 := by
  have : X ⊆ range (M + 1) := fun x hx => mem_range.2 (Nat.lt_succ_of_le (hX x hx))
  simpa using card_le_card this

/-- **Additive core.** A set `B ⊆ [0, L]` with `0, L ∈ B`, no common divisor, and
more than about a third of `[0, L]`, has every `t` in a suitable range among its
`2^(J+2)`-fold sums. -/
lemma core (hF : FreimanSparseLemma) (B : Finset ℕ) (L J t : ℕ) (h0 : 0 ∈ B) (hL : L ∈ B)
    (hB : ∀ b ∈ B, b ≤ L) (hg : ∀ d : ℕ, (∀ b ∈ B, d ∣ b) → d = 1) (h3 : L + 5 < 3 * B.card)
    (ht1 : t ≤ 2 ^ J * L) (ht2 : 2 * (L + 1) ≤ t + 2 * B.card)
    (ht3 : 2 * (2 * L + 4) ≤ t + 6 * B.card) : t ∈ 2 ^ (J + 2) • B := by
  have hBc := card_le_of_bound hB
  by_cases hden : L + 2 < 2 * B.card
  · obtain ⟨h1, -, -, -, h5⟩ := dense_iter B L hB h0 hL hden J
    have hmem := mem_add_of_few_missing (2 ^ J • B) (2 ^ J * L) t (L + 1 - B.card) h1 ht1
      (by omega) (by omega)
    rw [← two_pow_nsmul_succ] at hmem
    exact nsmul_mono_of_zero_mem h0 (Nat.pow_le_pow_right (by norm_num) (by omega)) hmem
  · push Not at hden
    have hFr := hF B L h0 hL hB hg hden
    have hX : ∀ x ∈ B + B, x ≤ 2 * L := mem_add_le hB
    have hXc := card_le_of_bound hX
    obtain ⟨h1, -, -, -, h5⟩ := dense_iter (B + B) (2 * L) hX (mem_add.2 ⟨0, h0, 0, h0, rfl⟩)
      (mem_add.2 ⟨L, hL, L, hL, (two_mul L).symm⟩) (by omega) J
    have ht1' : t ≤ 2 ^ J * (2 * L) := by nlinarith
    have hmem := mem_add_of_few_missing (2 ^ J • (B + B)) (2 ^ J * (2 * L)) t
      (2 * L + 1 - (B + B).card) h1 ht1' (by omega) (by omega)
    rw [← two_pow_nsmul_succ, ← two_nsmul, ← mul_nsmul] at hmem
    have e : 2 * 2 ^ (J + 1) = 2 ^ (J + 2) := by ring
    rwa [e] at hmem



/-- Membership in an iterated sumset gives a multiset of summands. -/
lemma exists_multiset_of_mem_nsmul (B : Finset ℕ) : ∀ (n x : ℕ), x ∈ n • B →
    ∃ M : Multiset ℕ, M.card = n ∧ (∀ y ∈ M, y ∈ B) ∧ M.sum = x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [zero_nsmul, mem_zero] at hx
    exact ⟨0, rfl, by simp, by simp [hx]⟩
  | succ n ih =>
    intro x hx
    rw [succ_nsmul] at hx
    obtain ⟨y, hy, b, hb, rfl⟩ := mem_add.1 hx
    obtain ⟨M, hM1, hM2, hM3⟩ := ih y hy
    refine ⟨b ::ₘ M, by simp [hM1], ?_, by simp [hM3, add_comm]⟩
    intro z hz
    rcases Multiset.mem_cons.1 hz with rfl | hz
    · exact hb
    · exact hM2 z hz

/-- Dropping zero summands. -/
lemma sum_filter_ne_zero' (M : Multiset ℕ) : (M.filter (0 < ·)).sum = M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    by_cases ha : a = 0
    · subst ha; simp [ih]
    · rw [Multiset.filter_cons_of_pos _ (Nat.pos_of_ne_zero ha), Multiset.sum_cons,
        Multiset.sum_cons, ih]

/-- Witnesses `d` with `g - d, g + d ∈ A`. -/
def W (A : Finset ℕ) (g : ℕ) : Finset ℕ := (Icc 1 g).filter (fun d => g - d ∈ A ∧ g + d ∈ A)

/-- Elements of `A` that are midpoints of at least `h` pairs of distinct elements of `A`. -/
def popular (A : Finset ℕ) (h : ℕ) : Finset ℕ := A.filter (fun g => h ≤ (W A g).card)

/-- **Midpoint replacement.** A sum of at most `h` elements of `A`, where every repeated
summand is popular, is a sum of distinct elements of `A`. -/
lemma replacement (A : Finset ℕ) (h : ℕ) : ∀ n : ℕ, ∀ M : Multiset ℕ,
    M.card - M.toFinset.card = n → (∀ x ∈ M, x ∈ A) →
    (∀ x ∈ M, 2 ≤ M.count x → x ∈ popular A h) → M.card ≤ h →
    ∃ S ⊆ A, ∑ x ∈ S, x = M.sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M hn hA hpop hcard
  by_cases hnd : M.Nodup
  · refine ⟨M.toFinset, fun x hx => hA x (Multiset.mem_toFinset.1 hx), ?_⟩
    show M.toFinset.sum id = M.sum
    rw [← Finset.sum_val, Multiset.toFinset_val, hnd.dedup]
  · rw [Multiset.nodup_iff_count_le_one] at hnd
    push Not at hnd
    obtain ⟨g, hg⟩ := hnd
    have hgM : g ∈ M := Multiset.count_pos.1 (by omega)
    have hgpop := hpop g hgM hg
    simp only [popular, mem_filter] at hgpop
    set V := M.toFinset with hV
    have hVlt : V.card < M.card := by
      have hle := Multiset.toFinset_card_le M
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact h1
      · exfalso
        have hnd' : M.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.1 h1
        rw [Multiset.nodup_iff_count_le_one] at hnd'; have := hnd' g; omega
    -- choose a fresh pair centred at `g`
    set Bd := (W A g).filter (fun d => g - d ∈ V ∨ g + d ∈ V)
    have hBd : Bd.card ≤ V.card := by
      refine card_le_card_of_injOn (fun d => if g - d ∈ V then g - d else g + d) ?_ ?_
      · intro d hd
        simp only [Bd, coe_filter, Set.mem_ofPred_eq] at hd
        simp only [mem_coe]
        split_ifs with h1
        · exact h1
        · exact hd.2.resolve_left h1
      · intro d1 hd1 d2 hd2 heq
        simp only [Bd, W, coe_filter, mem_filter, mem_Icc, Set.mem_ofPred_eq] at hd1 hd2
        simp only at heq
        split_ifs at heq <;> omega
    obtain ⟨d, hdW, hdBd⟩ : ∃ d ∈ W A g, d ∉ Bd := by
      by_contra hc; push Not at hc
      have := card_le_card (show W A g ⊆ Bd from hc); omega
    have hdW' := hdW
    simp only [W, mem_filter, mem_Icc] at hdW'
    obtain ⟨⟨hd1, hdg⟩, hgdA, hgdA'⟩ := hdW'
    have hfresh : g - d ∉ V ∧ g + d ∉ V := by
      simp only [Bd, mem_filter, not_and, not_or] at hdBd; exact hdBd hdW
    have hgM' : g ∈ M.erase g := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
    set R := (M.erase g).erase g with hR
    have hRle : R ≤ M := le_trans (Multiset.erase_le _ _) (Multiset.erase_le _ _)
    set M' := (g - d) ::ₘ (g + d) ::ₘ R with hM'
    have hcardR : R.card + 2 = M.card := by
      rw [hR, Multiset.card_erase_of_mem hgM', Multiset.card_erase_of_mem hgM]
      have : 0 < M.card := Multiset.card_pos_iff_exists_mem.2 ⟨g, hgM⟩
      have : (M.card.pred).pred + 2 = M.card := by
        have h2 : 2 ≤ M.card := by
          have := Multiset.card_le_card (Multiset.le_iff_count.2 (fun b => by
            rw [Multiset.count_replicate]; split_ifs with hb
            · subst hb; exact hg
            · exact Nat.zero_le _) : Multiset.replicate 2 g ≤ M)
          simpa using this
        simp only [Nat.pred_eq_sub_one]; omega
      exact this
    have hcard' : M'.card = M.card := by simp [hM']; omega
    have hsum' : M'.sum = M.sum := by
      have e1 := Multiset.sum_erase hgM
      have e2 := Multiset.sum_erase hgM'
      simp only [hM', Multiset.sum_cons]
      rw [← e1, ← e2, ← hR]; omega
    have hnotR1 : g - d ∉ R := fun h => hfresh.1 (Multiset.mem_toFinset.2 (Multiset.mem_of_le hRle h))
    have hnotR2 : g + d ∉ R := fun h => hfresh.2 (Multiset.mem_toFinset.2 (Multiset.mem_of_le hRle h))
    have hVR : V.erase g ⊆ R.toFinset := by
      intro x hx
      rw [mem_erase] at hx
      rw [Multiset.mem_toFinset, hR, Multiset.mem_erase_of_ne hx.1, Multiset.mem_erase_of_ne hx.1]
      exact Multiset.mem_toFinset.1 hx.2
    have hV' : V.card + 1 ≤ M'.toFinset.card := by
      have e : M'.toFinset = insert (g - d) (insert (g + d) R.toFinset) := by
        simp [hM', Multiset.toFinset_cons]
      rw [e, card_insert_of_notMem, card_insert_of_notMem (by simpa using hnotR2)]
      · have := card_le_card hVR
        have := card_erase_of_mem (Multiset.mem_toFinset.2 hgM)
        rw [← hV] at this
        omega
      · simp only [mem_insert, Multiset.mem_toFinset, not_or]; exact ⟨by omega, hnotR1⟩
    have hle' := Multiset.toFinset_card_le M'
    obtain ⟨S, hS, hSsum⟩ := ih (M'.card - M'.toFinset.card) (by omega) M' rfl
      (by
        intro x hx
        simp only [hM', Multiset.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact hgdA
        · exact hgdA'
        · exact hA x (Multiset.mem_of_le hRle hx))
      (by
        intro x hx hx2
        have hcR : Multiset.count x R ≤ Multiset.count x M := Multiset.count_le_of_le x hRle
        simp only [hM', Multiset.count_cons] at hx2
        by_cases h1 : x = g - d
        · subst h1
          have : Multiset.count (g - d) R = 0 := Multiset.count_eq_zero.2 hnotR1
          have hne : g - d ≠ g + d := by omega
          simp only [this, hne, ↓reduceIte] at hx2; omega
        · by_cases h2 : x = g + d
          · subst h2
            have : Multiset.count (g + d) R = 0 := Multiset.count_eq_zero.2 hnotR2
            simp only [this, h1, ↓reduceIte] at hx2; omega
          · simp only [h1, h2, ↓reduceIte, add_zero] at hx2
            exact hpop x (Multiset.count_pos.1 (by omega)) (by omega))
      (by omega)
    exact ⟨S, hS, hSsum.trans hsum'⟩


/-- Witnesses relative to a pair of sets. -/
def wit (I U : Finset ℕ) (g : ℕ) : Finset ℕ :=
  (Icc 1 g).filter (fun d => g - d ∈ I ∧ g + d ∈ U)

lemma wit_mono {I U I' U' : Finset ℕ} (hI : I ⊆ I') (hU : U ⊆ U') (g : ℕ) :
    wit I U g ⊆ wit I' U' g := by
  intro d hd
  simp only [wit, mem_filter] at hd ⊢
  exact ⟨hd.1, hI hd.2.1, hU hd.2.2⟩

/-- **Greedy 3AP-free subset.** Every finite `U ⊆ ℕ` has a 3AP-free subset `I` whose size,
together with the number of progressions `(g - d, g, g + d)` with `g - d, g ∈ I` and
`g + d ∈ U`, is at least `|U|`. -/
lemma greedy (U : Finset ℕ) : ∃ I ⊆ U, ThreeAPFree (I : Set ℕ) ∧
    U.card ≤ I.card + ∑ g ∈ I, (wit I U g).card := by
  induction U using Finset.induction_on_max with
  | empty => exact ⟨∅, empty_subset _, by simp [ThreeAPFree], by simp⟩
  | insert u U hlt ih =>
    obtain ⟨I, hIU, hfree, hcard⟩ := ih
    have huU : u ∉ U := fun h => lt_irrefl u (hlt u h)
    have huI : u ∉ I := fun h => huU (hIU h)
    by_cases hf : ThreeAPFree ((insert u I : Finset ℕ) : Set ℕ)
    · refine ⟨insert u I, insert_subset_insert u hIU, hf, ?_⟩
      rw [card_insert_of_notMem huU, card_insert_of_notMem huI]
      have h1 : ∑ g ∈ I, (wit I U g).card ≤ ∑ g ∈ I, (wit (insert u I) (insert u U) g).card :=
        sum_le_sum (fun g _ => card_le_card (wit_mono (subset_insert u I) (subset_insert u U) g))
      have h2 : ∑ g ∈ I, (wit (insert u I) (insert u U) g).card ≤
          ∑ g ∈ insert u I, (wit (insert u I) (insert u U) g).card :=
        sum_le_sum_of_subset (subset_insert u I)
      omega
    · refine ⟨I, (hIU.trans (subset_insert u U)), hfree, ?_⟩
      -- extract a progression through `u`
      simp only [ThreeAPFree, coe_insert, Set.mem_insert_iff, mem_coe] at hf
      push Not at hf
      obtain ⟨a, ha, b, hb, c, hc, habc, hab⟩ := hf
      have hIlt : ∀ x ∈ I, x < u := fun x hx => hlt x (hIU hx)
      obtain ⟨g, hgI, d, hd1, hdg, hgdI, hgdu⟩ : ∃ g ∈ I, ∃ d, 1 ≤ d ∧ d ≤ g ∧ g - d ∈ I ∧ g + d = u := by
        rcases hb with rfl | hb
        · exfalso
          rcases ha with rfl | ha
          · exact hab rfl
          · have := hIlt a ha
            rcases hc with rfl | hc
            · omega
            · have := hIlt c hc; omega
        · have hbu := hIlt b hb
          rcases ha with rfl | ha
          · rcases hc with rfl | hc
            · omega
            · exact ⟨b, hb, a - b, by omega, by omega, by rwa [show b - (a - b) = c by omega], by omega⟩
          · rcases hc with rfl | hc
            · have := hIlt a ha
              exact ⟨b, hb, c - b, by omega, by omega, by rwa [show b - (c - b) = a by omega], by omega⟩
            · exact absurd (hfree ha hb hc habc) hab
      have hlt' : ∑ g ∈ I, (wit I U g).card < ∑ g ∈ I, (wit I (insert u U) g).card := by
        apply sum_lt_sum
        · intro g' _; exact card_le_card (wit_mono (subset_refl I) (subset_insert u U) g')
        · refine ⟨g, hgI, card_lt_card ?_⟩
          refine Finset.ssubset_iff_subset_ne.2 ⟨wit_mono (subset_refl I) (subset_insert u U) g, ?_⟩
          intro heq
          have hdmem : d ∈ wit I (insert u U) g := by
            simp only [wit, mem_filter, mem_Icc, mem_insert]; exact ⟨⟨hd1, hdg⟩, hgdI, Or.inl hgdu⟩
          rw [← heq] at hdmem
          simp only [wit, mem_filter] at hdmem
          exact huU (hgdu ▸ hdmem.2.2)
      rw [card_insert_of_notMem huU]
      omega

/-- The unpopular part of `A` is at most `h` times a 3AP-free subset. -/
lemma card_unpopular_le (A : Finset ℕ) (h : ℕ) : ∃ I ⊆ A \ popular A h,
    ThreeAPFree (I : Set ℕ) ∧ (A \ popular A h).card ≤ h * I.card := by
  obtain ⟨I, hIU, hfree, hcard⟩ := greedy (A \ popular A h)
  refine ⟨I, hIU, hfree, ?_⟩
  have hb : ∀ g ∈ I, (wit I (A \ popular A h) g).card + 1 ≤ h := by
    intro g hg
    have hgU := hIU hg
    rw [mem_sdiff] at hgU
    have h1 : wit I (A \ popular A h) g ⊆ W A g := by
      intro d hd
      simp only [wit, W, mem_filter, mem_sdiff] at hd ⊢
      exact ⟨hd.1, (hIU hd.2.1 |> mem_sdiff.1).1, hd.2.2.1⟩
    have h2 : ¬ h ≤ (W A g).card := fun hh => hgU.2 (mem_filter.2 ⟨hgU.1, hh⟩)
    have := card_le_card h1
    omega
  have : ∑ g ∈ I, (wit I (A \ popular A h) g).card + I.card ≤ h * I.card := by
    calc ∑ g ∈ I, (wit I (A \ popular A h) g).card + I.card
        = ∑ g ∈ I, ((wit I (A \ popular A h) g).card + 1) := by rw [sum_add_distrib]; simp
      _ ≤ ∑ g ∈ I, h := sum_le_sum hb
      _ = h * I.card := by rw [sum_const, smul_eq_mul, mul_comm]
  omega



/-- A window of `[1, P]` longer than the number of bad positions meets `C \ F`. -/
lemma exists_in_window (C F : Finset ℕ) (P η a b : ℕ) (hC : C ⊆ Icc 1 P)
    (hmiss : P ≤ C.card + η) (ha : 1 ≤ a) (hb : b ≤ P) (hlen : η + F.card < b + 1 - a) :
    ∃ y ∈ C \ F, a ≤ y ∧ y ≤ b := by
  by_contra hne
  push Not at hne
  have hsub : Icc a b ⊆ (Icc 1 P \ C) ∪ F := by
    intro y hy
    rw [mem_Icc] at hy
    rw [mem_union, mem_sdiff, mem_Icc]
    by_cases hyC : y ∈ C
    · by_cases hyF : y ∈ F
      · exact Or.inr hyF
      · exact absurd hy.2 (not_le.2 (hne y (mem_sdiff.2 ⟨hyC, hyF⟩) hy.1))
    · exact Or.inl ⟨⟨by omega, by omega⟩, hyC⟩
  have h1 := card_le_card hsub
  have h2 := card_union_le (Icc 1 P \ C) F
  have h3 : (Icc 1 P \ C).card = P - C.card := by
    rw [card_sdiff_of_subset hC, Nat.card_Icc]; omega
  rw [Nat.card_Icc] at h1
  omega

/-- Complementary pairs: a target `w ≤ P` well above the number of bad positions is a sum
of two distinct elements of `C \ F`. -/
lemma exists_pair (C F : Finset ℕ) (P η w : ℕ) (hC : C ⊆ Icc 1 P) (hmiss : P ≤ C.card + η)
    (hw : 2 * (η + F.card) + 3 ≤ w) (hwP : w ≤ P) :
    ∃ u, 1 ≤ u ∧ 2 * u < w ∧ u ∈ C \ F ∧ w - u ∈ C \ F := by
  classical
  by_contra hne
  push Not at hne
  set Bad := (Icc 1 P \ C) ∪ F
  have hBad : Bad.card ≤ η + F.card := by
    have h2 : Bad.card ≤ (Icc 1 P \ C).card + F.card := card_union_le _ _
    have h3 : (Icc 1 P \ C).card = P - C.card := by
      rw [card_sdiff_of_subset hC, Nat.card_Icc]; omega
    omega
  have hmaps : Set.MapsTo (fun u => if u ∈ Bad then u else w - u) (Icc 1 ((w - 1) / 2) : Set ℕ)
      (Bad : Set ℕ) := by
    intro u hu
    simp only [coe_Icc, Set.mem_Icc] at hu
    simp only [mem_coe]
    split_ifs with h1
    · exact h1
    · have hu2 : 2 * u < w := by omega
      by_cases hc : u ∈ C \ F
      · have := hne u hu.1 hu2 hc
        simp only [Bad, mem_union, mem_sdiff, mem_Icc]
        by_cases hF : w - u ∈ F
        · exact Or.inr hF
        · exact Or.inl ⟨⟨by omega, by omega⟩, fun hC' => this (mem_sdiff.2 ⟨hC', hF⟩)⟩
      · exfalso; apply h1
        simp only [Bad, mem_union, mem_sdiff, mem_Icc]
        rw [mem_sdiff] at hc
        by_cases hF : u ∈ F
        · exact Or.inr hF
        · exact Or.inl ⟨⟨hu.1, by omega⟩, fun hC' => hc ⟨hC', hF⟩⟩
  have hinj : Set.InjOn (fun u => if u ∈ Bad then u else w - u) (Icc 1 ((w - 1) / 2) : Set ℕ) := by
    intro u1 hu1 u2 hu2 heq
    simp only [coe_Icc, Set.mem_Icc] at hu1 hu2
    simp only at heq
    split_ifs at heq <;> omega
  have := card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Icc] at this
  omega

/-- **Representation by distinct elements of a nearly complete set.** -/
lemma rep (C : Finset ℕ) (P η φ : ℕ) (hC : C ⊆ Icc 1 P) (hmiss : P ≤ C.card + η)
    (hP : 3 * (η + φ) + 3 ≤ P) : ∀ k w (F : Finset ℕ), 2 * (η + φ) + 3 ≤ w →
    2 * w ≤ (k + 2) * P → F.card + k ≤ φ → ∃ S ⊆ C \ F, ∑ x ∈ S, x = w := by
  have pair : ∀ (F : Finset ℕ) (w : ℕ), F.card ≤ φ → 2 * (η + φ) + 3 ≤ w → w ≤ P →
      ∃ S ⊆ C \ F, ∑ x ∈ S, x = w := by
    intro F w hF hw hwP
    obtain ⟨u, hu1, hu2, huC, hwuC⟩ := exists_pair C F P η w hC hmiss (by omega) hwP
    refine ⟨{u, w - u}, ?_, ?_⟩
    · intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huC
      · exact hwuC
    · rw [sum_pair (by omega)]; omega
  intro k
  induction k with
  | zero =>
    intro w F hw hwP hF
    exact pair F w (by omega) hw (by omega)
  | succ k ih =>
    intro w F hw hwP hF
    by_cases h1 : w ≤ P
    · exact pair F w (by omega) hw h1
    by_cases h2 : w < P + (2 * (η + φ) + 3)
    · obtain ⟨y, hy, hy1, hy2⟩ := exists_in_window C F P η (w - P) (w - (2 * (η + φ) + 3)) hC
        hmiss (by omega) (by omega) (by omega)
      obtain ⟨S, hS, hSsum⟩ := pair (insert y F) (w - y)
        (by have := card_insert_le y F; omega) (by omega) (by omega)
      have hyS : y ∉ S := fun h => (mem_sdiff.1 (hS h)).2 (mem_insert_self y F)
      refine ⟨insert y S, ?_, ?_⟩
      · rw [insert_subset_iff]
        exact ⟨hy, fun x hx => by
          have := mem_sdiff.1 (hS hx)
          exact mem_sdiff.2 ⟨this.1, fun h => this.2 (mem_insert_of_mem h)⟩⟩
      · rw [sum_insert hyS, hSsum]
        have := mem_sdiff.1 hy; omega
    · obtain ⟨y, hy, hy1, hy2⟩ := exists_in_window C F P η ((P + 1) / 2) P hC
        hmiss (by omega) le_rfl (by omega)
      obtain ⟨S, hS, hSsum⟩ := ih (w - y) (insert y F) (by omega)
        (by have e : (k + 1 + 2) * P = (k + 2) * P + P := by ring
            rw [e] at hwP; omega) (by have := card_insert_le y F; omega)
      have hyS : y ∉ S := fun h => (mem_sdiff.1 (hS h)).2 (mem_insert_self y F)
      refine ⟨insert y S, ?_, ?_⟩
      · rw [insert_subset_iff]
        exact ⟨hy, fun x hx => by
          have := mem_sdiff.1 (hS hx)
          exact mem_sdiff.2 ⟨this.1, fun h => this.2 (mem_insert_of_mem h)⟩⟩
      · rw [sum_insert hyS, hSsum]; omega


/-! ## The finite core of the odd-target theorem -/

lemma le_sub_of_mul {Q N t a : ℕ} (hQ : 1 ≤ Q) (hNt : N ≤ t) (ha : t ≤ Q * (t - N))
    (h : Q * a ≤ N) : a ≤ t - N := by
  have : Q * a ≤ Q * (t - N) := by omega
  exact Nat.le_of_mul_le_mul_left this (by omega)

/-- **Finite form of the theorem.** Under explicit finite hypotheses on `N`, `t` and the
size of the unpopular part (which Roth's theorem supplies), every set `A ⊆ [1, N]` with
`|A| ≥ ⌊N/2⌋` avoiding the odd sum `t` is the set of even numbers. -/
lemma eq_evens_of_finite_of_freimanSparse (hF : FreimanSparseLemma) (N t Q Q' J : ℕ)
    (A : Finset ℕ)
    (hQ : 1 ≤ Q) (hJ : 8 * Q' ≤ 2 ^ J) (hNt : N ≤ t) (ha : t ≤ Q * (t - N))
    (hb : t ≤ Q' * (N + 1)) (hN : 200 * Q * (Q' + 1) + 200 ≤ N) (ht : Odd t)
    (hA : A ⊆ Icc 1 N) (hav : AvoidsSum t A) (hcard : N / 2 ≤ A.card)
    (hu : 100 * Q * (A \ popular A (2 ^ (J + 2))).card ≤ N) : A = evens N := by
  classical
  set h := 2 ^ (J + 2) with hh
  set G := popular A h with hG
  set u := (A \ G).card with hu_def
  have hGA : G ⊆ A := filter_subset _ _
  have hAm : u + G.card = A.card := card_sdiff_add_card_eq_card hGA
  have e1 : 100 * Q * u = 100 * (Q * u) := by ring
  have e2 : 200 * Q * (Q' + 1) = 200 * (Q * Q') + 200 * Q := by ring
  have hQu : u ≤ Q * u := Nat.le_mul_of_pos_left u (by omega)
  have hQQ' : Q' ≤ Q * Q' := Nat.le_mul_of_pos_left Q' (by omega)
  have hdiff : 6 * u + 16 * Q' + 10 ≤ t - N := by
    apply le_sub_of_mul hQ hNt ha
    have : Q * (6 * u + 16 * Q' + 10) = 6 * (Q * u) + 16 * (Q * Q') + 10 * Q := by ring
    omega
  have hAN : ∀ x ∈ A, 1 ≤ x ∧ x ≤ N := fun x hx => by simpa using hA hx
  -- Step 1: the popular elements are all even.
  have hGeven : ∀ g ∈ G, Even g := by
    by_contra hodd
    push Not at hodd
    obtain ⟨g0, hg0G, hg0odd⟩ := hodd
    rw [Nat.not_even_iff_odd] at hg0odd
    have hne : G.Nonempty := ⟨g0, hg0G⟩
    set L := G.max' hne with hL
    have hLG : L ∈ G := max'_mem G hne
    have hGL : ∀ g ∈ G, g ≤ L := fun g hg => le_max' G g hg
    have hLN : L ≤ N := (hAN L (hGA hLG)).2
    have hmL : G.card ≤ L := by
      have : G ⊆ Icc 1 L := fun g hg => mem_Icc.2 ⟨(hAN g (hGA hg)).1, hGL g hg⟩
      simpa using card_le_card this
    have h0G : (0 : ℕ) ∉ G := fun h0 => by have := (hAN 0 (hGA h0)).1; omega
    set B := insert 0 G with hB
    have hBcard : B.card = G.card + 1 := card_insert_of_notMem h0G
    have hgcd : ∀ d : ℕ, (∀ b ∈ B, d ∣ b) → d = 1 := by
      intro d hd
      have hdg0 : d ∣ g0 := hd g0 (mem_insert_of_mem hg0G)
      rcases Nat.lt_or_ge d 3 with hd3 | hd3
      · rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
        · have := Nat.eq_zero_of_zero_dvd hdg0; have := (hAN g0 (hGA hg0G)).1; omega
        · rfl
        · exfalso; exact (Nat.not_even_iff_odd.2 hg0odd) (even_iff_two_dvd.2 hdg0)
      · exfalso
        have hcG : G.card ≤ N / d := by
          have hI : (Icc 1 (N / d)).card = N / d := by simp
          refine (card_le_card_of_injOn (t := Icc 1 (N / d)) (fun g => g / d) ?_ ?_).trans
            hI.le
          · intro g hg
            have hdg : d ∣ g := hd g (mem_insert_of_mem hg)
            have := hAN g (hGA hg)
            simp only [coe_Icc, Set.mem_Icc]
            obtain ⟨k, hk⟩ := hdg
            constructor
            · rw [hk, Nat.mul_div_cancel_left _ (by omega)]
              rcases Nat.eq_zero_or_pos k with hk0 | hk0
              · subst hk0; omega
              · exact hk0
            · exact Nat.div_le_div_right this.2
          · intro g1 hg1 g2 hg2 heq
            obtain ⟨k1, hk1⟩ := hd g1 (mem_insert_of_mem hg1)
            obtain ⟨k2, hk2⟩ := hd g2 (mem_insert_of_mem hg2)
            simp only at heq
            rw [hk1, hk2, Nat.mul_div_cancel_left _ (by omega),
              Nat.mul_div_cancel_left _ (by omega)] at heq
            rw [hk1, hk2, heq]
        have : N / d ≤ N / 3 := Nat.div_le_div_left hd3 (by norm_num)
        omega
    have hcore := core hF B L J t (mem_insert_self 0 G) (mem_insert_of_mem hLG)
      (by
        intro b hb
        rcases mem_insert.1 hb with rfl | hb
        · exact Nat.zero_le _
        · exact hGL b hb)
      hgcd (by omega)
      (by
        have h1 : Q' * (N + 1) ≤ Q' * (8 * L) := Nat.mul_le_mul_left _ (by omega)
        have h2 : 8 * Q' * L ≤ 2 ^ J * L := Nat.mul_le_mul_right _ hJ
        have : Q' * (8 * L) = 8 * Q' * L := by ring
        omega)
      (by omega) (by omega)
    obtain ⟨M0, hM0c, hM0B, hM0s⟩ := exists_multiset_of_mem_nsmul B _ t hcore
    set M := M0.filter (0 < ·) with hM
    have hMG : ∀ x ∈ M, x ∈ G := by
      intro x hx
      rw [hM, Multiset.mem_filter] at hx
      rcases mem_insert.1 (hM0B x hx.1) with h0 | hx'
      · omega
      · exact hx'
    have hMc : M.card ≤ h := by
      have := Multiset.card_le_card (Multiset.filter_le (0 < ·) M0)
      rw [← hM, hM0c] at this; exact this
    obtain ⟨S, hSA, hSsum⟩ := replacement A h _ M rfl (fun x hx => hGA (hMG x hx))
      (fun x hx _ => hMG x hx) hMc
    rw [hM, sum_filter_ne_zero', hM0s] at hSsum
    exact hav S hSA hSsum
  -- Step 2: `A` has no odd element.
  have hAeven : ∀ x ∈ A, Even x := by
    by_contra hodd
    push Not at hodd
    obtain ⟨x, hxA, hxodd⟩ := hodd
    rw [Nat.not_even_iff_odd] at hxodd
    set C := (Icc 1 (N / 2)).filter (fun j => 2 * j ∈ A) with hC
    have hCsub : C ⊆ Icc 1 (N / 2) := filter_subset _ _
    have hCm : G.card ≤ C.card := by
      refine card_le_card_of_injOn (fun g => g / 2) ?_ ?_
      · intro g hg
        obtain ⟨k, hk⟩ := hGeven g hg
        have := hAN g (hGA hg)
        simp only [hC, coe_filter, mem_Icc, Set.mem_ofPred_eq]
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have : 2 * (g / 2) = g := by omega
        rw [this]; exact hGA hg
      · intro g1 hg1 g2 hg2 heq
        obtain ⟨k1, hk1⟩ := hGeven g1 hg1
        obtain ⟨k2, hk2⟩ := hGeven g2 hg2
        simp only at heq; omega
    have hQ'2 : 200 * (Q' + 1) ≤ 200 * Q * (Q' + 1) := by
      have : 1 * (Q' + 1) ≤ Q * (Q' + 1) := Nat.mul_le_mul_right _ hQ
      omega
    have hxN := hAN x hxA
    obtain ⟨S, hS, hSsum⟩ := rep C (N / 2) u (4 * Q') hCsub (by omega) (by omega) (4 * Q')
      ((t - x) / 2) ∅ (by omega)
      (by
        have h1 : Q' * (N + 1) ≤ Q' * (4 * (N / 2)) := Nat.mul_le_mul_left _ (by omega)
        have : (4 * Q' + 2) * (N / 2) = Q' * (4 * (N / 2)) + 2 * (N / 2) := by ring
        omega)
      (by simp)
    rw [sdiff_empty] at hS
    have hxim : x ∉ S.image (fun j => 2 * j) := by
      simp only [mem_image, not_exists, not_and]
      intro j _ hj
      exact (Nat.not_even_iff_odd.2 hxodd) ⟨j, by omega⟩
    have hTA : insert x (S.image (fun j => 2 * j)) ⊆ A := by
      rw [insert_subset_iff]
      refine ⟨hxA, fun y hy => ?_⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hy
      exact (mem_filter.1 (hS hj)).2
    apply hav _ hTA
    rw [sum_insert hxim, sum_image (fun a _ b _ h => by simpa using h), ← mul_sum, hSsum]
    obtain ⟨a, ha'⟩ := ht
    obtain ⟨b, hb'⟩ := hxodd
    omega
  -- Conclusion.
  have hsub : A ⊆ evens N := fun x hx => mem_filter.2 ⟨hA hx, hAeven x hx⟩
  exact eq_of_subset_of_card_le hsub (by rw [card_evens]; exact hcard)

/-! ## Asymptotic statements -/

/-- Roth's theorem bounds the unpopular part. -/
lemma unpopular_small (A : Finset ℕ) (N h Q : ℕ) (hQ : 1 ≤ Q) (hh : 1 ≤ h)
    (hA : A ⊆ Icc 1 N)
    (hN : cornersTheoremBound ((1 / (100 * Q * h : ℝ)) / 3) ≤ N + 1) :
    100 * Q * (A \ popular A h).card ≤ N := by
  obtain ⟨I, hIU, hfree, hcard⟩ := card_unpopular_le A h
  have hIr : I ⊆ range (N + 1) := by
    intro x hx
    have := hA (mem_sdiff.1 (hIU hx)).1
    rw [mem_Icc] at this; rw [mem_range]; omega
  have hpos : (0 : ℝ) < 100 * Q * h := by positivity
  have hroth := roth_3ap_theorem_nat (1 / (100 * Q * h : ℝ)) (by positivity) (by exact_mod_cast hN)
    I hIr
  have hlt : (I.card : ℝ) < 1 / (100 * Q * h) * ((N + 1 : ℕ) : ℝ) := by
    by_contra hc; push Not at hc; exact hroth hc hfree
  have hlt2 : ((100 * Q * h * I.card : ℕ) : ℝ) < ((N + 1 : ℕ) : ℝ) := by
    push_cast at hlt ⊢
    rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hpos] at hlt
    linarith
  have hlt3 : 100 * Q * h * I.card < N + 1 := by exact_mod_cast hlt2
  have : 100 * Q * (A \ popular A h).card ≤ 100 * Q * (h * I.card) :=
    Nat.mul_le_mul_left _ hcard
  have e : 100 * Q * (h * I.card) = 100 * Q * h * I.card := by ring
  omega

/-- **Eventual structure of large avoiding sets** (conditional on Freiman's lemma). For
fixed `0 < c < 1` and all sufficiently large odd `t`, every `A ⊆ {1, …, ⌊ct⌋}` with
`|A| ≥ ⌊⌊ct⌋/2⌋` and no subset summing to `t` is the set of even numbers. -/
theorem eventually_eq_evens_of_freimanSparse (hF : FreimanSparseLemma) (c : ℝ) (hc0 : 0 < c)
    (hc1 : c < 1) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Odd t → ∀ A : Finset ℕ, A ⊆ Icc 1 ⌊c * t⌋₊ →
      AvoidsSum t A → ⌊c * t⌋₊ / 2 ≤ A.card → A = evens ⌊c * t⌋₊ := by
  have hθ : 0 < 1 - c := by linarith
  obtain ⟨Q, hQ⟩ := exists_nat_gt (1 / (1 - c))
  obtain ⟨Q', hQ'⟩ := exists_nat_gt (1 / c)
  set J := 8 * Q' with hJ
  have hJ' : 8 * Q' ≤ 2 ^ J := (Nat.lt_two_pow_self).le
  set h := 2 ^ (J + 2) with hh
  have hQ1 : 1 ≤ Q := by
    have : (0 : ℝ) < Q := lt_trans (by positivity) hQ
    exact_mod_cast this
  set N1 := max (200 * Q * (Q' + 1) + 200) (cornersTheoremBound ((1 / (100 * Q * h : ℝ)) / 3))
    with hN1
  refine ⟨⌈((N1 : ℝ) + 1) / c⌉₊, fun t hT ht A hA hav hcard => ?_⟩
  set N := ⌊c * t⌋₊ with hNdef
  have hct : ((N1 : ℝ) + 1) ≤ c * t := by
    have h1 : ((N1 : ℝ) + 1) / c ≤ t := (Nat.le_ceil _).trans (by exact_mod_cast hT)
    rwa [div_le_iff₀ hc0, mul_comm] at h1
  have hNle : (N : ℝ) ≤ c * t := Nat.floor_le (by positivity)
  have hNlt : c * t < N + 1 := Nat.lt_floor_add_one _
  have hN1N : N1 ≤ N := Nat.le_floor (by linarith)
  have hNt : N ≤ t := by
    have : (N : ℝ) ≤ t := hNle.trans (by nlinarith [show (0 : ℝ) ≤ t from by positivity])
    exact_mod_cast this
  have ha : t ≤ Q * (t - N) := by
    have h1 : (t : ℝ) ≤ Q * ((t : ℝ) - N) := by
      have h2 : (1 - c) * t ≤ (t : ℝ) - N := by linarith
      have h3 : 1 ≤ Q * (1 - c) := by
        rw [div_lt_iff₀ hθ] at hQ; linarith
      have ht0 : (0 : ℝ) ≤ t := by positivity
      calc (t : ℝ) ≤ Q * (1 - c) * t := by nlinarith
        _ = Q * ((1 - c) * t) := by ring
        _ ≤ Q * ((t : ℝ) - N) := by
          apply mul_le_mul_of_nonneg_left h2; positivity
    have : ((Q * (t - N) : ℕ) : ℝ) = Q * ((t : ℝ) - N) := by
      rw [Nat.cast_mul, Nat.cast_sub hNt]
    exact_mod_cast (this ▸ h1)
  have hb : t ≤ Q' * (N + 1) := by
    have h1 : (t : ℝ) < Q' * (N + 1) := by
      have h2 : 1 < Q' * c := by rw [div_lt_iff₀ hc0] at hQ'; linarith
      have hN0 : (0 : ℝ) ≤ N := by positivity
      nlinarith
    have : (t : ℝ) ≤ ((Q' * (N + 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hu := unpopular_small A N h Q hQ1 (Nat.one_le_two_pow) hA
    (le_trans (le_max_right _ _) (hN1N.trans (Nat.le_succ N)))
  exact eq_evens_of_finite_of_freimanSparse hF N t Q Q' J A hQ1 hJ' hNt ha hb
    (le_trans (le_max_left _ _) hN1N) ht hA hav hcard hu

/-- **Matijasevick's Conjecture 9.4, `0 < c < 1`** (conditional on Freiman's lemma). For every
fixed `0 < c < 1` and all sufficiently large odd `t`, `F(⌊ct⌋, t) = ⌊⌊ct⌋/2⌋`, and the even
numbers in `{1, …, ⌊ct⌋}` form the unique largest set with no subset summing to `t`. -/
theorem matijasevick_conjecture_9_4_of_freimanSparse (hF : FreimanSparseLemma) (c : ℝ)
    (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Odd t →
      F ⌊c * t⌋₊ t = ⌊c * t⌋₊ / 2 ∧
      (evens ⌊c * t⌋₊ ⊆ Icc 1 ⌊c * t⌋₊ ∧ AvoidsSum t (evens ⌊c * t⌋₊) ∧
        (evens ⌊c * t⌋₊).card = F ⌊c * t⌋₊ t) ∧
      ∀ A : Finset ℕ, A ⊆ Icc 1 ⌊c * t⌋₊ → AvoidsSum t A → A.card = F ⌊c * t⌋₊ t →
        A = evens ⌊c * t⌋₊ := by
  obtain ⟨T, hT⟩ := eventually_eq_evens_of_freimanSparse hF c hc0 hc1
  refine ⟨T, fun t hTt ht => ?_⟩
  set N := ⌊c * t⌋₊
  have hFeq : F N t = N / 2 := by
    apply le_antisymm
    · apply F_le
      intro A hA hav
      by_contra hlt
      push Not at hlt
      have := hT t hTt ht A hA hav hlt.le
      rw [this, card_evens] at hlt
      exact lt_irrefl _ hlt
    · have := card_le_F (evens_subset N) (avoids_evens ht N)
      rwa [card_evens] at this
  refine ⟨hFeq, ⟨evens_subset N, avoids_evens ht N, by rw [card_evens, hFeq]⟩, ?_⟩
  intro A hA hav hAc
  exact hT t hTt ht A hA hav (by rw [hAc, hFeq])

/-- **The size formula for `0 < c ≤ 1`** (conditional on Freiman's lemma). The hypothesis `hF`
is used only in the branch `c < 1`; the case `c = 1` needs no hypothesis and is stated
unconditionally as `F_self_of_odd`. -/
theorem size_formula_of_freimanSparse (hF : FreimanSparseLemma) (c : ℝ) (hc0 : 0 < c)
    (hc1 : c ≤ 1) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → Odd t → F ⌊c * t⌋₊ t = ⌊c * t⌋₊ / 2 := by
  rcases lt_or_eq_of_le hc1 with hc1 | rfl
  · obtain ⟨T, hT⟩ := matijasevick_conjecture_9_4_of_freimanSparse hF c hc0 hc1
    exact ⟨T, fun t hTt ht => (hT t hTt ht).1⟩
  · refine ⟨0, fun t _ ht => ?_⟩
    simp only [one_mul, Nat.floor_natCast]
    exact F_self_of_odd ht

end Erdos361OddTarget

