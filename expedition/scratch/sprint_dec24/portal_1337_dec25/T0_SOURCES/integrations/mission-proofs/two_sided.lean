-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeTableauLogConcave.Proof_two_sided.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeTableauLogConcave

open scoped Classical
open Filter Topology

open Prove2MeTableauLogConcave

namespace Prove2MeTableauLogConcave.Proof_two_sided

noncomputable def hk (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  (s.filter (fun q => q.1 = p.1 ∧ p.2 ≤ q.2)).card + (s.filter (fun q => q.2 = p.2 ∧ p.1 < q.1)).card

noncomputable def mult (s : Finset (ℕ × ℕ)) (h : ℕ) : ℕ := (s.filter (fun p => hk s p = h)).card

def good (a η : ℝ) (n : ℕ) (s : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ s, (hk s p : ℝ) ≤ η * n) ∧
    ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.sqrt n → a * Real.sqrt n ≤ mult s h

/- algebra: determinants -/
def qf {K : Type} [Field K] (q : K) (k : ℕ) : K := ∏ j ∈ Finset.range k, (1 - q^(j+1))

def uu {K : Type} [Field K] (q : K) (j l : ℕ) : K := q^(l*j) / qf q l

def ww {K : Type} [Field K] (q : K) (j l : ℕ) : K := ∑ k ∈ Finset.range (l+1), q^k * uu q j k

theorem qf_ne {K : Type} [Field K] {q : K} (hq : ∀ k : ℕ, 1 - q^(k+1) ≠ 0) (k : ℕ) : qf q k ≠ 0 :=
  Finset.prod_ne_zero_iff.2 (fun j _ => hq j)

theorem qf_succ {K : Type} [Field K] (q : K) (k : ℕ) : qf q (k+1) = qf q k * (1 - q^(k+1)) :=
  Finset.prod_range_succ _ _

theorem ww_succ {K : Type} [Field K] {q : K} (h0 : q ≠ 0) (hq : ∀ k : ℕ, 1 - q^(k+1) ≠ 0) (j l : ℕ) :
    ww q (j+1) l = q^(j+1) * uu q (j+1) l + (1 - q^(j+1)) * ww q j l := by
  induction l with
  | zero => simp [ww, uu, qf]
  | succ l ih =>
    have e : ∀ j, ww q j (l+1) = ww q j l + q^(l+1) * uu q j (l+1) := fun j => by
      unfold ww; rw [Finset.sum_range_succ]
    rw [e, e, ih]
    unfold uu
    have h1 := qf_ne hq l
    have h2 := hq l
    rw [qf_succ]
    field_simp
    ring

theorem ww_zero {K : Type} [Field K] {q : K} (hq : ∀ k : ℕ, 1 - q^(k+1) ≠ 0) (l : ℕ) :
    ww q 0 l = uu q 0 l := by
  induction l with
  | zero => simp [ww, uu, qf]
  | succ l ih =>
    have e : ∀ j, ww q j (l+1) = ww q j l + q^(l+1) * uu q j (l+1) := fun j => by
      unfold ww; rw [Finset.sum_range_succ]
    rw [e, ih]
    unfold uu
    have h1 := qf_ne hq l
    have h2 := hq l
    rw [qf_succ]
    field_simp
    ring

noncomputable def TT {K : Type} [Field K] (q : K) (m : ℕ) (k : ℕ) (l : Fin (m+1) → ℕ) : K :=
  Matrix.det (Matrix.of fun a b : Fin (m+1) =>
    if a.val < k then ww q b.val (l a) else q^(l a) * uu q b.val (l a))

noncomputable def DD {K : Type} [Field K] (q : K) (m : ℕ) (l : Fin (m+1) → ℕ) : K :=
  Matrix.det (Matrix.of fun a b : Fin (m+1) => uu q b.val (l a))

theorem TT_zero {K : Type} [Field K] (q : K) (m : ℕ) (l : Fin (m+1) → ℕ) :
    TT q m 0 l = q^(∑ a, l a) * DD q m l := by
  unfold TT DD
  simp only [Nat.not_lt_zero, if_false]
  rw [← Finset.prod_pow_eq_pow_sum]
  exact Matrix.det_mul_column (fun a => q^(l a)) (Matrix.of fun a b : Fin (m+1) => uu q b.val (l a))

theorem TT_top {K : Type} [Field K] {q : K} (h0 : q ≠ 0) (hq : ∀ k : ℕ, 1 - q^(k+1) ≠ 0)
    (m : ℕ) (l : Fin (m+1) → ℕ) :
    TT q m (m+1) l = q^(∑ a : Fin (m+1), a.val) * DD q m l := by
  unfold TT DD
  have h1 : ∀ a : Fin (m+1), a.val < m + 1 := fun a => a.2
  simp only [h1, if_true]
  rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Matrix.det_mul_row (fun b : Fin (m+1) => q^(b.val)) (Matrix.of fun a b : Fin (m+1) => uu q b.val (l a))]
  apply Matrix.det_eq_of_forall_col_eq_smul_add_pred (fun j : Fin m => 1 - q^(j.val+1))
  · intro i
    simp [ww_zero hq]
  · intro i j
    simp only [Matrix.of_apply, Fin.val_succ, Fin.val_castSucc]
    exact ww_succ h0 hq _ _

/-- the difference is the determinant with row i replaced -/
theorem TT_diff {K : Type} [Field K] (q : K) (m : ℕ) (l : Fin (m+1) → ℕ) (i : Fin (m+1)) :
    TT q m (i.val+1) l - TT q m i.val l = Matrix.det (Matrix.updateRow (Matrix.of fun a b : Fin (m+1) =>
      if a.val < i.val+1 then ww q b.val (l a) else q^(l a) * uu q b.val (l a)) i
      (fun b => ww q b.val (l i) - q^(l i) * uu q b.val (l i))) := by
  set A : Matrix (Fin (m+1)) (Fin (m+1)) K := Matrix.of fun a b : Fin (m+1) =>
      if a.val < i.val+1 then ww q b.val (l a) else q^(l a) * uu q b.val (l a) with hA
  have h1 : TT q m (i.val+1) l = Matrix.det (Matrix.updateRow A i (fun b => ww q b.val (l i))) := by
    unfold TT
    congr 1
    ext a b
    by_cases h : a = i
    · subst h; simp
    · simp [Matrix.updateRow_ne h, hA]
  have h2 : TT q m (i.val) l = Matrix.det (Matrix.updateRow A i (fun b => q^(l i) * uu q b.val (l i))) := by
    unfold TT
    congr 1
    ext a b
    by_cases h : a = i
    · subst h; simp
    · have h' : a.val ≠ i.val := fun h' => h (Fin.ext h')
      rw [Matrix.updateRow_ne h, hA]
      simp only [Matrix.of_apply]
      by_cases h3 : a.val < i.val
      · rw [if_pos h3, if_pos (by omega)]
      · rw [if_neg h3, if_neg (by omega)]
  rw [h1, h2, sub_eq_iff_eq_add, ← Matrix.det_updateRow_add]
  congr 2
  ext b
  simp

theorem TT_corner {K : Type} [Field K] (q : K) (m : ℕ) (l : Fin (m+1) → ℕ) (i : Fin (m+1))
    (hi : 0 < l i) :
    TT q m (i.val+1) l - TT q m i.val l = TT q m (i.val+1) (Function.update l i (l i - 1)) := by
  rw [TT_diff]
  unfold TT
  congr 1
  ext a b
  by_cases h : a = i
  · subst h
    simp only [Matrix.updateRow_self, Matrix.of_apply, Function.update_self]
    rw [if_pos (Nat.lt_succ_self _)]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hi
    rw [hk]
    unfold ww
    rw [Finset.sum_range_succ]
    simp
  · simp [Matrix.updateRow_ne h, Function.update_of_ne h]

theorem TT_noncorner {K : Type} [Field K] (q : K) (m : ℕ) (l : Fin (m+1) → ℕ) (i : Fin (m+1))
    (hi : l i = 0 ∨ ∃ i' : Fin (m+1), i'.val + 1 = i.val ∧ l i' + 1 = l i) :
    TT q m (i.val+1) l - TT q m i.val l = 0 := by
  rcases hi with hi | ⟨i', h1, h2⟩
  · rw [TT_diff]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro b
    simp [hi, ww]
  · rw [TT_corner q m l i (by omega)]
    unfold TT
    have hne : i' ≠ i := by rintro rfl; omega
    apply Matrix.det_zero_of_row_eq hne
    ext b
    simp only [Matrix.of_apply, Function.update_self, Function.update_of_ne hne]
    rw [if_pos (by omega), if_pos (by omega)]
    congr 1
    omega

theorem tele {K : Type} [Field K] (g : ℕ → K) (Q : K) (i N : ℕ) (hN : i < N) :
    ∑ j ∈ Finset.range N, (g (j+1) - g j) * (if i < j then Q else 1) =
      g (i+1) - g 0 + Q * (g N - g (i+1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.sum_congr rfl (g := fun j => g (j+1) - g j)]
    · rw [Finset.sum_range_sub]; ring
    · intro j hj
      rw [if_neg (by have := Finset.mem_range.1 hj; omega), mul_one]
  | succ N hN ih =>
    rw [Finset.sum_range_succ, ih, if_pos (by omega)]
    ring

theorem DD_eq {K : Type} [Field K] (q : K) (m : ℕ) (l : Fin (m+1) → ℕ) :
    DD q m l = (∏ a, (qf q (l a))⁻¹) * ∏ i : Fin (m+1), ∏ j ∈ Finset.Ioi i, (q^(l j) - q^(l i)) := by
  rw [← Matrix.det_vandermonde, ← Matrix.det_mul_column]
  unfold DD
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.vandermonde_apply, uu]
  rw [pow_mul, div_eq_inv_mul]

/- tableaux recursion -/
noncomputable def EE (n : ℕ) (s : Finset (ℕ × ℕ)) : Finset (Fin n → ℕ × ℕ) :=
  (Fintype.piFinset fun _ => s).filter (fun g => ∀ i j, g i ≤ g j → i ≤ j)

def majF {n : ℕ} (g : Fin n → ℕ × ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if j.val = i.val + 1 ∧ (g i).1 < (g j).1 then i.val + 1 else 0

theorem mem_EE {n : ℕ} {s : Finset (ℕ × ℕ)} {g : Fin n → ℕ × ℕ} :
    g ∈ EE n s ↔ (∀ i, g i ∈ s) ∧ ∀ i j, g i ≤ g j → i ≤ j := by
  simp [EE, Fintype.mem_piFinset]

theorem EE_inj {n : ℕ} {s : Finset (ℕ × ℕ)} {g : Fin n → ℕ × ℕ} (h : g ∈ EE n s) :
    Function.Injective g := fun i j hij =>
  le_antisymm ((mem_EE.1 h).2 i j hij.le) ((mem_EE.1 h).2 j i hij.ge)

theorem EE_surj {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s.card = n) {g : Fin n → ℕ × ℕ} (h : g ∈ EE n s)
    {p : ℕ × ℕ} (hp : p ∈ s) : ∃ i, g i = p := by
  have h1 : Finset.univ.image g = s := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact (mem_EE.1 h).1 i
    · rw [Finset.card_image_of_injective _ (EE_inj h), Finset.card_univ, Fintype.card_fin, hs]
  rw [← h1] at hp
  obtain ⟨i, _, h⟩ := Finset.mem_image.1 hp
  exact ⟨i, h⟩

theorem tabs_EE {K : Type} [Field K] (q : K) (s : Finset (ℕ × ℕ)) :
    ∑ f ∈ tabs s, q ^ (major f) = ∑ g ∈ EE s.card s, q ^ (majF g) := by
  apply Finset.sum_bij (fun (f : Filling s) _ => fun i => (f i).val)
  · intro f hf
    exact mem_EE.2 ⟨fun i => (f i).2, (Finset.mem_filter.1 hf).2⟩
  · intro f _ g _ h
    ext1 i
    exact Subtype.ext (congrFun h i)
  · intro g hg
    have hinj : Function.Injective (fun i => (⟨g i, (mem_EE.1 hg).1 i⟩ : ↥s)) := fun i j h =>
      EE_inj hg (congrArg Subtype.val h)
    have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
    exact ⟨Equiv.ofBijective _ hbij, Finset.mem_filter.2 ⟨Finset.mem_univ _, (mem_EE.1 hg).2⟩, rfl⟩
  · intro f _
    rfl

theorem majF_succ {n : ℕ} (g : Fin (n+2) → ℕ × ℕ) :
    majF g = majF (fun i : Fin (n+1) => g i.castSucc) +
      if (g (Fin.last n).castSucc).1 < (g (Fin.last (n+1))).1 then n+1 else 0 := by
  unfold majF
  rw [Fin.sum_univ_castSucc]
  have h1 : (∑ j : Fin (n+2), if j.val = (Fin.last (n+1)).val + 1 ∧ (g (Fin.last (n+1))).1 < (g j).1
      then (Fin.last (n+1)).val + 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    rintro ⟨h, _⟩
    have := j.2
    simp only [Fin.val_last] at h
    omega
  rw [h1, add_zero]
  simp_rw [Fin.sum_univ_castSucc (n := n+1)]
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro i _ hi
    rw [if_neg]
    rintro ⟨h, _⟩
    apply hi
    ext
    simp only [Fin.val_last, Fin.val_castSucc] at h ⊢
    omega
  · intro h; exact absurd (Finset.mem_univ _) h

noncomputable def MS {K : Type} [Field K] (q : K) (n : ℕ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ) : K :=
  ∑ g ∈ (EE (n+1) s).filter (fun g => g (Fin.last n) = c), q ^ (majF g)

theorem MS_sum {K : Type} [Field K] (q : K) (n : ℕ) (s : Finset (ℕ × ℕ)) (w : ℕ × ℕ → K) :
    ∑ c ∈ s, MS q n s c * w c = ∑ g ∈ EE (n+1) s, q ^ (majF g) * w (g (Fin.last n)) := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := EE (n+1) s) (t := s) (g := fun g => g (Fin.last n))
    (fun g hg => (mem_EE.1 hg).1 _)]
  apply Finset.sum_congr rfl
  intro c _
  unfold MS
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro g hg
  rw [(Finset.mem_filter.1 hg).2]

theorem MS_rec {K : Type} [Field K] (q : K) (n : ℕ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ) (hc : c ∈ s)
    (hmax : ∀ p ∈ s, c ≤ p → p = c) :
    MS q (n+1) s c = ∑ c' ∈ s.erase c, MS q n (s.erase c) c' * (if c'.1 < c.1 then q^(n+1) else 1) := by
  rw [MS_sum q n (s.erase c) (fun c' => if c'.1 < c.1 then q^(n+1) else 1)]
  unfold MS
  apply Finset.sum_bij' (fun g _ => fun i : Fin (n+1) => g i.castSucc)
    (fun g _ => (Fin.snoc g c : Fin (n+2) → ℕ × ℕ))
  · intro g hg
    obtain ⟨hg, hl⟩ := Finset.mem_filter.1 hg
    obtain ⟨h1, h2⟩ := mem_EE.1 hg
    refine mem_EE.2 ⟨fun i => Finset.mem_erase.2 ⟨fun h => ?_, h1 _⟩, fun i j h => ?_⟩
    · have := EE_inj hg (h.trans hl.symm)
      exact absurd this (Fin.castSucc_lt_last i).ne
    · exact Fin.castSucc_le_castSucc_iff.1 (h2 _ _ h)
  · intro g hg
    obtain ⟨h1, h2⟩ := mem_EE.1 hg
    refine Finset.mem_filter.2 ⟨mem_EE.2 ⟨fun i => ?_, fun i j => ?_⟩, by simp⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hc
      · simpa using Finset.mem_of_mem_erase (h1 i)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _; exact Fin.le_last _
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · intro h
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at h
          exact absurd (hmax _ (Finset.mem_of_mem_erase (h1 j)) h) (Finset.ne_of_mem_erase (h1 j))
        · intro h
          simp only [Fin.snoc_castSucc] at h
          exact Fin.castSucc_le_castSucc_iff.2 (h2 _ _ h)
  · intro g hg
    obtain ⟨hg, hl⟩ := Finset.mem_filter.1 hg
    ext1 i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [hl]
    · simp
  · intro g hg
    ext1 i
    simp
  · intro g hg
    obtain ⟨hg, hl⟩ := Finset.mem_filter.1 hg
    rw [majF_succ, pow_add, hl]
    congr 1
    split_ifs <;> simp

theorem MS_zero {K : Type} [Field K] (q : K) (n : ℕ) (s : Finset (ℕ × ℕ)) (hs : s.card = n + 1)
    (c p : ℕ × ℕ) (hp : p ∈ s) (hcp : c ≤ p) (hne : p ≠ c) : MS q n s c = 0 := by
  unfold MS
  rw [Finset.filter_eq_empty_iff.2, Finset.sum_empty]
  intro g hg hl
  obtain ⟨i, rfl⟩ := EE_surj hs hg hp
  have := (mem_EE.1 hg).2 (Fin.last n) i (by rw [hl]; exact hcp)
  have h2 : i = Fin.last n := le_antisymm (Fin.le_last _) this
  exact hne (by rw [h2, hl])

theorem MS_base {K : Type} [Field K] (q : K) (c : ℕ × ℕ) : MS q 0 {c} c = 1 := by
  unfold MS
  have : (EE (0+1) {c}).filter (fun g => g (Fin.last 0) = c) = {fun _ => c} := by
    ext g
    rw [Finset.mem_filter, mem_EE, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h, _⟩, _⟩
      ext1 i
      exact Finset.mem_singleton.1 (h i)
    · rintro rfl
      refine ⟨⟨fun i => Finset.mem_singleton_self _, fun i j _ => ?_⟩, rfl⟩
      omega
  rw [this, Finset.sum_singleton]
  simp [majF]

/-- shapes from beta numbers -/
noncomputable def dg (m : ℕ) (l : Fin (m+1) → ℕ) : Finset (ℕ × ℕ) :=
  Finset.univ.biUnion (fun i : Fin (m+1) => (Finset.range (l i - i.val)).image (fun y => (m - i.val, y)))

theorem mem_dg {m : ℕ} {l : Fin (m+1) → ℕ} {x y : ℕ} :
    (x, y) ∈ dg m l ↔ ∃ i : Fin (m+1), x + i.val = m ∧ y + i.val < l i := by
  simp only [dg, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨i, y', h, h1, rfl⟩
    exact ⟨i, by omega, by omega⟩
  · rintro ⟨i, h1, h2⟩
    exact ⟨i, y, by omega, by omega, rfl⟩

theorem card_dg (m : ℕ) (l : Fin (m+1) → ℕ) : (dg m l).card = ∑ i, (l i - i.val) := by
  unfold dg
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp hq
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨y', _, h⟩ := Finset.mem_image.1 hq
    simp only [Prod.mk.injEq] at h
    apply hij
    ext
    omega

theorem sm_gap {m : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) :
    ∀ (d : ℕ) (k k' : Fin (m+1)), k'.val = k.val + d → l k + d ≤ l k' := by
  intro d
  induction d with
  | zero => intro k k' h; rw [Fin.ext (by omega : k'.val = k.val)]; omega
  | succ d ih =>
    intro k k' h
    have h1 := ih k ⟨k.val + d, by omega⟩ rfl
    have h2 : l ⟨k.val + d, by omega⟩ < l k' := hl (by rw [Fin.lt_def]; simp only; omega)
    omega

theorem sm_le {m : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) (k : Fin (m+1)) : k.val ≤ l k := by
  have := sm_gap hl k.val ⟨0, by omega⟩ k (by simp)
  omega

theorem dg_max {m : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) (i : Fin (m+1)) (hi : i.val < l i)
    (hc : ∀ i' : Fin (m+1), i'.val + 1 = i.val → l i' + 1 < l i) :
    ∀ p ∈ dg m l, (m - i.val, l i - i.val - 1) ≤ p → p = (m - i.val, l i - i.val - 1) := by
  rintro ⟨x, y⟩ hp hle
  obtain ⟨k, h1, h2⟩ := mem_dg.1 hp
  rw [Prod.mk_le_mk] at hle
  have hk : k.val ≤ i.val := by omega
  rcases hk.eq_or_lt with h | h
  · have : k = i := Fin.ext h
    subst this
    rw [Prod.mk.injEq]; omega
  · exfalso
    have h3 := hc ⟨i.val - 1, by omega⟩ (by simp only; omega)
    have h4 := sm_gap hl (i.val - 1 - k.val) k ⟨i.val - 1, by omega⟩ (by simp only; omega)
    omega

theorem dg_erase {m : ℕ} (l : Fin (m+1) → ℕ) (i : Fin (m+1)) (hi : i.val < l i) :
    (dg m l).erase (m - i.val, l i - i.val - 1) = dg m (Function.update l i (l i - 1)) := by
  ext ⟨x, y⟩
  rw [Finset.mem_erase, mem_dg, mem_dg]
  constructor
  · rintro ⟨h, k, h1, h2⟩
    refine ⟨k, h1, ?_⟩
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self]
      by_contra h3
      apply h
      rw [Prod.mk.injEq]; omega
    · rwa [Function.update_of_ne hk]
  · rintro ⟨k, h1, h2⟩
    by_cases hk : k = i
    · subst hk
      rw [Function.update_self] at h2
      refine ⟨?_, k, h1, by omega⟩
      rw [Ne, Prod.mk.injEq]; omega
    · rw [Function.update_of_ne hk] at h2
      refine ⟨?_, k, h1, h2⟩
      rw [Ne, Prod.mk.injEq]
      rintro ⟨h3, _⟩
      apply hk; ext; omega

theorem update_sm {m : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) (i : Fin (m+1)) (hi : i.val < l i)
    (hc : ∀ i' : Fin (m+1), i'.val + 1 = i.val → l i' + 1 < l i) :
    StrictMono (Function.update l i (l i - 1)) := by
  intro a b hab
  have h := hl hab
  by_cases ha : a = i
  · subst ha
    rw [Function.update_self, Function.update_of_ne hab.ne']
    omega
  · by_cases hb : b = i
    · subst hb
      rw [Function.update_self, Function.update_of_ne ha]
      have hab' : a.val < b.val := hab
      have h3 := hc ⟨b.val - 1, by omega⟩ (by simp only; omega)
      have h4 := sm_gap hl (b.val - 1 - a.val) a ⟨b.val - 1, by omega⟩ (by simp only; omega)
      omega
    · rwa [Function.update_of_ne ha, Function.update_of_ne hb]

/-- the weighted sum over last cells is a sum over rows -/
theorem sum_rows {K : Type} [Field K] (q : K) (n m : ℕ) (l : Fin (m+1) → ℕ)
    (hn : (dg m l).card = n + 1) (w : ℕ → K) :
    ∑ c ∈ dg m l, MS q n (dg m l) c * w c.1 =
      ∑ i : Fin (m+1), if i.val < l i then MS q n (dg m l) (m - i.val, l i - i.val - 1) * w (m - i.val) else 0 := by
  rw [← Finset.sum_filter]
  rw [← Finset.sum_image (s := Finset.univ.filter (fun i : Fin (m+1) => i.val < l i))
    (g := fun i : Fin (m+1) => (m - i.val, l i - i.val - 1)) (f := fun c => MS q n (dg m l) c * w c.1)]
  · symm
    apply Finset.sum_subset
    · intro c hc
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hc
      have hi := (Finset.mem_filter.1 hi).2
      exact mem_dg.2 ⟨i, by omega, by omega⟩
    · rintro ⟨x, y⟩ hc hnot
      obtain ⟨i, h1, h2⟩ := mem_dg.1 hc
      have h3 : y + 1 + i.val < l i := by
        by_contra h
        apply hnot
        refine Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩, ?_⟩
        rw [Prod.mk.injEq]; omega
      rw [MS_zero q n _ hn (x, y) (x, y+1) (mem_dg.2 ⟨i, h1, h3⟩) (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
        (by simp), zero_mul]
  · intro i _ j _ h
    simp only [Prod.mk.injEq] at h
    ext
    omega

theorem TT_flat {K : Type} [Field K] (q : K) (m : ℕ) {l : Fin (m+1) → ℕ} (hl : StrictMono l)
    (i : Fin (m+1)) (hi : ¬ i.val < l i) : TT q m (i.val+1) l - TT q m i.val l = 0 := by
  have h1 := sm_le hl i
  apply TT_noncorner
  by_cases h0 : i.val = 0
  · left; omega
  · right
    refine ⟨⟨i.val - 1, by omega⟩, by simp only; omega, ?_⟩
    have h2 := sm_le hl ⟨i.val - 1, by omega⟩
    have h3 : l ⟨i.val - 1, by omega⟩ < l i := hl (by rw [Fin.lt_def]; simp only; omega)
    simp only at h2
    omega

theorem MS_formula {K : Type} [Field K] {q : K} (h0 : q ≠ 0) (hq : ∀ k : ℕ, 1 - q^(k+1) ≠ 0) (m : ℕ) :
    ∀ (n : ℕ) (l : Fin (m+1) → ℕ), StrictMono l → (dg m l).card = n + 1 → ∀ i : Fin (m+1), i.val < l i →
      q^(∑ a : Fin (m+1), a.val) * DD q m (fun a => a.val) *
        MS q n (dg m l) (m - i.val, l i - i.val - 1) = qf q n * (TT q m (i.val+1) l - TT q m i.val l) := by
  intro n
  induction n with
  | zero =>
    intro l hl hn i hi
    have hcm : (m - i.val, l i - i.val - 1) ∈ dg m l := mem_dg.2 ⟨i, by omega, by omega⟩
    have hc : dg m l = {(m - i.val, l i - i.val - 1)} := by
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1 hn
      rw [hc] at hcm
      rw [hc, ← Finset.mem_singleton.1 hcm]
    have hsum := card_dg m l
    rw [hn] at hsum
    have hlast : i.val = m := by
      by_contra hne
      have h2 : l i < l ⟨i.val+1, by omega⟩ := hl (by rw [Fin.lt_def]; simp only; omega)
      have h3 : (m - (i.val+1), 0) ∈ dg m l := mem_dg.2 ⟨⟨i.val+1, by omega⟩, by simp only; omega, by simp only; omega⟩
      rw [hc, Finset.mem_singleton, Prod.mk.injEq] at h3
      omega
    have hl' : Function.update l i (l i - 1) = fun a => a.val := by
      ext a
      have h4 : ∀ a, a ≠ i → l a = a.val := by
        intro a ha
        by_contra h
        have h5 := sm_le hl a
        have h3 : (m - a.val, 0) ∈ dg m l := mem_dg.2 ⟨a, by omega, by omega⟩
        rw [hc, Finset.mem_singleton, Prod.mk.injEq] at h3
        apply ha; ext; omega
      by_cases ha : a = i
      · subst ha
        rw [Function.update_self]
        by_contra h
        have h3 : (m - a.val, 0) ∈ dg m l := mem_dg.2 ⟨a, by omega, by omega⟩
        rw [hc, Finset.mem_singleton, Prod.mk.injEq] at h3
        omega
      · rw [Function.update_of_ne ha, h4 a ha]
    rw [TT_corner q m l i (by omega), hl', hc, MS_base, hlast, TT_top h0 hq]
    simp [qf]
  | succ n ih =>
    intro l hl hn i hi
    by_cases hc : ∀ i' : Fin (m+1), i'.val + 1 = i.val → l i' + 1 < l i
    · have hcm : (m - i.val, l i - i.val - 1) ∈ dg m l := mem_dg.2 ⟨i, by omega, by omega⟩
      have hl' := update_sm hl i hi hc
      have hn' : (dg m (Function.update l i (l i - 1))).card = n + 1 := by
        rw [← dg_erase l i hi, Finset.card_erase_of_mem hcm, hn]; omega
      rw [TT_corner q m l i (by omega), MS_rec q n _ _ hcm (dg_max hl i hi hc), dg_erase l i hi]
      have ih' := ih _ hl' hn'
      have hsz := card_dg m (Function.update l i (l i - 1))
      rw [hn'] at hsz
      generalize Function.update l i (l i - 1) = l' at *
      rw [sum_rows q n m l' hn' (fun x => if x < m - i.val then q^(n+1) else 1), Finset.mul_sum]
      have h1 : ∀ k : Fin (m+1), q^(∑ a : Fin (m+1), a.val) * DD q m (fun a => a.val) *
          (if k.val < l' k then MS q n (dg m l') (m - k.val, l' k - k.val - 1) *
            (if m - k.val < m - i.val then q^(n+1) else 1) else 0) =
          qf q n * ((TT q m (k.val+1) l' - TT q m k.val l') * (if i.val < k.val then q^(n+1) else 1)) := by
        intro k
        have h2 : (m - k.val < m - i.val) ↔ (i.val < k.val) := by omega
        simp only [h2]
        by_cases hk : k.val < l' k
        · rw [if_pos hk, ← mul_assoc, ih' k hk, mul_assoc]
        · rw [if_neg hk, TT_flat q m hl' k hk]; ring
      rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.mul_sum]
      rw [Fin.sum_univ_eq_sum_range (fun k => (TT q m (k+1) l' - TT q m k l') * (if i.val < k then q^(n+1) else 1)) (m+1)]
      rw [tele (fun k => TT q m k l') (q^(n+1)) i.val (m+1) i.2, TT_zero, TT_top h0 hq]
      have h3 : ∑ a, l' a = (n + 1) + ∑ a : Fin (m+1), a.val := by
        rw [hsz, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro a _
        have := sm_le hl' a
        omega
      rw [h3, pow_add, qf_succ]
      ring
    · push Not at hc
      obtain ⟨i', h1, h2⟩ := hc
      have h3 : l i' < l i := hl (by rw [Fin.lt_def]; omega)
      rw [TT_noncorner q m l i (Or.inr ⟨i', h1, by omega⟩)]
      rw [MS_zero q (n+1) _ hn _ (m - i'.val, l i - i.val - 1) (mem_dg.2 ⟨i', by omega, by omega⟩)
        (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩) (by rw [Ne, Prod.mk.injEq]; omega)]
      ring

theorem EE_formula {K : Type} [Field K] {q : K} (h0 : q ≠ 0) (hq : ∀ k : ℕ, 1 - q^(k+1) ≠ 0) (m n : ℕ)
    (l : Fin (m+1) → ℕ) (hl : StrictMono l) (hn : (dg m l).card = n + 1) :
    DD q m (fun a => a.val) * ∑ g ∈ EE (n+1) (dg m l), q ^ (majF g) = qf q (n+1) * DD q m l := by
  have hne : q^(∑ a : Fin (m+1), a.val) ≠ 0 := pow_ne_zero _ h0
  apply mul_left_cancel₀ hne
  have h := MS_sum q n (dg m l) (fun _ => 1)
  simp only [mul_one] at h
  have h' := sum_rows q n m l hn (fun _ => 1)
  simp only [mul_one] at h'
  rw [← h, h', ← mul_assoc, Finset.mul_sum]
  have h1 : ∀ k : Fin (m+1), q^(∑ a : Fin (m+1), a.val) * DD q m (fun a => a.val) *
      (if k.val < l k then MS q n (dg m l) (m - k.val, l k - k.val - 1) else 0) =
      qf q n * (TT q m (k.val+1) l - TT q m k.val l) := by
    intro k
    by_cases hk : k.val < l k
    · rw [if_pos hk, MS_formula h0 hq m n l hl hn k hk]
    · rw [if_neg hk, TT_flat q m hl k hk]; ring
  rw [Finset.sum_congr rfl (fun k _ => h1 k), ← Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun k => (TT q m (k+1) l - TT q m k l)) (m+1)]
  rw [Finset.sum_range_sub (fun k => TT q m k l), TT_zero, TT_top h0 hq]
  have hsz := card_dg m l
  rw [hn] at hsz
  have h3 : ∑ a, l a = (n + 1) + ∑ a : Fin (m+1), a.val := by
    rw [hsz, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have := sm_le hl a
    omega
  rw [h3, pow_add, qf_succ]
  ring

noncomputable def lg {m : ℕ} (l : Fin (m+1) → ℕ) (j : Fin (m+1)) (y : ℕ) : ℕ :=
  (Finset.univ.filter (fun k : Fin (m+1) => k.val < j.val ∧ y + k.val < l k)).card

theorem hk_dg {m : ℕ} (l : Fin (m+1) → ℕ) (j : Fin (m+1)) (y : ℕ) (hy : y + j.val < l j) :
    hk (dg m l) (m - j.val, y) = (l j - j.val - y) + lg l j y := by
  unfold hk
  congr 1
  · have : (dg m l).filter (fun q => q.1 = (m - j.val, y).1 ∧ (m - j.val, y).2 ≤ q.2) =
        (Finset.Ico y (l j - j.val)).image (fun z => (m - j.val, z)) := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter, mem_dg, Finset.mem_image]
      simp only [Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, h1, h2⟩, h3, h4⟩
        have : i = j := by ext; omega
        subst this
        exact ⟨b, ⟨h4, by omega⟩, h3.symm, rfl⟩
      · rintro ⟨z, ⟨h1, h2⟩, h3, rfl⟩
        exact ⟨⟨j, by omega, by omega⟩, h3.symm, h1⟩
    rw [this, Finset.card_image_of_injective _ (fun a b h => by simpa using h), Nat.card_Ico]
  · unfold lg
    have : (dg m l).filter (fun q => q.2 = (m - j.val, y).2 ∧ (m - j.val, y).1 < q.1) =
        (Finset.univ.filter (fun k : Fin (m+1) => k.val < j.val ∧ y + k.val < l k)).image
          (fun k => (m - k.val, y)) := by
      ext ⟨a, b⟩
      rw [Finset.mem_filter, mem_dg, Finset.mem_image]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, h1, h2⟩, rfl, h4⟩
        exact ⟨i, ⟨by omega, h2⟩, by omega, rfl⟩
      · rintro ⟨i, ⟨h1, h2⟩, h3, rfl⟩
        exact ⟨⟨i, by omega, h2⟩, rfl, by omega⟩
    rw [this, Finset.card_image_of_injective]
    intro a b h
    simp only [Prod.mk.injEq] at h
    ext; omega

theorem lg_ge {m : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) (j k : Fin (m+1)) (y : ℕ)
    (hk : k.val < j.val) (h : y + k.val < l k) : j.val - k.val ≤ lg l j y := by
  have : (Finset.Ico k j).card ≤ lg l j y := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
    have h1 : k.val ≤ i.val := h1
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, ?_⟩
    have := sm_gap hl (i.val - k.val) k i (by omega)
    omega
  simpa using this

theorem lg_le {m : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) (j k : Fin (m+1)) (y : ℕ)
    (hk : k.val < j.val) (h : ¬ y + k.val < l k) : lg l j y ≤ j.val - k.val - 1 := by
  have : lg l j y ≤ (Finset.Ioo k j).card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hi
    refine Finset.mem_Ioo.2 ⟨?_, h1⟩
    rw [Fin.lt_def]
    by_contra hc
    have := sm_gap hl (k.val - i.val) i k (by omega)
    omega
  simpa using this

theorem lg_le' {m : ℕ} (l : Fin (m+1) → ℕ) (j : Fin (m+1)) (y : ℕ) : lg l j y ≤ j.val := by
  have : lg l j y ≤ (Finset.Iio j).card := by
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_Iio.2 (Finset.mem_filter.1 hi).2.1
  simpa using this

theorem lg_anti {m : ℕ} (l : Fin (m+1) → ℕ) (j : Fin (m+1)) {y y' : ℕ} (h : y ≤ y') :
    lg l j y' ≤ lg l j y := by
  apply Finset.card_le_card
  intro i hi
  obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hi
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, by omega⟩

/-- the hooks in a row together with the beta differences fill an interval -/
theorem row_split {m : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) (j : Fin (m+1)) :
    ((Finset.range (l j - j.val)).image (fun y => hk (dg m l) (m - j.val, y) - 1)) ∪
      ((Finset.Iio j).image (fun i => l j - l i - 1)) = Finset.range (l j) ∧
    Disjoint ((Finset.range (l j - j.val)).image (fun y => hk (dg m l) (m - j.val, y) - 1))
      ((Finset.Iio j).image (fun i => l j - l i - 1)) ∧
    Set.InjOn (fun y => hk (dg m l) (m - j.val, y) - 1) (Finset.range (l j - j.val)) ∧
    Set.InjOn (fun i => l j - l i - 1) (Finset.Iio j) := by
  have hlj := sm_le hl j
  have hd : Disjoint ((Finset.range (l j - j.val)).image (fun y => hk (dg m l) (m - j.val, y) - 1))
      ((Finset.Iio j).image (fun i => l j - l i - 1)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨k, hk', h3⟩ := Finset.mem_image.1 h2
    have hy := Finset.mem_range.1 hy
    have hkj' : k < j := Finset.mem_Iio.1 hk'
    have hkj : k.val < j.val := hkj'
    have hll : l k < l j := hl hkj'
    rw [hk_dg l j y (by omega)] at h3
    by_cases hc : y + k.val < l k
    · have := lg_ge hl j k y hkj hc
      omega
    · have := lg_le hl j k y hkj hc
      omega
  have i1 : Set.InjOn (fun y => hk (dg m l) (m - j.val, y) - 1) (Finset.range (l j - j.val)) := by
    intro a ha b hb h
    have ha := Finset.mem_range.1 (Finset.mem_coe.1 ha)
    have hb := Finset.mem_range.1 (Finset.mem_coe.1 hb)
    simp only at h
    rw [hk_dg l j a (by omega), hk_dg l j b (by omega)] at h
    rcases lt_trichotomy a b with h1 | h1 | h1
    · have := lg_anti l j h1.le; omega
    · exact h1
    · have := lg_anti l j h1.le; omega
  have i2 : Set.InjOn (fun i => l j - l i - 1) (Finset.Iio j) := by
    intro a ha b hb h
    have ha : l a < l j := hl (Finset.mem_Iio.1 (Finset.mem_coe.1 ha))
    have hb : l b < l j := hl (Finset.mem_Iio.1 (Finset.mem_coe.1 hb))
    simp only at h
    exact hl.injective (by omega)
  refine ⟨?_, hd, i1, i2⟩
  apply Finset.eq_of_subset_of_card_le
  · intro t ht
    rw [Finset.mem_range]
    rcases Finset.mem_union.1 ht with h | h
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
      have hy := Finset.mem_range.1 hy
      rw [hk_dg l j y (by omega)]
      have := lg_le' l j y
      omega
    · obtain ⟨k, hk', rfl⟩ := Finset.mem_image.1 h
      have : l k < l j := hl (Finset.mem_Iio.1 hk')
      omega
  · rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn i1, Finset.card_image_of_injOn i2]
    simp
    omega

theorem hook_prod {K : Type} [Field K] (q : K) {m : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) :
    (∏ p ∈ dg m l, (1 - q^(hk (dg m l) p))) *
      ∏ i : Fin (m+1), ∏ j ∈ Finset.Ioi i, (1 - q^(l j - l i)) = ∏ j, qf q (l j) := by
  have h1 : ∏ p ∈ dg m l, (1 - q^(hk (dg m l) p)) =
      ∏ j : Fin (m+1), ∏ y ∈ Finset.range (l j - j.val), (1 - q^(hk (dg m l) (m - j.val, y))) := by
    conv_lhs => rw [show ∏ p ∈ dg m l, (1 - q^(hk (dg m l) p)) = ∏ p ∈ (Finset.univ.biUnion (fun i : Fin (m+1) =>
      (Finset.range (l i - i.val)).image (fun y => (m - i.val, y)))), (1 - q^(hk (dg m l) p)) from rfl]
    rw [Finset.prod_biUnion]
    · apply Finset.prod_congr rfl
      intro j _
      rw [Finset.prod_image]
      intro a _ b _ h
      simpa using h
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp hq
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨y', _, h⟩ := Finset.mem_image.1 hq
      simp only [Prod.mk.injEq] at h
      apply hij
      ext
      omega
  have h2 : ∏ i : Fin (m+1), ∏ j ∈ Finset.Ioi i, (1 - q^(l j - l i)) =
      ∏ j : Fin (m+1), ∏ i ∈ Finset.Iio j, (1 - q^(l j - l i)) := by
    apply Finset.prod_comm'
    intro x y
    simp
  rw [h1, h2, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  obtain ⟨e, d, i1, i2⟩ := row_split hl j
  unfold qf
  rw [← e, Finset.prod_union d, Finset.prod_image i1, Finset.prod_image i2]
  congr 1
  · apply Finset.prod_congr rfl
    intro y hy
    have hy := Finset.mem_range.1 hy
    rw [hk_dg l j y (by omega)]
    congr 2
    omega
  · apply Finset.prod_congr rfl
    intro i hi
    have : l i < l j := hl (Finset.mem_Iio.1 hi)
    congr 2
    omega

theorem hook_dg {K : Type} [Field K] {q : K} (h0 : q ≠ 0) (hq : ∀ k : ℕ, 1 - q^(k+1) ≠ 0) (m n : ℕ)
    (l : Fin (m+1) → ℕ) (hl : StrictMono l) (hn : (dg m l).card = n + 1) :
    ∃ b : ℕ, (∑ g ∈ EE (n+1) (dg m l), q ^ (majF g)) * ∏ p ∈ dg m l, (1 - q^(hk (dg m l) p)) =
      q^b * qf q (n+1) := by
  set P : (Fin (m+1) → ℕ) → K := fun l => ∏ i : Fin (m+1), ∏ j ∈ Finset.Ioi i, (-(q^(l i))) with hP
  have hP0 : ∀ l, P l ≠ 0 := fun l => Finset.prod_ne_zero_iff.2 (fun i _ =>
    Finset.prod_ne_zero_iff.2 (fun j _ => neg_ne_zero.2 (pow_ne_zero _ h0)))
  have key : ∀ l : Fin (m+1) → ℕ, StrictMono l →
      DD q m l * ∏ p ∈ dg m l, (1 - q^(hk (dg m l) p)) = P l := by
    intro l hl
    have hG : ∏ i : Fin (m+1), ∏ j ∈ Finset.Ioi i, (1 - q^(l j - l i)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun i _ => Finset.prod_ne_zero_iff.2 (fun j hj => by
        have h := hl (Finset.mem_Ioi.1 hj)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt h
        rw [show l j - l i = d + 1 by omega]
        exact hq d))
    have hQ : ∏ j, qf q (l j) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => qf_ne hq _)
    have hV : ∏ i : Fin (m+1), ∏ j ∈ Finset.Ioi i, (q^(l j) - q^(l i)) =
        P l * ∏ i : Fin (m+1), ∏ j ∈ Finset.Ioi i, (1 - q^(l j - l i)) := by
      rw [hP]
      simp only
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j hj
      have h := hl (Finset.mem_Ioi.1 hj)
      have : q^(l j) = q^(l i) * q^(l j - l i) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    apply mul_right_cancel₀ hG
    rw [mul_assoc, hook_prod q hl, DD_eq, hV, Finset.prod_inv_distrib]
    field_simp
  have hid : StrictMono (fun a : Fin (m+1) => a.val) := fun a b h => h
  have hempty : dg m (fun a : Fin (m+1) => a.val) = ∅ := by
    rw [← Finset.card_eq_zero, card_dg]; simp
  have k0 := key _ hid
  rw [hempty, Finset.prod_empty, mul_one] at k0
  have k1 := key l hl
  have hE := EE_formula h0 hq m n l hl hn
  refine ⟨∑ i : Fin (m+1), ∑ j ∈ Finset.Ioi i, (l i - i.val), ?_⟩
  have hPP : P l = P (fun a => a.val) * q^(∑ i : Fin (m+1), ∑ j ∈ Finset.Ioi i, (l i - i.val)) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    simp only [← Finset.prod_pow_eq_pow_sum]
    rw [hP]
    simp only
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have := sm_le hl i
    rw [neg_mul, ← pow_add]
    congr 2
    omega
  rw [k0] at hE
  apply mul_left_cancel₀ (hP0 (fun a => a.val))
  rw [← mul_assoc, hE, mul_assoc, k1, hPP]
  ring

theorem straight_bound {s : Finset (ℕ × ℕ)} (hs : straight s) {x y : ℕ} (h : (x, y) ∈ s) :
    x < s.card ∧ y < s.card := by
  constructor
  · have : ((Finset.range (x+1)).image (fun i => (i, y))).card ≤ s.card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      have := Finset.mem_range.1 hi
      exact hs _ h _ (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range] at this
    omega
  · have : ((Finset.range (y+1)).image (fun i => (x, i))).card ≤ s.card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      have := Finset.mem_range.1 hi
      exact hs _ h _ (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range] at this
    omega

theorem downclosed_count' (P : ℕ → Prop) (n : ℕ) (h1 : ∀ i, P i → i < n)
    (h2 : ∀ i j, j ≤ i → P i → P j) : ∃ N, ∀ i, P i ↔ i < N := by
  have hex : ∃ k, ¬ P k := ⟨n, fun h => lt_irrefl _ (h1 n h)⟩
  refine ⟨Nat.find hex, fun i => ⟨fun hk => ?_, fun hk => not_not.1 (Nat.find_min hex hk)⟩⟩
  by_contra hc
  exact Nat.find_spec hex (h2 _ _ (not_lt.1 hc) hk)

theorem exists_dg {s : Finset (ℕ × ℕ)} (hs : straight s) :
    ∃ l : Fin (s.card+1) → ℕ, StrictMono l ∧ dg s.card l = s := by
  have h : ∀ x : ℕ, ∃ N, ∀ y, (x, y) ∈ s ↔ y < N := fun x =>
    downclosed_count' (fun y => (x, y) ∈ s) s.card (fun y hy => (straight_bound hs hy).2)
      (fun i j hj hi => hs _ hi _ (Prod.mk_le_mk.2 ⟨le_rfl, hj⟩))
  choose r hr using h
  refine ⟨fun i => r (s.card - i.val) + i.val, ?_, ?_⟩
  · intro a b hab
    have hab : a.val < b.val := hab
    have : r (s.card - a.val) ≤ r (s.card - b.val) := by
      by_contra hc
      have h1 := (hr (s.card - a.val) (r (s.card - b.val))).2 (by omega)
      have h2 := (hr (s.card - b.val) (r (s.card - b.val))).1
        (hs _ h1 _ (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩))
      omega
    simp only
    omega
  · ext ⟨x, y⟩
    rw [mem_dg]
    constructor
    · rintro ⟨i, h1, h2⟩
      rw [hr]
      rw [show x = s.card - i.val by omega]
      omega
    · intro h
      have hb := (straight_bound hs h).1
      refine ⟨⟨s.card - x, by omega⟩, by simp only; omega, ?_⟩
      have := (hr x y).1 h
      simp only
      rw [show s.card - (s.card - x) = x by omega]
      omega

theorem q_hook_field {K : Type} [Field K] {q : K} (h0 : q ≠ 0) (hq : ∀ k : ℕ, 1 - q^(k+1) ≠ 0)
    (s : Finset (ℕ × ℕ)) (hs : straight s) :
    ∃ b : ℕ, (∑ f ∈ tabs s, q ^ (major f)) * ∏ p ∈ s, (1 - q ^ (hk s p)) =
      q ^ b * ∏ j ∈ Finset.range s.card, (1 - q ^ (j+1)) := by
  rw [tabs_EE]
  rcases Nat.eq_zero_or_pos s.card with h | h
  · refine ⟨0, ?_⟩
    have he := Finset.card_eq_zero.1 h
    subst he
    have : EE (Finset.card (∅ : Finset (ℕ × ℕ))) ∅ = {fun _ => (0,0)} := by
      ext g
      rw [mem_EE, Finset.mem_singleton]
      constructor
      · intro _; ext1 i; exact absurd i.2 (by simp)
      · intro _; exact ⟨fun i => absurd i.2 (by simp), fun i => absurd i.2 (by simp)⟩
    rw [this, Finset.sum_singleton]
    have h2 : majF (fun _ : Fin (Finset.card (∅ : Finset (ℕ × ℕ))) => ((0,0) : ℕ × ℕ)) = 0 := by
      unfold majF
      exact Finset.sum_eq_zero (fun i _ => absurd i.2 (by simp))
    rw [h2]
    simp
  · obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by omega⟩
    obtain ⟨l, hl, hd⟩ := exists_dg hs
    have h1 := hook_dg h0 hq s.card n l hl (by rw [hd, hn])
    rw [hd] at h1
    rw [hn]
    exact h1

/-- q-hook formula -/
theorem q_hook (s : Finset (ℕ × ℕ)) (hs : straight s) :
    ∃ b : ℕ, (∑ f ∈ tabs s, (Polynomial.X : Polynomial ℤ) ^ (major f)) *
      ∏ p ∈ s, (1 - (Polynomial.X : Polynomial ℤ) ^ (hk s p)) =
      Polynomial.X ^ b * ∏ j ∈ Finset.range s.card, (1 - (Polynomial.X : Polynomial ℤ) ^ (j+1)) := by
  have hinj : Function.Injective (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))) :=
    IsFractionRing.injective _ _
  have h0 : algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) Polynomial.X ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]; exact Polynomial.X_ne_zero
  obtain ⟨b, hb⟩ := q_hook_field (q := algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ)) Polynomial.X)
    h0 (fun k => by
      rw [← map_pow, ← map_one (algebraMap (Polynomial ℤ) (FractionRing (Polynomial ℤ))), ← map_sub, Ne,
        map_eq_zero_iff _ hinj, sub_eq_zero]
      intro h
      have := congrArg Polynomial.natDegree h
      simp at this) s hs
  refine ⟨b, hinj ?_⟩
  simp only [map_mul, map_sum, map_prod, map_sub, map_pow, map_one]
  exact hb

/- independent sites -/
noncomputable def PP (p : ℕ → ℝ) (R X : Finset ℕ) : ℝ := ∏ v ∈ R, (if v ∈ X then p v else 1 - p v)

theorem PP_ins0 (p : ℕ → ℝ) {R X : Finset ℕ} {a : ℕ} (ha : a ∉ R) (hX : X ⊆ R) :
    PP p (insert a R) X = (1 - p a) * PP p R X := by
  unfold PP
  rw [Finset.prod_insert ha, if_neg (fun h => ha (hX h))]

theorem PP_ins1 (p : ℕ → ℝ) {R X : Finset ℕ} {a : ℕ} (ha : a ∉ R) :
    PP p (insert a R) (insert a X) = p a * PP p R X := by
  unfold PP
  rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self _ _)]
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  have : v ≠ a := by rintro rfl; exact ha hv
  simp [Finset.mem_insert, this]

theorem PP_split (p : ℕ → ℝ) {R : Finset ℕ} {a : ℕ} (ha : a ∉ R) (f : Finset ℕ → ℝ) :
    ∑ X ∈ (insert a R).powerset, PP p (insert a R) X * f X =
      ∑ X ∈ R.powerset, PP p R X * ((1 - p a) * f X + p a * f (insert a X)) := by
  rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro X hX
  rw [PP_ins0 p ha (Finset.mem_powerset.1 hX), PP_ins1 p ha]
  ring

theorem PP_one (p : ℕ → ℝ) (R : Finset ℕ) : ∑ X ∈ R.powerset, PP p R X = 1 := by
  induction R using Finset.induction_on with
  | empty => simp [PP]
  | insert a R ha ih =>
    have := PP_split p ha (fun _ => 1)
    simp only [mul_one] at this
    rw [this]
    simpa using ih

theorem PP_nonneg {p : ℕ → ℝ} (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (R X : Finset ℕ) : 0 ≤ PP p R X :=
  Finset.prod_nonneg (fun v _ => by split_ifs <;> linarith [h0 v, h1 v])

theorem PP_var (p w : ℕ → ℝ) (R : Finset ℕ) :
    ∑ X ∈ R.powerset, PP p R X * (∑ v ∈ X, w v - ∑ v ∈ R, p v * w v)^2 =
      ∑ v ∈ R, p v * (1 - p v) * (w v)^2 := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert a R ha ih =>
    rw [PP_split p ha (fun X => (∑ v ∈ X, w v - ∑ v ∈ insert a R, p v * w v)^2)]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    have : p a * (1 - p a) * w a ^ 2 = ∑ X ∈ R.powerset, PP p R X * (p a * (1 - p a) * w a ^ 2) := by
      rw [← Finset.sum_mul, PP_one, one_mul]
    rw [this, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro X hX
    rw [Finset.sum_insert (fun h => ha (Finset.mem_powerset.1 hX h))]
    ring

theorem PP_site (p : ℕ → ℝ) (R : Finset ℕ) {a : ℕ} (ha : a ∈ R) :
    ∑ X ∈ R.powerset, PP p R X * (if a ∈ X then 1 else 0) = p a := by
  obtain ⟨R0, h, rfl⟩ : ∃ R0, a ∉ R0 ∧ R = insert a R0 :=
    ⟨R.erase a, Finset.notMem_erase _ _, (Finset.insert_erase ha).symm⟩
  rw [PP_split p h]
  have : ∀ X ∈ R0.powerset, PP p R0 X * ((1 - p a) * (if a ∈ X then (1:ℝ) else 0) +
      p a * (if a ∈ insert a X then (1:ℝ) else 0)) = PP p R0 X * p a := by
    intro X hX
    rw [if_neg (fun h' => h (Finset.mem_powerset.1 hX h')), if_pos (Finset.mem_insert_self _ _)]
    ring
  rw [Finset.sum_congr rfl this, ← Finset.sum_mul, PP_one, one_mul]

theorem PP_pairs {p : ℕ → ℝ} (h0 : ∀ v, 0 ≤ p v) (h1 : ∀ v, p v ≤ 1) (h : ℕ) (β : ℝ) (hβ : β ≤ 1)
    (J : Finset ℕ) :
    ∀ R : Finset ℕ, (∀ a ∈ J, a ∈ R ∧ a - h ∈ R ∧ a - h ∉ J ∧ h ≤ a ∧ β ≤ p a * (1 - p (a - h))) →
      ∑ X ∈ R.powerset, PP p R X * ∏ a ∈ J, (if a ∈ X ∧ a - h ∉ X then (1/2:ℝ) else 1) ≤
        (1 - β/2)^J.card := by
  induction J using Finset.induction_on with
  | empty => intro R _; simp [PP_one]
  | insert a J haJ ih =>
    intro R hR
    obtain ⟨h2, h3, h4, h5, h6⟩ := hR a (Finset.mem_insert_self _ _)
    have hne : a - h ≠ a := fun e => h4 (by rw [e]; exact Finset.mem_insert_self _ _)
    obtain ⟨R0, hb, ha, rfl⟩ : ∃ R0, a - h ∉ R0 ∧ a ∉ insert (a-h) R0 ∧ R = insert a (insert (a-h) R0) := by
      refine ⟨(R.erase a).erase (a-h), Finset.notMem_erase _ _, ?_, ?_⟩
      · rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hne, h3⟩)]
        exact Finset.notMem_erase _ _
      · rw [Finset.insert_erase (Finset.mem_erase.2 ⟨hne, h3⟩), Finset.insert_erase h2]
    have ha0 : a ∉ R0 := fun h' => ha (Finset.mem_insert_of_mem h')
    have hJ0 : ∀ b ∈ J, b ≠ a ∧ b ≠ a - h ∧ b - h ≠ a ∧ b - h ≠ a - h := by
      intro b hb'
      obtain ⟨g1, g2, g3, g4, g5⟩ := hR b (Finset.mem_insert_of_mem hb')
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro rfl; exact haJ hb'
      · rintro rfl; exact h4 (Finset.mem_insert_of_mem hb')
      · intro e; exact g3 (by rw [e]; exact Finset.mem_insert_self _ _)
      · intro e
        have : b = a := by omega
        subst this; exact haJ hb'
    have hih := ih R0 (by
      intro b hb'
      obtain ⟨g1, g2, g3, g4, g5⟩ := hR b (Finset.mem_insert_of_mem hb')
      obtain ⟨e1, e2, e3, e4⟩ := hJ0 b hb'
      refine ⟨?_, ?_, fun h' => g3 (Finset.mem_insert_of_mem h'), g4, g5⟩
      · simpa [Finset.mem_insert, e1, e2] using g1
      · simpa [Finset.mem_insert, e3, e4] using g2)
    rw [PP_split p ha, PP_split p hb]
    have key : ∀ X ∈ R0.powerset, PP p R0 X * ((1 - p (a-h)) * ((1 - p a) *
        ∏ b ∈ insert a J, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1) + p a *
        ∏ b ∈ insert a J, (if b ∈ insert a X ∧ b - h ∉ insert a X then (1/2:ℝ) else 1)) + p (a-h) * ((1 - p a) *
        ∏ b ∈ insert a J, (if b ∈ insert (a-h) X ∧ b - h ∉ insert (a-h) X then (1/2:ℝ) else 1) + p a *
        ∏ b ∈ insert a J, (if b ∈ insert a (insert (a-h) X) ∧ b - h ∉ insert a (insert (a-h) X) then (1/2:ℝ) else 1))) =
        (1 - p a * (1 - p (a-h)) / 2) * (PP p R0 X * ∏ b ∈ J, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1)) := by
      intro X hX
      have hX := Finset.mem_powerset.1 hX
      have c1 : a ∉ X := fun h' => ha0 (hX h')
      have c2 : a - h ∉ X := fun h' => hb (hX h')
      rw [Finset.prod_insert haJ, Finset.prod_insert haJ, Finset.prod_insert haJ, Finset.prod_insert haJ]
      have r1 : ∏ b ∈ J, (if b ∈ insert a X ∧ b - h ∉ insert a X then (1/2:ℝ) else 1) =
          ∏ b ∈ J, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1) := by
        apply Finset.prod_congr rfl
        intro b hb'
        obtain ⟨e1, e2, e3, e4⟩ := hJ0 b hb'
        simp [Finset.mem_insert, e1, e3]
      have r2 : ∏ b ∈ J, (if b ∈ insert (a-h) X ∧ b - h ∉ insert (a-h) X then (1/2:ℝ) else 1) =
          ∏ b ∈ J, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1) := by
        apply Finset.prod_congr rfl
        intro b hb'
        obtain ⟨e1, e2, e3, e4⟩ := hJ0 b hb'
        simp only [Finset.mem_insert, e2, e4, false_or]
      have r3 : ∏ b ∈ J, (if b ∈ insert a (insert (a-h) X) ∧ b - h ∉ insert a (insert (a-h) X) then (1/2:ℝ) else 1) =
          ∏ b ∈ J, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1) := by
        apply Finset.prod_congr rfl
        intro b hb'
        obtain ⟨e1, e2, e3, e4⟩ := hJ0 b hb'
        simp only [Finset.mem_insert, e1, e2, e3, e4, false_or]
      rw [r1, r2, r3]
      have s1 : (if a ∈ X ∧ a - h ∉ X then (1/2:ℝ) else 1) = 1 := if_neg (fun h' => c1 h'.1)
      have s2 : (if a ∈ insert a X ∧ a - h ∉ insert a X then (1/2:ℝ) else 1) = 1/2 :=
        if_pos ⟨Finset.mem_insert_self _ _, by rw [Finset.mem_insert]; push Not; exact ⟨hne, c2⟩⟩
      have s3 : (if a ∈ insert (a-h) X ∧ a - h ∉ insert (a-h) X then (1/2:ℝ) else 1) = 1 :=
        if_neg (fun h' => h'.2 (Finset.mem_insert_self _ _))
      have s4 : (if a ∈ insert a (insert (a-h) X) ∧ a - h ∉ insert a (insert (a-h) X) then (1/2:ℝ) else 1) = 1 :=
        if_neg (fun h' => h'.2 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      rw [s1, s2, s3, s4]
      ring
    rw [Finset.sum_congr rfl key, ← Finset.mul_sum, Finset.card_insert_of_notMem haJ, pow_succ']
    have hpos : 0 ≤ ∑ X ∈ R0.powerset, PP p R0 X * ∏ b ∈ J, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1) :=
      Finset.sum_nonneg (fun X _ => mul_nonneg (PP_nonneg h0 h1 _ _)
        (Finset.prod_nonneg (fun b _ => by split_ifs <;> norm_num)))
    apply mul_le_mul _ hih hpos (by linarith)
    linarith

/- energy -/
noncomputable def En (n : ℕ) (X : Finset ℕ) : ℝ :=
  ∑ v ∈ X, ((v:ℝ) - n) + ∑ v ∈ Finset.range (n+1), ((n:ℝ) - v)

noncomputable def pp (s : ℝ) (n v : ℕ) : ℝ := 1 / (1 + Real.exp (s * ((v:ℝ) - n)))

theorem pp_pos (s : ℝ) (n v : ℕ) : 0 < pp s n v := by unfold pp; positivity
theorem pp_le (s : ℝ) (n v : ℕ) : pp s n v ≤ 1 := by
  unfold pp; rw [div_le_one (by positivity)]; linarith [Real.exp_pos (s * ((v:ℝ) - n))]

noncomputable def Zi (s : ℝ) (n : ℕ) : ℝ :=
  ∏ v ∈ Finset.range (2*n+1), ((1 - pp s n v) * (if v ≤ n then Real.exp (s * ((n:ℝ) - v)) else 1))

theorem PP_eq (s : ℝ) (n : ℕ) {X : Finset ℕ} (hX : X ⊆ Finset.range (2*n+1)) :
    PP (pp s n) (Finset.range (2*n+1)) X = Real.exp (-s * En n X) * Zi s n := by
  unfold PP Zi En
  have h1 : Real.exp (-s * (∑ v ∈ X, ((v:ℝ) - n) + ∑ v ∈ Finset.range (n+1), ((n:ℝ) - v))) =
      ∏ v ∈ Finset.range (2*n+1), ((if v ∈ X then Real.exp (-s * ((v:ℝ) - n)) else 1) *
        (if v ≤ n then Real.exp (-s * ((n:ℝ) - v)) else 1)) := by
    rw [mul_add, Real.exp_add, Finset.prod_mul_distrib, Finset.mul_sum, Finset.mul_sum, Real.exp_sum, Real.exp_sum]
    rw [← Finset.prod_filter, ← Finset.prod_filter]
    congr 1
    · apply Finset.prod_congr _ (fun _ _ => rfl)
      ext v
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨hX h, h⟩, fun h => h.2⟩
    · apply Finset.prod_congr _ (fun _ _ => rfl)
      ext v
      rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      omega
  rw [h1, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  have e1 : (if v ≤ n then Real.exp (-s * ((n:ℝ) - v)) else 1) * (if v ≤ n then Real.exp (s * ((n:ℝ) - v)) else 1) = 1 := by
    split_ifs
    · rw [← Real.exp_add]; simp
    · simp
  have e2 : (if v ∈ X then pp s n v else 1 - pp s n v) =
      (if v ∈ X then Real.exp (-s * ((v:ℝ) - n)) else 1) * (1 - pp s n v) := by
    split_ifs
    · unfold pp
      have h3 := Real.exp_pos (s * ((v:ℝ) - n))
      rw [neg_mul, Real.exp_neg]
      field_simp
      ring
    · simp
  calc _ = _ := e2
    _ = (if v ∈ X then Real.exp (-s * ((v:ℝ) - n)) else 1) * (1 - pp s n v) *
        ((if v ≤ n then Real.exp (-s * ((n:ℝ) - v)) else 1) * (if v ≤ n then Real.exp (s * ((n:ℝ) - v)) else 1)) := by
          rw [e1, mul_one]
    _ = _ := by ring

theorem Zi_pos (s : ℝ) (n : ℕ) : 0 < Zi s n := by
  unfold Zi
  apply Finset.prod_pos
  intro v _
  apply mul_pos
  · unfold pp
    rw [sub_pos, div_lt_one (by positivity)]
    linarith [Real.exp_pos (s * ((v:ℝ) - n))]
  · split_ifs <;> positivity
/- shapes and beta sets -/
theorem shapes_iff {k : ℕ} {s : Finset (ℕ × ℕ)} : s ∈ shapes k ↔ straight s ∧ s.card = k := by
  constructor
  · intro h; exact ⟨(Finset.mem_filter.1 h).2, (Finset.mem_powersetCard.1 (Finset.mem_filter.1 h).1).2⟩
  · rintro ⟨h1, h2⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, h2⟩, h1⟩
    rintro ⟨x, y⟩ h
    have := straight_bound h1 h
    rw [h2] at this
    simpa using this

theorem dg_straight {m : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) : straight (dg m l) := by
  rintro ⟨x, y⟩ h ⟨x', y'⟩ hle
  rw [Prod.mk_le_mk] at hle
  obtain ⟨i, h1, h2⟩ := mem_dg.1 h
  refine mem_dg.2 ⟨⟨m - x', by omega⟩, by simp only; omega, ?_⟩
  have := sm_gap hl (m - x' - i.val) i ⟨m - x', by omega⟩ (by simp only; omega)
  simp only
  omega

theorem shapes_mono_succ (k : ℕ) : (shapes k).card ≤ (shapes (k+1)).card := by
  have h : ∀ s ∈ shapes k, ∃ N, ∀ y, ((0:ℕ), y) ∈ s ↔ y < N := fun s hs => by
    have hs := (shapes_iff.1 hs).1
    exact downclosed_count' (fun y => (0, y) ∈ s) s.card (fun y hy => (straight_bound hs hy).2)
      (fun i j hj hi => hs _ hi _ (Prod.mk_le_mk.2 ⟨le_rfl, hj⟩))
  choose! r hr using h
  apply Finset.card_le_card_of_injOn (fun s => insert (0, r s) s)
  · intro s hs
    have hs : s ∈ shapes k := hs
    obtain ⟨h1, h2⟩ := shapes_iff.1 hs
    apply Finset.mem_coe.2
    refine shapes_iff.2 ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
      rcases Finset.mem_insert.1 hp with h | h
      · rw [Prod.mk.injEq] at h
        rw [Prod.mk_le_mk] at hq
        have hx : x' = 0 := by omega
        subst hx
        rcases Nat.lt_or_ge y' (r s) with h3 | h3
        · exact Finset.mem_insert_of_mem ((hr s hs y').2 h3)
        · have : y' = r s := by omega
          rw [this]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (h1 _ h _ hq)
    · rw [Finset.card_insert_of_notMem, h2]
      intro h; have := (hr s hs _).1 h; omega
  · intro s hs t ht hst
    have hs : s ∈ shapes k := hs
    have ht : t ∈ shapes k := ht
    simp only at hst
    have e : r s = r t := by
      have a1 : (0, r s) ∈ insert (0, r t) t := by rw [← hst]; exact Finset.mem_insert_self _ _
      have a2 : (0, r t) ∈ insert (0, r s) s := by rw [hst]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.1 a1 with h | h
      · rw [Prod.mk.injEq] at h; exact h.2
      · rcases Finset.mem_insert.1 a2 with h' | h'
        · rw [Prod.mk.injEq] at h'; exact h'.2.symm
        · have := (hr t ht _).1 h
          have := (hr s hs _).1 h'
          omega
    have n1 : (0, r s) ∉ s := fun h => by have := (hr s hs _).1 h; omega
    have n2 : (0, r s) ∉ t := fun h => by have := (hr t ht _).1 h; omega
    rw [← e] at hst
    rw [← Finset.erase_insert n1, hst, Finset.erase_insert n2]

theorem shapes_mono {k n : ℕ} (h : k ≤ n) : (shapes k).card ≤ (shapes n).card :=
  monotone_nat_of_le_succ shapes_mono_succ h

theorem exists_l {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ∈ shapes n) :
    ∃ l : Fin (n+1) → ℕ, StrictMono l ∧ dg n l = s := by
  obtain ⟨h1, h2⟩ := shapes_iff.1 hs
  subst h2
  exact exists_dg h1

theorem sum_l {m k : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) (hk : (dg m l).card = k) :
    ∑ a, l a = k + ∑ a ∈ Finset.range (m+1), a := by
  rw [card_dg] at hk
  rw [← hk, ← Fin.sum_univ_eq_sum_range (fun a => a), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have := sm_le hl a
  omega

theorem En_image {n m : ℕ} {l : Fin (m+1) → ℕ} (hl : StrictMono l) :
    En n (Finset.univ.image l) = (dg m l).card + (((n:ℝ) - m)^2 - ((n:ℝ) - m)) / 2 := by
  unfold En
  rw [Finset.sum_image (fun a _ b _ h => hl.injective h)]
  have h1 := sum_l hl rfl
  have h2 : ∀ k : ℕ, ((∑ a ∈ Finset.range (k+1), a : ℕ) : ℝ) = (k:ℝ) * (k+1) / 2 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, Nat.cast_add, ih]; push_cast; ring
  have h3 : ((∑ a, l a : ℕ) : ℝ) = (dg m l).card + (m:ℝ) * (m+1) / 2 := by
    rw [h1, Nat.cast_add, h2]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have h4 := h2 n
  push_cast at h3 h4
  rw [h3, h4]
  simp
  ring

theorem count_low (n : ℕ) (hn : 2 ≤ n) :
    ((Finset.range (2*n+1)).powerset.filter (fun X => En n X ≤ n)).card ≤
      (2*n+2) * ((n+1) * (shapes n).card) := by
  have h : ∀ X ∈ (Finset.range (2*n+1)).powerset.filter (fun X => En n X ≤ n),
      ∃ m, X.card = m + 1 := by
    intro X hX
    obtain ⟨_, h2⟩ := Finset.mem_filter.1 hX
    rcases Nat.eq_zero_or_pos X.card with h | h
    · exfalso
      rw [Finset.card_eq_zero.1 h] at h2
      unfold En at h2
      rw [Finset.sum_empty, zero_add] at h2
      have h3 : ∑ v ∈ ({0, 1} : Finset ℕ), ((n:ℝ) - v) ≤ ∑ v ∈ Finset.range (n+1), ((n:ℝ) - v) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro v hv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rw [Finset.mem_range]; omega
        · intro v hv _
          have : (v:ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hv)
          linarith
      rw [Finset.sum_pair (by norm_num)] at h3
      have : (2:ℝ) ≤ n := by exact_mod_cast hn
      push_cast at h3
      linarith
    · exact ⟨X.card - 1, by omega⟩
  have hl : ∀ X ∈ (Finset.range (2*n+1)).powerset.filter (fun X => En n X ≤ n),
      ∃ s : Finset (ℕ × ℕ), s ∈ (Finset.range (n+1)).biUnion shapes ∧
        ∃ m, X.card = m + 1 ∧ ∃ l : Fin (m+1) → ℕ, StrictMono l ∧ X = Finset.univ.image l ∧ s = dg m l := by
    intro X hX
    obtain ⟨m, hm⟩ := h X hX
    obtain ⟨_, h2⟩ := Finset.mem_filter.1 hX
    have hs : StrictMono (X.orderEmbOfFin hm) := (X.orderEmbOfFin hm).strictMono
    have hX' : X = Finset.univ.image (X.orderEmbOfFin hm) := (Finset.image_orderEmbOfFin_univ X hm).symm
    refine ⟨dg m (X.orderEmbOfFin hm), ?_, m, hm, _, hs, hX', rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨(dg m (X.orderEmbOfFin hm)).card, ?_, shapes_iff.2 ⟨dg_straight hs, rfl⟩⟩
    rw [hX', En_image hs] at h2
    have h3 : (0:ℝ) ≤ ((n:ℝ) - m)^2 - ((n:ℝ) - m) := by
      have : (0:ℤ) ≤ ((n:ℤ) - m)^2 - ((n:ℤ) - m) := by
        rcases le_or_gt ((n:ℤ) - m) 0 with h | h <;> nlinarith
      exact_mod_cast this
    have h4 : ((dg m (X.orderEmbOfFin hm)).card : ℝ) ≤ n := by linarith
    rw [Finset.mem_range]
    have : (dg m (X.orderEmbOfFin hm)).card ≤ n := by exact_mod_cast h4
    omega
  choose! S hS1 hS2 using hl
  have h1 : ((Finset.range (2*n+1)).powerset.filter (fun X => En n X ≤ n)).card ≤
      (Finset.range (2*n+2) ×ˢ (Finset.range (n+1)).biUnion shapes).card := by
    apply Finset.card_le_card_of_injOn (fun X => (X.card, S X))
    · intro X hX
      apply Finset.mem_coe.2
      refine Finset.mem_product.2 ⟨?_, hS1 X hX⟩
      have := Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hX).1)
      rw [Finset.card_range] at this
      exact Finset.mem_range.2 (by simp only; omega)
    · intro X hX Y hY hXY
      simp only [Prod.mk.injEq] at hXY
      obtain ⟨m, hm, l, hl, e1, e2⟩ := hS2 X hX
      obtain ⟨m', hm', l', hl', e1', e2'⟩ := hS2 Y hY
      have : m = m' := by omega
      subst this
      rw [e2, e2'] at hXY
      have : l = l' := by
        ext i
        by_contra hne
        have key : ∀ l l' : Fin (m+1) → ℕ, StrictMono l → StrictMono l' → dg m l = dg m l' → l i < l' i → False := by
          intro l l' hl hl' he hlt
          have h1 := sm_le hl i
          have h2 : (m - i.val, l i - i.val) ∈ dg m l' := mem_dg.2 ⟨i, by omega, by omega⟩
          rw [← he] at h2
          obtain ⟨j, h3, h4⟩ := mem_dg.1 h2
          have : j = i := by ext; omega
          subst this
          omega
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact key l l' hl hl' hXY.2 h
        · exact key l' l hl' hl hXY.2.symm h
      rw [e1, e1', this]
  refine h1.trans ?_
  rw [Finset.card_product, Finset.card_range]
  apply Nat.mul_le_mul_left
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ k ∈ Finset.range (n+1), (shapes k).card ≤ ∑ k ∈ Finset.range (n+1), (shapes n).card :=
        Finset.sum_le_sum (fun k hk => shapes_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
    _ = _ := by simp

/-- the beta set of a shape: hooks -/
theorem beta_hooks {n : ℕ} {l : Fin (n+1) → ℕ} (hl : StrictMono l) :
    (∀ p ∈ dg n l, ∃ v ∈ Finset.univ.image l, hk (dg n l) p ≤ v ∧ v - hk (dg n l) p ∉ Finset.univ.image l) ∧
    ∀ h, 1 ≤ h → ((Finset.univ.image l).filter (fun v => h ≤ v ∧ v - h ∉ Finset.univ.image l)).card ≤
      mult (dg n l) h := by
  constructor
  · rintro ⟨x, y⟩ hp
    obtain ⟨j, h1, h2⟩ := mem_dg.1 hp
    obtain ⟨e, d, i1, i2⟩ := row_split hl j
    have hx : x = n - j.val := by omega
    subst hx
    have hmem : hk (dg n l) (n - j.val, y) - 1 ∈ (Finset.range (l j - j.val)).image (fun y => hk (dg n l) (n - j.val, y) - 1) :=
      Finset.mem_image.2 ⟨y, Finset.mem_range.2 (by omega), rfl⟩
    have h3 : hk (dg n l) (n - j.val, y) - 1 < l j := by
      rw [← Finset.mem_range, ← e]; exact Finset.mem_union_left _ hmem
    have hpos : 1 ≤ hk (dg n l) (n - j.val, y) := by
      rw [hk_dg l j y h2]; omega
    refine ⟨l j, Finset.mem_image_of_mem _ (Finset.mem_univ _), by omega, ?_⟩
    intro h4
    obtain ⟨i, _, h5⟩ := Finset.mem_image.1 h4
    have hij : i < j := by
      by_contra hc
      have := hl.monotone (not_lt.1 hc)
      omega
    exact Finset.disjoint_left.1 d hmem (Finset.mem_image.2 ⟨i, Finset.mem_Iio.2 hij, by omega⟩)
  · intro h hh
    have : ∀ v ∈ (Finset.univ.image l).filter (fun v => h ≤ v ∧ v - h ∉ Finset.univ.image l),
        ∃ p : ℕ × ℕ, p ∈ (dg n l).filter (fun p => hk (dg n l) p = h) ∧ ∃ j : Fin (n+1), l j = v ∧ p.1 = n - j.val := by
      intro v hv
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨e, d, i1, i2⟩ := row_split hl j
      have h4 : h - 1 ∈ Finset.range (l j) := Finset.mem_range.2 (by omega)
      rw [← e] at h4
      rcases Finset.mem_union.1 h4 with h5 | h5
      · obtain ⟨y, hy, h6⟩ := Finset.mem_image.1 h5
        have hy := Finset.mem_range.1 hy
        have h7 := hk_dg l j y (by omega)
        refine ⟨(n - j.val, y), Finset.mem_filter.2 ⟨mem_dg.2 ⟨j, by omega, by omega⟩, by omega⟩, j, rfl, rfl⟩
      · exfalso
        obtain ⟨i, hi, h6⟩ := Finset.mem_image.1 h5
        have : l i < l j := hl (Finset.mem_Iio.1 hi)
        exact h3 (Finset.mem_image.2 ⟨i, Finset.mem_univ _, by omega⟩)
    choose! f hf1 hf2 using this
    unfold mult
    apply Finset.card_le_card_of_injOn f
    · intro v hv; exact hf1 v hv
    · intro v hv w hw hvw
      obtain ⟨j, e1, e2⟩ := hf2 v hv
      obtain ⟨j', e1', e2'⟩ := hf2 w hw
      rw [hvw, e2'] at e2
      have : j = j' := by ext; omega
      rw [← e1, ← e1', this]
theorem sqrt_ge_ev (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ Real.sqrt n :=
  (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop B

theorem poly_exp (k : ℕ) (C b : ℝ) (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, C * Real.sqrt n ^ k ≤ Real.exp (b * Real.sqrt n) := by
  filter_upwards [sqrt_ge_ev (|C| * (k+1).factorial / b^(k+1)), sqrt_ge_ev 0] with n h1 h0
  have h2 := Real.pow_div_factorial_le_exp (b * Real.sqrt n) (by positivity) (k+1)
  refine le_trans ?_ h2
  have hf : (0:ℝ) < (k+1).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [div_le_iff₀ (by positivity)] at h1
  rw [le_div_iff₀ hf]
  calc C * Real.sqrt n ^ k * (k+1).factorial ≤ |C| * Real.sqrt n ^ k * (k+1).factorial := by
        gcongr; exact le_abs_self C
    _ = (|C| * (k+1).factorial) * Real.sqrt n ^ k := by ring
    _ ≤ (Real.sqrt n * b^(k+1)) * Real.sqrt n ^ k := by gcongr
    _ = _ := by ring

theorem geo_exp {t : ℝ} (ht : 0 < t) (n : ℕ) : ∑ j ∈ Finset.range n, Real.exp (-(t * ((j:ℝ)+1))) ≤ 1 / t := by
  have h : ∑ j ∈ Finset.range n, Real.exp (-(t * ((j:ℝ)+1))) ≤ (1 - Real.exp (-(t * n))) / t := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      refine (add_le_add_left ih _).trans ?_
      rw [div_add' _ _ _ ht.ne']
      apply div_le_div_of_nonneg_right _ ht.le
      have h1 := Real.add_one_le_exp t
      have h2 : Real.exp (-(t * n)) = Real.exp (-(t * ((n:ℝ)+1))) * Real.exp t := by
        rw [← Real.exp_add]; ring_nf
      push_cast
      rw [h2]
      nlinarith [Real.exp_pos (-(t * ((n:ℝ)+1)))]
  refine h.trans ?_
  apply div_le_div_of_nonneg_right _ ht.le
  linarith [Real.exp_pos (-(t * n))]

theorem two_side (n : ℕ) (g : ℕ → ℝ) :
    ∑ v ∈ Finset.range (2*n+1), g (if v ≤ n then n - v else v - n) = g 0 + 2 * ∑ j ∈ Finset.range n, g (j+1) := by
  rw [show 2*n+1 = (n+1)+n by ring, Finset.sum_range_add]
  have h1 : ∑ v ∈ Finset.range (n+1), g (if v ≤ n then n - v else v - n) = ∑ v ∈ Finset.range (n+1), g v := by
    rw [← Finset.sum_range_reflect g (n+1)]
    apply Finset.sum_congr rfl
    intro v hv
    rw [if_pos (Nat.lt_succ_iff.1 (Finset.mem_range.1 hv))]
    congr 1
  have h2 : ∑ x ∈ Finset.range n, g (if n + 1 + x ≤ n then n - (n+1+x) else n + 1 + x - n) =
      ∑ x ∈ Finset.range n, g (x+1) := by
    apply Finset.sum_congr rfl
    intro v _
    rw [if_neg (by omega)]
    congr 1
    omega
  rw [h1, h2, Finset.sum_range_succ']
  ring

noncomputable def mu (s : ℝ) (n : ℕ) : ℝ :=
  ∑ v ∈ Finset.range (2*n+1), pp s n v * ((v:ℝ) - n) + ∑ v ∈ Finset.range (n+1), ((n:ℝ) - v)

theorem mu_eq (s : ℝ) (n : ℕ) :
    mu s n = 2 * ∑ j ∈ Finset.range n, ((j:ℝ)+1) / (1 + Real.exp (s * ((j:ℝ)+1))) := by
  have h := two_side n (fun j => (j:ℝ) / (1 + Real.exp (s * (j:ℝ))))
  simp only [Nat.cast_zero, zero_div, zero_add, Nat.cast_add, Nat.cast_one] at h
  rw [← h]
  unfold mu
  have h1 : ∑ v ∈ Finset.range (n+1), ((n:ℝ) - v) = ∑ v ∈ Finset.range (2*n+1), (if v ≤ n then ((n:ℝ) - v) else 0) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]; omega
  rw [h1, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  unfold pp
  by_cases hv : v ≤ n
  · rw [if_pos hv, if_pos hv, Nat.cast_sub hv]
    have : Real.exp (s * ((v:ℝ) - n)) = (Real.exp (s * ((n:ℝ) - v)))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [this]
    have := Real.exp_pos (s * ((n:ℝ) - v))
    field_simp
    ring
  · rw [if_neg hv, if_neg hv, Nat.cast_sub (by omega)]
    ring

theorem mean_exists (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, ∃ s : ℝ, 1/(10 * Real.sqrt n) ≤ s ∧ s ≤ 4 / Real.sqrt n ∧ mu s n = (1-ε) * n := by
  filter_upwards [sqrt_ge_ev 9] with n hn
  set T := Real.sqrt n with hT
  have hT0 : 0 < T := by linarith
  have hTn : T * T = n := Real.mul_self_sqrt (by positivity)
  have hle : 1/(10*T) ≤ 4/T := by
    rw [div_le_div_iff₀ (by positivity) hT0]; nlinarith
  have hcont : ContinuousOn (fun s => mu s n) (Set.Icc (1/(10*T)) (4/T)) := by
    apply Continuous.continuousOn
    simp only [mu_eq]
    apply continuous_const.mul
    apply continuous_finset_sum
    intro j _
    apply Continuous.div continuous_const (by fun_prop)
    intro s
    positivity
  have hlow : (1-ε)*n ≤ mu (1/(10*T)) n := by
    rw [mu_eq]
    set J := ⌊3*T⌋₊ with hJ
    have j1 : (J:ℝ) ≤ 3*T := Nat.floor_le (by positivity)
    have j2 : 3*T < J + 1 := Nat.lt_floor_add_one _
    have j3 : J ≤ n := by
      have : (J:ℝ) ≤ n := by nlinarith
      exact_mod_cast this
    have hs : ∑ j ∈ Finset.range J, ((j:ℝ)+1) / (5/2) ≤
        ∑ j ∈ Finset.range n, ((j:ℝ)+1) / (1 + Real.exp (1/(10*T) * ((j:ℝ)+1))) := by
      refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono j3) (fun j _ _ => by positivity))
      intro j hj
      have hj' : (j:ℝ) + 1 ≤ J := by exact_mod_cast Finset.mem_range.1 hj
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      have h2 : 1/(10*T) * ((j:ℝ)+1) ≤ 3/10 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]; linarith
      have h3 : Real.exp (3/10) ≤ 3/2 := by
        have h4 := Real.add_one_le_exp (-(3/10:ℝ))
        have h5 : Real.exp (3/10) * Real.exp (-(3/10)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (3/10)]
      linarith [Real.exp_le_exp.2 h2]
    have hsum : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((j:ℝ)+1) / (5/2) = (k:ℝ) * (k+1) / 5 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [hsum] at hs
    have : (3*T - 1) * (3*T) ≤ J * (J+1) := by
      apply mul_le_mul <;> nlinarith
    nlinarith
  have hup : mu (4/T) n ≤ (1-ε)*n := by
    rw [mu_eq]
    have hs : ∑ j ∈ Finset.range n, ((j:ℝ)+1) / (1 + Real.exp (4/T * ((j:ℝ)+1))) ≤
        ∑ j ∈ Finset.range n, (T/4) * Real.exp (-(2/T * ((j:ℝ)+1))) := by
      apply Finset.sum_le_sum
      intro j _
      rw [div_le_iff₀ (by positivity)]
      have e1 : Real.exp (4/T * ((j:ℝ)+1)) = Real.exp (2/T * ((j:ℝ)+1)) * Real.exp (2/T * ((j:ℝ)+1)) := by
        rw [← Real.exp_add]; ring_nf
      have e2 : Real.exp (-(2/T * ((j:ℝ)+1))) * Real.exp (2/T * ((j:ℝ)+1)) = 1 := by
        rw [← Real.exp_add]; simp
      have e3 : 2 * (2/T * ((j:ℝ)+1)) ≤ Real.exp (2/T * ((j:ℝ)+1)) := by
        have h := Real.quadratic_le_exp_of_nonneg (x := 2/T * ((j:ℝ)+1)) (by positivity)
        nlinarith [sq_nonneg (2/T * ((j:ℝ)+1) - 1)]
      have e4 : T/4 * (2 * (2/T * ((j:ℝ)+1))) = (j:ℝ)+1 := by field_simp; ring
      have e5 := Real.exp_pos (-(2/T * ((j:ℝ)+1)))
      calc (j:ℝ)+1 = T/4 * (2 * (2/T * ((j:ℝ)+1))) := e4.symm
        _ ≤ T/4 * Real.exp (2/T * ((j:ℝ)+1)) := by gcongr
        _ = T/4 * (Real.exp (-(2/T * ((j:ℝ)+1))) * Real.exp (2/T * ((j:ℝ)+1))) * Real.exp (2/T * ((j:ℝ)+1)) := by rw [e2]; ring
        _ ≤ _ := by rw [e1]; nlinarith [mul_pos hT0 e5]
    rw [← Finset.mul_sum] at hs
    have h2 := geo_exp (t := 2/T) (by positivity) n
    have h3 : T/4 * (1/(2/T)) = n/8 := by rw [← hTn]; field_simp; ring
    have h4 := hs.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ T/4))
    rw [h3] at h4
    have : (0:ℝ) ≤ n := by positivity
    nlinarith
  obtain ⟨s, hs, hs2⟩ := intermediate_value_Icc' hle hcont ⟨hup, hlow⟩
  exact ⟨s, hs.1, hs.2, hs2⟩

theorem pp_up (s : ℝ) (n v : ℕ) : pp s n v ≤ Real.exp (-(s * ((v:ℝ) - n))) := by
  unfold pp
  rw [Real.exp_neg, ← one_div]
  apply div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _)
  linarith

theorem pp_dn (s : ℝ) (n v : ℕ) : 1 - pp s n v ≤ Real.exp (-(s * ((n:ℝ) - v))) := by
  unfold pp
  have h := Real.exp_pos (s * ((v:ℝ) - n))
  have : Real.exp (-(s * ((n:ℝ) - v))) = Real.exp (s * ((v:ℝ) - n)) := by ring_nf
  rw [this, one_sub_div (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

theorem var_bound {s : ℝ} (hs : 0 < s) (n : ℕ) :
    ∑ v ∈ Finset.range (2*n+1), pp s n v * (1 - pp s n v) * ((v:ℝ) - n)^2 ≤ 32 / s^3 := by
  have h1 : ∑ v ∈ Finset.range (2*n+1), pp s n v * (1 - pp s n v) * ((v:ℝ) - n)^2 ≤
      ∑ v ∈ Finset.range (2*n+1), (fun j : ℕ => (j:ℝ)^2 * Real.exp (-(s * j))) (if v ≤ n then n - v else v - n) := by
    apply Finset.sum_le_sum
    intro v _
    have a1 := pp_up s n v
    have a2 := pp_dn s n v
    have a3 := pp_pos s n v
    have a4 := pp_le s n v
    simp only
    by_cases hv : v ≤ n
    · rw [if_pos hv, Nat.cast_sub hv]
      have : ((v:ℝ) - n)^2 = ((n:ℝ) - v)^2 := by ring
      rw [this, mul_comm]
      gcongr
      nlinarith
    · rw [if_neg hv, Nat.cast_sub (by omega), mul_comm]
      gcongr
      nlinarith
  refine h1.trans ?_
  rw [two_side n (fun j : ℕ => (j:ℝ)^2 * Real.exp (-(s * j)))]
  have h2 : ∑ j ∈ Finset.range n, (((j+1:ℕ):ℝ))^2 * Real.exp (-(s * ((j+1:ℕ):ℝ))) ≤
      ∑ j ∈ Finset.range n, 8/s^2 * Real.exp (-(s/2 * ((j:ℝ)+1))) := by
    apply Finset.sum_le_sum
    intro j _
    push_cast
    have e1 : Real.exp (-(s * ((j:ℝ)+1))) = Real.exp (-(s/2 * ((j:ℝ)+1))) * Real.exp (-(s/2 * ((j:ℝ)+1))) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (-(s/2 * ((j:ℝ)+1))) * Real.exp (s/2 * ((j:ℝ)+1)) = 1 := by
      rw [← Real.exp_add]; simp
    have e3 := Real.quadratic_le_exp_of_nonneg (x := s/2 * ((j:ℝ)+1)) (by positivity)
    have e4 := Real.exp_pos (-(s/2 * ((j:ℝ)+1)))
    have e5 : (s/2 * ((j:ℝ)+1))^2/2 * Real.exp (-(s/2 * ((j:ℝ)+1))) ≤ 1 := by
      have : (s/2 * ((j:ℝ)+1))^2/2 ≤ Real.exp (s/2 * ((j:ℝ)+1)) := by
        have : 0 ≤ s/2 * ((j:ℝ)+1) := by positivity
        linarith
      calc _ ≤ Real.exp (s/2 * ((j:ℝ)+1)) * Real.exp (-(s/2 * ((j:ℝ)+1))) := by gcongr
        _ = 1 := by rw [mul_comm]; exact e2
    have e6 : ((j:ℝ)+1)^2 = 8/s^2 * ((s/2 * ((j:ℝ)+1))^2/2) := by field_simp; ring
    rw [e1, e6]
    calc _ = 8/s^2 * ((s/2 * ((j:ℝ)+1))^2/2 * Real.exp (-(s/2 * ((j:ℝ)+1)))) * Real.exp (-(s/2 * ((j:ℝ)+1))) := by ring
      _ ≤ 8/s^2 * 1 * Real.exp (-(s/2 * ((j:ℝ)+1))) := by gcongr
      _ = _ := by ring
  rw [← Finset.mul_sum] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left (geo_exp (t := s/2) (by positivity) n) (by positivity : 0 ≤ 8/s^2))
  have h4 : 8/s^2 * (1/(s/2)) = 16/s^3 := by field_simp; ring
  rw [h4] at h3
  have h5 : 32/s^3 = 2*(16/s^3) := by ring
  rw [h5]
  simp only [Nat.cast_zero]
  linarith

theorem lower_count (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1/4) :
    ∀ᶠ n : ℕ in atTop, ∃ s : ℝ, 1/(10 * Real.sqrt n) ≤ s ∧ s ≤ 4 / Real.sqrt n ∧
      1/2 ≤ ((2*n+2) * ((n+1) * (shapes n).card) : ℝ) * (Real.exp (-s * n) * Zi s n) * Real.exp (8 * ε * Real.sqrt n) := by
  filter_upwards [mean_exists ε h0 h1, sqrt_ge_ev (64000/ε^2), sqrt_ge_ev 9] with n h hbig h9
  obtain ⟨s, hs1, hs2, hmu⟩ := h
  refine ⟨s, hs1, hs2, ?_⟩
  set T := Real.sqrt n with hT
  have hT0 : 0 < T := by linarith
  have hTn : T * T = n := Real.mul_self_sqrt (by positivity)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  have hn2 : 2 ≤ n := by
    have : (2:ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  set R := Finset.range (2*n+1) with hR
  have hvar := PP_var (pp s n) (fun v => (v:ℝ) - n) R
  have hvb := var_bound hs0 n
  rw [← hR, ← hvar] at hvb
  have hE : ∀ X : Finset ℕ, ∑ v ∈ X, ((v:ℝ) - n) - ∑ v ∈ R, pp s n v * ((v:ℝ) - n) = En n X - (1-ε)*n := by
    intro X; rw [← hmu]; unfold En mu; ring
  simp only [hE] at hvb
  have hP0 : ∀ X, 0 ≤ PP (pp s n) R X := PP_nonneg (fun v => (pp_pos s n v).le) (pp_le s n) R
  have hone := PP_one (pp s n) R
  have hdec : 1 ≤ ∑ X ∈ R.powerset.filter (fun X => En n X ≤ n), Real.exp (-s*n) * Zi s n * Real.exp (8*ε*T) + 1/2 := by
    rw [Finset.sum_filter]
    have hvb2 : ∑ X ∈ R.powerset, PP (pp s n) R X * (En n X - (1-ε)*n)^2 / (ε*n)^2 ≤ 1/2 := by
      rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
      refine hvb.trans ?_
      have a1 : 1 ≤ s * (10*T) := by rwa [div_le_iff₀ (by positivity)] at hs1
      have a2 : 1 ≤ (s*(10*T))^3 := one_le_pow₀ a1
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hbig
      have a3 : 32 ≤ 32 * (s*(10*T))^3 := by linarith
      refine a3.trans ?_
      rw [← hTn]
      have : 32 * (s*(10*T))^3 = 32000 * (s^3 * T^3) := by ring
      rw [this]
      have : 1/2 * (ε * (T*T))^2 * s^3 = (T * ε^2) * (s^3*T^3) / 2 := by ring
      rw [this]
      have : 0 < s^3*T^3 := by positivity
      nlinarith
    calc (1:ℝ) = ∑ X ∈ R.powerset, PP (pp s n) R X := hone.symm
      _ ≤ ∑ X ∈ R.powerset, ((if En n X ≤ n then Real.exp (-s*n) * Zi s n * Real.exp (8*ε*T) else 0) +
          PP (pp s n) R X * (En n X - (1-ε)*n)^2 / (ε*n)^2) := by
        apply Finset.sum_le_sum
        intro X hX
        by_cases hc : (ε*n)^2 ≤ (En n X - (1-ε)*n)^2
        · have : PP (pp s n) R X ≤ PP (pp s n) R X * (En n X - (1-ε)*n)^2 / (ε*n)^2 := by
            rw [le_div_iff₀ (by positivity)]
            exact mul_le_mul_of_nonneg_left hc (hP0 X)
          have h3 : (0:ℝ) ≤ if En n X ≤ n then Real.exp (-s*n) * Zi s n * Real.exp (8*ε*T) else 0 := by
            have := Zi_pos s n
            split_ifs <;> positivity
          linarith
        · have h2 := abs_lt_of_sq_lt_sq (not_le.1 hc) (by positivity)
          rw [abs_lt] at h2
          rw [if_pos (by linarith)]
          have h3 : 0 ≤ PP (pp s n) R X * (En n X - (1-ε)*n)^2 / (ε*n)^2 := by
            have := hP0 X
            positivity
          have h4 : PP (pp s n) R X ≤ Real.exp (-s*n) * Zi s n * Real.exp (8*ε*T) := by
            rw [PP_eq s n (Finset.mem_powerset.1 hX)]
            have := Zi_pos s n
            have h5 : Real.exp (-s * En n X) ≤ Real.exp (-s*n) * Real.exp (8*ε*T) := by
              rw [← Real.exp_add]
              apply Real.exp_le_exp.2
              have h6 : s * n ≤ 4 * T := by
                rw [le_div_iff₀ hT0] at hs2
                rw [← hTn]; nlinarith
              nlinarith
            calc _ ≤ (Real.exp (-s*n) * Real.exp (8*ε*T)) * Zi s n := by gcongr
              _ = _ := by ring
          linarith
      _ ≤ _ := by rw [Finset.sum_add_distrib]; linarith
  rw [Finset.sum_const, nsmul_eq_mul] at hdec
  have hc := count_low n hn2
  have hc' : ((R.powerset.filter (fun X => En n X ≤ n)).card : ℝ) ≤ (2*n+2) * ((n+1) * (shapes n).card) := by
    exact_mod_cast hc
  have hz := Zi_pos s n
  have := mul_le_mul_of_nonneg_right hc' (by positivity : 0 ≤ Real.exp (-s*n) * Zi s n * Real.exp (8*ε*T))
  nlinarith
theorem digit_uniq {h p p' v v' : ℕ} (hv : v < h) (hv' : v' < h) (e : p*h+v = p'*h+v') : p = p' ∧ v = v' := by
  have hh : 0 < h := by omega
  have h1 : (p*h+v)/h = p := by rw [mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt hv, add_zero]
  have h2 : (p'*h+v')/h = p' := by rw [mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt hv', add_zero]
  have : p = p' := by rw [← h1, ← h2, e]
  subst this
  exact ⟨rfl, by omega⟩

/-- pair sites -/
theorem exists_J (n h : ℕ) (hh : 1 ≤ h) (T : ℝ) (hT : 9 ≤ T) (hTn : T * T = n) (hhT : (h:ℝ) ≤ T) :
    ∃ J : Finset ℕ, T ≤ J.card ∧ ∀ a ∈ J, n + h ≤ a ∧ (a:ℝ) ≤ n + 4 * T ∧ a - h ∉ J := by
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  set U := ⌈T/h⌉₊ with hU
  have u1 : T / h ≤ U := Nat.le_ceil _
  have u2 : (U:ℝ) < T/h + 1 := Nat.ceil_lt_add_one (by positivity)
  have u3 : T ≤ U * h := by rwa [div_le_iff₀ hh0] at u1
  have u4 : (U:ℝ) * h ≤ 2*T := by
    have : (U:ℝ) * h ≤ (T/h+1) * h := by gcongr
    have e : (T/h+1)*h = T + h := by field_simp
    linarith
  refine ⟨(Finset.range U ×ˢ Finset.range h).image (fun x => n + ((2*x.1+1)*h + x.2)), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range, Finset.card_range]
    · push_cast; exact u3
    · rintro ⟨u, v⟩ hx ⟨u', v'⟩ hy e
      have hx := Finset.mem_product.1 (Finset.mem_coe.1 hx)
      have hy := Finset.mem_product.1 (Finset.mem_coe.1 hy)
      simp only [Finset.mem_range] at hx hy e
      have := digit_uniq hx.2 hy.2 (Nat.add_left_cancel e)
      rw [Prod.mk.injEq]; omega
  · intro a ha
    obtain ⟨⟨u, v⟩, hx, rfl⟩ := Finset.mem_image.1 ha
    have hx := Finset.mem_product.1 hx
    simp only [Finset.mem_range] at hx
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨?_, ?_, ?_⟩
    · simp only; nlinarith
    · have : (2*u+1)*h + v ≤ 2*(U*h) := by
        have : (u+1)*h ≤ U*h := Nat.mul_le_mul_right _ hx1
        nlinarith
      have : (((2*u+1)*h + v : ℕ):ℝ) ≤ 2*(U*h) := by exact_mod_cast this
      push_cast at this ⊢
      linarith
    · intro hc
      obtain ⟨⟨u', v'⟩, hy, e⟩ := Finset.mem_image.1 hc
      have hy := Finset.mem_product.1 hy
      simp only [Finset.mem_range] at hy e
      have e2 : (2*u+1)*h = 2*u*h + h := by ring
      have e3 : (2*u'+1)*h + v' = 2*u*h + v := by omega
      have := digit_uniq hy.2 hx2 e3
      omega

set_option maxHeartbeats 1000000 in
theorem upper_bad (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ s : ℝ,
    1/(10 * Real.sqrt n) ≤ s → s ≤ 4 / Real.sqrt n →
      (((shapes n).filter (fun S => ¬ good (1/(8*(1+Real.exp 16))) η n S)).card : ℝ) * (Real.exp (-s*n) * Zi s n) ≤
        2 * (2*n+1) * Real.exp (-(η/20 * Real.sqrt n)) + Real.sqrt n * Real.exp (-(1/(8*(1+Real.exp 16)) * Real.sqrt n)) := by
  filter_upwards [sqrt_ge_ev 9] with n h9 s hs1 hs2
  set T := Real.sqrt n with hT
  have hT0 : 0 < T := by linarith
  have hTn : T * T = n := Real.mul_self_sqrt (by positivity)
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) hs1
  set a := 1/(8*(1+Real.exp 16)) with ha
  have ha0 : 0 < a := by positivity
  set R := Finset.range (2*n+1) with hR
  have hJ : ∀ h : ℕ, ∃ J : Finset ℕ, 1 ≤ h → (h:ℝ) ≤ T → (T ≤ J.card ∧ ∀ b ∈ J, n + h ≤ b ∧ (b:ℝ) ≤ n + 4 * T ∧ b - h ∉ J) := by
    intro h
    by_cases hc : 1 ≤ h ∧ (h:ℝ) ≤ T
    · obtain ⟨J, hJ⟩ := exists_J n h hc.1 T h9 hTn hc.2
      exact ⟨J, fun _ _ => hJ⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ hc⟩
  choose J hJ using hJ
  have hP0 : ∀ X, 0 ≤ PP (pp s n) R X := PP_nonneg (fun v => (pp_pos s n v).le) (pp_le s n) R
  have hst : 1 ≤ s * (10*T) := by rwa [div_le_iff₀ (by positivity)] at hs1
  -- the mass of the three kinds of bad events
  have m1 : ∀ v ∈ R, ∑ X ∈ R.powerset, PP (pp s n) R X * (if (n:ℝ) + η*n/2 ≤ v ∧ v ∈ X then 1 else 0) ≤ Real.exp (-(η/20*T)) := by
    intro v hv
    by_cases hc : (n:ℝ) + η*n/2 ≤ v
    · simp only [hc, true_and]
      rw [PP_site _ _ hv]
      refine (pp_up s n v).trans (Real.exp_le_exp.2 ?_)
      have : η * n / 2 ≤ (v:ℝ) - n := by linarith
      have h3 : s * (η*n/2) ≤ s * ((v:ℝ) - n) := by gcongr
      have h4 : s * (η*n/2) = (s*(10*T)) * (η/20*T) := by rw [← hTn]; ring
      have h5 : 0 ≤ η/20*T := by positivity
      nlinarith
    · simp only [hc, false_and, if_false, mul_zero, Finset.sum_const_zero]
      positivity
  have m2 : ∀ v ∈ R, ∑ X ∈ R.powerset, PP (pp s n) R X * (if (v:ℝ) + η*n/2 ≤ n ∧ v ∉ X then 1 else 0) ≤ Real.exp (-(η/20*T)) := by
    intro v hv
    by_cases hc : (v:ℝ) + η*n/2 ≤ n
    · have e : ∀ X ∈ R.powerset, PP (pp s n) R X * (if (v:ℝ) + η*n/2 ≤ n ∧ v ∉ X then 1 else 0) =
          PP (pp s n) R X - PP (pp s n) R X * (if v ∈ X then 1 else 0) := by
        intro X _
        by_cases h : v ∈ X <;> simp [hc, h]
      rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, PP_site _ _ hv, PP_one]
      refine (pp_dn s n v).trans (Real.exp_le_exp.2 ?_)
      have : η * n / 2 ≤ (n:ℝ) - v := by linarith
      have h3 : s * (η*n/2) ≤ s * ((n:ℝ) - v) := by gcongr
      have h4 : s * (η*n/2) = (s*(10*T)) * (η/20*T) := by rw [← hTn]; ring
      have h5 : 0 ≤ η/20*T := by positivity
      nlinarith
    · simp only [hc, false_and, if_false, mul_zero, Finset.sum_const_zero]
      positivity
  have m3 : ∀ h ∈ Finset.Icc 1 ⌊T⌋₊, ∑ X ∈ R.powerset, PP (pp s n) R X * (Real.exp (a*T) *
      ∏ b ∈ J h, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1)) ≤ Real.exp (-(a*T)) := by
    intro h hh
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hh
    have h2' : (h:ℝ) ≤ T := (Nat.le_floor_iff hT0.le).1 h2
    obtain ⟨hc, hJ'⟩ := hJ h h1 h2'
    have hp := PP_pairs (p := pp s n) (fun v => (pp_pos s n v).le) (pp_le s n) h (4*a) (by
      rw [ha]
      have := Real.exp_pos 16
      rw [← mul_div_assoc, div_le_one (by positivity)]; linarith) (J h) R (by
      intro b hb
      obtain ⟨k1, k2, k3⟩ := hJ' b hb
      have k4 : (b:ℝ) ≤ 2*n := by nlinarith
      have k5 : b ≤ 2*n := by exact_mod_cast k4
      refine ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega), k3, by omega, ?_⟩
      have k6 : 1/2 ≤ 1 - pp s n (b-h) := by
        have k7 : (0:ℝ) ≤ ((b-h:ℕ):ℝ) - n := by
          have : (n:ℝ) ≤ ((b-h:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ b-h)
          linarith
        have k8 : 1 ≤ Real.exp (s * (((b-h:ℕ):ℝ) - n)) := Real.one_le_exp (by positivity)
        have : pp s n (b-h) ≤ 1/2 := by
          unfold pp
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        linarith
      have k9 : 1/(1+Real.exp 16) ≤ pp s n b := by
        unfold pp
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        have : s * ((b:ℝ) - n) ≤ 16 := by
          have q1 : (b:ℝ) - n ≤ 4*T := by linarith
          have q2 : s * T ≤ 4 := by rwa [le_div_iff₀ hT0] at hs2
          have q3 : s * ((b:ℝ) - n) ≤ s * (4*T) := by gcongr
          linarith
        linarith [Real.exp_le_exp.2 this]
      calc 4*a = 1/(1+Real.exp 16) * (1/2) := by rw [ha]; field_simp; ring
        _ ≤ _ := by gcongr; exact (pp_pos s n b).le)
    have e : ∑ X ∈ R.powerset, PP (pp s n) R X * (Real.exp (a*T) *
        ∏ b ∈ J h, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1)) =
        Real.exp (a*T) * ∑ X ∈ R.powerset, PP (pp s n) R X * ∏ b ∈ J h, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun X _ => by ring)
    rw [e]
    have a1 : a ≤ 1/8 := by
      rw [ha]
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      linarith [Real.exp_pos 16]
    have h3 : (1 - 4*a/2)^(J h).card ≤ Real.exp (-(2*a*T)) := by
      calc (1 - 4*a/2)^(J h).card ≤ (Real.exp (-(2*a)))^(J h).card := by
            apply pow_le_pow_left₀ (by linarith)
            have := Real.add_one_le_exp (-(2*a)); linarith
        _ = Real.exp (-(2*a*(J h).card)) := by rw [← Real.exp_nat_mul]; ring_nf
        _ ≤ _ := by apply Real.exp_le_exp.2; nlinarith
    calc _ ≤ Real.exp (a*T) * Real.exp (-(2*a*T)) := by gcongr; exact hp.trans h3
      _ = _ := by rw [← Real.exp_add]; ring_nf
  -- each bad shape is caught
  have hl : ∀ S ∈ (shapes n).filter (fun S => ¬ good a η n S), ∃ X ∈ R.powerset, (∃ l : Fin (n+1) → ℕ, StrictMono l ∧ dg n l = S ∧ X = Finset.univ.image l) ∧
      PP (pp s n) R X = Real.exp (-s*n) * Zi s n ∧
      1 ≤ ∑ v ∈ R, (if (n:ℝ) + η*n/2 ≤ v ∧ v ∈ X then (1:ℝ) else 0) + ∑ v ∈ R, (if (v:ℝ) + η*n/2 ≤ n ∧ v ∉ X then (1:ℝ) else 0) +
        ∑ h ∈ Finset.Icc 1 ⌊T⌋₊, Real.exp (a*T) * ∏ b ∈ J h, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1) := by
    intro S hS
    obtain ⟨hS1, hS2⟩ := Finset.mem_filter.1 hS
    obtain ⟨l, hl, hd⟩ := exists_l hS1
    have hcard : (dg n l).card = n := by rw [hd]; exact (shapes_iff.1 hS1).2
    have hXR : Finset.univ.image l ⊆ R := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
      have h1 := card_dg n l
      rw [hcard] at h1
      have h2 : l j - j.val ≤ ∑ i, (l i - i.val) :=
        Finset.single_le_sum (f := fun i : Fin (n+1) => l i - i.val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      rw [hR, Finset.mem_range]
      omega
    obtain ⟨bh1, bh2⟩ := beta_hooks hl
    refine ⟨Finset.univ.image l, Finset.mem_powerset.2 hXR, ⟨l, hl, hd, rfl⟩, ?_, ?_⟩
    · rw [PP_eq s n hXR, En_image hl, hcard]
      simp
    · generalize Finset.univ.image l = X at *
      have p1 : 0 ≤ ∑ v ∈ R, (if (n:ℝ) + η*n/2 ≤ v ∧ v ∈ X then (1:ℝ) else 0) :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      have p2 : 0 ≤ ∑ v ∈ R, (if (v:ℝ) + η*n/2 ≤ n ∧ v ∉ X then (1:ℝ) else 0) :=
        Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      have p3' : ∀ h, 0 ≤ Real.exp (a*T) * ∏ b ∈ J h, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1) := fun h =>
        mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num))
      have p3 : 0 ≤ ∑ h ∈ Finset.Icc 1 ⌊T⌋₊, Real.exp (a*T) * ∏ b ∈ J h, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1) :=
        Finset.sum_nonneg (fun h _ => p3' h)
      rw [good, not_and_or] at hS2
      rcases hS2 with hS2 | hS2
      · push Not at hS2
        obtain ⟨p, hp, hp2⟩ := hS2
        rw [← hd] at hp hp2
        obtain ⟨v, hv, hv1, hv2⟩ := bh1 p hp
        by_cases hc : (n:ℝ) + η*n/2 ≤ v
        · have := Finset.single_le_sum (f := fun v : ℕ => if (n:ℝ) + η*n/2 ≤ v ∧ v ∈ X then (1:ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (hXR hv)
          rw [if_pos ⟨hc, hv⟩] at this
          linarith
        · have hu : v - hk (dg n l) p ∈ R := by
            have := Finset.mem_range.1 (hXR hv)
            exact Finset.mem_range.2 (by omega)
          have := Finset.single_le_sum (f := fun v : ℕ => if (v:ℝ) + η*n/2 ≤ n ∧ v ∉ X then (1:ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hu
          rw [if_pos ⟨by rw [Nat.cast_sub hv1]; linarith, hv2⟩] at this
          linarith
      · push Not at hS2
        obtain ⟨h, h1, h2, h3⟩ := hS2
        have hh : h ∈ Finset.Icc 1 ⌊T⌋₊ := Finset.mem_Icc.2 ⟨h1, (Nat.le_floor_iff hT0.le).2 h2⟩
        have := Finset.single_le_sum (f := fun h : ℕ => Real.exp (a*T) * ∏ b ∈ J h, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1))
            (fun h _ => p3' h) hh
        have key : 1 ≤ Real.exp (a*T) * ∏ b ∈ J h, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1) := by
          rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
          have q1 : ((J h).filter (fun b => b ∈ X ∧ b - h ∉ X)).card ≤ mult (dg n l) h := by
            refine le_trans (Finset.card_le_card ?_) (bh2 h h1)
            intro b hb
            obtain ⟨g1, g2, g3⟩ := Finset.mem_filter.1 hb
            have := ((hJ h h1 h2).2 b g1).1
            exact Finset.mem_filter.2 ⟨g2, by omega, g3⟩
          rw [← hd] at h3
          have q2 : (((J h).filter (fun b => b ∈ X ∧ b - h ∉ X)).card : ℝ) ≤ a*T := by
            have : (((J h).filter (fun b => b ∈ X ∧ b - h ∉ X)).card : ℝ) ≤ mult (dg n l) h := by exact_mod_cast q1
            linarith
          have q3 : Real.exp (-1) ≤ 1/2 := by
            rw [Real.exp_neg, ← one_div]
            apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
            have := Real.add_one_le_exp (1:ℝ); linarith
          calc (1:ℝ) = Real.exp (a*T) * Real.exp (-(a*T)) := by rw [← Real.exp_add]; simp
            _ ≤ Real.exp (a*T) * Real.exp (((J h).filter (fun b => b ∈ X ∧ b - h ∉ X)).card * (-1)) := by
              gcongr; linarith
            _ ≤ _ := by
              rw [Real.exp_nat_mul]; gcongr
        linarith
  choose! X hX1 hX2 hX3 hX4 using hl
  have hinj : Set.InjOn X ((shapes n).filter (fun S => ¬ good a η n S)) := by
    intro S hS S' hS' e
    obtain ⟨l, h1, h2, h3⟩ := hX2 S hS
    obtain ⟨l', h1', h2', h3'⟩ := hX2 S' hS'
    rw [h3, h3'] at e
    have : l = l' := (h1.range_inj h1').1 (by
      have := congrArg (fun X : Finset ℕ => (X : Set ℕ)) e
      simpa using this)
    rw [← h2, ← h2', this]
  have hfin : (((shapes n).filter (fun S => ¬ good a η n S)).card : ℝ) * (Real.exp (-s*n) * Zi s n) ≤
      ∑ X ∈ R.powerset, PP (pp s n) R X * (∑ v ∈ R, (if (n:ℝ) + η*n/2 ≤ v ∧ v ∈ X then (1:ℝ) else 0) + ∑ v ∈ R, (if (v:ℝ) + η*n/2 ≤ n ∧ v ∉ X then (1:ℝ) else 0) +
        ∑ h ∈ Finset.Icc 1 ⌊T⌋₊, Real.exp (a*T) * ∏ b ∈ J h, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    have hnn : ∀ X, 0 ≤ PP (pp s n) R X * (∑ v ∈ R, (if (n:ℝ) + η*n/2 ≤ v ∧ v ∈ X then (1:ℝ) else 0) + ∑ v ∈ R, (if (v:ℝ) + η*n/2 ≤ n ∧ v ∉ X then (1:ℝ) else 0) +
        ∑ h ∈ Finset.Icc 1 ⌊T⌋₊, Real.exp (a*T) * ∏ b ∈ J h, (if b ∈ X ∧ b - h ∉ X then (1/2:ℝ) else 1)) := by
      intro X
      refine mul_nonneg (hP0 X) (add_nonneg (add_nonneg ?_ ?_) ?_)
      · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      · exact Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
      · exact Finset.sum_nonneg (fun _ _ => mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num)))
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (s := ((shapes n).filter (fun S => ¬ good a η n S)).image X)
      (Finset.image_subset_iff.2 hX1) (fun X _ _ => hnn X))
    rw [Finset.sum_image hinj]
    apply Finset.sum_le_sum
    intro S hS
    have h1 := hX4 S hS
    have h2 := hP0 (X S)
    rw [← hX3 S hS]
    nlinarith
  refine hfin.trans ?_
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := R.powerset) (t := R), Finset.sum_comm (s := R.powerset) (t := Finset.Icc 1 ⌊T⌋₊)]
  have f1 := Finset.sum_le_sum m1
  have f2 := Finset.sum_le_sum m2
  have f3 := Finset.sum_le_sum m3
  rw [Finset.sum_const, nsmul_eq_mul, hR, Finset.card_range, ← hR] at f1 f2
  rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc] at f3
  have f4 : ((⌊T⌋₊ + 1 - 1 : ℕ) : ℝ) * Real.exp (-(a*T)) ≤ T * Real.exp (-(a*T)) := by
    gcongr
    simpa using Nat.floor_le hT0.le
  push_cast at f1 f2
  linarith

set_option maxHeartbeats 1000000 in
theorem short_hooks : ∃ a : ℝ, 0 < a ∧ ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    (((shapes n).filter (fun s => ¬ good a η n s)).card : ℝ) ≤
      Real.exp (-c * Real.sqrt n) * (shapes n).card := by
  refine ⟨1/(8*(1+Real.exp 16)), by positivity, ?_⟩
  intro η hη
  set a := 1/(8*(1+Real.exp 16)) with ha
  have ha0 : 0 < a := by positivity
  set c0 := min a (η/20) with hc0
  have c0p : 0 < c0 := lt_min ha0 (by positivity)
  set ε := min (1/4) (c0/32) with hε
  have ε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have ε1 : ε ≤ c0/32 := min_le_right _ _
  refine ⟨c0/2, by positivity, ?_⟩
  filter_upwards [upper_bad η hη, lower_count ε ε0 (min_le_left _ _), sqrt_ge_ev 9,
    poly_exp 6 112 (c0/4) (by positivity)] with n h1 h2 h9 h4
  obtain ⟨s, hs1, hs2, h2⟩ := h2
  have h1 := h1 s hs1 hs2
  rw [← ha] at h1
  set T := Real.sqrt n with hT
  have hT0 : 0 < T := by linarith
  have hTn : T * T = n := Real.mul_self_sqrt (by positivity)
  set w := Real.exp (-s*n) * Zi s n with hw
  have hw0 : 0 < w := mul_pos (Real.exp_pos _) (Zi_pos _ _)
  set N := ((shapes n).card : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hn1 : (1:ℝ) ≤ n := by nlinarith
  have b1 : 2 * (2*n+1) * Real.exp (-(η/20*T)) + T * Real.exp (-(a*T)) ≤ 7 * n * Real.exp (-(c0*T)) := by
    have e1 : Real.exp (-(η/20*T)) ≤ Real.exp (-(c0*T)) := by
      apply Real.exp_le_exp.2; have := min_le_right a (η/20); nlinarith
    have e2 : Real.exp (-(a*T)) ≤ Real.exp (-(c0*T)) := by
      apply Real.exp_le_exp.2; have := min_le_left a (η/20); nlinarith
    have e3 := Real.exp_pos (-(c0*T))
    have e4 : T ≤ n := by nlinarith
    calc _ ≤ 2 * (2*n+1) * Real.exp (-(c0*T)) + n * Real.exp (-(c0*T)) := by gcongr
      _ ≤ _ := by nlinarith
  have b2 : Real.exp (8*ε*T) ≤ Real.exp (c0*T/4) := by
    apply Real.exp_le_exp.2; nlinarith
  have b3 : 1 ≤ 8 * n^2 * 2 * N * w * Real.exp (c0*T/4) := by
    have g1 : ((2*n+2) * ((n+1) * N) : ℝ) ≤ 8 * n^2 * N := by nlinarith [mul_nonneg hN0 (by nlinarith : (0:ℝ) ≤ 8*n^2 - (2*n+2)*(n+1))]
    have g2 : ((2*n+2) * ((n+1) * N) : ℝ) * w * Real.exp (8*ε*T) ≤ 8 * n^2 * N * w * Real.exp (c0*T/4) :=
      mul_le_mul (mul_le_mul_of_nonneg_right g1 hw0.le) b2 (Real.exp_pos _).le (mul_nonneg (mul_nonneg (by positivity) hN0) hw0.le)
    linarith
  have b4 : 112 * n^3 ≤ Real.exp (c0/4*T) := by
    refine le_trans (le_of_eq ?_) h4
    rw [← hTn]; ring
  apply le_of_mul_le_mul_right _ hw0
  refine (h1.trans b1).trans ?_
  have e0 := Real.exp_pos (-(c0*T))
  calc 7 * n * Real.exp (-(c0*T)) = 7 * n * Real.exp (-(c0*T)) * 1 := by ring
    _ ≤ 7 * n * Real.exp (-(c0*T)) * (8 * n^2 * 2 * N * w * Real.exp (c0*T/4)) := by gcongr
    _ = (112 * n^3) * (Real.exp (-(c0*T)) * Real.exp (c0*T/4)) * N * w := by ring
    _ ≤ Real.exp (c0/4*T) * (Real.exp (-(c0*T)) * Real.exp (c0*T/4)) * N * w := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf

/- Fourier criterion -/
noncomputable def WW (θ : ℝ) : ℝ := 2 - 2 * Real.cos θ

theorem WW_nonneg (θ : ℝ) : 0 ≤ WW θ := by unfold WW; linarith [Real.cos_le_one θ]
theorem WW_le (θ : ℝ) : WW θ ≤ θ^2 := by
  unfold WW; linarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
theorem WW_ge {θ : ℝ} (h : |θ| ≤ 1) : θ^2/2 ≤ WW θ := by
  have := Real.cos_bound h
  rw [abs_le] at this
  have h4 : |θ|^4 = θ^2 * θ^2 := by
    rw [show |θ|^4 = (|θ|^2)^2 by ring, sq_abs]; ring
  have h2 : θ^2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
  unfold WW
  rw [h4] at this
  nlinarith [this.2, sq_nonneg θ]
theorem WW_cont : Continuous WW := by unfold WW; fun_prop

theorem gauss_moment {V : ℝ} (hV : 0 < V) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ θ in (0:ℝ)..ρ, θ * Real.exp (-(V*θ^2/8)) ≤ 4 / V := by
  have h : ∀ θ ∈ Set.uIcc (0:ℝ) ρ, HasDerivAt (fun θ : ℝ => -(4/V) * Real.exp (-(V*θ^2/8))) (θ * Real.exp (-(V*θ^2/8))) θ := by
    intro θ _
    have h1 : HasDerivAt (fun θ : ℝ => -(V*θ^2/8)) (-(V*(2*θ)/8)) θ := by
      have := (((hasDerivAt_pow 2 θ).const_mul V).div_const 8).fun_neg
      simpa using this
    have h2 := h1.exp.const_mul (-(4/V))
    have h3 : 4/V*V = 4 := by field_simp
    have e : θ * Real.exp (-(V*θ^2/8)) = -(4/V) * (Real.exp (-(V*θ^2/8)) * (-(V*(2*θ)/8))) := by
      linear_combination (-(Real.exp (-(V*θ^2/8))*θ/4)) * h3
    rw [e]
    exact h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h (by apply Continuous.intervalIntegrable; fun_prop)]
  have := Real.exp_pos (-(V*ρ^2/8))
  have h4 : 0 < 4/V := by positivity
  simp
  nlinarith

theorem crit : ∃ c0 : ℝ, 0 < c0 ∧ ∀ (φ : ℝ → ℂ) (V B ρ : ℝ) (E : ℂ), Continuous φ → 0 < V → 0 ≤ B → 0 < ρ → ρ ≤ 1 →
    (∀ θ : ℝ, |θ| ≤ ρ → ∃ r : ℂ, φ θ = Complex.exp (-(V*θ^2/2 : ℝ) + r) ∧ ‖r‖ ≤ B * |θ|^3) →
    B * ρ ≤ V/4 → 1 ≤ ρ * Real.sqrt V → B ≤ c0 * (V * Real.sqrt V) → ‖E‖ ≤ c0 / (V * Real.sqrt V) →
    0 < ((∫ θ in (-ρ)..ρ, (WW θ : ℂ) * φ θ) + E).re := by
  refine ⟨1/1000000, by norm_num, ?_⟩
  intro φ V B ρ E hφ hV hB hρ hρ1 hexp hBρ hρV hBV hE
  set σ := Real.sqrt V with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hV
  have hσ2 : σ * σ = V := Real.mul_self_sqrt hV.le
  -- pointwise
  have hpt : ∀ θ : ℝ, |θ| ≤ ρ → Real.exp (-(V*θ^2/2)) - B * |θ|^3 * Real.exp (-(V*θ^2/4)) ≤ (φ θ).re := by
    intro θ hθ
    obtain ⟨r, h1, h2⟩ := hexp θ hθ
    have h3 : ‖r‖ ≤ V*θ^2/4 := by
      refine h2.trans ?_
      have : B * |θ|^3 = (B * |θ|) * θ^2 := by rw [← sq_abs]; ring
      rw [this]
      have : B * |θ| ≤ V/4 := (mul_le_mul_of_nonneg_left hθ hB).trans hBρ
      nlinarith [sq_nonneg θ]
    have h4 : ‖Complex.exp r - 1‖ ≤ ‖r‖ * Real.exp ‖r‖ := by
      have := Complex.norm_exp_sub_sum_le_norm_mul_exp r 1
      simpa using this
    have h5 : φ θ - (Real.exp (-(V*θ^2/2)) : ℂ) = (Real.exp (-(V*θ^2/2)) : ℂ) * (Complex.exp r - 1) := by
      rw [h1, Complex.exp_add]; push_cast; ring
    have h6 : ‖φ θ - (Real.exp (-(V*θ^2/2)) : ℂ)‖ ≤ B * |θ|^3 * Real.exp (-(V*θ^2/4)) := by
      rw [h5, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc _ ≤ Real.exp (-(V*θ^2/2)) * ((B*|θ|^3) * Real.exp (V*θ^2/4)) := by
            gcongr
            exact h4.trans (by gcongr)
        _ = B * |θ|^3 * (Real.exp (-(V*θ^2/2)) * Real.exp (V*θ^2/4)) := by ring
        _ = _ := by rw [← Real.exp_add]; ring_nf
    have h7 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h6)).1
    rw [Complex.sub_re, Complex.ofReal_re] at h7
    linarith
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun θ => WW θ * (φ θ).re) MeasureTheory.volume a b := fun a b =>
    (WW_cont.mul (Complex.continuous_re.comp hφ)).intervalIntegrable a b
  have hre : (∫ θ in (-ρ)..ρ, (WW θ : ℂ) * φ θ).re = ∫ θ in (-ρ)..ρ, WW θ * (φ θ).re := by
    have h := Complex.reCLM.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (a := -ρ) (b := ρ)
      (f := fun θ => (WW θ : ℂ) * φ θ) (((Complex.continuous_ofReal.comp WW_cont).mul hφ).intervalIntegrable _ _)
    simp only [Complex.reCLM_apply] at h
    rw [← h]
    apply intervalIntegral.integral_congr
    intro θ _
    simp
  -- error term pointwise
  have herr : ∀ θ : ℝ, WW θ * (B * |θ|^3 * Real.exp (-(V*θ^2/4))) ≤ (128*B/V^2) * (|θ| * Real.exp (-(V*θ^2/8))) := by
    intro θ
    have e1 : Real.exp (-(V*θ^2/4)) = Real.exp (-(V*θ^2/8)) * Real.exp (-(V*θ^2/8)) := by rw [← Real.exp_add]; ring_nf
    have e2 := Real.quadratic_le_exp_of_nonneg (x := V*θ^2/8) (by positivity)
    have e3 : (V*θ^2/8)^2/2 * Real.exp (-(V*θ^2/8)) ≤ 1 := by
      have : Real.exp (V*θ^2/8) * Real.exp (-(V*θ^2/8)) = 1 := by rw [← Real.exp_add]; simp
      rw [← this]
      gcongr
      have : 0 ≤ V*θ^2/8 := by positivity
      linarith
    have e4 : θ^2 * |θ|^3 = |θ| * (θ^2)^2 := by
      have : |θ|^3 = |θ| * θ^2 := by rw [← sq_abs]; ring
      rw [this]; ring
    calc _ ≤ θ^2 * (B * |θ|^3 * Real.exp (-(V*θ^2/4))) := by gcongr; exact WW_le θ
      _ = B * |θ| * (θ^2)^2 * (Real.exp (-(V*θ^2/8)) * Real.exp (-(V*θ^2/8))) := by rw [e1]; linear_combination B * Real.exp (-(V*θ^2/8)) * Real.exp (-(V*θ^2/8)) * e4
      _ = (128*B/V^2) * (|θ| * Real.exp (-(V*θ^2/8))) * ((V*θ^2/8)^2/2 * Real.exp (-(V*θ^2/8))) := by field_simp; ring
      _ ≤ (128*B/V^2) * (|θ| * Real.exp (-(V*θ^2/8))) * 1 := by gcongr
      _ = _ := by ring
  have herrI : ∫ θ in (-ρ)..ρ, (128*B/V^2) * (|θ| * Real.exp (-(V*θ^2/8))) ≤ 1024*B/V^3 := by
    rw [intervalIntegral.integral_const_mul]
    have hc : ∀ a b : ℝ, IntervalIntegrable (fun θ : ℝ => |θ| * Real.exp (-(V*θ^2/8))) MeasureTheory.volume a b := fun a b => by
      apply Continuous.intervalIntegrable; fun_prop
    have hr : ∫ θ in (0:ℝ)..ρ, |θ| * Real.exp (-(V*θ^2/8)) = ∫ θ in (0:ℝ)..ρ, θ * Real.exp (-(V*θ^2/8)) := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le hρ.le] at hθ
      simp only [abs_of_nonneg hθ.1]
    have hl : ∫ θ in (-ρ)..0, |θ| * Real.exp (-(V*θ^2/8)) = ∫ θ in (0:ℝ)..ρ, |θ| * Real.exp (-(V*θ^2/8)) := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := ρ) (fun θ : ℝ => |θ| * Real.exp (-(V*θ^2/8)))
      rw [neg_zero] at this
      rw [← this]
      apply intervalIntegral.integral_congr
      intro θ _
      simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc (-ρ) 0) (hc 0 ρ), hl, hr]
    have := gauss_moment hV hρ.le
    calc _ ≤ (128*B/V^2) * (4/V + 4/V) := by gcongr
      _ = _ := by field_simp; ring
  -- main term
  have hmain : 1/(200 * (V*σ)) ≤ ∫ θ in (-ρ)..ρ, WW θ * Real.exp (-(V*θ^2/2)) := by
    have hd : 1/σ ≤ ρ := by rw [div_le_iff₀ hσ0]; exact hρV
    have hs0 : 0 < 1/σ := by positivity
    have h1 : ∫ θ in (1/(2*σ))..(1/σ), WW θ * Real.exp (-(V*θ^2/2)) ≤ ∫ θ in (-ρ)..ρ, WW θ * Real.exp (-(V*θ^2/2)) := by
      have hh : 1/(2*σ) ≤ 1/σ := by gcongr; linarith
      have hh0 : 0 < 1/(2*σ) := by positivity
      apply intervalIntegral.integral_mono_interval (by linarith) hh hd
      · exact Filter.Eventually.of_forall (fun θ => mul_nonneg (WW_nonneg θ) (Real.exp_pos _).le)
      · apply Continuous.intervalIntegrable; exact WW_cont.mul (by fun_prop)
    refine le_trans ?_ h1
    have h2 : ∫ θ in (1/(2*σ))..(1/σ), (1/(32*V):ℝ) ≤ ∫ θ in (1/(2*σ))..(1/σ), WW θ * Real.exp (-(V*θ^2/2)) := by
      apply intervalIntegral.integral_mono_on (by gcongr; linarith) (by simp) (by
        apply Continuous.intervalIntegrable; exact WW_cont.mul (by fun_prop))
      intro θ hθ
      obtain ⟨t1, t2⟩ := hθ
      have t0 : 0 < θ := lt_of_lt_of_le (by positivity) t1
      have t3 : θ * σ ≤ 1 := by rwa [le_div_iff₀ hσ0] at t2
      have t4 : 1 ≤ θ * (2*σ) := by rwa [div_le_iff₀ (by positivity)] at t1
      have t5 : V * θ^2 ≤ 1 := by rw [← hσ2]; nlinarith [mul_pos t0 hσ0]
      have t6 : 1 ≤ 4 * (V * θ^2) := by rw [← hσ2]; nlinarith [mul_pos t0 hσ0]
      have t7 : 1/2 ≤ Real.exp (-(V*θ^2/2)) := by
        have := Real.add_one_le_exp (-(V*θ^2/2)); linarith
      have t8 := WW_ge (θ := θ) (by rw [abs_of_pos t0]; linarith)
      have t9 : 1/(8*V) ≤ θ^2/2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
      calc 1/(32*V) ≤ 1/(8*V) * (1/2) := by rw [div_mul_div_comm]; apply div_le_div₀ <;> nlinarith
        _ ≤ WW θ * _ := mul_le_mul (t9.trans t8) t7 (by norm_num) (WW_nonneg θ)
    refine le_trans ?_ h2
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have : (1/σ - 1/(2*σ)) * (1/(32*V)) = 1/(64*(V*σ)) := by field_simp; ring
    rw [this]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith [mul_pos hV hσ0])
  have htot : (∫ θ in (-ρ)..ρ, WW θ * Real.exp (-(V*θ^2/2))) - (∫ θ in (-ρ)..ρ, (128*B/V^2) * (|θ| * Real.exp (-(V*θ^2/8)))) ≤
      ∫ θ in (-ρ)..ρ, WW θ * (φ θ).re := by
    rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; exact WW_cont.mul (by fun_prop))
      (by apply Continuous.intervalIntegrable; fun_prop)]
    apply intervalIntegral.integral_mono_on (by linarith) (by
      apply Continuous.intervalIntegrable; exact (WW_cont.mul (by fun_prop)).sub (by fun_prop)) (hint _ _)
    intro θ hθ
    have h1 := hpt θ (abs_le.2 hθ)
    have h2 := herr θ
    have h3 := mul_le_mul_of_nonneg_left h1 (WW_nonneg θ)
    rw [mul_sub] at h3
    linarith
  have hBf : 1024*B/V^3 ≤ 1024/1000000 / (V*σ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : V^3 = (V*σ)*(V*σ) := by rw [show (V*σ)*(V*σ) = V*V*(σ*σ) by ring, hσ2]; ring
    rw [this]
    have h0 : 0 < V*σ := by positivity
    nlinarith
  have hEr := (abs_le.1 ((Complex.abs_re_le_norm E).trans hE)).1
  rw [Complex.add_re, hre]
  have hx : 0 < 1/(V*σ) := by positivity
  have r1 : 1/(200*(V*σ)) = 1/200 * (1/(V*σ)) := by field_simp
  have r2 : 1024/1000000/(V*σ) = 1024/1000000 * (1/(V*σ)) := by ring
  have r3 : 1/1000000/(V*σ) = 1/1000000 * (1/(V*σ)) := by ring
  rw [r1] at hmain
  rw [r2] at hBf
  rw [r3] at hEr
  nlinarith

theorem int_exp (m : ℤ) : ∫ θ in (-Real.pi)..Real.pi, Complex.exp (m * θ * Complex.I) = if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · subst h; simp; ring
  · have hc : (m:ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast h) Complex.I_ne_zero
    have h1 : ∀ θ : ℝ, Complex.exp (m * θ * Complex.I) = Complex.exp ((m * Complex.I) * θ) := fun θ => by ring_nf
    simp only [h1]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (m * Complex.I * (Real.pi:ℝ)) = Complex.exp (m * Complex.I * ((-Real.pi:ℝ):ℂ)) := by
      rw [Complex.exp_eq_exp_iff_exists_int]
      exact ⟨m, by push_cast; ring⟩
    rw [this]; simp

/-- coefficient extraction -/
theorem coef_int (D : ℕ) (c : ℕ → ℝ) (k : ℕ) (hk : k + 2 < D) (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, (WW θ : ℂ) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) *
      ∑ j ∈ Finset.range D, (c j : ℂ) * ((r:ℂ) * Complex.exp (θ * Complex.I))^j) =
    2 * Real.pi * ((2 * (c (k+1) * r^(k+1)) - c k * r^k - c (k+2) * r^(k+2) : ℝ) : ℂ) := by
  have h1 : ∀ θ : ℝ, (WW θ : ℂ) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) *
      ∑ j ∈ Finset.range D, (c j : ℂ) * ((r:ℂ) * Complex.exp (θ * Complex.I))^j) =
      ∑ j ∈ Finset.range D, ((c j * r^j : ℝ) : ℂ) * (2 * Complex.exp (((j:ℤ) - (k+1) : ℤ) * θ * Complex.I)
        - Complex.exp (((j:ℤ) - k : ℤ) * θ * Complex.I) - Complex.exp (((j:ℤ) - (k+2) : ℤ) * θ * Complex.I)) := by
    intro θ
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hW : (WW θ : ℂ) = 2 - Complex.exp (θ * Complex.I) - Complex.exp (-(θ * Complex.I)) := by
      unfold WW
      push_cast
      rw [Complex.cos]
      ring_nf
    rw [hW, mul_pow, ← Complex.exp_nat_mul]
    have e1 : Complex.exp (((j:ℤ) - (k+1) : ℤ) * θ * Complex.I) = Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * Complex.exp (j * (θ * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (((j:ℤ) - k : ℤ) * θ * Complex.I) = Complex.exp (θ * Complex.I) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * Complex.exp (j * (θ * Complex.I))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have e3 : Complex.exp (((j:ℤ) - (k+2) : ℤ) * θ * Complex.I) = Complex.exp (-(θ * Complex.I)) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * Complex.exp (j * (θ * Complex.I))) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [e1, e2, e3]
    push_cast
    ring
  simp only [h1]
  have hci : ∀ m : ℤ, IntervalIntegrable (fun θ : ℝ => Complex.exp (m * θ * Complex.I)) MeasureTheory.volume (-Real.pi) Real.pi := fun m => by
    apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_finset_sum (fun j _ => by apply Continuous.intervalIntegrable; fun_prop)]
  have h2 : ∀ j ∈ Finset.range D, ∫ θ in (-Real.pi)..Real.pi, ((c j * r^j : ℝ) : ℂ) * (2 * Complex.exp (((j:ℤ) - (k+1) : ℤ) * θ * Complex.I)
        - Complex.exp (((j:ℤ) - k : ℤ) * θ * Complex.I) - Complex.exp (((j:ℤ) - (k+2) : ℤ) * θ * Complex.I)) =
      (if j = k+1 then ((c j * r^j : ℝ) : ℂ) * (2 * (2 * Real.pi)) else 0) - (if j = k then ((c j * r^j : ℝ) : ℂ) * (2 * Real.pi) else 0)
        - (if j = k+2 then ((c j * r^j : ℝ) : ℂ) * (2 * Real.pi) else 0) := by
    intro j _
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (((hci _).const_mul 2).sub (hci _)) (hci _),
      intervalIntegral.integral_sub ((hci _).const_mul 2) (hci _), intervalIntegral.integral_const_mul, int_exp, int_exp, int_exp]
    have c1 : ((j:ℤ) - (k+1) = 0) ↔ j = k+1 := by omega
    have c2 : ((j:ℤ) - k = 0) ↔ j = k := by omega
    have c3 : ((j:ℤ) - (k+2) = 0) ↔ j = k+2 := by omega
    simp only [c1, c2, c3]
    split_ifs <;> first | omega | (push_cast; ring)
  rw [Finset.sum_congr rfl h2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega))]
  push_cast
  ring

/- tail expansion of one hook factor -/
theorem exp_third (y : ℝ) : ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y:ℂ)^2/2‖ ≤ 4 * |y|^3 := by
  rcases le_or_gt |y| 1 with h | h
  · have hn : ‖(y:ℂ) * Complex.I‖ = |y| := by simp
    have h1 := Complex.exp_bound (x := (y:ℂ) * Complex.I) (by rw [hn]; exact h) (n := 3) (by norm_num)
    rw [hn] at h1
    have e : Complex.exp (y * Complex.I) - ∑ m ∈ Finset.range 3, ((y:ℂ) * Complex.I)^m / (m.factorial : ℂ) =
        Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y:ℂ)^2/2 := by
      simp [Finset.sum_range_succ, Nat.factorial, mul_pow]
      ring
    rw [e] at h1
    refine h1.trans ?_
    have : 0 ≤ |y|^3 := by positivity
    norm_num [Nat.factorial]
    nlinarith
  · have h1 : ‖Complex.exp (y * Complex.I) - 1 - y * Complex.I + (y:ℂ)^2/2‖ ≤ 1 + 1 + |y| + |y|^2/2 := by
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) ?_)) ?_
      · rw [Complex.norm_exp_ofReal_mul_I]; simp
      · simp
      · simp
    refine h1.trans ?_
    have h2 : 1 ≤ |y|^3 := one_le_pow₀ h.le
    have h3 : |y| ≤ |y|^3 := by nlinarith [mul_pos (by linarith : (0:ℝ) < |y|) (by nlinarith : (0:ℝ) < |y|^2 - 1)]
    have h4 : |y|^2 ≤ |y|^3 := by nlinarith [sq_nonneg |y|]
    linarith

noncomputable def BB (d h : ℕ) (t : ℝ) : ℝ := ∑' l : ℕ, ((h:ℝ) * l)^d * (Real.exp (-(h*t))^l / l)

theorem BB_summable (d h : ℕ) {t : ℝ} (hh : 1 ≤ h) (ht : 0 < t) :
    Summable (fun l : ℕ => ((h:ℝ) * l)^d * (Real.exp (-(h*t))^l / l)) := by
  have hz : ‖Real.exp (-(h*t))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    have : (0:ℝ) < h := by exact_mod_cast hh
    have := mul_pos this ht
    linarith
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one d hz).mul_left ((h:ℝ)^d)
  apply Summable.of_nonneg_of_le (fun l => by positivity) _ h1
  intro l
  rw [mul_pow, mul_assoc]
  have : Real.exp (-(h*t))^l / l ≤ Real.exp (-(h*t))^l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; simp
    · exact div_le_self (by positivity) (by exact_mod_cast h)
  gcongr

theorem BB_nonneg (d h : ℕ) (t : ℝ) : 0 ≤ BB d h t := tsum_nonneg (fun l => by positivity)

theorem BB_ge (d h : ℕ) {t : ℝ} (hh : 1 ≤ h) (ht : 0 < t) : (h:ℝ)^d * Real.exp (-(h*t)) ≤ BB d h t := by
  have := (BB_summable d h hh ht).le_tsum 1 (fun l _ => by positivity)
  unfold BB
  simpa using this

theorem factor_exp (h : ℕ) {t : ℝ} (hh : 1 ≤ h) (ht : 0 < t) (θ : ℝ) :
    ∃ R : ℂ, ‖R‖ ≤ 4 * |θ|^3 * BB 3 h t ∧
      ((1 - Real.exp (-(h*t)) : ℝ) : ℂ) / (1 - (Real.exp (-(h*t)) : ℂ) * Complex.exp (((h:ℝ)*θ : ℝ) * Complex.I)) =
        Complex.exp (θ * BB 1 h t * Complex.I - θ^2 * BB 2 h t / 2 + R) := by
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  set z := Real.exp (-(h*t)) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := by
    rw [hz, Real.exp_lt_one_iff]; have := mul_pos hh0 ht; linarith
  set u : ℂ := Complex.exp (((h:ℝ)*θ : ℝ) * Complex.I) with hu
  have hun : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have n1 : ‖(z:ℂ) * u‖ < 1 := by
    rw [norm_mul, hun, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]; exact hz1
  have n2 : ‖(z:ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz0]; exact hz1
  have s1 := Complex.hasSum_taylorSeries_neg_log n1
  have s2 := Complex.hasSum_taylorSeries_neg_log n2
  have hB : ∀ d, HasSum (fun l : ℕ => (((h:ℝ) * l)^d * (z^l / l) : ℂ)) (BB d h t : ℂ) := by
    intro d
    have h1 : HasSum (fun l : ℕ => ((h:ℝ) * l)^d * (z^l / l)) (BB d h t) := (BB_summable d h hh ht).hasSum
    have h2 := Complex.hasSum_ofReal.2 h1
    convert h2 using 1
    funext l
    first | (push_cast; done) | (push_cast; ring)
  have b1 := (hB 1).mul_left ((θ:ℂ) * Complex.I)
  have b2 := (hB 2).mul_left ((θ:ℂ)^2/2)
  have s3 := ((s1.sub s2).sub b1).add b2
  refine ⟨(-Complex.log (1 - z * u) - -Complex.log (1 - z)) - (θ:ℂ) * Complex.I * BB 1 h t + (θ:ℂ)^2/2 * BB 2 h t, ?_, ?_⟩
  · rw [← s3.tsum_eq]
    have hb := ((BB_summable 3 h hh ht).hasSum.mul_left (4 * |θ|^3))
    apply tsum_of_norm_bounded hb
    intro l
    have e : ((z:ℂ) * u)^l / l - (z:ℂ)^l / l - (θ:ℂ) * Complex.I * (((h:ℝ) * l)^1 * (z^l / l)) +
        (θ:ℂ)^2/2 * (((h:ℝ) * l)^2 * (z^l / l)) = ((z^l / l : ℝ) : ℂ) *
        (Complex.exp (((h:ℝ)*l*θ : ℝ) * Complex.I) - 1 - ((h:ℝ)*l*θ : ℝ) * Complex.I + (((h:ℝ)*l*θ : ℝ):ℂ)^2/2) := by
      have : u^l = Complex.exp (((h:ℝ)*l*θ : ℝ) * Complex.I) := by
        rw [hu, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [mul_pow, this]
      push_cast
      ring
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have := exp_third ((h:ℝ)*l*θ)
    have e2 : |(h:ℝ)*l*θ|^3 = ((h:ℝ)*l)^3 * |θ|^3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (h:ℝ)*l), mul_pow]
    rw [e2] at this
    calc _ ≤ (z^l / l) * (4 * (((h:ℝ)*l)^3 * |θ|^3)) := by gcongr
      _ = _ := by ring
  · have g1 : (1:ℂ) - z * u ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      rw [← h0] at n1; simp at n1
    have g2 : (1:ℂ) - z ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      rw [← h0] at n2; simp at n2
    have : (θ:ℂ) * BB 1 h t * Complex.I - (θ:ℂ)^2 * BB 2 h t / 2 + ((-Complex.log (1 - z * u) - -Complex.log (1 - z)) - (θ:ℂ) * Complex.I * BB 1 h t + (θ:ℂ)^2/2 * BB 2 h t)
        = Complex.log (1 - z) - Complex.log (1 - z * u) := by ring
    rw [this, Complex.exp_sub, Complex.exp_log g1, Complex.exp_log g2]
    push_cast
    rfl

/- evaluation of the generating function -/
theorem major_le {s : Finset (ℕ × ℕ)} (f : Filling s) : major f ≤ s.card * (s.card * s.card) := by
  unfold major
  calc _ ≤ ∑ i : Fin s.card, ∑ j : Fin s.card, s.card := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        split_ifs
        · exact i.2
        · exact Nat.zero_le _
    _ = _ := by simp

theorem coeff_zero {s : Finset (ℕ × ℕ)} {k : ℕ} (hk : s.card * (s.card * s.card) < k) : coeff s k = 0 := by
  unfold coeff
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ h
  have := major_le f
  omega

/-- number of degrees used in evaluations -/
def dgr (s : Finset (ℕ × ℕ)) : ℕ := s.card * (s.card * s.card) + 3

theorem sum_coeff (s : Finset (ℕ × ℕ)) (q : ℂ) :
    ∑ f ∈ tabs s, q ^ (major f) = ∑ k ∈ Finset.range (dgr s), (coeff s k : ℂ) * q^k := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := tabs s) (t := Finset.range (dgr s)) (g := fun f => major f)
    (fun f _ => Finset.mem_range.2 (by have := major_le f; unfold dgr; omega))]
  apply Finset.sum_congr rfl
  intro k _
  unfold coeff
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro f hf
  rw [(Finset.mem_filter.1 hf).2]

theorem eval_hook (s : Finset (ℕ × ℕ)) (hs : straight s) : ∃ b : ℕ, ∀ q : ℂ,
    (∑ k ∈ Finset.range (dgr s), (coeff s k : ℂ) * q^k) * ∏ p ∈ s, (1 - q^(hk s p)) =
      q^b * ∏ j ∈ Finset.range s.card, (1 - q^(j+1)) := by
  obtain ⟨b, hb⟩ := q_hook s hs
  refine ⟨b, fun q => ?_⟩
  have := congrArg (Polynomial.aeval q) hb
  simp only [map_mul, map_sum, map_prod, map_sub, map_pow, map_one, Polynomial.aeval_X] at this
  rw [← sum_coeff]
  exact this

/-- a positive second difference after tilting excludes a failure -/
theorem not_fails_of_tilt (s : Finset (ℕ × ℕ))
    (h : ∀ k, 0 < coeff s k → 0 < coeff s (k+2) → ∃ r : ℝ, 0 < r ∧
      0 < 2 * ((coeff s (k+1) : ℝ) * r^(k+1)) - coeff s k * r^k - coeff s (k+2) * r^(k+2)) : ¬ fails s := by
  rintro ⟨k, hk⟩
  have h1 : 0 < coeff s k * coeff s (k+2) := lt_of_le_of_lt (Nat.zero_le _) hk
  obtain ⟨r, hr, h2⟩ := h k (Nat.pos_of_mul_pos_right h1) (Nat.pos_of_mul_pos_left h1)
  have hk' : ((coeff s (k+1) : ℝ))^2 < coeff s k * coeff s (k+2) := by exact_mod_cast hk
  set x : ℝ := (coeff s k : ℝ)
  set y : ℝ := (coeff s (k+1) : ℝ)
  set z : ℝ := (coeff s (k+2) : ℝ)
  have hy : 0 ≤ y := Nat.cast_nonneg _
  have e : 0 < r^k := by positivity
  have h3 : 0 < r^k * (2*(y*r) - x - z*r^2) := by
    have : r^k * (2*(y*r) - x - z*r^2) = 2 * (y * r^(k+1)) - x * r^k - z * r^(k+2) := by ring
    rw [this]; exact h2
  have h4 : x + z*r^2 < 2*(y*r) := by
    have := pos_of_mul_pos_right h3 e.le
    linarith
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have h5 : (x + z*r^2)^2 < (2*(y*r))^2 := pow_lt_pow_left₀ h4 (by positivity) (by norm_num)
  have h6 : y^2 * r^2 < x * z * r^2 := by gcongr
  nlinarith [sq_nonneg (x - z*r^2)]

theorem hk_pos {s : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hp : p ∈ s) : 1 ≤ hk s p := by
  unfold hk
  have : 0 < (s.filter (fun q => q.1 = p.1 ∧ p.2 ≤ q.2)).card :=
    Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨hp, rfl, le_rfl⟩⟩
  omega

noncomputable def NN (s : Finset (ℕ × ℕ)) (q : ℂ) : ℂ := ∑ k ∈ Finset.range (dgr s), (coeff s k : ℂ) * q^k

theorem prod_factor_exp {ι : Type} (S : Finset ι) (h : ι → ℕ) (hh : ∀ i ∈ S, 1 ≤ h i) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ∃ R : ℂ, ‖R‖ ≤ 4 * |θ|^3 * ∑ i ∈ S, BB 3 (h i) t ∧
      ∏ i ∈ S, (((1 - Real.exp (-(h i*t)) : ℝ) : ℂ) / (1 - (Real.exp (-(h i*t)) : ℂ) * Complex.exp (((h i:ℝ)*θ : ℝ) * Complex.I))) =
        Complex.exp (θ * (∑ i ∈ S, BB 1 (h i) t : ℝ) * Complex.I - θ^2 * (∑ i ∈ S, BB 2 (h i) t : ℝ) / 2 + R) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert i S hi ih =>
    obtain ⟨R, h1, h2⟩ := ih (fun j hj => hh j (Finset.mem_insert_of_mem hj))
    obtain ⟨R', h1', h2'⟩ := factor_exp (h i) (hh i (Finset.mem_insert_self _ _)) ht θ
    refine ⟨R' + R, ?_, ?_⟩
    · rw [Finset.sum_insert hi, mul_add]
      exact (norm_add_le _ _).trans (add_le_add h1' h1)
    · rw [Finset.prod_insert hi, h2, h2', ← Complex.exp_add, Finset.sum_insert hi, Finset.sum_insert hi]
      congr 1
      push_cast
      ring

/-- expansion of the normalized generating function at a positive tilt -/
theorem NN_tail (s : Finset (ℕ × ℕ)) (hs : straight s) : ∃ b : ℕ, ∀ t : ℝ, 0 < t → ∀ θ : ℝ,
    ∃ R : ℂ, ‖R‖ ≤ 4 * |θ|^3 * (∑ p ∈ s, BB 3 (hk s p) t + ∑ j ∈ Finset.range s.card, BB 3 (j+1) t) ∧
      NN s ((Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)) = NN s (Real.exp (-t) : ℂ) *
        Complex.exp (θ * (b + ∑ p ∈ s, BB 1 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 1 (j+1) t : ℝ) * Complex.I
          - θ^2 * (∑ p ∈ s, BB 2 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 2 (j+1) t : ℝ) / 2 + R) := by
  obtain ⟨b, hb⟩ := eval_hook s hs
  refine ⟨b, fun t ht θ => ?_⟩
  obtain ⟨R1, h1, e1⟩ := prod_factor_exp s (hk s) (fun p hp => hk_pos hp) ht θ
  obtain ⟨R2, h2, e2⟩ := prod_factor_exp (Finset.range s.card) (fun j => j+1) (fun j _ => Nat.succ_pos j) ht θ
  refine ⟨R1 - R2, ?_, ?_⟩
  · rw [mul_add]; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  · set q : ℂ := (Real.exp (-t) : ℂ) with hq
    set u : ℂ := Complex.exp (θ * Complex.I) with hu
    have pw : ∀ h : ℕ, q^h = (Real.exp (-(h*t)) : ℂ) := by
      intro h
      rw [hq, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring
    have pu : ∀ h : ℕ, u^h = Complex.exp (((h:ℝ)*θ : ℝ) * Complex.I) := by
      intro h
      rw [hu, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have lt1 : ∀ h : ℕ, 1 ≤ h → Real.exp (-(h*t)) < 1 := by
      intro h hh
      rw [Real.exp_lt_one_iff]
      have : (0:ℝ) < h := by exact_mod_cast hh
      have := mul_pos this ht
      linarith
    have ne1 : ∀ h : ℕ, 1 ≤ h → (1:ℂ) - q^h ≠ 0 := by
      intro h hh h0
      have h3 := lt1 h hh
      rw [pw, sub_eq_zero] at h0
      have : (1:ℝ) = Real.exp (-(h*t)) := by exact_mod_cast h0
      linarith
    have ne2 : ∀ h : ℕ, 1 ≤ h → (1:ℂ) - (q*u)^h ≠ 0 := by
      intro h hh h0
      have h3 := lt1 h hh
      rw [mul_pow, pw, pu, sub_eq_zero] at h0
      have h4 := congrArg norm h0
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h4
      rw [norm_one, mul_one] at h4
      linarith
    have a1 : ∏ p ∈ s, ((1 - q^(hk s p)) / (1 - (q*u)^(hk s p))) =
        Complex.exp (θ * (∑ p ∈ s, BB 1 (hk s p) t : ℝ) * Complex.I - θ^2 * (∑ p ∈ s, BB 2 (hk s p) t : ℝ) / 2 + R1) := by
      rw [← e1]
      apply Finset.prod_congr rfl
      intro p _
      rw [mul_pow, pw, pu]; push_cast; rfl
    have a2 : ∏ j ∈ Finset.range s.card, ((1 - q^(j+1)) / (1 - (q*u)^(j+1))) =
        Complex.exp (θ * (∑ j ∈ Finset.range s.card, BB 1 (j+1) t : ℝ) * Complex.I - θ^2 * (∑ j ∈ Finset.range s.card, BB 2 (j+1) t : ℝ) / 2 + R2) := by
      rw [← e2]
      apply Finset.prod_congr rfl
      intro p _
      rw [mul_pow, pw, pu]; push_cast; rfl
    rw [Finset.prod_div_distrib] at a1 a2
    have b1 := hb (q*u)
    have b2 := hb q
    have c1 : ∏ p ∈ s, (1 - q^(hk s p)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => ne1 _ (hk_pos hp))
    have c2 : ∏ p ∈ s, (1 - (q*u)^(hk s p)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => ne2 _ (hk_pos hp))
    have c3 : ∏ j ∈ Finset.range s.card, (1 - q^(j+1)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => ne1 _ (Nat.succ_pos j))
    have c4 : ∏ j ∈ Finset.range s.card, (1 - (q*u)^(j+1)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => ne2 _ (Nat.succ_pos j))
    have hub : u^b = Complex.exp (θ * (b:ℝ) * Complex.I) := by rw [pu]; congr 1; push_cast; ring
    have split : Complex.exp (θ * (b + ∑ p ∈ s, BB 1 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 1 (j+1) t : ℝ) * Complex.I
          - θ^2 * (∑ p ∈ s, BB 2 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 2 (j+1) t : ℝ) / 2 + (R1 - R2)) =
        u^b * ((∏ p ∈ s, (1 - q^(hk s p))) / ∏ p ∈ s, (1 - (q*u)^(hk s p))) /
          ((∏ j ∈ Finset.range s.card, (1 - q^(j+1))) / ∏ j ∈ Finset.range s.card, (1 - (q*u)^(j+1))) := by
      rw [a1, a2, hub, ← Complex.exp_add, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [split]
    unfold NN
    rw [mul_pow] at b1
    have d1 := eq_div_of_mul_eq c2 b1
    have d2 := eq_div_of_mul_eq c1 b2
    rw [d1, d2]
    field_simp

theorem NN_cont (s : Finset (ℕ × ℕ)) (r : ℝ) : Continuous (fun θ : ℝ => NN s ((r:ℂ) * Complex.exp (θ * Complex.I))) := by
  unfold NN; fun_prop

/-- positivity of the second difference from an expansion near 0 and an outer estimate -/
theorem tilt_apply : ∃ c0 : ℝ, 0 < c0 ∧ ∀ (s : Finset (ℕ × ℕ)) (k : ℕ) (r V B ρ P : ℝ), k + 2 < dgr s →
    0 < P → NN s (r:ℂ) = (P:ℂ) → 0 < V → 0 ≤ B → 0 < ρ → ρ ≤ 1 →
    (∀ θ : ℝ, |θ| ≤ ρ → ∃ R : ℂ, ‖R‖ ≤ B * |θ|^3 ∧ NN s ((r:ℂ) * Complex.exp (θ * Complex.I)) = NN s (r:ℂ) *
        Complex.exp (θ * ((k:ℝ) + 1 : ℝ) * Complex.I - θ^2 * (V:ℂ) / 2 + R)) →
    B * ρ ≤ V/4 → 1 ≤ ρ * Real.sqrt V → B ≤ c0 * (V * Real.sqrt V) →
    ‖(∫ θ in (-Real.pi)..(-ρ), (WW θ : ℂ) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * NN s ((r:ℂ) * Complex.exp (θ * Complex.I)))) +
      ∫ θ in ρ..Real.pi, (WW θ : ℂ) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * NN s ((r:ℂ) * Complex.exp (θ * Complex.I)))‖
      ≤ c0 / (V * Real.sqrt V) * P →
    0 < 2 * ((coeff s (k+1) : ℝ) * r^(k+1)) - coeff s k * r^k - coeff s (k+2) * r^(k+2) := by
  obtain ⟨c0, h0, hc⟩ := crit
  refine ⟨c0, h0, ?_⟩
  intro s k r V B ρ P hk hP hNP hV hB hρ hρ1 hexp hBρ hρV hBV hout
  have hPc : (P:ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  set g : ℝ → ℂ := fun θ => (WW θ : ℂ) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * NN s ((r:ℂ) * Complex.exp (θ * Complex.I))) with hg
  have hgc : Continuous g := by
    rw [hg]
    exact (Complex.continuous_ofReal.comp WW_cont).mul (Continuous.mul (by fun_prop) (NN_cont s r))
  have hgi : ∀ a b : ℝ, IntervalIntegrable g MeasureTheory.volume a b := fun a b => hgc.intervalIntegrable a b
  set Out : ℂ := (∫ θ in (-Real.pi)..(-ρ), g θ) + ∫ θ in ρ..Real.pi, g θ with hOut
  have h1 := hc (fun θ => Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * NN s ((r:ℂ) * Complex.exp (θ * Complex.I)) / P) V B ρ (Out / P)
    ((Continuous.mul (by fun_prop) (NN_cont s r)).div_const _) hV hB hρ hρ1 (by
      intro θ hθ
      obtain ⟨R, hR, e⟩ := hexp θ hθ
      refine ⟨R, ?_, hR⟩
      rw [e, hNP]
      rw [mul_div_assoc, mul_div_right_comm, div_self hPc, one_mul, ← Complex.exp_add]
      congr 1
      push_cast
      ring) hBρ hρV hBV (by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hP, div_le_iff₀ hP]
      exact hout)
  have h2 : (∫ θ in (-ρ)..ρ, (WW θ : ℂ) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * NN s ((r:ℂ) * Complex.exp (θ * Complex.I)) / P)) =
      (∫ θ in (-ρ)..ρ, g θ) / P := by
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro θ _
    simp only [hg]
    ring
  have h3 := coef_int (dgr s) (fun j => (coeff s j : ℝ)) k hk r
  have h4 : (∫ θ in (-Real.pi)..Real.pi, g θ) = (∫ θ in (-ρ)..ρ, g θ) + Out := by
    rw [hOut, ← intervalIntegral.integral_add_adjacent_intervals (hgi (-Real.pi) (-ρ)) (hgi (-ρ) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals (hgi (-ρ) ρ) (hgi ρ Real.pi)]
    ring
  have h5 : (∫ θ in (-Real.pi)..Real.pi, g θ) = 2 * Real.pi * ((2 * ((coeff s (k+1) : ℝ) * r^(k+1)) - coeff s k * r^k - coeff s (k+2) * r^(k+2) : ℝ) : ℂ) := by
    rw [← h3]
    apply intervalIntegral.integral_congr
    intro θ _
    simp [hg, NN]
  rw [h2, ← add_div, ← h4, h5] at h1
  set x : ℝ := 2 * ((coeff s (k+1) : ℝ) * r^(k+1)) - coeff s k * r^k - coeff s (k+2) * r^(k+2) with hx
  have h6 : (2 * Real.pi * (x:ℂ) / (P:ℂ)) = ((2 * Real.pi * x / P : ℝ) : ℂ) := by push_cast; ring
  rw [h6, Complex.ofReal_re] at h1
  have h7 : 0 < 2 * Real.pi * x := by
    by_contra hcon
    have := div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hP.le
    linarith
  exact pos_of_mul_pos_right h7 (by positivity)

theorem BB_le (d h : ℕ) {t : ℝ} (hh : 1 ≤ h) (ht : 0 < t) :
    BB (d+1) h t ≤ 4^(d+1) * d.factorial / t^(d+1) * Real.exp (-(h*t/2)) := by
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  have hf : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  unfold BB
  apply Real.tsum_le_of_sum_range_le (fun l => by positivity)
  intro n
  rcases n with _ | n
  · simp; positivity
  rw [Finset.sum_range_succ']
  have hx : 0 < (h:ℝ)*t/4 := by positivity
  have hterm : ∀ l : ℕ, ((h:ℝ) * ((l+1:ℕ):ℝ))^(d+1) * (Real.exp (-(h*t))^(l+1) / ((l+1:ℕ):ℝ)) ≤
      (h * (d.factorial * 4^d / t^d) * Real.exp (-(h*t/2))) * Real.exp (-((h:ℝ)*t/4 * ((l:ℝ)+1))) := by
    intro l
    push_cast
    set m : ℝ := (l:ℝ)+1 with hm
    have hm1 : 1 ≤ m := by rw [hm]; have : (0:ℝ) ≤ l := Nat.cast_nonneg l; linarith
    have e1 := Real.pow_div_factorial_le_exp (h*t/4*m) (by positivity) d
    rw [div_le_iff₀ hf] at e1
    have e2 : Real.exp (-(h*t))^(l+1) = Real.exp (-(h*t*m)) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have e3 : ((h:ℝ)*m)^d = (h*t/4*m)^d * (4^d/t^d) := by
      rw [← div_pow, ← mul_pow]; congr 1; field_simp
    have e4 : Real.exp (-(h*t*m)) * Real.exp (h*t/4*m) ≤ Real.exp (-(h*t/2)) * Real.exp (-((h:ℝ)*t/4 * m)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have := mul_le_mul_of_nonneg_left hm1 (by positivity : 0 ≤ (h:ℝ)*t/2)
      linarith
    rw [e2]
    calc ((h:ℝ)*m)^(d+1) * (Real.exp (-(h*t*m)) / m) = h * ((h:ℝ)*m)^d * Real.exp (-(h*t*m)) := by
          rw [pow_succ]; field_simp
      _ = h * ((h*t/4*m)^d * (4^d/t^d)) * Real.exp (-(h*t*m)) := by rw [e3]
      _ ≤ h * ((Real.exp (h*t/4*m) * d.factorial) * (4^d/t^d)) * Real.exp (-(h*t*m)) := by gcongr
      _ = h * (d.factorial * 4^d / t^d) * (Real.exp (-(h*t*m)) * Real.exp (h*t/4*m)) := by ring
      _ ≤ h * (d.factorial * 4^d / t^d) * (Real.exp (-(h*t/2)) * Real.exp (-((h:ℝ)*t/4 * m))) := by gcongr
      _ = _ := by ring
  have hs := Finset.sum_le_sum (fun l (_ : l ∈ Finset.range n) => hterm l)
  rw [← Finset.mul_sum] at hs
  have hs2 := hs.trans (mul_le_mul_of_nonneg_left (geo_exp hx n) (by positivity))
  have e5 : (h * (d.factorial * 4^d / t^d) * Real.exp (-(h*t/2))) * (1/((h:ℝ)*t/4)) =
      4^(d+1) * d.factorial / t^(d+1) * Real.exp (-(h*t/2)) := by
    rw [pow_succ, pow_succ]; field_simp
  rw [e5] at hs2
  simp only [Nat.cast_zero, mul_zero, zero_pow (Nat.succ_ne_zero d), zero_mul, add_zero]
  exact hs2

/-- total numerator contribution -/
theorem BB_num_le (d n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j ∈ Finset.range n, BB (d+1) (j+1) t ≤ 2 * 4^(d+1) * d.factorial / t^(d+2) := by
  calc _ ≤ ∑ j ∈ Finset.range n, 4^(d+1) * d.factorial / t^(d+1) * Real.exp (-(t/2 * ((j:ℝ)+1))) := by
        apply Finset.sum_le_sum
        intro j _
        have := BB_le d (j+1) (Nat.succ_pos j) ht
        refine this.trans (le_of_eq ?_)
        congr 2
        push_cast; ring
    _ ≤ 4^(d+1) * d.factorial / t^(d+1) * (1/(t/2)) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (geo_exp (by positivity) n) (by positivity)
    _ = _ := by rw [pow_succ t (d+1)]; field_simp

/- equal hooks form an antichain -/
theorem hk_strict {s : Finset (ℕ × ℕ)} (hs : straight s) {x y x' y' : ℕ} (hp' : (x', y') ∈ s)
    (hx : x ≤ x') (hy : y ≤ y') (hne : x < x' ∨ y < y') : hk s (x', y') < hk s (x, y) := by
  unfold hk
  have r1 : (s.filter (fun q => q.1 = (x',y').1 ∧ (x',y').2 ≤ q.2)).card ≤ (s.filter (fun q => q.1 = (x,y).1 ∧ y' ≤ q.2)).card := by
    apply Finset.card_le_card_of_injOn (fun q => (x, q.2))
    · rintro ⟨u, v⟩ hq
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      simp only at h2 h3
      subst h2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hs _ h1 _ (Prod.mk_le_mk.2 ⟨hx, le_rfl⟩), rfl, h3⟩)
    · rintro ⟨u, v⟩ hq ⟨u', v'⟩ hq' h
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2.1
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2.1
      simp only [Prod.mk.injEq, true_and] at h h1 h2 ⊢
      exact ⟨by omega, h⟩
  have r2 : (s.filter (fun q => q.2 = (x',y').2 ∧ (x',y').1 < q.1)).card ≤ (s.filter (fun q => q.2 = (x,y).2 ∧ x' < q.1)).card := by
    apply Finset.card_le_card_of_injOn (fun q => (q.1, y))
    · rintro ⟨u, v⟩ hq
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hq)
      simp only at h2 h3
      subst h2
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hs _ h1 _ (Prod.mk_le_mk.2 ⟨le_rfl, hy⟩), rfl, h3⟩)
    · rintro ⟨u, v⟩ hq ⟨u', v'⟩ hq' h
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2.1
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hq')).2.1
      simp only [Prod.mk.injEq, and_true] at h h1 h2 ⊢
      exact ⟨h, by omega⟩
  have r3 : (s.filter (fun q => q.1 = (x,y).1 ∧ y' ≤ q.2)).card + (if y < y' then 1 else 0) ≤ (s.filter (fun q => q.1 = (x,y).1 ∧ (x,y).2 ≤ q.2)).card := by
    split_ifs with h
    · apply Finset.card_lt_card
      refine Finset.ssubset_iff_of_subset (fun q hq => ?_) |>.2 ⟨(x, y), ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
        exact Finset.mem_filter.2 ⟨h1, h2, hy.trans h3⟩
      · exact Finset.mem_filter.2 ⟨hs _ hp' _ (Prod.mk_le_mk.2 ⟨hx, hy⟩), rfl, le_rfl⟩
      · intro hq
        have := (Finset.mem_filter.1 hq).2.2
        simp only at this; omega
    · apply Finset.card_le_card
      intro q hq
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_filter.2 ⟨h1, h2, hy.trans h3⟩
  have r4 : (s.filter (fun q => q.2 = (x,y).2 ∧ x' < q.1)).card + (if x < x' then 1 else 0) ≤ (s.filter (fun q => q.2 = (x,y).2 ∧ (x,y).1 < q.1)).card := by
    split_ifs with h
    · apply Finset.card_lt_card
      refine Finset.ssubset_iff_of_subset (fun q hq => ?_) |>.2 ⟨(x', y), ?_, ?_⟩
      · obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
        exact Finset.mem_filter.2 ⟨h1, h2, lt_of_le_of_lt hx h3⟩
      · exact Finset.mem_filter.2 ⟨hs _ hp' _ (Prod.mk_le_mk.2 ⟨le_rfl, hy⟩), rfl, h⟩
      · intro hq
        have := (Finset.mem_filter.1 hq).2.2
        simp only at this; omega
    · apply Finset.card_le_card
      intro q hq
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hq
      exact Finset.mem_filter.2 ⟨h1, h2, lt_of_le_of_lt hx h3⟩
  split_ifs at r3 r4 <;> omega

theorem mult_sq {s : Finset (ℕ × ℕ)} (hs : straight s) (h : ℕ) : mult s h * mult s h ≤ 2 * s.card := by
  set S := s.filter (fun p => hk s p = h) with hS
  have anti : ∀ p ∈ S, ∀ q ∈ S, p.1 ≤ q.1 → p.2 ≤ q.2 → p = q := by
    rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq h1 h2
    obtain ⟨_, e1⟩ := Finset.mem_filter.1 hp
    obtain ⟨m2, e2⟩ := Finset.mem_filter.1 hq
    simp only at h1 h2
    by_contra hne
    rw [Prod.mk.injEq] at hne
    have := hk_strict hs m2 h1 h2 (by omega)
    omega
  have key : ((S ×ˢ S).filter (fun x => x.1.1 ≤ x.2.1)).card ≤ s.card := by
    apply Finset.card_le_card_of_injOn (fun x => (x.1.1, x.2.2))
    · rintro ⟨p, q⟩ hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨hp, hq⟩ := Finset.mem_product.1 h1
      simp only at h2 hp hq
      exact hs _ (Finset.mem_filter.1 hq).1 _ ⟨h2, le_rfl⟩
    · rintro ⟨p, q⟩ hx ⟨p', q'⟩ hx' e
      obtain ⟨hp, hq⟩ := Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).1
      obtain ⟨hp', hq'⟩ := Finset.mem_product.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hx')).1
      simp only [Prod.mk.injEq] at e hp hq hp' hq'
      have a1 : p = p' := by
        rcases le_total p.2 p'.2 with h1 | h1
        · exact anti _ hp _ hp' e.1.le h1
        · exact (anti _ hp' _ hp e.1.ge h1).symm
      have a2 : q = q' := by
        rcases le_total q.1 q'.1 with h1 | h1
        · exact anti _ hq _ hq' h1 e.2.le
        · exact (anti _ hq' _ hq h1 e.2.ge).symm
      rw [a1, a2]
  have key2 : ((S ×ˢ S).filter (fun x => ¬ x.1.1 ≤ x.2.1)).card ≤ ((S ×ˢ S).filter (fun x => x.1.1 ≤ x.2.1)).card := by
    apply Finset.card_le_card_of_injOn Prod.swap
    · rintro ⟨p, q⟩ hx
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨hp, hq⟩ := Finset.mem_product.1 h1
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hq, hp⟩, (not_le.1 h2).le⟩)
    · exact Prod.swap_injective.injOn
  have := Finset.card_filter_add_card_filter_not (s := S ×ˢ S) (fun x => x.1.1 ≤ x.2.1)
  rw [Finset.card_product] at this
  unfold mult
  rw [← hS]
  omega

/-- grouping cells by hook length -/
theorem sum_by_hook (s : Finset (ℕ × ℕ)) (N : ℕ) (hN : ∀ p ∈ s, hk s p ≤ N) (g : ℕ → ℝ) :
    ∑ p ∈ s, g (hk s p) = ∑ j ∈ Finset.range N, (mult s (j+1) : ℝ) * g (j+1) := by
  have h1 : ∑ p ∈ s, g (hk s p) = ∑ h ∈ Finset.Icc 1 N, (mult s h : ℝ) * g h := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s) (t := Finset.Icc 1 N) (g := hk s)
      (fun p hp => Finset.mem_Icc.2 ⟨hk_pos hp, hN p hp⟩)]
    apply Finset.sum_congr rfl
    intro h _
    unfold mult
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.1 hp).2]
  rw [h1, Finset.range_eq_Ico, Finset.sum_Ico_add' (fun h => (mult s h : ℝ) * g h) 0 N 1]
  rfl

theorem exists_hook_bound (s : Finset (ℕ × ℕ)) : ∃ N, ∀ p ∈ s, hk s p ≤ N :=
  ⟨s.sup (hk s), fun _ hp => Finset.le_sup hp⟩

theorem BB2_ge (h : ℕ) {t : ℝ} (hh : 1 ≤ h) (ht : 0 < t) (hht : h * t ≤ 1) : 1/(3*t^2) ≤ BB 2 h t := by
  have hh0 : (0:ℝ) < h := by exact_mod_cast hh
  set z := Real.exp (-(h*t)) with hz
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z < 1 := by rw [hz, Real.exp_lt_one_iff]; have := mul_pos hh0 ht; linarith
  have e : BB 2 h t = (h:ℝ)^2 * (z/(1-z)^2) := by
    rw [← tsum_coe_mul_geometric_of_norm_lt_one (by rw [Real.norm_eq_abs, abs_of_pos hz0]; exact hz1), ← tsum_mul_left]
    unfold BB
    apply tsum_congr
    intro l
    rw [← hz]
    rcases Nat.eq_zero_or_pos l with h0 | h0
    · subst h0; simp
    · have : (l:ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
  rw [e]
  have h1 : 1 - z ≤ h*t := by have := Real.add_one_le_exp (-(h*t)); linarith
  have h2 : 1/3 ≤ z := by
    have h3 : Real.exp (-1) ≤ z := Real.exp_le_exp.2 (by linarith)
    have h4 : 1/3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, ← one_div]
      apply div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _)
      linarith [Real.exp_one_lt_d9]
    linarith
  have h5 : 0 < 1 - z := by linarith
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have h6 : (1-z)^2 ≤ (h*t)^2 := by gcongr
  have h7 : 0 ≤ (h:ℝ)^2*t^2 := by positivity
  nlinarith

/-- upper bound for the total third-order hook sum -/
theorem hook_sum_le {s : Finset (ℕ × ℕ)} (hs : straight s) (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ p ∈ s, BB (d+1) (hk s p) t ≤ 4^(d+1) * d.factorial / t^(d+1) * min (s.card : ℝ) (4 * Real.sqrt s.card / t) := by
  have h1 : ∑ p ∈ s, BB (d+1) (hk s p) t ≤ 4^(d+1) * d.factorial / t^(d+1) * ∑ p ∈ s, Real.exp (-(hk s p*t/2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun p hp => BB_le d _ (hk_pos hp) ht)
  refine h1.trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity))
  · calc _ ≤ ∑ p ∈ s, (1:ℝ) := Finset.sum_le_sum (fun p _ => Real.exp_le_one_iff.2 (by
          have : 0 ≤ (hk s p : ℝ)*t/2 := by positivity
          linarith))
      _ = _ := by simp
  · obtain ⟨N, hN⟩ := exists_hook_bound s
    rw [sum_by_hook s N hN (fun h => Real.exp (-(h*t/2)))]
    have hm : ∀ h, (mult s h : ℝ) ≤ 2 * Real.sqrt s.card := by
      intro h
      have h2 : (mult s h : ℝ) * mult s h ≤ 2 * s.card := by exact_mod_cast mult_sq hs h
      have h3 := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) s.card)
      apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
      nlinarith [Nat.cast_nonneg (α := ℝ) s.card]
    calc _ ≤ ∑ j ∈ Finset.range N, 2 * Real.sqrt s.card * Real.exp (-(t/2 * ((j:ℝ)+1))) := by
          apply Finset.sum_le_sum
          intro j _
          have e : -(((j+1:ℕ):ℝ)*t/2) = -(t/2 * ((j:ℝ)+1)) := by push_cast; ring
          rw [e]
          gcongr
          exact hm _
      _ ≤ 2 * Real.sqrt s.card * (1/(t/2)) := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (geo_exp (by positivity) N) (by positivity)
      _ = _ := by field_simp; ring

/-- lower bound for the second-order hook sum from the short hooks -/
theorem hook_sum_ge {s : Finset (ℕ × ℕ)} (L : ℕ) (m : ℝ) {t : ℝ} (ht : 0 < t) (hL : (L:ℝ) * t ≤ 1)
    (hm : ∀ h, 1 ≤ h → h ≤ L → m ≤ mult s h) (hm0 : 0 ≤ m) :
    m * L / (3*t^2) ≤ ∑ p ∈ s, BB 2 (hk s p) t := by
  obtain ⟨N, hN⟩ := exists_hook_bound s
  rw [sum_by_hook s (max N L) (fun p hp => (hN p hp).trans (le_max_left _ _)) (fun h => BB 2 h t)]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right N L))
    (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (BB_nonneg _ _ _)))
  calc m * L / (3*t^2) = ∑ j ∈ Finset.range L, m * (1/(3*t^2)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have h1 : ((j+1:ℕ):ℝ) * t ≤ 1 := by
        have : ((j+1:ℕ):ℝ) ≤ L := by exact_mod_cast hj'
        nlinarith
      exact mul_le_mul (hm _ (Nat.succ_pos j) hj') (BB2_ge (j+1) (Nat.succ_pos j) ht h1) (by positivity) (Nat.cast_nonneg _)

/- outer estimates at a positive tilt -/
theorem inv_sq_sum (n : ℕ) : ∑ l ∈ Finset.range n, 1/((l:ℝ)+1)^2 ≤ 2 := by
  have h : ∀ n : ℕ, ∑ l ∈ Finset.range (n+1), 1/((l:ℝ)+1)^2 ≤ 2 - 1/((n:ℝ)+1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have : 1/(((n+1:ℕ):ℝ)+1)^2 ≤ 1/((n:ℝ)+1) - 1/(((n+1:ℕ):ℝ)+1) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases n with _ | n
  · simp
  · have := h n
    have h1 : 0 ≤ 1/((n:ℝ)+1) := by positivity
    linarith

theorem num_log_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∑ j ∈ Finset.range n, -Real.log (1 - Real.exp (-(((j:ℝ)+1)*t))) ≤ 2 / t := by
  have hz : ∀ j : ℕ, 0 < Real.exp (-(((j:ℝ)+1)*t)) ∧ Real.exp (-(((j:ℝ)+1)*t)) < 1 := fun j => by
    refine ⟨Real.exp_pos _, ?_⟩
    rw [Real.exp_lt_one_iff]
    have : 0 < ((j:ℝ)+1)*t := by positivity
    linarith
  have hs : HasSum (fun l : ℕ => ∑ j ∈ Finset.range n, Real.exp (-(((j:ℝ)+1)*t))^(l+1) / ((l:ℝ)+1))
      (∑ j ∈ Finset.range n, -Real.log (1 - Real.exp (-(((j:ℝ)+1)*t)))) :=
    hasSum_sum (fun j _ => Real.hasSum_pow_div_log_of_abs_lt_one (by
      rw [abs_of_pos (hz j).1]; exact (hz j).2))
  rw [← hs.tsum_eq]
  apply Real.tsum_le_of_sum_range_le (fun l => Finset.sum_nonneg (fun j _ => by positivity))
  intro m
  calc _ ≤ ∑ l ∈ Finset.range m, (1/t) * (1/((l:ℝ)+1)^2) := by
        apply Finset.sum_le_sum
        intro l _
        rw [← Finset.sum_div]
        have h1 : ∑ j ∈ Finset.range n, Real.exp (-(((j:ℝ)+1)*t))^(l+1) =
            ∑ j ∈ Finset.range n, Real.exp (-((((l:ℝ)+1)*t) * ((j:ℝ)+1))) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        rw [h1, div_le_iff₀ (by positivity)]
        refine (geo_exp (by positivity) n).trans (le_of_eq ?_)
        field_simp
    _ ≤ (1/t) * 2 := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (inv_sq_sum m) (by positivity)
    _ = _ := by ring

/-- the numerator is at most `exp (4/t)` after normalisation -/
theorem num_prod_le (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ∏ j ∈ Finset.range n, ((1 + Real.exp (-(((j:ℝ)+1)*t))) / (1 - Real.exp (-(((j:ℝ)+1)*t)))) ≤ Real.exp (4/t) := by
  have hz : ∀ j : ℕ, 0 < Real.exp (-(((j:ℝ)+1)*t)) ∧ Real.exp (-(((j:ℝ)+1)*t)) < 1 := fun j => by
    refine ⟨Real.exp_pos _, ?_⟩
    rw [Real.exp_lt_one_iff]
    have : 0 < ((j:ℝ)+1)*t := by positivity
    linarith
  calc _ ≤ ∏ j ∈ Finset.range n, Real.exp (2 * -Real.log (1 - Real.exp (-(((j:ℝ)+1)*t)))) := by
        apply Finset.prod_le_prod
        · intro j _
          have := hz j
          have h1 : 0 < 1 - Real.exp (-(((j:ℝ)+1)*t)) := by linarith
          positivity
        · intro j _
          obtain ⟨h1, h2⟩ := hz j
          set z := Real.exp (-(((j:ℝ)+1)*t))
          have h3 : 0 < 1 - z := by linarith
          rw [two_mul, Real.exp_add, Real.exp_neg, Real.exp_log h3, div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [← one_div, le_div_iff₀ h3]
          nlinarith [sq_nonneg z]
    _ = Real.exp (2 * ∑ j ∈ Finset.range n, -Real.log (1 - Real.exp (-(((j:ℝ)+1)*t)))) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have := num_log_le n ht
        have e : 4/t = 2*(2/t) := by ring
        rw [e]; linarith

theorem norm_one_sub_sq (z x : ℝ) : ‖(1:ℂ) - (z:ℂ) * Complex.exp (x * Complex.I)‖^2 = (1-z)^2 + 4*z*Real.sin (x/2)^2 := by
  have h1 : (1:ℂ) - (z:ℂ) * Complex.exp (x * Complex.I) = ((1 - z * Real.cos x : ℝ) : ℂ) + ((-(z * Real.sin x) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I]; push_cast; ring
  rw [h1, Complex.sq_norm, Complex.normSq_add_mul_I]
  have h2 : Real.cos x = 1 - 2 * Real.sin (x/2)^2 := by
    have h := Real.cos_two_mul (x/2)
    rw [show 2*(x/2) = x by ring] at h
    have h' := Real.sin_sq_add_cos_sq (x/2)
    linarith
  have h3 := Real.sin_sq_add_cos_sq x
  have h4 : Real.sin x^2 = 1 - Real.cos x^2 := by linarith
  calc _ = 1 - 2*z*Real.cos x + z^2 * (Real.sin x^2 + Real.cos x^2) := by ring
    _ = _ := by rw [h3, h2]; ring

/-- the generating function off the real axis at tilt `t` -/
theorem NN_outer (s : Finset (ℕ × ℕ)) (hs : straight s) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖NN s ((Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I))‖ ≤ ‖NN s (Real.exp (-t) : ℂ)‖ * Real.exp (4/t) *
      ∏ p ∈ s, ((1 - Real.exp (-(hk s p*t))) / ‖(1:ℂ) - (Real.exp (-(hk s p*t)) : ℂ) * Complex.exp (((hk s p : ℝ)*θ : ℝ) * Complex.I)‖) := by
  obtain ⟨b, hb⟩ := eval_hook s hs
  set q : ℂ := (Real.exp (-t) : ℂ) with hq
  set u : ℂ := Complex.exp (θ * Complex.I) with hu
  have pw : ∀ h : ℕ, q^h = (Real.exp (-(h*t)) : ℂ) := by
    intro h
    rw [hq, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring
  have pu : ∀ h : ℕ, u^h = Complex.exp (((h:ℝ)*θ : ℝ) * Complex.I) := by
    intro h
    rw [hu, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have lt1 : ∀ h : ℕ, 1 ≤ h → Real.exp (-(h*t)) < 1 := by
    intro h hh
    rw [Real.exp_lt_one_iff]
    have : (0:ℝ) < h := by exact_mod_cast hh
    have := mul_pos this ht
    linarith
  have n1 : ∀ h : ℕ, 1 ≤ h → ‖(1:ℂ) - q^h‖ = 1 - Real.exp (-(h*t)) := by
    intro h hh
    rw [pw, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
    linarith [lt1 h hh]
  have n2 : ∀ h : ℕ, 1 ≤ h → 0 < ‖(1:ℂ) - (q*u)^h‖ := by
    intro h hh
    rw [norm_pos_iff]
    intro h0
    have h3 := lt1 h hh
    rw [mul_pow, pw, pu, sub_eq_zero] at h0
    have h4 := congrArg norm h0
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), norm_one, mul_one] at h4
    linarith
  have n3 : ∀ h : ℕ, ‖(1:ℂ) - (q*u)^h‖ ≤ 1 + Real.exp (-(h*t)) := by
    intro h
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [mul_pow, pw, pu, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    simp
  have b1 := congrArg norm (hb (q*u))
  have b2 := congrArg norm (hb q)
  rw [norm_mul, norm_mul, norm_prod, norm_prod, norm_pow, norm_mul] at b1
  rw [norm_mul, norm_mul, norm_prod, norm_prod, norm_pow] at b2
  have hu1 : ‖u‖ = 1 := by rw [hu]; exact Complex.norm_exp_ofReal_mul_I θ
  rw [hu1, mul_one] at b1
  have d1 : 0 < ∏ p ∈ s, ‖(1:ℂ) - (q*u)^(hk s p)‖ := Finset.prod_pos (fun p hp => n2 _ (hk_pos hp))
  have d2 : 0 < ∏ j ∈ Finset.range s.card, ‖(1:ℂ) - q^(j+1)‖ := Finset.prod_pos (fun j _ => by
    rw [n1 _ (Nat.succ_pos j)]; linarith [lt1 _ (Nat.succ_pos j)])
  have key : ∏ j ∈ Finset.range s.card, ‖(1:ℂ) - (q*u)^(j+1)‖ ≤ Real.exp (4/t) * ∏ j ∈ Finset.range s.card, ‖(1:ℂ) - q^(j+1)‖ := by
    rw [← div_le_iff₀ d2, ← Finset.prod_div_distrib]
    refine le_trans (Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)) (num_prod_le s.card ht)
    have h1 := lt1 (j+1) (Nat.succ_pos j)
    have h2 := n3 (j+1)
    rw [n1 _ (Nat.succ_pos j)]
    push_cast at h1 h2 ⊢
    apply div_le_div_of_nonneg_right h2 (by linarith)
  have goalprod : ∏ p ∈ s, ((1 - Real.exp (-(hk s p*t))) / ‖(1:ℂ) - (Real.exp (-(hk s p*t)) : ℂ) * Complex.exp (((hk s p : ℝ)*θ : ℝ) * Complex.I)‖) =
      (∏ p ∈ s, ‖(1:ℂ) - q^(hk s p)‖) / ∏ p ∈ s, ‖(1:ℂ) - (q*u)^(hk s p)‖ := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [n1 _ (hk_pos hp), mul_pow, pw, pu]
  rw [goalprod, ← mul_div_assoc, le_div_iff₀ d1]
  unfold NN
  rw [b1]
  calc _ ≤ ‖q‖^b * (Real.exp (4/t) * ∏ j ∈ Finset.range s.card, ‖(1:ℂ) - q^(j+1)‖) := by gcongr
    _ = Real.exp (4/t) * (‖q‖^b * ∏ j ∈ Finset.range s.card, ‖(1:ℂ) - q^(j+1)‖) := by ring
    _ = _ := by rw [← b2]; ring

/-- sine estimate: many short multiples are away from the period lattice -/
theorem sine_sum (L : ℕ) {θ : ℝ} (h0 : 0 < Real.sin (θ/2)) :
    (L:ℝ)/2 - 1/(2 * Real.sin (θ/2)) ≤ ∑ h ∈ Finset.range L, Real.sin (((h:ℝ)+1)*θ/2)^2 := by
  have h : ∀ L : ℕ, ∑ h ∈ Finset.range L, Real.sin (((h:ℝ)+1)*θ/2)^2 =
      (L:ℝ)/2 - (Real.sin (((L:ℝ)+1/2)*θ) - Real.sin (θ/2)) / (4 * Real.sin (θ/2)) := by
    intro L
    induction L with
    | zero => simp; left; ring_nf
    | succ L ih =>
      rw [Finset.sum_range_succ, ih]
      have e1 : Real.sin ((((L+1:ℕ):ℝ)+1/2)*θ) = Real.sin (((L:ℝ)+1/2)*θ) + 2 * Real.sin (θ/2) * Real.cos (((L:ℝ)+1)*θ) := by
        have a1 : (((L+1:ℕ):ℝ)+1/2)*θ = ((L:ℝ)+1)*θ + θ/2 := by push_cast; ring
        have a2 : ((L:ℝ)+1/2)*θ = ((L:ℝ)+1)*θ - θ/2 := by ring
        rw [a1, a2, Real.sin_add, Real.sin_sub]; ring
      have e2 : Real.cos (((L:ℝ)+1)*θ) = 1 - 2 * Real.sin (((L:ℝ)+1)*θ/2)^2 := by
        have h := Real.cos_two_mul (((L:ℝ)+1)*θ/2)
        rw [show 2*(((L:ℝ)+1)*θ/2) = ((L:ℝ)+1)*θ by ring] at h
        have h' := Real.sin_sq_add_cos_sq (((L:ℝ)+1)*θ/2)
        linarith
      rw [e1, e2]
      push_cast
      field_simp
      ring
  rw [h L]
  have h1 := Real.sin_le_one (((L:ℝ)+1/2)*θ)
  have h2 : (Real.sin (((L:ℝ)+1/2)*θ) - Real.sin (θ/2)) / (4 * Real.sin (θ/2)) ≤ 1/(2 * Real.sin (θ/2)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/- choice of the tilt, symmetry -/
theorem exists_tilt (D : ℕ) (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k) (m : ℝ) (j : ℕ) (hj : j ∈ Finset.range D)
    (hjm : (j:ℝ) < m) (hcj : 0 < c j) (h0 : 0 ≤ ∑ k ∈ Finset.range D, ((k:ℝ) - m) * c k) :
    ∃ t : ℝ, 0 ≤ t ∧ ∑ k ∈ Finset.range D, ((k:ℝ) - m) * c k * Real.exp (-(k*t)) = 0 := by
  set G : ℝ → ℝ := fun t => ∑ k ∈ Finset.range D, ((k:ℝ) - m) * c k * Real.exp (-(k*t)) with hG
  have hGc : Continuous G := by
    rw [hG]; exact continuous_finset_sum _ (fun k _ => by fun_prop)
  set S := ∑ k ∈ Finset.range D, |(k:ℝ) - m| * c k with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun k _ => mul_nonneg (abs_nonneg _) (hc k))
  have hδ : 0 < (m - j) * c j := mul_pos (by linarith) hcj
  have hmj : 0 < m - j := by linarith
  set T := S / ((m - j) * c j) / (m - j) with hT
  have hT0 : 0 ≤ T := by positivity
  have hneg : G T ≤ 0 := by
    have h1 : G T ≤ Real.exp (-(m*T)) * S - (m - j) * c j * Real.exp (-(j*T)) := by
      have h2 : G T + (m - j) * c j * Real.exp (-(j*T)) = ∑ k ∈ (Finset.range D).erase j, ((k:ℝ) - m) * c k * Real.exp (-(k*T)) := by
        rw [hG]
        simp only
        rw [← Finset.add_sum_erase _ _ hj]
        ring
      have h3 : ∑ k ∈ (Finset.range D).erase j, ((k:ℝ) - m) * c k * Real.exp (-(k*T)) ≤ Real.exp (-(m*T)) * S := by
        rw [hS, Finset.mul_sum]
        refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
          (fun k _ _ => mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (hc k))))
        intro k _
        rcases le_or_gt (k:ℝ) m with h | h
        · have a1 : ((k:ℝ) - m) * c k * Real.exp (-(k*T)) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (hc k)) (Real.exp_pos _).le
          exact a1.trans (mul_nonneg (Real.exp_pos _).le (mul_nonneg (abs_nonneg _) (hc k)))
        · rw [abs_of_pos (by linarith), mul_comm (Real.exp (-(m*T)))]
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) (hc k))
          apply Real.exp_le_exp.2
          nlinarith
      linarith
    have h4 : Real.exp (-(m*T)) * S ≤ (m - j) * c j * Real.exp (-(j*T)) := by
      have h5 : Real.exp (-(j*T)) = Real.exp (-(m*T)) * Real.exp ((m-j)*T) := by
        rw [← Real.exp_add]; ring_nf
      have h6 : (m-j)*T = S / ((m - j) * c j) := by rw [hT]; field_simp
      have h7 := Real.add_one_le_exp ((m-j)*T)
      have h8 : S = (m - j) * c j * ((m-j)*T) := by rw [h6]; field_simp
      rw [h5]
      have h9 : S ≤ (m - j) * c j * Real.exp ((m-j)*T) := by
        calc S = (m - j) * c j * ((m-j)*T) := h8
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      calc _ ≤ Real.exp (-(m*T)) * ((m - j) * c j * Real.exp ((m-j)*T)) := mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le
        _ = _ := by ring
    linarith
  have hpos : 0 ≤ G 0 := by simpa [hG] using h0
  obtain ⟨t, ht, ht2⟩ := intermediate_value_Icc' hT0 hGc.continuousOn ⟨hneg, hpos⟩
  exact ⟨t, ht.1, ht2⟩

/-- reciprocal functional equation -/
theorem NN_symm (s : Finset (ℕ × ℕ)) (hs : straight s) : ∃ b : ℕ, ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
    NN s q⁻¹ * q^(2*b + ∑ j ∈ Finset.range s.card, (j+1)) = NN s q * q^(∑ p ∈ s, hk s p) := by
  obtain ⟨b, hb⟩ := eval_hook s hs
  refine ⟨b, fun q h0 h1 => ?_⟩
  have b1 := hb q
  have b2 := hb q⁻¹
  have flip : ∀ h : ℕ, (1 - q⁻¹^h) * q^h = -(1 - q^h) := by
    intro h
    rw [sub_mul, one_mul, ← mul_pow, inv_mul_cancel₀ h0, one_pow]; ring
  have e1 : (∏ p ∈ s, (1 - q⁻¹^(hk s p))) * q^(∑ p ∈ s, hk s p) = (-1)^s.card * ∏ p ∈ s, (1 - q^(hk s p)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun p _ => flip _), Finset.prod_neg]
  have e2 : (∏ j ∈ Finset.range s.card, (1 - q⁻¹^(j+1))) * q^(∑ j ∈ Finset.range s.card, (j+1)) =
      (-1)^s.card * ∏ j ∈ Finset.range s.card, (1 - q^(j+1)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun p _ => flip _), Finset.prod_neg, Finset.card_range]
  have ne : ∏ p ∈ s, (1 - q^(hk s p)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 (fun p hp h => ?_)
    have h2 := congrArg norm (sub_eq_zero.1 h)
    rw [norm_one, norm_pow] at h2
    have := pow_lt_one₀ (norm_nonneg q) h1 (Nat.one_le_iff_ne_zero.1 (hk_pos hp))
    linarith
  have sg : ((-1:ℂ))^s.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have hqb : q⁻¹^b * q^b = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
  unfold NN
  set N1 := ∑ k ∈ Finset.range (dgr s), (coeff s k : ℂ) * q⁻¹^k
  set N0 := ∑ k ∈ Finset.range (dgr s), (coeff s k : ℂ) * q^k
  set P1 := ∏ p ∈ s, (1 - q⁻¹^(hk s p))
  set P0 := ∏ p ∈ s, (1 - q^(hk s p))
  set Q1 := ∏ j ∈ Finset.range s.card, (1 - q⁻¹^(j+1))
  set Q0 := ∏ j ∈ Finset.range s.card, (1 - q^(j+1))
  set A := q^(∑ p ∈ s, hk s p)
  rw [pow_add]
  set C := q^(∑ j ∈ Finset.range s.card, (j+1))
  apply mul_left_cancel₀ (mul_ne_zero sg ne)
  have hq2 : q^(2*b) = q^b * q^b := by rw [two_mul, pow_add]
  rw [hq2]
  calc (-1)^s.card * P0 * (N1 * (q^b * q^b * C)) = (P1 * A) * (N1 * (q^b * q^b * C)) := by rw [e1]
    _ = (N1 * P1) * A * q^b * q^b * C := by ring
    _ = (q⁻¹^b * q^b) * (Q1 * C) * A * q^b := by rw [b2]; ring
    _ = (-1)^s.card * (q^b * Q0) * A := by rw [hqb, e2]; ring
    _ = _ := by rw [← b1]; ring

theorem coeff_dgr {s : Finset (ℕ × ℕ)} {k : ℕ} (hk : dgr s ≤ k) : coeff s k = 0 :=
  coeff_zero (by unfold dgr at hk; omega)

/-- symmetry of the coefficients -/
theorem coeff_symm (s : Finset (ℕ × ℕ)) (hs : straight s) : ∃ E H : ℕ, ∀ k,
    coeff s k = if k + H ≤ E then coeff s (E - H - k) else 0 := by
  obtain ⟨b, hb⟩ := NN_symm s hs
  set E := 2*b + ∑ j ∈ Finset.range s.card, (j+1) with hE
  set H := ∑ p ∈ s, hk s p with hH
  refine ⟨E, H, fun k => ?_⟩
  set D := dgr s with hD
  let P1 : Polynomial ℂ := ∑ i ∈ Finset.range D, Polynomial.C (coeff s i : ℂ) * Polynomial.X^(D - i + E)
  let P2 : Polynomial ℂ := ∑ i ∈ Finset.range D, Polynomial.C (coeff s i : ℂ) * Polynomial.X^(i + H + D)
  have hP : P1 = P2 := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hinf : Set.Infinite ((fun x : ℝ => (x:ℂ)) '' Set.Ioo (0:ℝ) 1) :=
      (Set.Ioo_infinite (by norm_num)).image (Complex.ofReal_injective.injOn)
    refine hinf.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    have h0 : (x:ℂ) ≠ 0 := by exact_mod_cast hx.1.ne'
    have h1 := hb (x:ℂ) h0 (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2)
    show P1.eval (x:ℂ) = P2.eval (x:ℂ)
    simp only [P1, P2, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have h2 := congrArg (fun z => z * (x:ℂ)^D) h1
    simp only [NN, Finset.sum_mul] at h2
    refine Eq.trans ?_ (h2.trans ?_)
    · apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.1 hi
      have e : (x:ℂ)^D = (x:ℂ)^i * (x:ℂ)^(D-i) := by rw [← pow_add]; congr 1; omega
      have e2 : (x:ℂ)⁻¹^i * (x:ℂ)^i = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
      rw [e, pow_add]
      linear_combination (-((coeff s i : ℂ) * (x:ℂ)^E * (x:ℂ)^(D-i))) * e2
    · apply Finset.sum_congr rfl
      intro i _
      rw [pow_add, pow_add]; ring
  have hco := congrArg (fun P => Polynomial.coeff P (k + H + D)) hP
  simp only [P1, P2, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero] at hco
  have pick : ∀ k0 : ℕ, ∑ i ∈ Finset.range D, (if k0 = i then (coeff s i : ℂ) else 0) = coeff s k0 := by
    intro k0
    by_cases h : k0 < D
    · rw [Finset.sum_eq_single k0]
      · rw [if_pos rfl]
      · intro i _ hi; rw [if_neg (Ne.symm hi)]
      · intro h'; exact absurd (Finset.mem_range.2 h) h'
    · have h0 : coeff s k0 = 0 := coeff_dgr (not_lt.1 h)
      rw [h0, Finset.sum_eq_zero]
      · simp
      · intro i hi
        have := Finset.mem_range.1 hi
        rw [if_neg (by omega)]
  have r : ∑ i ∈ Finset.range D, (if k + H + D = i + H + D then (coeff s i : ℂ) else 0) = coeff s k := by
    rw [← pick k]
    exact Finset.sum_congr rfl (fun i _ => if_congr (by omega) rfl rfl)
  have l : ∑ i ∈ Finset.range D, (if k + H + D = D - i + E then (coeff s i : ℂ) else 0) = ((if k + H ≤ E then coeff s (E - H - k) else 0 : ℕ) : ℂ) := by
    by_cases hc : k + H ≤ E
    · rw [if_pos hc, ← pick (E - H - k)]
      exact Finset.sum_congr rfl (fun i hi => if_congr (by have := Finset.mem_range.1 hi; omega) rfl rfl)
    · rw [if_neg hc]
      rw [Finset.sum_eq_zero]
      · simp
      · intro i hi
        have := Finset.mem_range.1 hi
        rw [if_neg (by omega)]
  rw [r, l] at hco
  exact_mod_cast hco.symm

/-- a normalised hook factor off the real axis -/
theorem ratio_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (x : ℝ) :
    (1 - z) / ‖(1:ℂ) - (z:ℂ) * Complex.exp (x * Complex.I)‖ ≤ 1 ∧
    ∀ y : ℝ, 0 ≤ y → y * (1-z)^2 ≤ 4*z*Real.sin (x/2)^2 →
      (1 - z) / ‖(1:ℂ) - (z:ℂ) * Complex.exp (x * Complex.I)‖ ≤ 1 / Real.sqrt (1 + y) := by
  have h1 := norm_one_sub_sq z x
  set N := ‖(1:ℂ) - (z:ℂ) * Complex.exp (x * Complex.I)‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hz : 0 < 1 - z := by linarith
  have gen : ∀ y : ℝ, 0 ≤ y → y * (1-z)^2 ≤ 4*z*Real.sin (x/2)^2 → (1 - z) / N ≤ 1 / Real.sqrt (1 + y) := by
    intro y hy h
    have hs : 0 < Real.sqrt (1+y) := Real.sqrt_pos.2 (by linarith)
    have hs2 : Real.sqrt (1+y) * Real.sqrt (1+y) = 1+y := Real.mul_self_sqrt (by linarith)
    have hle : (1-z) * Real.sqrt (1+y) ≤ N := by
      apply le_of_sq_le_sq _ hN0
      rw [h1, mul_pow, sq (Real.sqrt (1+y)), hs2]; linarith
    have hNp : 0 < N := lt_of_lt_of_le (by positivity) hle
    rw [div_le_div_iff₀ hNp hs]; linarith
  refine ⟨?_, gen⟩
  have := gen 0 le_rfl (by rw [zero_mul]; positivity)
  simpa using this

/- shape test -/

theorem cf_exp {ι : Type} (S : Finset ι) (w x : ι → ℝ) (J μ v : ℝ) (hw : ∀ i ∈ S, 0 ≤ w i)
    (h1 : ∑ i ∈ S, w i = 1) (hx : ∀ i ∈ S, 0 ≤ x i ∧ x i ≤ J) (hμ : μ = ∑ i ∈ S, w i * x i)
    (hv : v = ∑ i ∈ S, w i * (x i - μ)^2) (θ : ℝ) (hθ : |θ| * J ≤ 1/8) :
    ∃ R : ℂ, ‖R‖ ≤ 5 * |θ|^3 * J^3 ∧
      ∑ i ∈ S, (w i : ℂ) * Complex.exp ((θ * x i : ℝ) * Complex.I) =
        Complex.exp (θ * μ * Complex.I - θ^2 * v / 2 + R) := by
  have hne : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with h | h
    · subst h; simp at h1
    · exact h
  obtain ⟨i0, hi0⟩ := hne
  have hJ : 0 ≤ J := le_trans (hx i0 hi0).1 (hx i0 hi0).2
  have hμ0 : 0 ≤ μ := by rw [hμ]; exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (hx i hi).1
  have hμJ : μ ≤ J := by
    rw [hμ]
    calc ∑ i ∈ S, w i * x i ≤ ∑ i ∈ S, w i * J :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hx i hi).2 (hw i hi)
      _ = J := by rw [← Finset.sum_mul, h1, one_mul]
  have habs : ∀ i ∈ S, |x i - μ| ≤ J := fun i hi => by
    rw [abs_le]; constructor <;> linarith [(hx i hi).1, (hx i hi).2]
  have hv0 : 0 ≤ v := by rw [hv]; exact Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hvJ : v ≤ J^2 := by
    rw [hv]
    calc ∑ i ∈ S, w i * (x i - μ)^2 ≤ ∑ i ∈ S, w i * J^2 :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
            (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (habs i hi) 2) (hw i hi)
      _ = J^2 := by rw [← Finset.sum_mul, h1, one_mul]
  set X := |θ| * J with hX
  have hX0 : 0 ≤ X := by positivity
  let y : ι → ℝ := fun i => θ * (x i - μ)
  let E : ι → ℂ := fun i => Complex.exp (y i * Complex.I) - 1 - y i * Complex.I + (y i:ℂ)^2/2
  have hE : ∀ i ∈ S, ‖E i‖ ≤ 4 * X^3 := fun i hi => by
    refine (exp_third (y i)).trans ?_
    have : |y i| ≤ X := by
      simp only [y, abs_mul]; exact mul_le_mul_of_nonneg_left (habs i hi) (abs_nonneg _)
    have := pow_le_pow_left₀ (abs_nonneg _) this 3
    linarith
  set T : ℂ := ∑ i ∈ S, (w i : ℂ) * E i with hT
  have hTn : ‖T‖ ≤ 4 * X^3 := by
    calc ‖T‖ ≤ ∑ i ∈ S, ‖(w i : ℂ) * E i‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, w i * (4 * X^3) := Finset.sum_le_sum fun i hi => by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i hi)]
          exact mul_le_mul_of_nonneg_left (hE i hi) (hw i hi)
      _ = 4 * X^3 := by rw [← Finset.sum_mul, h1, one_mul]
  have hsum : ∑ i ∈ S, (w i : ℂ) * Complex.exp (y i * Complex.I) = 1 + (-(θ^2 * v / 2) + T) := by
    have h1' : ∑ i ∈ S, (w i : ℂ) = 1 := by exact_mod_cast h1
    have h2' : ∑ i ∈ S, (w i : ℂ) * y i = 0 := by
      have : ∑ i ∈ S, w i * y i = 0 := by
        have : ∀ i ∈ S, w i * y i = θ * (w i * x i) - θ * μ * w i := fun i _ => by simp only [y]; ring
        rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1, ← hμ]; ring
      exact_mod_cast this
    have h3' : ∑ i ∈ S, (w i : ℂ) * (y i:ℂ)^2 = θ^2 * v := by
      have : ∑ i ∈ S, w i * (y i)^2 = θ^2 * v := by
        rw [hv, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [y]; ring
      exact_mod_cast this
    have : ∀ i ∈ S, (w i : ℂ) * Complex.exp (y i * Complex.I) =
        w i + (w i * y i) * Complex.I - (w i * (y i:ℂ)^2)/2 + w i * E i := fun i _ => by
      simp only [E]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_div, h1', h2', h3']; ring
  set z : ℂ := -(θ^2 * v / 2) + T with hz
  have hzn : ‖z‖ ≤ X^2 := by
    have h1 : ‖(-((θ:ℂ)^2 * v / 2))‖ ≤ X^2/2 := by
      have : (-((θ:ℂ)^2 * v / 2)) = ((-(θ^2 * v/2) : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity), hX, mul_pow, sq_abs]
      nlinarith [sq_nonneg θ]
    have := norm_add_le (-((θ:ℂ)^2 * v / 2)) T
    nlinarith [sq_nonneg X]
  have hz1 : ‖z‖ ≤ 1/2 := by nlinarith
  have hne1 : 1 + z ≠ 0 := by
    intro h
    have : z = -1 := by linear_combination h
    rw [this] at hz1; norm_num at hz1
  have hlog := Complex.norm_log_one_add_sub_self_le (z := z) (by linarith)
  have hlog' : ‖Complex.log (1+z) - z‖ ≤ X^3 := by
    refine hlog.trans ?_
    have : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖z‖^2 * (1-‖z‖)⁻¹/2 ≤ ‖z‖^2 * 2 / 2 := by gcongr
      _ = ‖z‖^2 := by ring
      _ ≤ (X^2)^2 := by gcongr
      _ = X^3 * X := by ring
      _ ≤ X^3 * 1 := by gcongr; linarith
      _ = X^3 := mul_one _
  refine ⟨T + (Complex.log (1+z) - z), ?_, ?_⟩
  · refine (norm_add_le _ _).trans ?_
    have : 5 * |θ|^3 * J^3 = 5 * X^3 := by rw [hX]; ring
    rw [this]; linarith
  · have e1 : (θ:ℂ) * μ * Complex.I - θ^2 * v / 2 + (T + (Complex.log (1+z) - z)) =
        θ * μ * Complex.I + Complex.log (1+z) := by rw [hz]; ring
    rw [e1, Complex.exp_add, Complex.exp_log hne1, ← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; simp only [y]; push_cast; ring

theorem mean_unique {ι : Type} (S : Finset ι) (w x : ι → ℝ) (m M V B ρ : ℝ)
    (hm : ∑ i ∈ S, w i * x i = m) (hρ : 0 < ρ)
    (h : ∀ θ : ℝ, |θ| ≤ ρ → ∃ R : ℂ, ‖R‖ ≤ B * |θ|^3 ∧
      ∑ i ∈ S, (w i : ℂ) * Complex.exp ((θ * x i : ℝ) * Complex.I) =
        Complex.exp (θ * M * Complex.I - θ^2 * V / 2 + R)) : M = m := by
  choose! R hR hf using h
  have hev : ∀ᶠ θ : ℝ in 𝓝 0, |θ| ≤ ρ := by
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) hρ] with θ hθ
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hθ; exact hθ.le
  have hRO : R =O[𝓝 (0:ℝ)] fun θ => ‖θ - 0‖^3 := by
    refine Asymptotics.IsBigO.of_bound B ?_
    filter_upwards [hev] with θ hθ
    rw [sub_zero, norm_pow, norm_norm, Real.norm_eq_abs]
    exact hR θ hθ
  have hRd : HasDerivAt R 0 0 := by
    have := (hRO.hasFDerivAt (𝕜 := ℝ) (by norm_num)).hasDerivAt
    simpa using this
  have hR0 : R 0 = 0 := by
    have := hR 0 (by simpa using hρ.le)
    simpa using this
  have hid : HasDerivAt (fun θ : ℝ => (θ:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hg : HasDerivAt (fun θ : ℝ => (θ:ℂ) * M * Complex.I - (θ:ℂ)^2 * V / 2 + R θ) (M * Complex.I) 0 := by
    have := (((hid.mul_const (M:ℂ)).mul_const Complex.I).sub (((hid.pow 2).mul_const (V:ℂ)).div_const 2)).add hRd
    refine this.congr_deriv ?_
    simp
  have hge := hg.cexp
  have h1 : HasDerivAt (fun θ : ℝ => ∑ i ∈ S, (w i : ℂ) * Complex.exp ((θ * x i : ℝ) * Complex.I)) (M * Complex.I) 0 := by
    refine (hge.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hev] with θ hθ using hf θ hθ
    · simp [hR0]
  have h2 : HasDerivAt (fun θ : ℝ => ∑ i ∈ S, (w i : ℂ) * Complex.exp ((θ * x i : ℝ) * Complex.I))
      (∑ i ∈ S, (w i : ℂ) * (x i * Complex.I)) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have := (((hid.mul_const (x i:ℂ)).mul_const Complex.I).cexp).const_mul (w i : ℂ)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp
    · exact Filter.Eventually.of_forall fun θ => by push_cast; rfl
  have h3 := h1.unique h2
  have h4 : ((∑ i ∈ S, w i * x i : ℝ) : ℂ) * Complex.I = M * Complex.I := by
    rw [h3]; push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
  have := mul_right_cancel₀ Complex.I_ne_zero h4
  rw [← hm]; exact_mod_cast this.symm


noncomputable def Pj (j : ℕ) (q : ℂ) : ℂ := ∑ i ∈ Finset.range j, q^i
noncomputable def Pr (j : ℕ) (r : ℝ) : ℝ := ∑ i ∈ Finset.range j, r^i

theorem Pj_real (j : ℕ) (r : ℝ) : Pj j (r:ℂ) = (Pr j r : ℂ) := by unfold Pj Pr; push_cast; rfl
theorem Pr_pos {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) : 0 < Pr j r :=
  Finset.sum_pos (fun i _ => pow_pos hr i) ⟨0, Finset.mem_range.2 hj⟩

theorem geo_NN (s : Finset (ℕ × ℕ)) (b : ℕ) (hb : ∀ q : ℂ,
    (∑ k ∈ Finset.range (dgr s), (coeff s k : ℂ) * q^k) * ∏ p ∈ s, (1 - q^(hk s p)) =
      q^b * ∏ j ∈ Finset.range s.card, (1 - q^(j+1))) (q : ℂ) :
    NN s q * ∏ p ∈ s, Pj (hk s p) q = q^b * ∏ j ∈ Finset.range s.card, Pj (j+1) q := by
  have hc : ∀ j, Continuous (Pj j) := fun j => by unfold Pj; fun_prop
  have hN : Continuous (NN s) := by unfold NN; fun_prop
  have key : (fun q => NN s q * ∏ p ∈ s, Pj (hk s p) q) = fun q => q^b * ∏ j ∈ Finset.range s.card, Pj (j+1) q := by
    refine Continuous.ext_on (dense_compl_singleton (1:ℂ)) ?_ ?_ ?_
    · exact hN.mul (continuous_finset_prod _ fun p _ => hc _)
    · exact (continuous_pow b).mul (continuous_finset_prod _ fun p _ => hc _)
    · intro q hq
      have hq1 : 1 - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
      have h := hb q
      have e : ∀ j, 1 - q^j = Pj j q * (1-q) := fun j => (geom_sum_mul_neg q j).symm
      simp only [e] at h
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_range,
        ← mul_assoc, ← mul_assoc] at h
      exact mul_right_cancel₀ (pow_ne_zero _ hq1) h
  exact congrFun key q

theorem Pj_le (j : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖Pj j ((r:ℂ) * Complex.exp (θ * Complex.I))‖ ≤ Pr j r := by
  unfold Pj Pr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_pow, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem Pj_ge (j : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    (1 - j * |θ|) * Pr j r ≤ ‖Pj j ((r:ℂ) * Complex.exp (θ * Complex.I))‖ := by
  have h : ‖(Pr j r : ℂ) - Pj j ((r:ℂ) * Complex.exp (θ * Complex.I))‖ ≤ j * |θ| * Pr j r := by
    rw [← Pj_real]; unfold Pj Pr
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have e : (r:ℂ)^i - ((r:ℂ) * Complex.exp (θ * Complex.I))^i = -((r^i : ℝ) : ℂ) * (Complex.exp (Complex.I * (i * θ : ℝ)) - 1) := by
      rw [mul_pow, ← Complex.exp_nat_mul]; push_cast
      rw [show (i:ℂ) * (θ * Complex.I) = Complex.I * (i * θ) by ring]; ring
    rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans ?_
    rw [Real.norm_eq_abs, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.mem_range.1 hi).le) (abs_nonneg _)
  have h2 := norm_sub_norm_le (Pr j r : ℂ) (Pj j ((r:ℂ) * Complex.exp (θ * Complex.I)))
  have h3 : ‖(Pr j r : ℂ)‖ = Pr j r := by
    rw [Complex.norm_real, Real.norm_of_nonneg]; exact Finset.sum_nonneg fun i _ => (pow_pos hr i).le
  rw [h3] at h2; linarith

theorem Pj_far (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ n) (hj2 : n ≤ 2 * j) (A x θ : ℝ) (hA : 1 ≤ A) (hx : |x| * n ≤ A)
    (hx1 : |x| ≤ 1) (hθ0 : 0 < |θ|) (hθ : |θ| ≤ Real.pi) :
    ‖Pj j ((Real.exp x:ℂ) * Complex.exp (θ * Complex.I))‖ ≤ (40 * Real.exp (2*A) / (n * |θ|)) * Pr j (Real.exp x) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hxj : ∀ i : ℕ, i ≤ n → |(i:ℝ) * x| ≤ A := fun i hi => by
    rw [abs_mul, Nat.abs_cast]
    have : (i:ℝ) ≤ n := by exact_mod_cast hi
    nlinarith [abs_nonneg x]
  have hPr : (n/2:ℝ) * Real.exp (-A) ≤ Pr j (Real.exp x) := by
    unfold Pr
    calc (n/2:ℝ) * Real.exp (-A) ≤ j * Real.exp (-A) := by
          have : (n:ℝ) ≤ 2 * j := by exact_mod_cast hj2
          gcongr; linarith
      _ = ∑ i ∈ Finset.range j, Real.exp (-A) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i hi => by
          rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.2
          have := (abs_le.1 (hxj i ((Finset.mem_range.1 hi).le.trans hj))).1; linarith
  set q := (Real.exp x:ℂ) * Complex.exp (θ * Complex.I) with hq
  have hgeo : Pj j q * (1 - q) = 1 - q^j := geom_sum_mul_neg q j
  have hnq : ‖q‖ = Real.exp x := by
    rw [hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h1 : ‖1 - q^j‖ ≤ 2 * Real.exp A := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow, hnq, ← Real.exp_nat_mul]
    have := Real.exp_le_exp.2 ((abs_le.1 (hxj j hj)).2)
    have := Real.one_le_exp (show 0 ≤ A by linarith)
    linarith
  have h2 : |θ|/5 ≤ ‖1 - q‖ := by
    have h := norm_one_sub_sq (Real.exp x) θ
    rw [← hq] at h
    have hsin : (|θ|/Real.pi)^2 ≤ Real.sin (θ/2)^2 := by
      have h3 := Real.mul_le_sin (x := |θ|/2) (by positivity) (by linarith)
      have h4 : Real.sin (|θ|/2)^2 = Real.sin (θ/2)^2 := by
        rcases abs_cases θ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        rw [neg_div, Real.sin_neg, neg_sq]
      rw [← h4]
      refine pow_le_pow_left₀ (by positivity) (le_trans (le_of_eq ?_) h3) 2
      field_simp
    have he : (1/3:ℝ) ≤ Real.exp x := by
      have h5 : Real.exp (-1) ≤ Real.exp x := Real.exp_le_exp.2 (by linarith [(abs_le.1 hx1).1])
      have h6 : (1/3:ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
      linarith
    have hpi : (|θ|/4)^2 ≤ (|θ|/Real.pi)^2 := by
      have := Real.pi_le_four
      have := Real.pi_pos
      gcongr
    have h7 : (|θ|/5)^2 ≤ ‖1 - q‖^2 := by
      rw [h]
      have : (0:ℝ) ≤ Real.sin (θ/2)^2 := sq_nonneg _
      nlinarith [sq_nonneg (1 - Real.exp x), sq_nonneg |θ|]
    exact abs_le_of_sq_le_sq' h7 (norm_nonneg _) |>.2
  have h3 : ‖Pj j q‖ * ‖1 - q‖ ≤ 2 * Real.exp A := by rw [← norm_mul, hgeo]; exact h1
  have h4 : ‖Pj j q‖ * (|θ|/5) ≤ 2 * Real.exp A := le_trans (by gcongr) h3
  have h5 : ‖Pj j q‖ ≤ 10 * Real.exp A / |θ| := by rw [le_div_iff₀ hθ0]; linarith
  refine h5.trans ?_
  calc 10 * Real.exp A / |θ| ≤ 20 * Real.exp A / |θ| := by gcongr; norm_num
    _ = (40 * Real.exp (2*A) / (n * |θ|)) * ((n/2:ℝ) * Real.exp (-A)) := by
        rw [two_mul, Real.exp_add, Real.exp_neg]; field_simp; ring
    _ ≤ _ := by gcongr

theorem Pj_double (j : ℕ) (r : ℝ) (hr : 0 < r) (θ : ℝ) :
    Pr j r^2 - ‖Pj j ((r:ℂ) * Complex.exp ((2*θ:ℝ) * Complex.I))‖^2 ≤
      4 * (Pr j r^2 - ‖Pj j ((r:ℂ) * Complex.exp (θ * Complex.I))‖^2) := by
  have key : ∀ θ : ℝ, ‖Pj j ((r:ℂ) * Complex.exp (θ * Complex.I))‖^2 =
      ∑ a ∈ Finset.range j, ∑ c ∈ Finset.range j, r^a * r^c * Real.cos ((a:ℝ) * θ - c * θ) := by
    intro θ
    have e : Pj j ((r:ℂ) * Complex.exp (θ * Complex.I)) =
        ((∑ a ∈ Finset.range j, r^a * Real.cos (a*θ) : ℝ) : ℂ) + ((∑ a ∈ Finset.range j, r^a * Real.sin (a*θ) : ℝ) : ℂ) * Complex.I := by
      unfold Pj; push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_pow, ← Complex.exp_nat_mul, show (a:ℂ) * (θ * Complex.I) = (a * θ) * Complex.I by ring, Complex.exp_mul_I]; ring
    rw [e, Complex.sq_norm, Complex.normSq_add_mul_I, sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Real.cos_sub]; ring
  have k0 : Pr j r^2 = ∑ a ∈ Finset.range j, ∑ c ∈ Finset.range j, r^a * r^c := by
    unfold Pr; rw [sq, Finset.sum_mul_sum]
  rw [key, key, k0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun c _ => ?_
  have h1 : (a:ℝ) * (2*θ) - c * (2*θ) = 2 * (a * θ - c * θ) := by ring
  rw [h1, Real.cos_two_mul]
  have h2 : (0:ℝ) < r^a * r^c := by positivity
  nlinarith [mul_nonneg h2.le (sq_nonneg (1 - Real.cos (a * θ - c * θ)))]


noncomputable def mm (j : ℕ) (r : ℝ) : ℝ := ∑ i ∈ Finset.range j, r^i / Pr j r * i
noncomputable def vv (j : ℕ) (r : ℝ) : ℝ := ∑ i ∈ Finset.range j, r^i / Pr j r * ((i:ℝ) - mm j r)^2

theorem wsum {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) : ∑ i ∈ Finset.range j, r^i / Pr j r = 1 := by
  rw [← Finset.sum_div]; exact div_self (Pr_pos hj hr).ne'

theorem vv_nonneg (j : ℕ) {r : ℝ} (hr : 0 < r) : 0 ≤ vv j r := by
  unfold vv
  refine Finset.sum_nonneg fun i hi => mul_nonneg (div_nonneg (by positivity) ?_) (sq_nonneg _)
  exact Finset.sum_nonneg fun i _ => (pow_pos hr i).le

theorem vv_le {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) : vv j r ≤ (j:ℝ)^2 := by
  have hP := Pr_pos hj hr
  have h0 : 0 ≤ mm j r := Finset.sum_nonneg fun i _ => by positivity
  have h1 : mm j r ≤ j := by
    unfold mm
    calc _ ≤ ∑ i ∈ Finset.range j, r^i / Pr j r * j := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (by exact_mod_cast (Finset.mem_range.1 hi).le) (by positivity)
      _ = j := by rw [← Finset.sum_mul, wsum hj hr, one_mul]
  unfold vv
  calc _ ≤ ∑ i ∈ Finset.range j, r^i / Pr j r * (j:ℝ)^2 := Finset.sum_le_sum fun i hi => by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have : (i:ℝ) ≤ j := by exact_mod_cast (Finset.mem_range.1 hi).le
          have : (0:ℝ) ≤ i := Nat.cast_nonneg i
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [abs_le]; constructor <;> linarith
    _ = _ := by rw [← Finset.sum_mul, wsum hj hr, one_mul]

theorem sq_sum_ge (j : ℕ) (c : ℝ) : ((j:ℝ)^3 - j)/12 ≤ ∑ i ∈ Finset.range j, ((i:ℝ) - c)^2 := by
  have h : ∑ i ∈ Finset.range j, ((i:ℝ) - c)^2 = ((j:ℝ)^3 - j)/12 + j * (((j:ℝ)-1)/2 - c)^2 := by
    induction j with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [h]; have : (0:ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_nonneg this (sq_nonneg (((j:ℝ)-1)/2 - c))]

theorem vv_ge {j n : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) {A x : ℝ} (hx : |x| * n ≤ A) :
    Real.exp (-(2*A)) * (((j:ℝ)^2 - 1)/12) ≤ vv j (Real.exp x) := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have hb : ∀ i : ℕ, i < j → |(i:ℝ) * x| ≤ A := fun i hi => by
    rw [abs_mul, Nat.abs_cast]
    have : (i:ℝ) ≤ n := by exact_mod_cast hi.le.trans hjn
    nlinarith [abs_nonneg x]
  have hP := Pr_pos hj (Real.exp_pos x)
  have hP2 : Pr j (Real.exp x) ≤ j * Real.exp A := by
    unfold Pr
    calc _ ≤ ∑ i ∈ Finset.range j, Real.exp A := Finset.sum_le_sum fun i hi => by
          rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (abs_le.1 (hb i (Finset.mem_range.1 hi))).2
      _ = _ := by simp
  have hw : ∀ i ∈ Finset.range j, Real.exp (-(2*A)) / j ≤ Real.exp x^i / Pr j (Real.exp x) := fun i hi => by
    have h1 : Real.exp (-A) ≤ Real.exp x^i := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hb i (Finset.mem_range.1 hi))).1])
    calc Real.exp (-(2*A)) / j = Real.exp (-A) / (j * Real.exp A) := by
          rw [show -(2*A) = -A + -A by ring, Real.exp_add, Real.exp_neg]; field_simp
      _ ≤ _ := div_le_div₀ (by positivity) h1 hP hP2
  unfold vv
  calc _ = Real.exp (-(2*A)) / j * (((j:ℝ)^3 - j)/12) := by field_simp
    _ ≤ Real.exp (-(2*A)) / j * ∑ i ∈ Finset.range j, ((i:ℝ) - mm j (Real.exp x))^2 :=
        mul_le_mul_of_nonneg_left (sq_sum_ge j _) (by positivity)
    _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)

theorem cf_one {j : ℕ} (hj : 1 ≤ j) {r : ℝ} (hr : 0 < r) (θ : ℝ) (hθ : |θ| * j ≤ 1/8) :
    ∃ R : ℂ, ‖R‖ ≤ 5 * |θ|^3 * (j:ℝ)^3 ∧ Pj j ((r:ℂ) * Complex.exp (θ * Complex.I)) = Pj j (r:ℂ) *
      Complex.exp (θ * (mm j r) * Complex.I - θ^2 * (vv j r) / 2 + R) := by
  have hP := Pr_pos hj hr
  obtain ⟨R, h1, h2⟩ := cf_exp (Finset.range j) (fun i => r^i / Pr j r) (fun i => (i:ℝ)) j (mm j r) (vv j r)
    (fun i _ => by positivity) (wsum hj hr)
    (fun i hi => ⟨Nat.cast_nonneg i, by exact_mod_cast (Finset.mem_range.1 hi).le⟩) rfl rfl θ hθ
  refine ⟨R, h1, ?_⟩
  rw [← h2, Pj_real, Finset.mul_sum]; unfold Pj
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (Pr j r : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  rw [mul_pow, ← Complex.exp_nat_mul]; push_cast
  rw [show (i:ℂ) * (θ * Complex.I) = θ * i * Complex.I by ring]; field_simp

theorem cf_prod {ι : Type} (S : Finset ι) (h : ι → ℕ) (hh : ∀ i ∈ S, 1 ≤ h i) {r : ℝ} (hr : 0 < r) (θ : ℝ)
    (hθ : ∀ i ∈ S, |θ| * h i ≤ 1/8) :
    ∃ R : ℂ, ‖R‖ ≤ 5 * |θ|^3 * ∑ i ∈ S, (h i:ℝ)^3 ∧
      ∏ i ∈ S, Pj (h i) ((r:ℂ) * Complex.exp (θ * Complex.I)) = (∏ i ∈ S, Pj (h i) (r:ℂ)) *
      Complex.exp (θ * (∑ i ∈ S, mm (h i) r : ℝ) * Complex.I - θ^2 * (∑ i ∈ S, vv (h i) r : ℝ) / 2 + R) := by
  have H : ∀ i ∈ S, _ := fun i hi => cf_one (hh i hi) hr θ (hθ i hi)
  choose! R h1 h2 using H
  refine ⟨∑ i ∈ S, R i, ?_, ?_⟩
  · rw [Finset.mul_sum]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum h1)
  · rw [Finset.prod_congr rfl h2, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]; push_cast
    rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]

theorem NN_center (s : Finset (ℕ × ℕ)) (b : ℕ) (hg : ∀ q : ℂ,
    NN s q * ∏ p ∈ s, Pj (hk s p) q = q^b * ∏ j ∈ Finset.range s.card, Pj (j+1) q)
    (hH : ∀ p ∈ s, hk s p ≤ s.card) {r : ℝ} (hr : 0 < r) (θ : ℝ) (hθ : |θ| * s.card ≤ 1/8) :
    ∃ R : ℂ, ‖R‖ ≤ 5 * |θ|^3 * (∑ p ∈ s, (hk s p:ℝ)^3 + ∑ j ∈ Finset.range s.card, ((j+1 : ℕ):ℝ)^3) ∧
      NN s ((r:ℂ) * Complex.exp (θ * Complex.I)) = NN s (r:ℂ) *
        Complex.exp (θ * (b + ∑ j ∈ Finset.range s.card, mm (j+1) r - ∑ p ∈ s, mm (hk s p) r : ℝ) * Complex.I
          - θ^2 * (∑ j ∈ Finset.range s.card, vv (j+1) r - ∑ p ∈ s, vv (hk s p) r : ℝ) / 2 + R) := by
  have hle : ∀ m : ℕ, m ≤ s.card → |θ| * m ≤ 1/8 := fun m hm => by
    have : (m:ℝ) ≤ s.card := by exact_mod_cast hm
    exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans hθ
  obtain ⟨R1, h1, e1⟩ := cf_prod s (hk s) (fun p hp => hk_pos hp) hr θ (fun p hp => hle _ (hH p hp))
  obtain ⟨R2, h2, e2⟩ := cf_prod (Finset.range s.card) (fun j => j+1) (fun j _ => Nat.succ_pos j) hr θ
    (fun j hj => hle _ (Finset.mem_range.1 hj))
  refine ⟨R2 - R1, ?_, ?_⟩
  · rw [mul_add, add_comm]; exact (norm_sub_le _ _).trans (add_le_add h2 h1)
  · have g1 := hg ((r:ℂ) * Complex.exp (θ * Complex.I))
    have g2 := hg (r:ℂ)
    rw [e1, e2] at g1
    have hne : ∏ p ∈ s, Pj (hk s p) (r:ℂ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => by
      rw [Pj_real]; exact_mod_cast (Pr_pos (hk_pos hp) hr).ne'
    set X1 := (θ:ℂ) * (∑ i ∈ s, mm (hk s i) r : ℝ) * Complex.I - θ^2 * (∑ i ∈ s, vv (hk s i) r : ℝ) / 2 + R1 with hX1
    set X2 := (θ:ℂ) * (∑ i ∈ Finset.range s.card, mm (i+1) r : ℝ) * Complex.I - θ^2 * (∑ i ∈ Finset.range s.card, vv (i+1) r : ℝ) / 2 + R2 with hX2
    have e3 : (θ:ℂ) * (b + ∑ j ∈ Finset.range s.card, mm (j+1) r - ∑ p ∈ s, mm (hk s p) r : ℝ) * Complex.I
          - θ^2 * (∑ j ∈ Finset.range s.card, vv (j+1) r - ∑ p ∈ s, vv (hk s p) r : ℝ) / 2 + (R2 - R1) =
          θ * b * Complex.I + X2 - X1 := by
      rw [hX1, hX2]; push_cast; ring
    rw [e3, Complex.exp_sub, Complex.exp_add]
    rw [mul_pow, ← Complex.exp_nat_mul, show (b:ℂ) * (θ * Complex.I) = θ * b * Complex.I by ring] at g1
    refine mul_right_cancel₀ (mul_ne_zero hne (Complex.exp_ne_zero X1)) ?_
    rw [g1]
    have e4 : NN s (r:ℂ) * (Complex.exp (θ * b * Complex.I) * Complex.exp X2 / Complex.exp X1) *
        ((∏ p ∈ s, Pj (hk s p) (r:ℂ)) * Complex.exp X1) =
        (NN s (r:ℂ) * ∏ p ∈ s, Pj (hk s p) (r:ℂ)) * (Complex.exp (θ * b * Complex.I) * Complex.exp X2) := by
      have := Complex.exp_ne_zero X1
      field_simp
    rw [e4, g2]; ring

/-- comparison of the modulus on a ray with the value on the axis -/
theorem center_ratio (s : Finset (ℕ × ℕ)) (b : ℕ) (hg : ∀ q : ℂ,
    NN s q * ∏ p ∈ s, Pj (hk s p) q = q^b * ∏ j ∈ Finset.range s.card, Pj (j+1) q)
    {r : ℝ} (hr : 0 < r) (θ H κ : ℝ) (hH : ∀ p ∈ s, (hk s p:ℝ) ≤ H) (hHθ : H * |θ| < 1) (hκ : 0 ≤ κ)
    (hk1 : ∀ j, j ≤ s.card → s.card ≤ 2 * j → ‖Pj j ((r:ℂ) * Complex.exp (θ * Complex.I))‖ ≤ κ * Pr j r) (hκ1 : κ ≤ 1) :
    ‖NN s ((r:ℂ) * Complex.exp (θ * Complex.I))‖ * (1 - H * |θ|)^s.card ≤ κ^(s.card/2) * ‖NN s (r:ℂ)‖ := by
  set q := (r:ℂ) * Complex.exp (θ * Complex.I) with hq
  have g1 := congrArg norm (hg q)
  have g2 := congrArg norm (hg (r:ℂ))
  have hnq : ‖q‖ = r := by
    rw [hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hnr : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [norm_mul, norm_mul, norm_pow, norm_prod, norm_prod, hnq] at g1
  rw [norm_mul, norm_mul, norm_pow, norm_prod, norm_prod, hnr] at g2
  have hPn : ∀ j, ‖Pj j (r:ℂ)‖ = Pr j r := fun j => by
    rw [Pj_real, Complex.norm_real, Real.norm_of_nonneg]; exact Finset.sum_nonneg fun i _ => (pow_pos hr i).le
  simp only [hPn] at g2
  have hD : (1 - H * |θ|)^s.card * ∏ p ∈ s, Pr (hk s p) r ≤ ∏ p ∈ s, ‖Pj (hk s p) q‖ := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun p hp => mul_nonneg (by linarith) (Pr_pos (hk_pos hp) hr).le) fun p hp => ?_
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Pr_pos (hk_pos hp) hr).le) (Pj_ge _ hr θ)
    have := mul_le_mul_of_nonneg_right (hH p hp) (abs_nonneg θ); linarith
  have hNu : ∏ j ∈ Finset.range s.card, ‖Pj (j+1) q‖ ≤ κ^(s.card/2) * ∏ j ∈ Finset.range s.card, Pr (j+1) r := by
    have h1 : ∏ j ∈ Finset.range s.card, ‖Pj (j+1) q‖ ≤
        ∏ j ∈ Finset.range s.card, ((if s.card ≤ 2*(j+1) then κ else 1) * Pr (j+1) r) := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j hj => ?_
      split_ifs with h
      · exact hk1 _ (Finset.mem_range.1 hj) h
      · rw [one_mul]; exact Pj_le _ hr θ
    refine h1.trans ?_
    rw [Finset.prod_mul_distrib]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun j _ => (Pr_pos (Nat.succ_pos j) hr).le)
    rw [← Finset.prod_filter, Finset.prod_const]
    refine pow_le_pow_of_le_one hκ hκ1 ?_
    calc s.card/2 = (Finset.Ico (s.card - s.card/2) s.card).card := by rw [Nat.card_Ico]; omega
      _ ≤ _ := Finset.card_le_card fun j hj => by
          rw [Finset.mem_Ico] at hj; rw [Finset.mem_filter, Finset.mem_range]; omega
  have hDp : 0 < ∏ p ∈ s, Pr (hk s p) r := Finset.prod_pos fun p hp => Pr_pos (hk_pos hp) hr
  refine le_of_mul_le_mul_right ?_ hDp
  calc _ = ‖NN s q‖ * ((1 - H * |θ|)^s.card * ∏ p ∈ s, Pr (hk s p) r) := by ring
    _ ≤ ‖NN s q‖ * ∏ p ∈ s, ‖Pj (hk s p) q‖ := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
    _ = r^b * ∏ j ∈ Finset.range s.card, ‖Pj (j+1) q‖ := g1
    _ ≤ r^b * (κ^(s.card/2) * ∏ j ∈ Finset.range s.card, Pr (j+1) r) := mul_le_mul_of_nonneg_left hNu (by positivity)
    _ = κ^(s.card/2) * (‖NN s (r:ℂ)‖ * ∏ p ∈ s, Pr (hk s p) r) := by rw [g2]; ring
    _ = _ := by ring


theorem hook_outer (s : Finset (ℕ × ℕ)) {t θ : ℝ} (ht : 0 < t) (h0 : 0 < θ) (h1 : θ ≤ Real.pi) (L : ℕ) (m : ℝ)
    (hL : 8 ≤ L) (hLt : L * t ≤ 1) (hm0 : 0 ≤ m) (hm : ∀ h, 1 ≤ h → h ≤ L → m ≤ mult s h) (y : ℝ) (hy : 0 ≤ y)
    (hy1 : y ≤ 1/16 * (θ/t)^2) (hy2 : y ≤ 1/16 / (L*t)^2) :
    ∏ p ∈ s, ((1 - Real.exp (-(hk s p*t))) / ‖(1:ℂ) - (Real.exp (-(hk s p*t)) : ℂ) * Complex.exp (((hk s p : ℝ)*θ : ℝ) * Complex.I)‖)
      ≤ Real.exp (-(1/16 * m * L * Real.log (1+y))) := by
  have hL0 : (8:ℝ) ≤ L := by exact_mod_cast hL
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  obtain ⟨G, hGs, hGc, hG⟩ : ∃ G : Finset ℕ, G ⊆ Finset.range L ∧ (L:ℝ)/8 ≤ G.card ∧
      ∀ i ∈ G, y * ((i:ℝ)+1)^2 * t^2 ≤ 4/3 * Real.sin (((i:ℝ)+1)*θ/2)^2 := by
    by_cases hc : θ ≤ 8/L
    · refine ⟨Finset.range (L/4), Finset.range_subset_range.2 (Nat.div_le_self _ _), ?_, fun i hi => ?_⟩
      · rw [Finset.card_range]
        have : L ≤ 8 * (L/4) := by omega
        have : (L:ℝ) ≤ 8 * ((L/4 : ℕ):ℝ) := by exact_mod_cast this
        linarith
      · have h2 : 4 * (i+1) ≤ L := by have := Finset.mem_range.1 hi; omega
        have h2' : 4 * ((i:ℝ)+1) ≤ L := by exact_mod_cast h2
        have h3 : ((i:ℝ)+1)*θ/2 ≤ 1 := by
          have : L * θ ≤ 8 := by rw [le_div_iff₀ (by linarith)] at hc; linarith
          nlinarith
        have h4 := Real.mul_le_sin (x := ((i:ℝ)+1)*θ/2) (by positivity) (by linarith [Real.pi_gt_three])
        have h5 : ((i:ℝ)+1)*θ/4 ≤ Real.sin (((i:ℝ)+1)*θ/2) := by
          refine le_trans ?_ h4
          have : 2/Real.pi * (((i:ℝ)+1)*θ/2) = ((i:ℝ)+1)*θ/Real.pi := by field_simp
          rw [this]; gcongr
        have h6 := pow_le_pow_left₀ (by positivity) h5 2
        have h7 : y * t^2 ≤ 1/16 * θ^2 := by
          have := mul_le_mul_of_nonneg_right hy1 (sq_nonneg t)
          rwa [div_pow, mul_assoc, div_mul_cancel₀ _ (by positivity)] at this
        have h8 := mul_le_mul_of_nonneg_right h7 (sq_nonneg ((i:ℝ)+1))
        nlinarith [sq_nonneg (((i:ℝ)+1)*θ)]
    · push Not at hc
      have hLθ : 8 ≤ L * θ := by rw [div_lt_iff₀ (by linarith)] at hc; linarith
      have hsin : 2/L ≤ Real.sin (θ/2) := by
        have h4 := Real.mul_le_sin (x := θ/2) (by positivity) (by linarith)
        refine le_trans ?_ h4
        have : 2/Real.pi * (θ/2) = θ/Real.pi := by field_simp
        rw [this, div_le_div_iff₀ (by linarith) hpi]; nlinarith
      have hsp : 0 < Real.sin (θ/2) := lt_of_lt_of_le (by positivity) hsin
      have hsum := sine_sum L hsp
      have h9 : 1/(2*Real.sin (θ/2)) ≤ L/4 := by
        rw [div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hsin (show (0:ℝ) ≤ L/2 by positivity)
        have e : (L:ℝ)/2 * (2/L) = 1 := by field_simp
        rw [e] at this; linarith
      refine ⟨(Finset.range L).filter (fun i => 1/20 ≤ Real.sin (((i:ℝ)+1)*θ/2)^2), Finset.filter_subset _ _, ?_, fun i hi => ?_⟩
      · have h10 : ∑ h ∈ Finset.range L, Real.sin (((h:ℝ)+1)*θ/2)^2 ≤
            ∑ h ∈ Finset.range L, ((if 1/20 ≤ Real.sin (((h:ℝ)+1)*θ/2)^2 then 1 else 0) + 1/20) := by
          refine Finset.sum_le_sum fun i _ => ?_
          split_ifs with h
          · linarith [Real.sin_sq_le_one (((i:ℝ)+1)*θ/2)]
          · push Not at h; linarith
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h10
        linarith
      · rw [Finset.mem_filter, Finset.mem_range] at hi
        have h2 : ((i:ℝ)+1) ≤ L := by exact_mod_cast hi.1
        have h7 : y * (L*t)^2 ≤ 1/16 := by rwa [le_div_iff₀ (by positivity)] at hy2
        have h8 : ((i:ℝ)+1)^2 ≤ (L:ℝ)^2 := pow_le_pow_left₀ (by positivity) h2 2
        have : y * ((i:ℝ)+1)^2 * t^2 ≤ y * (L:ℝ)^2 * t^2 := by gcongr
        nlinarith [hi.2]
  have hy1' : 0 < 1 + y := by linarith
  have hfac : ∀ p ∈ s, ((1 - Real.exp (-(hk s p*t))) / ‖(1:ℂ) - (Real.exp (-(hk s p*t)) : ℂ) * Complex.exp (((hk s p : ℝ)*θ : ℝ) * Complex.I)‖) ≤
      if hk s p - 1 ∈ G then 1/Real.sqrt (1+y) else 1 := by
    intro p hp
    have hk1 : 1 ≤ hk s p := hk_pos hp
    have hk1' : (1:ℝ) ≤ hk s p := by exact_mod_cast hk1
    have hz1 : Real.exp (-(hk s p*t)) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith
    obtain ⟨r1, r2⟩ := ratio_le (Real.exp_pos _) hz1 ((hk s p:ℝ)*θ)
    split_ifs with h
    · refine r2 y hy ?_
      have h3 := hG _ h
      have h4 : (((hk s p - 1 : ℕ):ℝ)+1) = hk s p := by
        have : (hk s p - 1) + 1 = hk s p := by omega
        exact_mod_cast this
      rw [h4] at h3
      have hle : (hk s p : ℝ) ≤ L := by
        have := Finset.mem_range.1 (hGs h)
        have : hk s p ≤ L := by omega
        exact_mod_cast this
      have h5 : (hk s p:ℝ) * t ≤ 1 := by nlinarith
      have h6 : 1 - Real.exp (-(hk s p*t)) ≤ hk s p * t := by linarith [Real.add_one_le_exp (-(hk s p*t))]
      have h7 : (1/3:ℝ) ≤ Real.exp (-(hk s p*t)) := by
        have h5 : Real.exp (-1) ≤ Real.exp (-(hk s p*t)) := Real.exp_le_exp.2 (by linarith)
        have h6 : (1/3:ℝ) ≤ Real.exp (-1) := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith [Real.exp_one_lt_d9])
        linarith
      have h8 : (1 - Real.exp (-(hk s p*t)))^2 ≤ (hk s p * t)^2 := pow_le_pow_left₀ (by linarith) h6 2
      have h9 := mul_le_mul_of_nonneg_left h8 hy
      nlinarith [sq_nonneg (Real.sin ((hk s p:ℝ)*θ/2))]
    · exact r1
  refine (Finset.prod_le_prod (fun p hp => ?_) hfac).trans ?_
  · refine div_nonneg ?_ (norm_nonneg _)
    have : Real.exp (-(hk s p*t)) ≤ 1 := by rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ hk s p := Nat.cast_nonneg _; nlinarith
    linarith
  · rw [← Finset.prod_filter, Finset.prod_const]
    have hcard : (L:ℝ)/8 * m ≤ ((s.filter (fun p => hk s p - 1 ∈ G)).card : ℝ) := by
      have h1 : (s.filter (fun p => hk s p - 1 ∈ G)).card = ∑ i ∈ G, mult s (i+1) := by
        refine (Finset.card_eq_sum_card_fiberwise (s := s.filter (fun p => hk s p - 1 ∈ G)) (f := fun p => hk s p - 1) (t := G) (fun p hp => (Finset.mem_filter.1 hp).2)).trans ?_
        refine Finset.sum_congr rfl fun i hi => ?_
        unfold mult
        congr 1; ext p
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, by have := hk_pos a; omega⟩
        · rintro ⟨a, b⟩; exact ⟨⟨a, by rw [b]; exact hi⟩, by omega⟩
      rw [h1]; push_cast
      calc (L:ℝ)/8 * m ≤ G.card * m := by gcongr
        _ = ∑ i ∈ G, m := by simp
        _ ≤ _ := Finset.sum_le_sum fun i hi => hm _ (by omega) (Finset.mem_range.1 (hGs hi))
    have hlog : 0 ≤ Real.log (1+y) := Real.log_nonneg (by linarith)
    have e : 1/Real.sqrt (1+y) = Real.exp (-(Real.log (1+y)/2)) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy1', one_div, ← Real.exp_neg]; congr 1; ring
    rw [e, ← Real.exp_nat_mul, Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right hcard hlog
    nlinarith

theorem rect_max (s : Finset (ℕ × ℕ)) (β x1 x2 M : ℝ) (hβ : 0 < β) (hβ1 : β < Real.pi) (hx : x1 < x2)
    (h1 : ∀ θ : ℝ, β ≤ |θ| → |θ| ≤ Real.pi → ‖NN s ((Real.exp x1:ℂ) * Complex.exp (θ * Complex.I))‖ ≤ M)
    (h2 : ∀ θ : ℝ, β ≤ |θ| → |θ| ≤ Real.pi → ‖NN s ((Real.exp x2:ℂ) * Complex.exp (θ * Complex.I))‖ ≤ M)
    (h3 : ∀ θ x : ℝ, |θ| = β → x1 ≤ x → x ≤ x2 → ‖NN s ((Real.exp x:ℂ) * Complex.exp (θ * Complex.I))‖ ≤ M)
    (x θ : ℝ) (hx1 : x1 ≤ x) (hx2 : x ≤ x2) (ht1 : β ≤ |θ|) (ht2 : |θ| ≤ Real.pi) :
    ‖NN s ((Real.exp x:ℂ) * Complex.exp (θ * Complex.I))‖ ≤ M := by
  let f : ℂ → ℂ := fun w => NN s (Complex.exp w)
  have hf : Differentiable ℂ f := by
    simp only [f]; unfold NN; fun_prop
  have hfe : ∀ (x θ : ℝ), f ⟨x, θ⟩ = NN s ((Real.exp x:ℂ) * Complex.exp (θ * Complex.I)) := fun x θ => by
    simp only [f]; rw [Complex.mk_eq_add_mul_I, Complex.exp_add, Complex.ofReal_exp]
  have hper : ∀ (x θ : ℝ), f ⟨x, θ⟩ = f ⟨x, θ + 2*Real.pi⟩ := fun x θ => by
    simp only [f]; congr 1
    rw [Complex.mk_eq_add_mul_I, Complex.mk_eq_add_mul_I]
    push_cast
    rw [show (x:ℂ) + (θ + 2*Real.pi) * Complex.I = (x + θ * Complex.I) + 2*Real.pi*Complex.I by ring, Complex.exp_periodic]
  have hred : ∀ θ : ℝ, β ≤ θ → θ ≤ 2*Real.pi - β → ∃ φ : ℝ, β ≤ |φ| ∧ |φ| ≤ Real.pi ∧ ∀ x, f ⟨x, θ⟩ = f ⟨x, φ⟩ := by
    intro θ a b
    by_cases h : θ ≤ Real.pi
    · exact ⟨θ, by rwa [abs_of_nonneg (by linarith)], by rwa [abs_of_nonneg (by linarith)], fun x => rfl⟩
    · push Not at h
      refine ⟨θ - 2*Real.pi, ?_, ?_, fun x => ?_⟩
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [hper x (θ - 2*Real.pi)]; congr 2; ring
  have hint : (Set.Ioo β (2*Real.pi - β)).Nonempty := ⟨Real.pi, hβ1, by linarith⟩
  have main : ∀ z ∈ Set.Icc x1 x2 ×ℂ Set.Icc β (2*Real.pi - β), ‖f z‖ ≤ M := by
    intro z hz
    refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := Set.Ioo x1 x2 ×ℂ Set.Ioo β (2*Real.pi - β))
      ((Metric.isBounded_Ioo _ _).reProdIm (Metric.isBounded_Ioo _ _)) hf.diffContOnCl ?_ ?_
    · intro w hw
      rw [Complex.frontier_reProdIm, closure_Ioo hx.ne, closure_Ioo (by linarith), frontier_Ioo hx, frontier_Ioo (by linarith)] at hw
      rcases hw with hw | hw
      · rw [Complex.mem_reProdIm] at hw
        obtain ⟨⟨a, b⟩, c⟩ := hw
        rcases c with c | c
        · have := h3 β w.re (abs_of_pos hβ) a b
          rw [← hfe, ← c] at this; exact this
        · have := h3 (-β) w.re (by rw [abs_neg, abs_of_pos hβ]) a b
          rw [← hfe, hper] at this
          have e : -β + 2*Real.pi = w.im := by rw [Set.mem_singleton_iff.1 c]; ring
          rw [e] at this; exact this
      · rw [Complex.mem_reProdIm] at hw
        obtain ⟨c, a, b⟩ := hw
        obtain ⟨φ, p1, p2, p3⟩ := hred _ a b
        rcases c with c | c
        · have := h1 φ p1 p2
          rw [← hfe, ← p3, ← c] at this; exact this
        · have := h2 φ p1 p2
          rw [← hfe, ← p3, ← Set.mem_singleton_iff.1 c] at this; exact this
    · rw [Complex.closure_reProdIm, closure_Ioo hx.ne, closure_Ioo (by linarith)]; exact hz
  rcases le_total 0 θ with h | h
  · rw [abs_of_nonneg h] at ht1 ht2
    rw [← hfe]; exact main _ ⟨⟨hx1, hx2⟩, ht1, by show θ ≤ _; linarith⟩
  · rw [abs_of_nonpos h] at ht1 ht2
    rw [← hfe, hper]; exact main _ ⟨⟨hx1, hx2⟩, by show β ≤ θ + _; linarith, by show θ + _ ≤ _; linarith⟩

theorem kappa_ex (A D δ : ℝ) (hA : 1 ≤ A) (hδ : 0 < δ) (hD : 160 * Real.exp (2*A) ≤ D) : ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧
    ∀ n j : ℕ, ∀ x θ : ℝ, D ≤ n → A ≤ n → j ≤ n → n ≤ 2*j → |x| * n ≤ A → δ ≤ n * |θ| → n * |θ| ≤ D →
      ‖Pj j ((Real.exp x:ℂ) * Complex.exp (θ * Complex.I))‖ ≤ κ * Pr j (Real.exp x) := by
  set B0 := 80 * Real.exp (2*A) with hB0
  have hB0p : 0 < B0 := by positivity
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (B0/δ) (show (1:ℝ) < 2 by norm_num)
  have hm' : B0 / 2^m ≤ δ := by
    rw [div_lt_iff₀ hδ] at hm; rw [div_le_iff₀ (by positivity)]; linarith
  have key : ∀ m : ℕ, ∀ n j : ℕ, ∀ x θ : ℝ, D ≤ n → A ≤ n → j ≤ n → n ≤ 2*j → |x| * n ≤ A → B0/2^m ≤ n * |θ| → n * |θ| ≤ D →
      (3/4)/4^m * Pr j (Real.exp x)^2 ≤ Pr j (Real.exp x)^2 - ‖Pj j ((Real.exp x:ℂ) * Complex.exp (θ * Complex.I))‖^2 := by
    intro m n j x θ hn hAn hj hj2 hx h1 h2
    have hn0 : (0:ℝ) < n := by linarith
    have hθ0 : 0 < |θ| := by
      by_contra h
      have : |θ| = 0 := le_antisymm (not_lt.1 h) (abs_nonneg _)
      rw [this, mul_zero] at h1; have : 0 < B0/2^m := by positivity
      linarith
    have far : B0 ≤ n * |θ| → (3/4) * Pr j (Real.exp x)^2 ≤ Pr j (Real.exp x)^2 - ‖Pj j ((Real.exp x:ℂ) * Complex.exp (θ * Complex.I))‖^2 := by
      intro h
      have hx1 : |x| ≤ 1 := by
        by_contra hc; push Not at hc; nlinarith
      have hθπ : |θ| ≤ Real.pi := by
        have : |θ| ≤ 1 := by by_contra hc; push Not at hc; nlinarith
        linarith [Real.pi_gt_three]
      have h3 := Pj_far n j (by exact_mod_cast hn0) hj hj2 A x θ hA hx hx1 hθ0 hθπ
      have hP : 0 ≤ Pr j (Real.exp x) := Finset.sum_nonneg fun i _ => (pow_pos (Real.exp_pos x) i).le
      have h4 : 40 * Real.exp (2*A) / (n * |θ|) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 hP)
      have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
      nlinarith
    induction m generalizing θ with
    | zero => simpa using far (by simpa using h1)
    | succ m ih =>
      have hs := sq_nonneg (Pr j (Real.exp x))
      by_cases h : B0 ≤ n * |θ|
      · refine le_trans (mul_le_mul_of_nonneg_right ?_ hs) (far h)
        exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
      · push Not at h
        have e : |2*θ| = 2 * |θ| := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        have h3 := ih (2*θ) (by rw [e]; rw [pow_succ, ← div_div] at h1; linarith) (by rw [e]; linarith) (by rw [e]; positivity)
          (fun h => by
            have := far
            clear this
            have hx1 : |x| ≤ 1 := by
              by_contra hc; push Not at hc; nlinarith
            have hn2 : (n:ℝ) * |2*θ| ≤ D := by rw [e]; linarith
            have hθπ : |2*θ| ≤ Real.pi := by
              have : |2*θ| ≤ 1 := by by_contra hc; push Not at hc; nlinarith
              linarith [Real.pi_gt_three]
            have h3 := Pj_far n j (by exact_mod_cast hn0) hj hj2 A x (2*θ) hA hx hx1 (by rw [e]; positivity) hθπ
            have hP : 0 ≤ Pr j (Real.exp x) := Finset.sum_nonneg fun i _ => (pow_pos (Real.exp_pos x) i).le
            have h4 : 40 * Real.exp (2*A) / (n * |2*θ|) ≤ 1/2 := by
              rw [div_le_iff₀ (by rw [e]; positivity)]; linarith
            have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 hP)
            have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
            nlinarith)
        have h4 := Pj_double j (Real.exp x) (Real.exp_pos x) θ
        have h5 := h3.trans h4
        rw [pow_succ, ← div_div]
        nlinarith
  have hc0 : 0 < (3/4:ℝ)/4^m := by positivity
  have hc1 : (3/4:ℝ)/4^m ≤ 3/4 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  refine ⟨Real.sqrt (1 - (3/4)/4^m), Real.sqrt_pos.2 (by linarith), by rw [Real.sqrt_lt' one_pos]; linarith, ?_⟩
  intro n j x θ hn hAn hj hj2 hx h1 h2
  have h3 := key m n j x θ hn hAn hj hj2 hx (hm'.trans h1) h2
  have hP : 0 ≤ Pr j (Real.exp x) := Finset.sum_nonneg fun i _ => (pow_pos (Real.exp_pos x) i).le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith


noncomputable def PV (s : Finset (ℕ × ℕ)) (r : ℝ) : ℝ := ∑ k ∈ Finset.range (dgr s), (coeff s k : ℝ) * r^k

theorem NN_real (s : Finset (ℕ × ℕ)) (r : ℝ) : NN s (r:ℂ) = (PV s r : ℂ) := by unfold NN PV; push_cast; rfl
theorem PV_nonneg (s : Finset (ℕ × ℕ)) {r : ℝ} (hr : 0 < r) : 0 ≤ PV s r :=
  Finset.sum_nonneg fun k _ => by positivity
theorem NN_norm (s : Finset (ℕ × ℕ)) {r : ℝ} (hr : 0 < r) : ‖NN s (r:ℂ)‖ = PV s r := by
  rw [NN_real, Complex.norm_real, Real.norm_of_nonneg (PV_nonneg s hr)]
theorem PV_pos (s : Finset (ℕ × ℕ)) {r : ℝ} (hr : 0 < r) {k : ℕ} (hk : k < dgr s) (hc : 0 < coeff s k) : 0 < PV s r := by
  unfold PV
  have : (0:ℝ) < coeff s k := by exact_mod_cast hc
  exact Finset.sum_pos' (fun k _ => by positivity) ⟨k, Finset.mem_range.2 hk, by positivity⟩

theorem major_le2 {s : Finset (ℕ × ℕ)} (f : Filling s) : major f ≤ s.card * s.card := by
  unfold major
  calc _ ≤ ∑ i : Fin s.card, s.card := Finset.sum_le_sum fun i _ => ?_
    _ = _ := by simp
  calc _ ≤ ∑ j : Fin s.card, if j.val = i.val + 1 then i.val + 1 else 0 := Finset.sum_le_sum fun j _ => by
        by_cases h : j.val = i.val + 1
        · rw [if_pos h]; split_ifs <;> omega
        · rw [if_neg h, if_neg (fun hc => h hc.1)]
    _ = (Finset.univ.filter (fun j : Fin s.card => j.val = i.val + 1)).card * (i.val + 1) := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    _ ≤ 1 * s.card := by
        refine Nat.mul_le_mul ?_ i.isLt
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        exact Fin.ext (hx.2.trans hy.2.symm)
    _ = _ := one_mul _

theorem coeff_zero2 {s : Finset (ℕ × ℕ)} {k : ℕ} (hk : s.card * s.card < k) : coeff s k = 0 := by
  unfold coeff
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f _ h
  have := major_le2 f; omega

theorem PV_shift (s : Finset (ℕ × ℕ)) {x x' u : ℝ} (hu : 0 ≤ u) (h : x - x' ≤ u) :
    PV s (Real.exp x) ≤ Real.exp (u * (s.card:ℝ)^2) * PV s (Real.exp x') := by
  unfold PV
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  by_cases hk : s.card * s.card < k
  · rw [coeff_zero2 hk]; simp
  · push Not at hk
    have hk' : (k:ℝ) ≤ (s.card:ℝ)^2 := by rw [sq]; exact_mod_cast hk
    have h0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
    have : Real.exp x^k ≤ Real.exp (u * (s.card:ℝ)^2) * Real.exp x'^k := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      nlinarith
    calc _ ≤ (coeff s k:ℝ) * (Real.exp (u * (s.card:ℝ)^2) * Real.exp x'^k) := by gcongr
      _ = _ := by ring

theorem NN_abs (s : Finset (ℕ × ℕ)) (r θ : ℝ) :
    ‖NN s ((r:ℂ) * Complex.exp (θ * Complex.I))‖ = ‖NN s ((r:ℂ) * Complex.exp (|θ| * Complex.I))‖ := by
  rcases abs_cases θ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  have e : (r:ℂ) * Complex.exp ((-θ:ℝ) * Complex.I) = (starRingEnd ℂ) ((r:ℂ) * Complex.exp (θ * Complex.I)) := by
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; congr 2; ring
  have e2 : ∀ q, NN s ((starRingEnd ℂ) q) = (starRingEnd ℂ) (NN s q) := fun q => by
    unfold NN; rw [map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul, map_pow, Complex.conj_natCast]
  rw [e, e2, Complex.norm_conj]

theorem NN_inv (s : Finset (ℕ × ℕ)) (hs : straight s) {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖NN s ((Real.exp t:ℂ) * Complex.exp (θ * Complex.I))‖ * PV s (Real.exp (-t)) =
      ‖NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I))‖ * PV s (Real.exp t) := by
  obtain ⟨b, hb⟩ := NN_symm s hs
  have hlt : Real.exp (-t) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  have key : ∀ θ : ℝ, ‖NN s ((Real.exp t:ℂ) * Complex.exp (θ * Complex.I))‖ * Real.exp (-t)^(2*b + ∑ j ∈ Finset.range s.card, (j+1)) =
      ‖NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I))‖ * Real.exp (-t)^(∑ p ∈ s, hk s p) := by
    intro θ
    set q := (Real.exp (-t):ℂ) * Complex.exp ((-θ:ℝ) * Complex.I) with hq
    have hn : ‖q‖ = Real.exp (-t) := by
      rw [hq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h := congrArg norm (hb q (by rw [← norm_pos_iff, hn]; exact Real.exp_pos _) (by rw [hn]; exact hlt))
    rw [norm_mul, norm_mul, norm_pow, norm_pow, hn] at h
    have e : q⁻¹ = (Real.exp t:ℂ) * Complex.exp (θ * Complex.I) := by
      rw [hq, mul_inv, ← Complex.exp_neg, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]; congr 2; push_cast; ring
    rw [e] at h
    rw [h, NN_abs s _ θ, hq, NN_abs s _ (-θ), abs_neg]
  have k1 := key θ
  have k0 := key 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at k0
  rw [NN_norm s (Real.exp_pos _), NN_norm s (Real.exp_pos _)] at k0
  have hp : (0:ℝ) < Real.exp (-t)^(2*b + ∑ j ∈ Finset.range s.card, (j+1)) := by positivity
  have hp2 : (0:ℝ) < Real.exp (-t)^(∑ p ∈ s, hk s p) := by positivity
  refine mul_right_cancel₀ (mul_pos hp hp2).ne' ?_
  linear_combination (PV s (Real.exp (-t)) * Real.exp (-t)^(∑ p ∈ s, hk s p)) * k1 - (‖NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I))‖ * Real.exp (-t)^(∑ p ∈ s, hk s p)) * k0

theorem out_side (s : Finset (ℕ × ℕ)) (hs : straight s) {t θ : ℝ} (ht : 0 < t) (h0 : 0 < |θ|) (h1 : |θ| ≤ Real.pi) (L : ℕ) (m : ℝ)
    (hL : 8 ≤ L) (hLt : L * t ≤ 1) (hm0 : 0 ≤ m) (hm : ∀ h, 1 ≤ h → h ≤ L → m ≤ mult s h) (y : ℝ) (hy : 0 ≤ y)
    (hy1 : y ≤ 1/16 * (|θ|/t)^2) (hy2 : y ≤ 1/16 / (L*t)^2) :
    ‖NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I))‖ ≤
      Real.exp (4/t - 1/16 * m * L * Real.log (1+y)) * PV s (Real.exp (-t)) := by
  rw [NN_abs]
  refine (NN_outer s hs ht |θ|).trans ?_
  rw [NN_norm s (Real.exp_pos _)]
  have h := hook_outer s ht h0 h1 L m hL hLt hm0 hm y hy hy1 hy2
  rw [sub_eq_add_neg, Real.exp_add]
  calc _ ≤ PV s (Real.exp (-t)) * Real.exp (4/t) * _ := mul_le_mul_of_nonneg_left h
          (mul_nonneg (PV_nonneg s (Real.exp_pos _)) (Real.exp_pos _).le)
    _ = _ := by ring

theorem tilt_mean (s : Finset (ℕ × ℕ)) (k : ℕ) (t V B ρ Mn : ℝ) (hk : k + 2 < dgr s) (hc : 0 < coeff s k)
    (hz : ∑ j ∈ Finset.range (dgr s), ((j:ℝ) - ((k:ℝ)+1)) * coeff s j * Real.exp (-(j*t)) = 0) (hρ : 0 < ρ)
    (h : ∀ θ : ℝ, |θ| ≤ ρ → ∃ R : ℂ, ‖R‖ ≤ B * |θ|^3 ∧ NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I)) =
      NN s (Real.exp (-t):ℂ) * Complex.exp (θ * (Mn:ℂ) * Complex.I - θ^2 * (V:ℂ) / 2 + R)) : Mn = k + 1 := by
  have hP := PV_pos s (Real.exp_pos (-t)) (show k < dgr s by omega) hc
  have hP' : (PV s (Real.exp (-t)) : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  refine mean_unique (Finset.range (dgr s)) (fun j => coeff s j * Real.exp (-t)^j / PV s (Real.exp (-t))) (fun j => (j:ℝ))
    ((k:ℝ)+1) Mn V B ρ ?_ hρ fun θ hθ => ?_
  · have e : ∀ j ∈ Finset.range (dgr s), (coeff s j:ℝ) * Real.exp (-t)^j / PV s (Real.exp (-t)) * j =
        (((j:ℝ) - ((k:ℝ)+1)) * coeff s j * Real.exp (-(j*t)) + ((k:ℝ)+1) * (coeff s j * Real.exp (-t)^j)) / PV s (Real.exp (-t)) := by
      intro j _
      rw [← Real.exp_nat_mul, show (j:ℝ) * -t = -(j*t) by ring]; ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_div, Finset.sum_add_distrib, hz, zero_add, ← Finset.mul_sum]
    exact mul_div_cancel_right₀ _ hP.ne'
  · obtain ⟨R, h1, h2⟩ := h θ hθ
    refine ⟨R, h1, ?_⟩
    rw [NN_real] at h2
    refine mul_left_cancel₀ hP' ?_
    rw [← h2, Finset.mul_sum]; unfold NN
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← Complex.exp_nat_mul, show (j:ℂ) * (θ * Complex.I) = θ * j * Complex.I by ring]
    push_cast; field_simp

theorem tilt_fin : ∃ c1 : ℝ, 0 < c1 ∧ ∀ (s : Finset (ℕ × ℕ)) (k : ℕ) (t V B ρ Mn ε : ℝ), k + 2 < dgr s → 0 < coeff s k →
    ∑ j ∈ Finset.range (dgr s), ((j:ℝ) - ((k:ℝ)+1)) * coeff s j * Real.exp (-(j*t)) = 0 →
    0 < V → 0 ≤ B → 0 < ρ → ρ ≤ 1 →
    (∀ θ : ℝ, |θ| ≤ ρ → ∃ R : ℂ, ‖R‖ ≤ B * |θ|^3 ∧ NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I)) =
      NN s (Real.exp (-t):ℂ) * Complex.exp (θ * (Mn:ℂ) * Complex.I - θ^2 * (V:ℂ) / 2 + R)) →
    B * ρ ≤ V/4 → 1 ≤ ρ * Real.sqrt V → B ≤ c1 * (V * Real.sqrt V) →
    (∀ θ : ℝ, ρ ≤ |θ| → |θ| ≤ Real.pi → ‖NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I))‖ ≤ ε * PV s (Real.exp (-t))) →
    ε ≤ c1 / (V * Real.sqrt V) →
    0 < 2 * ((coeff s (k+1) : ℝ) * Real.exp (-t)^(k+1)) - coeff s k * Real.exp (-t)^k - coeff s (k+2) * Real.exp (-t)^(k+2) := by
  obtain ⟨c0, hc0, H⟩ := tilt_apply
  refine ⟨c0/32, by positivity, fun s k t V B ρ Mn ε hk hc hz hV hB hρ hρ1 h1 h2 h3 h4 h5 h6 => ?_⟩
  have hMn := tilt_mean s k t V B ρ Mn hk hc hz hρ h1
  subst hMn
  have hP := PV_pos s (Real.exp_pos (-t)) (show k < dgr s by omega) hc
  have hVs : 0 < V * Real.sqrt V := by positivity
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_le_four
  refine H s k (Real.exp (-t)) V B ρ (PV s (Real.exp (-t))) hk hP (NN_real s _) hV hB hρ hρ1 h1 h2 h3
    (h4.trans (by apply mul_le_mul_of_nonneg_right _ hVs.le; linarith)) ?_
  have hb : ∀ θ : ℝ, ρ ≤ |θ| → |θ| ≤ Real.pi → ‖(WW θ : ℂ) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I)))‖ ≤
      4 * (ε * PV s (Real.exp (-t))) := by
    intro θ a b
    have e : Complex.exp (-(((k+1:ℕ):ℂ) * θ * Complex.I)) = Complex.exp (((-((k+1:ℕ) * θ) : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [norm_mul, norm_mul, e, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (WW_nonneg θ)]
    refine mul_le_mul ?_ (h5 θ a b) (norm_nonneg _) (by norm_num)
    unfold WW; linarith [Real.neg_one_le_cos θ]
  have hε : 0 ≤ ε * PV s (Real.exp (-t)) := le_trans (norm_nonneg _) (h5 Real.pi (by rw [abs_of_pos hpi]; linarith [Real.pi_gt_three]) (abs_of_pos hpi).le)
  have i1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -Real.pi) (b := -ρ) (C := 4 * (ε * PV s (Real.exp (-t))))
    (f := fun θ : ℝ => (WW θ : ℂ) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I))))
    (fun θ hθ => by
      rw [Set.uIoc_of_le (by linarith [Real.pi_gt_three])] at hθ
      apply hb <;> rw [abs_of_neg (by linarith [hθ.2])] <;> linarith [hθ.1, hθ.2])
  have i2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := ρ) (b := Real.pi) (C := 4 * (ε * PV s (Real.exp (-t))))
    (f := fun θ : ℝ => (WW θ : ℂ) * (Complex.exp (-((k+1:ℕ) * θ * Complex.I)) * NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I))))
    (fun θ hθ => by
      rw [Set.uIoc_of_le (by linarith [Real.pi_gt_three])] at hθ
      apply hb <;> rw [abs_of_pos (by linarith [hθ.1])] <;> linarith [hθ.1, hθ.2])
  refine (norm_add_le _ _).trans ((add_le_add i1 i2).trans ?_)
  have a1 : |-ρ - -Real.pi| ≤ 4 := by rw [abs_le]; constructor <;> linarith [Real.pi_gt_three]
  have a2 : |Real.pi - ρ| ≤ 4 := by rw [abs_le]; constructor <;> linarith [Real.pi_gt_three]
  have b1 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 4 * (ε * PV s (Real.exp (-t))) by linarith)
  have b2 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 4 * (ε * PV s (Real.exp (-t))) by linarith)
  have b3 := mul_le_mul_of_nonneg_right h6 hP.le
  have b4 : c0 / 32 / (V * Real.sqrt V) * PV s (Real.exp (-t)) = (c0 / (V * Real.sqrt V) * PV s (Real.exp (-t)))/32 := by ring
  rw [b4] at b3
  linarith

theorem NN_tail2 (s : Finset (ℕ × ℕ)) (b : ℕ) (hb : ∀ q : ℂ,
    (∑ k ∈ Finset.range (dgr s), (coeff s k : ℂ) * q^k) * ∏ p ∈ s, (1 - q^(hk s p)) =
      q^b * ∏ j ∈ Finset.range s.card, (1 - q^(j+1))) : ∀ t : ℝ, 0 < t → ∀ θ : ℝ,
    ∃ R : ℂ, ‖R‖ ≤ 4 * |θ|^3 * (∑ p ∈ s, BB 3 (hk s p) t + ∑ j ∈ Finset.range s.card, BB 3 (j+1) t) ∧
      NN s ((Real.exp (-t) : ℂ) * Complex.exp (θ * Complex.I)) = NN s (Real.exp (-t) : ℂ) *
        Complex.exp (θ * (b + ∑ p ∈ s, BB 1 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 1 (j+1) t : ℝ) * Complex.I
          - θ^2 * (∑ p ∈ s, BB 2 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 2 (j+1) t : ℝ) / 2 + R) := by
  intro t ht θ
  obtain ⟨R1, h1, e1⟩ := prod_factor_exp s (hk s) (fun p hp => hk_pos hp) ht θ
  obtain ⟨R2, h2, e2⟩ := prod_factor_exp (Finset.range s.card) (fun j => j+1) (fun j _ => Nat.succ_pos j) ht θ
  refine ⟨R1 - R2, ?_, ?_⟩
  · rw [mul_add]; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  · set q : ℂ := (Real.exp (-t) : ℂ) with hq
    set u : ℂ := Complex.exp (θ * Complex.I) with hu
    have pw : ∀ h : ℕ, q^h = (Real.exp (-(h*t)) : ℂ) := by
      intro h
      rw [hq, ← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; ring
    have pu : ∀ h : ℕ, u^h = Complex.exp (((h:ℝ)*θ : ℝ) * Complex.I) := by
      intro h
      rw [hu, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have lt1 : ∀ h : ℕ, 1 ≤ h → Real.exp (-(h*t)) < 1 := by
      intro h hh
      rw [Real.exp_lt_one_iff]
      have : (0:ℝ) < h := by exact_mod_cast hh
      have := mul_pos this ht
      linarith
    have ne1 : ∀ h : ℕ, 1 ≤ h → (1:ℂ) - q^h ≠ 0 := by
      intro h hh h0
      have h3 := lt1 h hh
      rw [pw, sub_eq_zero] at h0
      have : (1:ℝ) = Real.exp (-(h*t)) := by exact_mod_cast h0
      linarith
    have ne2 : ∀ h : ℕ, 1 ≤ h → (1:ℂ) - (q*u)^h ≠ 0 := by
      intro h hh h0
      have h3 := lt1 h hh
      rw [mul_pow, pw, pu, sub_eq_zero] at h0
      have h4 := congrArg norm h0
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h4
      rw [norm_one, mul_one] at h4
      linarith
    have a1 : ∏ p ∈ s, ((1 - q^(hk s p)) / (1 - (q*u)^(hk s p))) =
        Complex.exp (θ * (∑ p ∈ s, BB 1 (hk s p) t : ℝ) * Complex.I - θ^2 * (∑ p ∈ s, BB 2 (hk s p) t : ℝ) / 2 + R1) := by
      rw [← e1]
      apply Finset.prod_congr rfl
      intro p _
      rw [mul_pow, pw, pu]; push_cast; rfl
    have a2 : ∏ j ∈ Finset.range s.card, ((1 - q^(j+1)) / (1 - (q*u)^(j+1))) =
        Complex.exp (θ * (∑ j ∈ Finset.range s.card, BB 1 (j+1) t : ℝ) * Complex.I - θ^2 * (∑ j ∈ Finset.range s.card, BB 2 (j+1) t : ℝ) / 2 + R2) := by
      rw [← e2]
      apply Finset.prod_congr rfl
      intro p _
      rw [mul_pow, pw, pu]; push_cast; rfl
    rw [Finset.prod_div_distrib] at a1 a2
    have b1 := hb (q*u)
    have b2 := hb q
    have c1 : ∏ p ∈ s, (1 - q^(hk s p)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => ne1 _ (hk_pos hp))
    have c2 : ∏ p ∈ s, (1 - (q*u)^(hk s p)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => ne2 _ (hk_pos hp))
    have c3 : ∏ j ∈ Finset.range s.card, (1 - q^(j+1)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => ne1 _ (Nat.succ_pos j))
    have c4 : ∏ j ∈ Finset.range s.card, (1 - (q*u)^(j+1)) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun j _ => ne2 _ (Nat.succ_pos j))
    have hub : u^b = Complex.exp (θ * (b:ℝ) * Complex.I) := by rw [pu]; congr 1; push_cast; ring
    have split : Complex.exp (θ * (b + ∑ p ∈ s, BB 1 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 1 (j+1) t : ℝ) * Complex.I
          - θ^2 * (∑ p ∈ s, BB 2 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 2 (j+1) t : ℝ) / 2 + (R1 - R2)) =
        u^b * ((∏ p ∈ s, (1 - q^(hk s p))) / ∏ p ∈ s, (1 - (q*u)^(hk s p))) /
          ((∏ j ∈ Finset.range s.card, (1 - q^(j+1))) / ∏ j ∈ Finset.range s.card, (1 - (q*u)^(j+1))) := by
      rw [a1, a2, hub, ← Complex.exp_add, ← Complex.exp_sub]
      congr 1
      push_cast
      ring
    rw [split]
    unfold NN
    rw [mul_pow] at b1
    have d1 := eq_div_of_mul_eq c2 b1
    have d2 := eq_div_of_mul_eq c1 b2
    rw [d1, d2]
    field_simp


theorem BB_shift (d h : ℕ) (hd : 1 ≤ d) (hh : 1 ≤ h) {t0 t : ℝ} (h0 : 0 < t0) (ht : t0 ≤ t) :
    BB d h t ≤ Real.exp (-(t - t0)) * BB d h t0 := by
  unfold BB
  rw [← tsum_mul_left]
  refine (BB_summable d h hh (lt_of_lt_of_le h0 ht)).tsum_le_tsum (fun l => ?_) ((BB_summable d h hh h0).mul_left _)
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl; simp
  · have e : Real.exp (-(h*t))^l ≤ Real.exp (-(t-t0)) * Real.exp (-(h*t0))^l := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have h1 : (1:ℝ) ≤ h * l := by exact_mod_cast Nat.mul_pos hh hl
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ht)]
    calc _ ≤ ((h:ℝ)*l)^d * (Real.exp (-(t-t0)) * Real.exp (-(h*t0))^l / l) := by gcongr
      _ = _ := by ring

set_option maxHeartbeats 2000000 in
theorem tail_mid (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) : ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ n : ℕ in atTop, ∀ s : Finset (ℕ × ℕ),
    straight s → s.card = n → (∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.sqrt n → a * Real.sqrt n ≤ mult s h) →
    ∀ (k : ℕ) (t : ℝ), A ≤ t * n → t ≤ 1/8 → k + 2 < dgr s → 0 < coeff s k →
    ∑ j ∈ Finset.range (dgr s), ((j:ℝ) - ((k:ℝ)+1)) * coeff s j * Real.exp (-(j*t)) = 0 →
    0 < 2 * ((coeff s (k+1) : ℝ) * Real.exp (-t)^(k+1)) - coeff s k * Real.exp (-t)^k - coeff s (k+2) * Real.exp (-t)^(k+2) := by
  obtain ⟨c1, hc1, H⟩ := tilt_fin
  set δ : ℝ := a/150000 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  set y : ℝ := δ^2/16 with hy
  have hy0 : 0 < y := by positivity
  set g : ℝ := Real.log (1+y) with hg
  have hg0 : 0 < g := Real.log_pos (by linarith)
  set q : ℝ := a/12 with hq
  have hq0 : 0 < q := by positivity
  refine ⟨1 + 384/a + 256/(a*g), by have : 0 < 384/a := by positivity
                                    have : 0 < 256/(a*g) := by positivity
                                    linarith, ?_⟩
  set A : ℝ := 1 + 384/a + 256/(a*g) with hA
  have hA1 : 1 ≤ A := by
    have : 0 < 384/a := by positivity
    have : 0 < 256/(a*g) := by positivity
    linarith
  have hA2 : 384 ≤ A * a := by
    have : 0 < 256/(a*g) := by positivity
    have h1 : 384/a ≤ A := by linarith
    rwa [div_le_iff₀ ha] at h1
  have hA3 : 256 ≤ A * (a*g) := by
    have : 0 < 384/a := by positivity
    have h1 : 256/(a*g) ≤ A := by linarith
    rwa [div_le_iff₀ (by positivity)] at h1
  filter_upwards [sqrt_ge_ev A, sqrt_ge_ev 8, sqrt_ge_ev (1/(q*δ^2)), sqrt_ge_ev ((3072/(c1*q))^2/q),
    poly_exp 9 (512/c1) (a*g/64) (by positivity)] with n e1 e2 e3 e4 e5 s hs hn hm k t hAt ht8 hkd hc hz
  set S := Real.sqrt n with hS
  have hS0 : 0 < S := by linarith
  have hSS : S * S = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn0 : (0:ℝ) < n := by rw [← hSS]; positivity
  have ht : 0 < t := by
    by_contra h; push Not at h; nlinarith only [h, hAt, hA1, hn0]
  set mn : ℝ := min S (1/t) with hmn
  have hmn8 : 8 ≤ mn := le_min e2 (by rw [le_div_iff₀ ht]; linarith)
  have hmnS : mn ≤ S := min_le_left _ _
  have hmnt : mn * t ≤ 1 := by
    have : mn ≤ 1/t := min_le_right _ _
    rwa [le_div_iff₀ ht] at this
  set K : ℝ := S * mn with hK
  have hKS : S ≤ K := by rw [hK]; nlinarith only [hmn8, hS0]
  have hK0 : 0 < K := by positivity
  have hKn : K ≤ n := by rw [← hSS, hK]; gcongr
  have hKt : A ≤ K * t := by
    rcases min_choice S (1/t) with h | h
    · rw [hK, hmn, h, hSS]; linarith
    · rw [hK, hmn, h]; rw [mul_assoc, one_div, inv_mul_cancel₀ ht.ne', mul_one]; exact e1
  set L := ⌊mn⌋₊ with hL
  have hL1 : (L:ℝ) ≤ mn := Nat.floor_le (by linarith)
  have hL2 : mn/2 ≤ L := by have := Nat.lt_floor_add_one mn; rw [← hL] at this; linarith
  have hL8 : 8 ≤ L := Nat.le_floor (by exact_mod_cast hmn8)
  have hLt : L * t ≤ 1 := le_trans (by gcongr) hmnt
  have hmL : ∀ h, 1 ≤ h → h ≤ L → a * S ≤ mult s h := fun h h1 h2 =>
    hm h h1 (le_trans (by exact_mod_cast h2) (hL1.trans hmnS))
  have hmin : min (n:ℝ) (4*S/t) ≤ 4*K := by
    rcases min_choice S (1/t) with h | h
    · refine (min_le_left _ _).trans ?_
      rw [hK, hmn, h, hSS]; linarith
    · refine (min_le_right _ _).trans (le_of_eq ?_)
      rw [hK, hmn, h]; ring
  obtain ⟨b, hb⟩ := NN_tail s hs
  have hu2 := hook_sum_le hs 1 ht
  have hu3 := hook_sum_le hs 2 ht
  have hl2 := hook_sum_ge (s := s) L (a*S) ht hLt hmL (by positivity)
  have hn2 := BB_num_le 1 n ht
  have hn3 := BB_num_le 2 n ht
  rw [hn] at hu2 hu3
  norm_num [Nat.factorial] at hu2 hu3 hn2 hn3
  have hn20 : 0 ≤ ∑ j ∈ Finset.range s.card, BB 2 (j+1) t := Finset.sum_nonneg fun j _ => BB_nonneg _ _ _
  set V : ℝ := ∑ p ∈ s, BB 2 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 2 (j+1) t with hV
  have hV1 : q * K / t^2 ≤ V := by
    have h1 : a * K / (6*t^2) ≤ a * S * L / (3*t^2) := by
      have : a * S * (mn/2) ≤ a * S * L := by gcongr
      have h3 : a * K / 2 ≤ a * S * L := by rw [hK]; linarith
      rw [show a * K / (6*t^2) = (a*K/2)/(3*t^2) by ring]
      gcongr
    have h2 : 32/t^3 ≤ a * K / (12*t^2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 384 ≤ a * (K * t) := by nlinarith only [hA2, hKt, ha]
      nlinarith only [mul_le_mul_of_nonneg_right this (sq_nonneg t)]
    have h3 : q * K / t^2 = a * K/(6*t^2) - a * K/(12*t^2) := by rw [hq]; ring
    rw [hV, h3, hn]; linarith
  have hV2 : V ≤ 64 * K / t^2 := by
    have h1 : 16/t^2 * min (n:ℝ) (4*S/t) ≤ 16/t^2 * (4*K) := by gcongr
    have h2 : 16/t^2 * (4*K) = 64 * K/t^2 := by ring
    linarith
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV1
  have hsV1 : Real.sqrt (q*K) / t ≤ Real.sqrt V := by
    rw [show Real.sqrt (q*K) / t = Real.sqrt (q*K/t^2) by rw [Real.sqrt_div (by positivity), Real.sqrt_sq ht.le]]
    exact Real.sqrt_le_sqrt hV1
  have hB : 4 * (∑ p ∈ s, BB 3 (hk s p) t + ∑ j ∈ Finset.range s.card, BB 3 (j+1) t) ≤ 3072 * K/t^3 := by
    have h1 : 128/t^3 * min (n:ℝ) (4*S/t) ≤ 128/t^3 * (4*K) := by gcongr
    have h2 : 256/t^4 ≤ 256*K/t^3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ K * t := hA1.trans hKt
      nlinarith only [mul_le_mul_of_nonneg_right this (pow_pos ht 3).le]
    have h3 : 3072 * K/t^3 = 4*(128/t^3 * (4*K) + 256*K/t^3) := by ring
    rw [h3, hn]; linarith
  refine H s k t V (3072 * K/t^3) (δ*t) (b + ∑ p ∈ s, BB 1 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 1 (j+1) t)
    (Real.exp (4/t - 1/16 * (a*S) * L * g)) hkd hc hz hV0 (by positivity) (by positivity) (by nlinarith only [hδ0, hδ1, ht, ht8]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro θ _
    obtain ⟨R, h1, h2⟩ := hb t ht θ
    refine ⟨R, h1.trans ?_, h2⟩
    have := mul_le_mul_of_nonneg_left hB (show 0 ≤ |θ|^3 by positivity)
    linarith
  · have : 3072 * K/t^3 * (δ*t) = 3072*δ * (K/t^2) := by field_simp
    rw [this]
    have h2 : q * K/t^2 = q * (K/t^2) := by ring
    have h3 : 0 < K/t^2 := by positivity
    have h4 : 3072 * δ ≤ q/4 := by rw [hδ, hq]; linarith
    have := mul_le_mul_of_nonneg_right h4 h3.le
    linarith
  · have h1 : 1 ≤ δ * Real.sqrt (q*K) := by
      rw [show δ * Real.sqrt (q*K) = Real.sqrt (δ^2*(q*K)) by rw [Real.sqrt_mul (sq_nonneg δ) (q*K), Real.sqrt_sq hδ0.le]]
      rw [Real.one_le_sqrt]
      have := e3.trans hKS
      rw [div_le_iff₀ (by positivity)] at this; linarith
    calc (1:ℝ) ≤ δ * Real.sqrt (q*K) := h1
      _ = δ * t * (Real.sqrt (q*K)/t) := by field_simp
      _ ≤ _ := by gcongr
  · have h1 : 3072/(c1*q) ≤ Real.sqrt (q*K) := by
      apply Real.le_sqrt_of_sq_le
      have := e4.trans hKS
      rw [div_le_iff₀ hq0] at this; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    calc 3072 * K/t^3 ≤ (Real.sqrt (q*K) * (c1*q)) * K/t^3 := by gcongr
      _ = c1 * ((q*K/t^2) * (Real.sqrt (q*K)/t)) := by field_simp
      _ ≤ _ := by gcongr
  · intro θ h1 h2
    refine out_side s hs ht (lt_of_lt_of_le (by positivity) h1) h2 L (a*S) hL8 hLt (by positivity) hmL y hy0.le ?_ ?_
    · have : δ ≤ |θ|/t := by rwa [le_div_iff₀ ht]
      have := pow_le_pow_left₀ hδ0.le this 2
      rw [hy]; linarith
    · rw [le_div_iff₀ (by positivity)]
      have h3 : (L*t)^2 ≤ 1 := pow_le_one₀ (by positivity) hLt
      have h4 : δ^2 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      rw [hy]; nlinarith only [h3, h4, sq_nonneg (L*t), sq_nonneg δ]
  · have h1 : 4/t ≤ a*g/64 * K := by
      rw [div_le_iff₀ ht]
      have := mul_le_mul_of_nonneg_left hKt (show 0 ≤ a*g by positivity)
      nlinarith only [this, hA3]
    have h2 : a * g/32 * K ≤ 1/16 * (a*S) * L * g := by
      have : a * g * S * (mn/2) ≤ a * g * S * L := by gcongr
      rw [hK]; linarith
    have h3 : V * Real.sqrt V ≤ 512 * S^9 := by
      have h4 : V ≤ 64 * S^6 := by
        refine hV2.trans ?_
        have h5 : 1 ≤ t * n := hA1.trans hAt
        have h6 : 1/t^2 ≤ (n:ℝ)^2 := by
          rw [div_le_iff₀ (by positivity)]
          have := one_le_pow₀ h5 (n := 2); rw [mul_pow] at this; linarith
        calc 64 * K/t^2 = 64 * K * (1/t^2) := by ring
          _ ≤ 64 * n * (n:ℝ)^2 := by gcongr
          _ = 64 * S^6 := by rw [← hSS]; ring
      have h5 : Real.sqrt V ≤ 8 * S^3 := by
        rw [Real.sqrt_le_left (by positivity)]
        refine h4.trans (le_of_eq (by ring))
      calc V * Real.sqrt V ≤ (64 * S^6) * (8 * S^3) := by gcongr
        _ = _ := by ring
    calc Real.exp (4/t - 1/16 * (a*S) * L * g) ≤ Real.exp (-(a*g/64 * S)) := by
          rw [Real.exp_le_exp]
          have : a*g/64 * S ≤ a*g/64 * K := by gcongr
          linarith
      _ ≤ c1 / (512 * S^9) := by
          rw [Real.exp_neg, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
          have := mul_le_mul_of_nonneg_right e5 hc1.le
          have h7 : 512/c1 * S^9 * c1 = 512 * S^9 := by field_simp
          rw [h7] at this; exact this
      _ ≤ _ := by gcongr


set_option maxHeartbeats 2000000 in
theorem tail_top (a : ℝ) (ha : 0 < a) : ∃ J : ℕ, ∀ᶠ n : ℕ in atTop, ∀ s : Finset (ℕ × ℕ),
    straight s → s.card = n → (a * Real.sqrt n ≤ mult s 1) → ∀ b : ℕ, (∀ q : ℂ,
    (∑ k ∈ Finset.range (dgr s), (coeff s k : ℂ) * q^k) * ∏ p ∈ s, (1 - q^(hk s p)) =
      q^b * ∏ j ∈ Finset.range s.card, (1 - q^(j+1))) →
    ∀ (k : ℕ) (t : ℝ), 1/8 ≤ t → k + 2 < dgr s → 0 < coeff s k → (b:ℝ) + J < k + 1 →
    ∑ j ∈ Finset.range (dgr s), ((j:ℝ) - ((k:ℝ)+1)) * coeff s j * Real.exp (-(j*t)) = 0 →
    0 < 2 * ((coeff s (k+1) : ℝ) * Real.exp (-t)^(k+1)) - coeff s k * Real.exp (-t)^k - coeff s (k+2) * Real.exp (-t)^(k+2) := by
  obtain ⟨c1, hc1, H⟩ := tilt_fin
  set C : ℝ := 30000000 with hC
  have hC0 : 0 < C := by rw [hC]; norm_num
  set δ : ℝ := min 1 (a/(8*C)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : C * δ ≤ a/8 := by
    have : δ ≤ a/(8*C) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  set q : ℝ := a/2 with hq
  have hq0 : 0 < q := by positivity
  set g : ℝ := a*δ^2/16 with hg
  have hg0 : 0 < g := by positivity
  have hlim : ∀ᶠ K : ℝ in atTop, Real.exp (32 - g*K) * (C*K)^2 ≤ c1 := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp (tendsto_id.const_mul_atTop hg0)
    have h2 := h1.const_mul (Real.exp 32 * C^2/g^2)
    rw [mul_zero] at h2
    filter_upwards [h2.eventually_le_const hc1] with K hK
    refine le_trans (le_of_eq ?_) hK
    simp only [Function.comp, id]
    rw [sub_eq_add_neg, Real.exp_add]; field_simp
  obtain ⟨K1, hK1⟩ := Filter.eventually_atTop.1 hlim
  set K0 : ℝ := max (max K1 1) (max (1/(q*δ^2)) ((C/(c1*q))^2/q)) with hK0
  obtain ⟨J, hJ⟩ := exists_nat_gt (C * K0)
  refine ⟨J, ?_⟩
  filter_upwards [sqrt_ge_ev 1, sqrt_ge_ev (65536/a)] with n e1 e2 s hs hn hm b hb k t ht8 hkd hc hkJ hz
  set S := Real.sqrt n with hS
  have hS0 : 0 < S := by linarith
  have hSS : S * S = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have ht : 0 < t := by linarith
  set z := Real.exp (-t) with hz'
  have hz0 : 0 < z := Real.exp_pos _
  have hz1 : z ≤ 1 := by rw [hz', Real.exp_le_one_iff]; linarith
  have h18 : Real.exp (-(t - 1/8)) ≤ 2 * z := by
    rw [show -(t - 1/8) = 1/8 + -t by ring, Real.exp_add, ← hz']
    have : Real.exp (1/8) ≤ 2 := by
      have h1 : Real.exp (1/8) ≤ Real.exp (1/2) := Real.exp_le_exp.2 (by norm_num)
      have h2 : Real.exp (1/2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
      have h3 := Real.exp_one_lt_d9
      nlinarith only [h1, h2, h3, Real.exp_pos (1/2)]
    gcongr
  set K : ℝ := S * z with hK
  have hKp : 0 < K := by positivity
  have hzK : z ≤ K := by rw [hK]; nlinarith only [e1, hz0]
  have h80 : (0:ℝ) < 1/8 := by norm_num
  have hhook : ∀ d, 1 ≤ d → ∑ p ∈ s, BB d (hk s p) t ≤ 2 * z * ∑ p ∈ s, BB d (hk s p) (1/8) := fun d hd => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => (BB_shift d _ hd (hk_pos hp) h80 ht8).trans
      (mul_le_mul_of_nonneg_right h18 (BB_nonneg _ _ _))
  have hnum : ∀ d, 1 ≤ d → ∑ j ∈ Finset.range s.card, BB d (j+1) t ≤ 2 * z * ∑ j ∈ Finset.range s.card, BB d (j+1) (1/8) := fun d hd => by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => (BB_shift d _ hd (Nat.succ_pos _) h80 ht8).trans
      (mul_le_mul_of_nonneg_right h18 (BB_nonneg _ _ _))
  have hmin : min (n:ℝ) (4 * S / (1/8)) ≤ 32 * S := (min_le_right _ _).trans (le_of_eq (by ring))
  have hu : ∀ d : ℕ, ∑ p ∈ s, BB (d+1) (hk s p) t ≤ 2 * (4^(d+1) * d.factorial / (1/8)^(d+1)) * 32 * K := fun d => by
    have h1 := hook_sum_le hs d h80
    rw [hn] at h1
    have h2 : (4:ℝ)^(d+1) * d.factorial / (1/8)^(d+1) * min (n:ℝ) (4 * S / (1/8)) ≤ 4^(d+1) * d.factorial / (1/8)^(d+1) * (32 * S) := by gcongr
    calc _ ≤ 2 * z * ∑ p ∈ s, BB (d+1) (hk s p) (1/8) := hhook (d+1) (by omega)
      _ ≤ 2 * z * (4^(d+1) * d.factorial / (1/8)^(d+1) * (32 * S)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = _ := by rw [hK]; ring
  have hv : ∀ d : ℕ, ∑ j ∈ Finset.range s.card, BB (d+1) (j+1) t ≤ 2 * (2 * 4^(d+1) * d.factorial / (1/8)^(d+2)) * z := fun d => by
    calc _ ≤ 2 * z * ∑ j ∈ Finset.range s.card, BB (d+1) (j+1) (1/8) := hnum (d+1) (by omega)
      _ ≤ 2 * z * (2 * 4^(d+1) * d.factorial / (1/8)^(d+2)) := by
          refine mul_le_mul_of_nonneg_left (BB_num_le d _ h80) (by positivity)
      _ = _ := by ring
  have u1 := hu 0
  have u2 := hu 1
  have u3 := hu 2
  have v2 := hv 1
  have v3 := hv 2
  norm_num [Nat.factorial] at u1 u2 u3 v2 v3
  have v10 : 0 ≤ ∑ j ∈ Finset.range s.card, BB 1 (j+1) t := Finset.sum_nonneg fun j _ => BB_nonneg _ _ _
  have v20 : 0 ≤ ∑ j ∈ Finset.range s.card, BB 2 (j+1) t := Finset.sum_nonneg fun j _ => BB_nonneg _ _ _
  have hexp := NN_tail2 s b hb t ht
  set V : ℝ := ∑ p ∈ s, BB 2 (hk s p) t - ∑ j ∈ Finset.range s.card, BB 2 (j+1) t with hV
  have hlow : a * S * z ≤ ∑ p ∈ s, BB 2 (hk s p) t := by
    calc a * S * z ≤ mult s 1 * z := by gcongr
      _ = ∑ p ∈ s.filter (fun p => hk s p = 1), z := by unfold mult; simp
      _ ≤ ∑ p ∈ s.filter (fun p => hk s p = 1), BB 2 (hk s p) t := Finset.sum_le_sum fun p hp => by
          have h1 := BB_ge 2 (hk s p) (hk_pos (Finset.mem_filter.1 hp).1) ht
          rw [(Finset.mem_filter.1 hp).2] at h1 ⊢
          simpa using h1
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => BB_nonneg _ _ _
  have hV1 : q * K ≤ V := by
    rw [div_le_iff₀ ha] at e2
    have h1 : 32768 * z ≤ a * S * z / 2 := by nlinarith only [e2, hz0]
    rw [hV, hq, hK]; linarith
  have hV2 : V ≤ C * K := by rw [hV, hC]; linarith
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV1
  have hMn := tilt_mean s k t V _ 1 _ hkd hc hz one_pos (fun θ _ => by
    obtain ⟨R, h1, h2⟩ := hexp θ
    exact ⟨R, h1.trans (le_of_eq (by ring)), h2⟩ : ∀ θ : ℝ, |θ| ≤ 1 → ∃ R : ℂ, ‖R‖ ≤ (4 * (∑ p ∈ s, BB 3 (hk s p) t + ∑ j ∈ Finset.range s.card, BB 3 (j+1) t)) * |θ|^3 ∧ _)
  have hKbig : K0 < K := by
    have h1 : (J:ℝ) < C * K := by
      have : (k:ℝ) + 1 ≤ b + C * K := by rw [← hMn, hC]; linarith
      linarith
    have h2 := hJ.trans h1
    exact lt_of_mul_lt_mul_left h2 hC0.le
  have k1 : K1 ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hKbig.le
  have k2 : 1 ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hKbig.le
  have k3 : 1/(q*δ^2) ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hKbig.le
  have k4 : (C/(c1*q))^2/q ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hKbig.le
  have hsV1 : Real.sqrt (q*K) ≤ Real.sqrt V := Real.sqrt_le_sqrt hV1
  refine H s k t V (C * K) δ _ (Real.exp (32 - g*K)) hkd hc hz hV0 (by positivity) hδ0 hδ1 (fun θ _ => by
    obtain ⟨R, h1, h2⟩ := hexp θ
    refine ⟨R, h1.trans ?_, h2⟩
    have h3 : 4 * (∑ p ∈ s, BB 3 (hk s p) t + ∑ j ∈ Finset.range s.card, BB 3 (j+1) t) ≤ C * K := by rw [hC]; linarith
    have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ |θ|^3 by positivity)
    linarith) ?_ ?_ ?_ ?_ ?_
  · have := mul_le_mul_of_nonneg_right hδ2 hKp.le
    rw [hq] at hV1; linarith
  · have h1 : 1 ≤ δ * Real.sqrt (q*K) := by
      rw [show δ * Real.sqrt (q*K) = Real.sqrt (δ^2*(q*K)) by rw [Real.sqrt_mul (sq_nonneg δ) (q*K), Real.sqrt_sq hδ0.le]]
      rw [Real.one_le_sqrt]
      rw [div_le_iff₀ (by positivity)] at k3; linarith
    exact h1.trans (by gcongr)
  · have h1 : C/(c1*q) ≤ Real.sqrt (q*K) := by
      apply Real.le_sqrt_of_sq_le
      rw [div_le_iff₀ hq0] at k4; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    calc C * K ≤ (Real.sqrt (q*K) * (c1*q)) * K := by gcongr
      _ = c1 * ((q*K) * Real.sqrt (q*K)) := by ring
      _ ≤ _ := by gcongr
  · intro θ h1 h2
    refine (NN_outer s hs ht θ).trans ?_
    rw [NN_norm s (Real.exp_pos _), ← hz']
    set y0 : ℝ := z * δ^2/4 with hy0
    have hy0p : 0 < y0 := by positivity
    have hy01 : y0 ≤ 1 := by
      have : δ^2 ≤ 1 := pow_le_one₀ hδ0.le hδ1
      have : z * δ^2 ≤ 1 := by nlinarith only [this, hz0, hz1, sq_nonneg δ]
      rw [hy0]; linarith
    have hsin : δ^2/16 ≤ Real.sin (θ/2)^2 := by
      have h3 := Real.mul_le_sin (x := |θ|/2) (by positivity) (by linarith)
      have h4 : Real.sin (|θ|/2)^2 = Real.sin (θ/2)^2 := by
        rcases abs_cases θ with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
        rw [neg_div, Real.sin_neg, neg_sq]
      have h5 : δ/4 ≤ Real.sin (|θ|/2) := by
        refine le_trans ?_ h3
        have := Real.pi_pos
        have := Real.pi_le_four
        have e : 2/Real.pi * (|θ|/2) = |θ|/Real.pi := by field_simp
        rw [e]; gcongr
      rw [← h4]
      have := pow_le_pow_left₀ (by positivity) h5 2
      linarith
    have hfac : ∀ p ∈ s, ((1 - Real.exp (-(hk s p*t))) / ‖(1:ℂ) - (Real.exp (-(hk s p*t)) : ℂ) * Complex.exp (((hk s p : ℝ)*θ : ℝ) * Complex.I)‖) ≤
        if hk s p = 1 then Real.exp (-(y0/4)) else 1 := by
      intro p hp
      have hk1' : (1:ℝ) ≤ hk s p := by exact_mod_cast hk_pos hp
      have hz1 : Real.exp (-(hk s p*t)) < 1 := by rw [Real.exp_lt_one_iff]; nlinarith only [hk1', ht]
      obtain ⟨r1, r2⟩ := ratio_le (Real.exp_pos _) hz1 ((hk s p:ℝ)*θ)
      split_ifs with h
      · refine (r2 y0 hy0p.le ?_).trans ?_
        · rw [h]; simp only [Nat.cast_one, one_mul]
          rw [← hz']
          have h6 : (1 - z)^2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have h7 := mul_le_mul_of_nonneg_left h6 hy0p.le
          have h8 := mul_le_mul_of_nonneg_left hsin (show 0 ≤ 4 * z by positivity)
          rw [hy0] at h7 ⊢; linarith
        · have h9 : Real.exp (y0/4) ≤ Real.sqrt (1+y0) := by
            apply Real.le_sqrt_of_sq_le
            rw [← Real.exp_nat_mul]
            have h10 := Real.add_one_le_exp (-(y0/2))
            have h11 : Real.exp (y0/2) * Real.exp (-(y0/2)) = 1 := by rw [← Real.exp_add]; simp
            have h12 : ((2:ℕ):ℝ) * (y0/4) = y0/2 := by push_cast; ring
            rw [h12]
            nlinarith only [h10, h11, hy01, hy0p, Real.exp_pos (y0/2)]
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (Real.exp_pos _) h9
      · exact r1
    have hprod := Finset.prod_le_prod (s := s) (fun p hp => by
      refine div_nonneg ?_ (norm_nonneg _)
      have : Real.exp (-(hk s p*t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ hk s p := Nat.cast_nonneg _; nlinarith only [this, ht]
      linarith) hfac
    rw [← Finset.prod_filter, Finset.prod_const, ← Real.exp_nat_mul] at hprod
    have h4t : Real.exp (4/t) ≤ Real.exp 32 := by
      rw [Real.exp_le_exp, div_le_iff₀ ht]; linarith
    have hlast : Real.exp (((s.filter (fun p => hk s p = 1)).card : ℝ) * -(y0/4)) ≤ Real.exp (-(g*K)) := by
      rw [Real.exp_le_exp]
      have h1 : a * S ≤ ((s.filter (fun p => hk s p = 1)).card : ℝ) := hm
      have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ y0/4 by positivity)
      have h3 : g * K = a * S * (y0/4) := by rw [hg, hK, hy0]; ring
      linarith
    have hPV := PV_nonneg s hz0
    calc _ ≤ PV s z * Real.exp 32 * Real.exp (-(g*K)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h4t hPV) (hprod.trans hlast) ?_ (by positivity)
          refine Finset.prod_nonneg fun p hp => div_nonneg ?_ (norm_nonneg _)
          have : Real.exp (-(hk s p*t)) ≤ 1 := by
            rw [Real.exp_le_one_iff]; have : (0:ℝ) ≤ hk s p := Nat.cast_nonneg _; nlinarith only [this, ht]
          linarith
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  · have h1 := hK1 K k1
    have hCK : 1 ≤ C * K := by rw [hC]; linarith
    have h2 : V * Real.sqrt V ≤ (C*K)^2 := by
      have h3 : Real.sqrt V ≤ C * K := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith only [hV2, hCK]
      calc V * Real.sqrt V ≤ (C*K) * (C*K) := by gcongr
        _ = _ := by ring
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by gcongr) h1


theorem low_poly (s : Finset (ℕ × ℕ)) (hs : straight s) : ∃ b : ℕ, ∃ G : Polynomial ℂ, (∀ q : ℂ,
    (∑ k ∈ Finset.range (dgr s), (coeff s k : ℂ) * q^k) * ∏ p ∈ s, (1 - q^(hk s p)) =
      q^b * ∏ j ∈ Finset.range s.card, (1 - q^(j+1))) ∧
    (∀ k, (coeff s k : ℂ) = if b ≤ k then G.coeff (k-b) else 0) ∧
    ∀ q : ℂ, G.eval q * ∏ p ∈ s, (1 - q^(hk s p)) = ∏ j ∈ Finset.range s.card, (1 - q^(j+1)) := by
  obtain ⟨b, hb⟩ := q_hook s hs
  have hX : (Polynomial.X : Polynomial ℤ)^b ∣ ∑ f ∈ tabs s, (Polynomial.X : Polynomial ℤ) ^ (major f) := by
    refine Polynomial.prime_X.pow_dvd_of_dvd_mul_right b (b := ∏ p ∈ s, (1 - (Polynomial.X : Polynomial ℤ) ^ (hk s p))) ?_ ⟨_, hb⟩
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod, Finset.prod_eq_one]
    · norm_num
    · intro p hp
      have := hk_pos hp
      simp [zero_pow (show hk s p ≠ 0 by omega)]
  obtain ⟨G, hG⟩ := hX
  have hG2 : G * ∏ p ∈ s, (1 - (Polynomial.X : Polynomial ℤ) ^ (hk s p)) = ∏ j ∈ Finset.range s.card, (1 - (Polynomial.X : Polynomial ℤ) ^ (j+1)) := by
    rw [hG, mul_assoc] at hb
    exact mul_left_cancel₀ (pow_ne_zero _ Polynomial.X_ne_zero) hb
  refine ⟨b, G.map (Int.castRingHom ℂ), fun q => ?_, fun k => ?_, fun q => ?_⟩
  · have h := congrArg (Polynomial.aeval q) hb
    simp only [map_mul, map_sum, map_prod, map_sub, map_pow, map_one, Polynomial.aeval_X] at h
    rw [← sum_coeff]; exact h
  · have h := congrArg (fun p : Polynomial ℤ => p.coeff k) hG
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow_mul'] at h
    have h1 : (coeff s k : ℤ) = ∑ f ∈ tabs s, (if k = major f then (1:ℤ) else 0) := by
      unfold coeff
      rw [Finset.sum_boole]; congr 2; ext f; simp only [Finset.mem_filter, eq_comm]
    rw [← h1] at h
    have h2 : (coeff s k : ℂ) = ((coeff s k : ℤ) : ℂ) := by push_cast; rfl
    rw [h2, h]; split_ifs <;> simp
  · have h := congrArg (fun p : Polynomial ℤ => (p.map (Int.castRingHom ℂ)).eval q) hG2
    simpa [Polynomial.map_prod, Polynomial.eval_prod] using h

theorem one_sub_exp {z : ℂ} (hz : ‖z‖ ≤ 1/2) : ∃ E : ℂ, ‖E‖ ≤ ‖z‖^2 ∧ 1 - z = Complex.exp (-z + E) := by
  have h := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg] at h
  have hne : 1 + -z ≠ 0 := by
    intro h
    have : z = 1 := by linear_combination -h
    rw [this] at hz; norm_num at hz
  refine ⟨Complex.log (1 + -z) - -z, h.trans ?_, ?_⟩
  · have : (1 - ‖z‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖z‖^2 * (1-‖z‖)⁻¹/2 ≤ ‖z‖^2 * 2 / 2 := by gcongr
      _ = ‖z‖^2 := by ring
  · rw [show -z + (Complex.log (1 + -z) - -z) = Complex.log (1 + -z) by ring, Complex.exp_log hne]; ring

theorem geo_half (N : ℕ) : ∑ j ∈ Finset.range N, (1/2:ℝ)^(j+1) ≤ 1 := by
  have : ∑ j ∈ Finset.range N, (1/2:ℝ)^(j+1) = 1 - (1/2)^N := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  rw [this]; linarith [pow_pos (show (0:ℝ) < 1/2 by norm_num) N]

theorem low_est (s : Finset (ℕ × ℕ)) (hs : straight s) (G : Polynomial ℂ)
    (hG : ∀ q : ℂ, G.eval q * ∏ p ∈ s, (1 - q^(hk s p)) = ∏ j ∈ Finset.range s.card, (1 - q^(j+1)))
    (S : ℝ) (hS : 40 ≤ S) (hSS : S * S = s.card) (q : ℂ) (hq : ‖q‖ = 1/S) :
    ‖G.eval q - Complex.exp ((mult s 1 : ℂ) * q)‖ ≤ 1000 / S := by
  have hS0 : 0 < S := by linarith
  set ρ := ‖q‖ with hρ
  have hρ0 : 0 < ρ := by rw [hq]; positivity
  have hρ1 : ρ ≤ 1/40 := by rw [hq]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hρS : ρ * S = 1 := by rw [hq]; field_simp
  have hmul : ∀ h, (mult s h : ℝ) ≤ 2 * S := fun h => by
    have h1 : (mult s h : ℝ) * mult s h ≤ 2 * s.card := by exact_mod_cast mult_sq hs h
    rw [← hSS] at h1
    by_contra hc; push Not at hc
    nlinarith only [h1, hc, hS0]
  have hp : ∀ h : ℕ, 1 ≤ h → ‖q^h‖ ≤ 2 * ρ * (1/2)^h := fun h hh => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hh
    rw [norm_pow, pow_succ, pow_succ]
    have := pow_le_pow_left₀ hρ0.le (show ρ ≤ 1/2 by linarith) m
    nlinarith only [this, hρ0]
  have hp1 : ∀ h : ℕ, 1 ≤ h → ‖q^h‖ ≤ 1/2 := fun h hh => by
    rw [norm_pow]
    calc ρ^h ≤ ρ^1 := pow_le_pow_of_le_one hρ0.le (by linarith) hh
      _ ≤ 1/2 := by linarith
  have H1 : ∀ p ∈ s, ∃ E : ℂ, ‖E‖ ≤ ‖q^(hk s p)‖^2 ∧ 1 - q^(hk s p) = Complex.exp (-q^(hk s p) + E) :=
    fun p h => one_sub_exp (hp1 _ (hk_pos h))
  have H2 : ∀ j ∈ Finset.range s.card, ∃ E : ℂ, ‖E‖ ≤ ‖q^(j+1)‖^2 ∧ 1 - q^(j+1) = Complex.exp (-q^(j+1) + E) :=
    fun j _ => one_sub_exp (hp1 _ (Nat.succ_pos j))
  choose! E1 a1 b1 using H1
  choose! E2 a2 b2 using H2
  set T : ℂ := ∑ j ∈ Finset.range s.card, (-q^(j+1) + E2 j) - ∑ p ∈ s, (E1 p - (if hk s p = 1 then 0 else q^(hk s p))) with hT
  have hGe : G.eval q = Complex.exp ((mult s 1 : ℂ) * q + T) := by
    have h := hG q
    rw [Finset.prod_congr rfl b1, Finset.prod_congr rfl b2, ← Complex.exp_sum, ← Complex.exp_sum] at h
    refine mul_right_cancel₀ (Complex.exp_ne_zero (∑ p ∈ s, (-q^(hk s p) + E1 p))) ?_
    rw [h, ← Complex.exp_add]; congr 1
    have e : (mult s 1 : ℂ) * q = ∑ p ∈ s, (if hk s p = 1 then q else 0) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [e, hT, sub_eq_add_neg, ← Finset.sum_neg_distrib, add_comm (∑ p ∈ s, _) (_ + _), add_assoc, add_assoc,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine (add_eq_left.2 ?_).symm
    refine Finset.sum_eq_zero ?_
    intro p _
    split_ifs with h
    · rw [h]; ring
    · ring
  have hTn : ‖T‖ ≤ 20 * ρ := by
    have t1 : ‖∑ j ∈ Finset.range s.card, (-q^(j+1) + E2 j)‖ ≤ 4 * ρ := by
      calc _ ≤ ∑ j ∈ Finset.range s.card, 4 * ρ * (1/2:ℝ)^(j+1) := norm_sum_le_of_le _ fun j hj => by
            refine (norm_add_le _ _).trans ?_
            rw [norm_neg]
            have h1 := hp (j+1) (Nat.succ_pos j)
            have h2 := hp1 (j+1) (Nat.succ_pos j)
            have h3 := a2 j hj
            nlinarith only [h1, h2, h3, norm_nonneg (q^(j+1))]
        _ ≤ 4 * ρ * 1 := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (geo_half _) (by positivity)
        _ = _ := mul_one _
    have t2 : ‖∑ p ∈ s, (E1 p - (if hk s p = 1 then 0 else q^(hk s p)))‖ ≤ 16 * ρ := by
      obtain ⟨N, hN⟩ := exists_hook_bound s
      have hb : ∀ p ∈ s, ‖E1 p - (if hk s p = 1 then 0 else q^(hk s p))‖ ≤ 8 * ρ^2 * (1/2:ℝ)^(hk s p) := fun p h => by
        have h0 := hk_pos h
        have h3 := a1 p h
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' h0
        rw [norm_pow, hm, ← hρ] at h3
        have h5 := pow_le_pow_left₀ hρ0.le (show ρ ≤ 1/2 by linarith) m
        have h6 : ρ^m ≤ 1 := pow_le_one₀ hρ0.le (by linarith)
        have h7 : 0 ≤ ρ^m := by positivity
        have h8 : (ρ^(m+1))^2 ≤ ρ^2 * (1/2:ℝ)^m := by
          rw [show (ρ^(m+1))^2 = ρ^2*(ρ^m)^2 by ring]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          nlinarith only [h5, h6, h7]
        rw [hm]
        split_ifs with h
        · rw [sub_zero, show 8*ρ^2*(1/2:ℝ)^(m+1) = 4*(ρ^2*(1/2)^m) by ring]
          have : 0 ≤ ρ^2 * (1/2:ℝ)^m := by positivity
          linarith only [this, h8, h3]
        · obtain ⟨r, rfl⟩ : ∃ r, m = r+1 := ⟨m-1, by omega⟩
          refine (norm_sub_le _ _).trans ?_
          rw [norm_pow]
          have h9 := pow_le_pow_left₀ hρ0.le (show ρ ≤ 1/2 by linarith) r
          have h10 := mul_le_mul_of_nonneg_left h9 (sq_nonneg ρ)
          have e1 : ρ^(r+1+1) = ρ^2*ρ^r := by ring
          have e2 : ρ^2 * (1/2:ℝ)^(r+1) = ρ^2*(1/2)^r/2 := by ring
          have e3 : 8*ρ^2 * (1/2:ℝ)^(r+1+1) = 2*(ρ^2*(1/2)^r) := by ring
          have h11 : 0 ≤ ρ^2*(1/2:ℝ)^r := by positivity
          rw [e2] at h8; rw [← hρ, e3]
          have h12 : ρ^(r+1+1) ≤ ρ^2*(1/2:ℝ)^r := by rw [e1]; exact h10
          linarith only [h8, h3, h12, h11]
      calc _ ≤ ∑ p ∈ s, 8 * ρ^2 * (1/2:ℝ)^(hk s p) := norm_sum_le_of_le _ hb
        _ = ∑ j ∈ Finset.range N, (mult s (j+1) : ℝ) * (8 * ρ^2 * (1/2:ℝ)^(j+1)) := sum_by_hook s N hN (fun h => 8 * ρ^2 * (1/2:ℝ)^h)
        _ ≤ ∑ j ∈ Finset.range N, (2*S) * (8 * ρ^2 * (1/2:ℝ)^(j+1)) := Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hmul _) (by positivity)
        _ = 16 * ρ * (ρ * S) * ∑ j ∈ Finset.range N, (1/2:ℝ)^(j+1) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ 16 * ρ * (ρ * S) * 1 := mul_le_mul_of_nonneg_left (geo_half _) (by positivity)
        _ = _ := by rw [hρS]; ring
    rw [hT]; refine (norm_sub_le _ _).trans ?_
    linarith only [t1, t2]
  have hmq : ‖Complex.exp ((mult s 1 : ℂ) * q)‖ ≤ 9 := by
    refine (Complex.norm_exp_le_exp_norm _).trans ?_
    rw [norm_mul, Complex.norm_natCast]
    have h1 : (mult s 1 : ℝ) * ρ ≤ 2 := by
      have := mul_le_mul_of_nonneg_right (hmul 1) hρ0.le
      linarith only [this, hρS]
    refine (Real.exp_le_exp.2 h1).trans ?_
    have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; nlinarith only [Real.exp_one_lt_d9, Real.exp_pos 1]
  rw [hGe, Complex.exp_add]
  have h1 := Complex.norm_exp_sub_one_le (x := T) (by linarith)
  calc _ = ‖Complex.exp ((mult s 1 : ℂ) * q)‖ * ‖Complex.exp T - 1‖ := by rw [← norm_mul]; congr 1; ring
    _ ≤ 9 * (2 * (20 * ρ)) := by gcongr; linarith
    _ ≤ 1000 * ρ := by linarith
    _ = _ := by rw [hq]; ring

theorem low_coef (G : Polynomial ℂ) (m : ℂ) (S C : ℝ) (hS : 0 < S) (j : ℕ)
    (h : ∀ q : ℂ, ‖q‖ = 1/S → ‖G.eval q - Complex.exp (m * q)‖ ≤ C) :
    ‖G.coeff j - m^j / j.factorial‖ ≤ C * S^j := by
  have hit : ∀ j, iteratedDeriv j (fun q => G.eval q - Complex.exp (m * q)) =
      fun q => (Polynomial.derivative^[j] G).eval q - m^j * Complex.exp (m * q) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [iteratedDeriv_succ, ih]; funext q
      have h1 := (Polynomial.derivative^[j] G).hasDerivAt q
      have h2 := (((hasDerivAt_id q).const_mul m).cexp).const_mul (m^j)
      have h3 := (h1.sub h2).deriv
      rw [Function.iterate_succ_apply']
      refine Eq.trans ?_ (h3.trans ?_)
      · rfl
      · simp only [id]; ring
  have hd : Differentiable ℂ (fun q => G.eval q - Complex.exp (m * q)) := G.differentiable.sub (by fun_prop)
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1/S) (C := C) j (by positivity)
    hd.diffContOnCl (fun z hz => h z (by simpa using hz))
  rw [hit] at h1
  simp only [mul_zero, Complex.exp_zero, mul_one] at h1
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul] at h1
  have hf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
  have hf' : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
  have e : (j.factorial : ℂ) * G.coeff j - m^j = j.factorial * (G.coeff j - m^j/j.factorial) := by field_simp
  rw [e, norm_mul, Complex.norm_natCast, mul_div_assoc] at h1
  have h2 := le_of_mul_le_mul_left h1 hf
  refine h2.trans (le_of_eq ?_)
  rw [one_div, inv_pow, div_inv_eq_mul]


theorem center_side (s : Finset (ℕ × ℕ)) (hs : straight s) (n : ℕ) (a A y0 D τ θ : ℝ) (ha : 0 < a) (hA : 1 ≤ A) (hy : 0 ≤ y0)
    (hlog : Real.log (1+y0) = 32*(5+A)/a) (hD : 4*A*(1+y0) ≤ D) (e1 : A ≤ Real.sqrt n) (e2 : 8 ≤ Real.sqrt n)
    (e3 : 16*A^2*y0 ≤ Real.sqrt n)
    (hm : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.sqrt n → a * Real.sqrt n ≤ mult s h)
    (h1 : 1/n ≤ τ) (h2 : τ ≤ A/n) (h3 : D/n ≤ |θ|) (h4 : |θ| ≤ Real.pi) :
    ‖NN s ((Real.exp (-τ):ℂ) * Complex.exp (θ * Complex.I))‖ ≤ Real.exp (-((1+A)*n)) * PV s (Real.exp (-τ)) := by
  set S := Real.sqrt n with hS
  have hS0 : 0 < S := by linarith
  have hSS : S * S = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn0 : (0:ℝ) < n := by rw [← hSS]; positivity
  have hτ : 0 < τ := lt_of_lt_of_le (by positivity) h1
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hL1 : ((⌊S⌋₊ : ℕ):ℝ) ≤ S := Nat.floor_le hS0.le
  have hL2 : S/2 ≤ (⌊S⌋₊ : ℕ) := by have := Nat.lt_floor_add_one S; linarith
  have hL8 : 8 ≤ ⌊S⌋₊ := Nat.le_floor (by exact_mod_cast e2)
  have hLτ : (⌊S⌋₊ : ℕ) * τ ≤ A/S := by
    calc _ ≤ S * (A/n) := by gcongr
      _ = A/S := by rw [← hSS]; field_simp
  have hAS : A/S ≤ 1 := by rw [div_le_one hS0]; exact e1
  refine (out_side s hs hτ (lt_of_lt_of_le (by positivity) h3) h4 ⌊S⌋₊ (a*S) hL8 (hLτ.trans hAS) (by positivity)
    (fun h a b => hm h a (le_trans (by exact_mod_cast b) hL1)) y0 hy ?_ ?_).trans ?_
  · have h5 : 4*(1+y0) ≤ |θ|/τ := by
      rw [le_div_iff₀ hτ]
      calc 4*(1+y0) * τ ≤ 4*(1+y0)*(A/n) := by gcongr
        _ = 4*A*(1+y0)/n := by ring
        _ ≤ D/n := by gcongr
        _ ≤ _ := h3
    have h6 := pow_le_pow_left₀ (by positivity) h5 2
    have h7 : 16*y0 ≤ (4*(1+y0))^2 := by nlinarith only [hy, sq_nonneg y0]
    linarith only [h6, h7]
  · rw [le_div_iff₀ (by positivity)]
    have h5 := pow_le_pow_left₀ (by positivity) hLτ 2
    have h6 : y0 * (A/S)^2 ≤ 1/16 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have : S ≤ S^2 := by nlinarith only [e2, hS0]
      linarith only [this, e3]
    exact (mul_le_mul_of_nonneg_left h5 hy).trans h6
  · refine mul_le_mul_of_nonneg_right ?_ (PV_nonneg s (Real.exp_pos _))
    rw [Real.exp_le_exp, hlog]
    have h5 : 4/τ ≤ 4*n := by
      rw [div_le_iff₀ hτ]
      rw [div_le_iff₀ hn0] at h1; linarith only [h1]
    have h6 : (5+A)*n ≤ 1/16 * (a*S) * (⌊S⌋₊:ℕ) * (32*(5+A)/a) := by
      have e : 1/16 * (a*S) * ((⌊S⌋₊:ℕ):ℝ) * (32*(5+A)/a) = 2*(5+A)*(S*(⌊S⌋₊:ℕ)) := by field_simp; ring
      rw [e, ← hSS]
      have := mul_le_mul_of_nonneg_left hL2 (show 0 ≤ 2*(5+A)*S by positivity)
      linarith only [this]
    linarith only [h5, h6]

set_option maxHeartbeats 1000000 in
theorem center_outer (a A : ℝ) (ha : 0 < a) (hA : 1 ≤ A) : ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ s : Finset (ℕ × ℕ),
    straight s → s.card = n → (∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.sqrt n → a * Real.sqrt n ≤ mult s h) →
    ∀ H : ℝ, (∀ p ∈ s, (hk s p:ℝ) ≤ H) → 0 ≤ H → H * D ≤ n/2 → ∀ k, k < dgr s → 0 < coeff s k →
    ∀ t θ : ℝ, 0 ≤ t → t * n ≤ A → D/n ≤ |θ| → |θ| ≤ Real.pi →
      ‖NN s ((Real.exp (-t):ℂ) * Complex.exp (θ * Complex.I))‖ ≤ Real.exp (-(n:ℝ)) * PV s (Real.exp (-t)) := by
  set A' := A + 1 with hA'
  have hA'1 : 1 ≤ A' := by linarith
  set y0 := Real.exp (32*(5+A')/a) - 1 with hy0
  have hy : 0 ≤ y0 := by
    have := Real.one_le_exp (show 0 ≤ 32*(5+A')/a by positivity); linarith
  have hlog : Real.log (1+y0) = 32*(5+A')/a := by rw [hy0, add_sub_cancel, Real.log_exp]
  set D := 4*A'*(1+y0) + 40*Real.exp (2*A') * Real.exp (4*(A'+2)) with hD
  have hD1 : 4*A'*(1+y0) ≤ D := by rw [hD]; linarith [Real.exp_pos (2*A'), mul_pos (Real.exp_pos (2*A')) (Real.exp_pos (4*(A'+2)))]
  have hD2 : 40*Real.exp (2*A') * Real.exp (4*(A'+2)) ≤ D := by
    have : 0 ≤ 4*A'*(1+y0) := by positivity
    rw [hD]; linarith only [this]
  have hD3 : 1 ≤ D := by nlinarith
  refine ⟨D, hD3, ?_⟩
  filter_upwards [sqrt_ge_ev A', sqrt_ge_ev 8, sqrt_ge_ev (16*A'^2*y0), eventually_ge_atTop (2:ℕ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop D, tendsto_natCast_atTop_atTop.eventually_ge_atTop A'] with n e1 e2 e3 e4 e5 e6
  intro s hs hn hm H hH hH0 hHD k hk hc t θ ht0 htA hθ1 hθ2
  have hn0 : (0:ℝ) < n := by linarith
  have hP := fun x : ℝ => PV_pos s (Real.exp_pos x) hk hc
  have hpi := Real.pi_gt_three
  have hDn : D/n ≤ 1 := by rw [div_le_one hn0]; exact e5
  have shift : ∀ x : ℝ, x ≤ 1/n → PV s (Real.exp x) ≤ Real.exp (A'*n) * PV s (Real.exp (-t)) := fun x hx => by
    have h := PV_shift s (x := x) (x' := -t) (u := A'/n) (by positivity) (by
      have : t ≤ A/n := by rw [le_div_iff₀ hn0]; exact htA
      have e : A'/n = A/n + 1/n := by rw [hA']; ring
      linarith)
    rw [hn] at h
    have e : A'/n * (n:ℝ)^2 = A'*n := by field_simp
    rwa [e] at h
  have fin : ∀ x : ℝ, x ≤ 1/n → Real.exp (-((1+A')*n)) * PV s (Real.exp x) ≤ Real.exp (-(n:ℝ)) * PV s (Real.exp (-t)) := fun x hx => by
    refine (mul_le_mul_of_nonneg_left (shift x hx) (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  refine rect_max s (D/n) (-(A'/n)) (1/n) _ (by positivity) (by linarith) (by
      have : 0 < A'/n := by positivity
      have : 0 < 1/(n:ℝ) := by positivity
      linarith) ?_ ?_ ?_ (-t) θ (by
      have : t ≤ A/n := by rw [le_div_iff₀ hn0]; exact htA
      have : A/n ≤ A'/n := by gcongr; linarith
      linarith) (by have : 0 < 1/(n:ℝ) := by positivity
                    linarith) hθ1 hθ2
  · intro φ p1 p2
    exact (center_side s hs n a A' y0 D (A'/n) φ ha hA'1 hy hlog hD1 e1 e2 e3 hm (by gcongr) le_rfl p1 p2).trans
      (fin _ (by have : 0 < A'/n := by positivity
                 have : 0 < 1/(n:ℝ) := by positivity
                 linarith))
  · intro φ p1 p2
    have h1 := center_side s hs n a A' y0 D (1/n) φ ha hA'1 hy hlog hD1 e1 e2 e3 hm le_rfl (by gcongr) p1 p2
    have h2 := NN_inv s hs (show 0 < 1/(n:ℝ) by positivity) φ
    refine le_trans ?_ (fin _ le_rfl)
    refine le_of_mul_le_mul_right ?_ (hP (-(1/n)))
    rw [h2]
    have := mul_le_mul_of_nonneg_right h1 (hP (1/n)).le
    linarith only [this]
  · intro φ x p1 p2 p3
    refine le_trans ?_ (fin x p3)
    have hφ : 0 < |φ| := by rw [p1]; positivity
    have hHφ : H * |φ| ≤ 1/2 := by
      rw [p1, ← mul_div_assoc, div_le_iff₀ hn0]; linarith only [hHD]
    have hxn : |x| * n ≤ A' := by
      rw [← le_div_iff₀ hn0, abs_le]
      refine ⟨p2, p3.trans (by gcongr)⟩
    have hx1 : |x| ≤ 1 := by
      by_contra h; push Not at h; nlinarith only [h, hxn, e6, hn0]
    have h1 := center_ratio s _ (geo_NN s _ (eval_hook s hs).choose_spec) (Real.exp_pos x) φ H (Real.exp (-(4*(A'+2)))) hH (by linarith)
      (Real.exp_pos _).le (fun j h1 h2 => by
        rw [hn] at h1 h2
        refine (Pj_far n j (by omega) h1 h2 A' x φ hA'1 hxn hx1 hφ (by rw [p1]; linarith)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun i _ => (pow_pos (Real.exp_pos x) i).le)
        have e : (n:ℝ) * |φ| = D := by rw [p1]; field_simp
        rw [e, div_le_iff₀ (by linarith), Real.exp_neg, ← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
        exact hD2) (by rw [Real.exp_le_one_iff]; linarith)
    rw [hn, NN_norm s (Real.exp_pos x), ← Real.exp_nat_mul] at h1
    have h2 : Real.exp (-(n:ℝ)) ≤ (1 - H*|φ|)^n := by
      have h3 : Real.exp (-1) ≤ 1 - H*|φ| := by
        have : Real.exp (-1) ≤ 1/2 := by
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
        linarith
      have := pow_le_pow_left₀ (Real.exp_pos _).le h3 n
      rwa [← Real.exp_nat_mul, mul_neg_one] at this
    have h4 : Real.exp (((n/2:ℕ):ℝ) * -(4*(A'+2))) ≤ Real.exp (-((2+A')*n)) := by
      rw [Real.exp_le_exp]
      have : (n:ℝ) ≤ 4 * ((n/2:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 4 * (n/2))
      nlinarith only [this, hA'1]
    have h5 := (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans (h1.trans (mul_le_mul_of_nonneg_right h4 (hP x).le))
    refine le_of_mul_le_mul_right ?_ (Real.exp_pos (-(n:ℝ)))
    refine h5.trans (le_of_eq ?_)
    rw [show -((2+A')*n) = -((1+A')*(n:ℝ)) + -(n:ℝ) by ring, Real.exp_add]; ring

theorem center_V (s : Finset (ℕ × ℕ)) (n : ℕ) (hn : s.card = n) (hn2 : 2 ≤ n) (A x H : ℝ) (hx : |x| * n ≤ A) (hH0 : 0 ≤ H)
    (hH : ∀ p ∈ s, (hk s p:ℝ) ≤ H) :
    Real.exp (-(2*A)) * ((n:ℝ)^3/36) - n * H^2 ≤
      ∑ j ∈ Finset.range s.card, vv (j+1) (Real.exp x) - ∑ p ∈ s, vv (hk s p) (Real.exp x) ∧
    ∑ j ∈ Finset.range s.card, vv (j+1) (Real.exp x) - ∑ p ∈ s, vv (hk s p) (Real.exp x) ≤ (n:ℝ)^3 := by
  have hx0 := Real.exp_pos x
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn2
  have h1 : ∑ p ∈ s, vv (hk s p) (Real.exp x) ≤ n * H^2 := by
    calc _ ≤ ∑ p ∈ s, H^2 := Finset.sum_le_sum fun p hp => (vv_le (hk_pos hp) hx0).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (hH p hp) 2)
      _ = _ := by rw [Finset.sum_const, hn, nsmul_eq_mul]
  have h2 : 0 ≤ ∑ p ∈ s, vv (hk s p) (Real.exp x) := Finset.sum_nonneg fun p _ => vv_nonneg _ hx0
  have h3 : ∑ j ∈ Finset.range s.card, vv (j+1) (Real.exp x) ≤ (n:ℝ)^3 := by
    calc _ ≤ ∑ j ∈ Finset.range s.card, (n:ℝ)^2 := Finset.sum_le_sum fun j hj => (vv_le (Nat.succ_pos j) hx0).trans
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (by rw [hn] at hj; exact_mod_cast Finset.mem_range.1 hj) 2)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, hn, nsmul_eq_mul]; ring
  have h4 : ∀ m : ℕ, ∑ j ∈ Finset.range m, ((((j+1:ℕ):ℝ)^2 - 1)/12) = (2*(m:ℝ)^3+3*(m:ℝ)^2-5*m)/72 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have h5 : Real.exp (-(2*A)) * ((n:ℝ)^3/36) ≤ ∑ j ∈ Finset.range s.card, vv (j+1) (Real.exp x) := by
    calc _ ≤ Real.exp (-(2*A)) * ∑ j ∈ Finset.range s.card, ((((j+1:ℕ):ℝ)^2 - 1)/12) := by
          rw [h4, hn]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          nlinarith only [hn']
      _ ≤ _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_le_sum fun j hj => vv_ge (Nat.succ_pos j) (by rw [hn] at hj; exact Finset.mem_range.1 hj) hx
  constructor <;> linarith only [h1, h2, h3, h5]


set_option maxHeartbeats 1000000 in
theorem center_case (a A : ℝ) (ha : 0 < a) (hA : 1 ≤ A) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ s : Finset (ℕ × ℕ),
    straight s → s.card = n → good a η n s →
    ∀ (k : ℕ) (t : ℝ), 0 ≤ t → t * n ≤ A → k + 2 < dgr s → 0 < coeff s k →
    ∑ j ∈ Finset.range (dgr s), ((j:ℝ) - ((k:ℝ)+1)) * coeff s j * Real.exp (-(j*t)) = 0 →
    0 < 2 * ((coeff s (k+1) : ℝ) * Real.exp (-t)^(k+1)) - coeff s k * Real.exp (-t)^k - coeff s (k+2) * Real.exp (-t)^(k+2) := by
  obtain ⟨c1, hc1, HH⟩ := tilt_fin
  obtain ⟨D, hD1, hD⟩ := center_outer a A ha hA
  set c : ℝ := Real.exp (-(2*A))/100 with hc
  have hc0 : 0 < c := by positivity
  have hcle : c ≤ 1/100 := by
    have : Real.exp (-(2*A)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
    rw [hc]; linarith
  set δ : ℝ := c/40 with hδ
  have hδ0 : 0 < δ := by positivity
  set D' : ℝ := D + 160*Real.exp (2*A) with hD'
  have hD'0 : D ≤ D' := by rw [hD']; linarith [Real.exp_pos (2*A)]
  have hD'1 : 1 ≤ D' := hD1.trans hD'0
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := kappa_ex A D' δ hA hδ0 (by rw [hD']; linarith)
  set g : ℝ := -Real.log κ with hg
  have hg0 : 0 < g := by have := Real.log_neg hκ0 hκ1; linarith
  have hκg : κ = Real.exp (-g) := by rw [hg, neg_neg, Real.exp_log hκ0]
  set η : ℝ := min c (min (1/(2*D')) (g/(16*D'))) with hη
  have hη0 : 0 < η := lt_min hc0 (lt_min (by positivity) (by positivity))
  have hη1 : η ≤ c := min_le_left _ _
  have hη2 : η * D' ≤ 1/2 := by
    have : η ≤ 1/(2*D') := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  have hη3 : η * D' ≤ g/16 := by
    have : η ≤ g/(16*D') := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  set g' : ℝ := min 1 (g/8) with hg'
  have hg'0 : 0 < g' := lt_min one_pos (by positivity)
  refine ⟨η, hη0, ?_⟩
  filter_upwards [hD, eventually_ge_atTop (2:ℕ), tendsto_natCast_atTop_atTop.eventually_ge_atTop D',
    tendsto_natCast_atTop_atTop.eventually_ge_atTop A, sqrt_ge_ev 1, sqrt_ge_ev (1/(δ^2*c)),
    sqrt_ge_ev (10/(c1*(c*Real.sqrt c))), poly_exp 9 (1/c1) g' hg'0] with n e1 e2 e3 e4 e5 e6 e7 e8
  intro s hs hn hgood k t ht0 htA hkd hco hz
  set S := Real.sqrt n with hS
  have hS0 : 0 < S := by linarith only [e5]
  have hSS : S * S = n := Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hn0 : (0:ℝ) < n := by rw [← hSS]; positivity
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast e2
  have hSn : S ≤ n := by rw [← hSS]; nlinarith only [e5]
  have htx : |(-t)| * n ≤ A := by rw [abs_neg, abs_of_nonneg ht0]; exact htA
  have hη1' : η ≤ 1 := by linarith only [hη1, hcle]
  have hHn : ∀ p ∈ s, hk s p ≤ s.card := fun p hp => by
    have h1 := hgood.1 p hp
    have : (hk s p:ℝ) ≤ n := h1.trans (by nlinarith only [hη1', hn0])
    rw [hn]; exact_mod_cast this
  obtain ⟨hV1', hV2⟩ := center_V s n hn e2 A (-t) (η*n) htx (by positivity) hgood.1
  have hexp := fun θ hθ => NN_center s _ (geo_NN s _ (eval_hook s hs).choose_spec) hHn (Real.exp_pos (-t)) θ hθ
  set V : ℝ := ∑ j ∈ Finset.range s.card, vv (j+1) (Real.exp (-t)) - ∑ p ∈ s, vv (hk s p) (Real.exp (-t)) with hV
  have hV1 : c * (n:ℝ)^3 ≤ V := by
    refine le_trans ?_ hV1'
    have h1 : η^2 ≤ c := by nlinarith only [hη1, hη0, hη1']
    have h2 : (n:ℝ) * (η*n)^2 = η^2 * (n:ℝ)^3 := by ring
    have h3 : 0 < (n:ℝ)^3 := by positivity
    have h4 := mul_le_mul_of_nonneg_right h1 h3.le
    have h5 : Real.exp (-(2*A)) = 100*c := by rw [hc]; ring
    rw [h2, h5]; nlinarith only [h4, mul_pos hc0 h3]
  have hV0 : 0 < V := lt_of_lt_of_le (by positivity) hV1
  have hP := PV_pos s (Real.exp_pos (-t)) (show k < dgr s by omega) hco
  have hsV : Real.sqrt c * S^3 ≤ Real.sqrt V := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, Real.sq_sqrt hc0.le]
    refine le_trans (le_of_eq ?_) hV1
    rw [← hSS]; ring
  have hB : 5 * (∑ p ∈ s, (hk s p:ℝ)^3 + ∑ j ∈ Finset.range s.card, ((j+1 : ℕ):ℝ)^3) ≤ 10 * (n:ℝ)^4 := by
    have h1 : ∑ p ∈ s, (hk s p:ℝ)^3 ≤ (n:ℝ)^4 := by
      calc _ ≤ ∑ p ∈ s, (n:ℝ)^3 := Finset.sum_le_sum fun p hp =>
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by have := hHn p hp; rw [hn] at this; exact_mod_cast this) 3
        _ = _ := by rw [Finset.sum_const, hn, nsmul_eq_mul]; ring
    have h2 : ∑ j ∈ Finset.range s.card, ((j+1 : ℕ):ℝ)^3 ≤ (n:ℝ)^4 := by
      calc _ ≤ ∑ j ∈ Finset.range s.card, (n:ℝ)^3 := Finset.sum_le_sum fun p hp =>
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by have := Finset.mem_range.1 hp; rw [hn] at this; exact_mod_cast this) 3
        _ = _ := by rw [Finset.sum_const, Finset.card_range, hn, nsmul_eq_mul]; ring
    linarith only [h1, h2]
  have hg1 : Real.exp (-(n:ℝ)) ≤ Real.exp (-(g'*n)) := by
    rw [Real.exp_le_exp]
    have : g' ≤ 1 := min_le_left _ _
    nlinarith only [this, hn0]
  refine HH s k t V (10*(n:ℝ)^4) (δ/n) _ (Real.exp (-(g'*n))) hkd hco hz hV0 (by positivity) (by positivity)
    (by rw [div_le_one hn0]; linarith only [hδ, hcle, hn2]) (fun θ hθ => by
      obtain ⟨R, h1, h2⟩ := hexp θ (by
        rw [hn]; rw [le_div_iff₀ hn0] at hθ; linarith only [hθ, hδ, hcle])
      refine ⟨R, h1.trans ?_, h2⟩
      have := mul_le_mul_of_nonneg_left hB (show 0 ≤ |θ|^3 by positivity)
      linarith only [this]) ?_ ?_ ?_ ?_ ?_
  · have : 10*(n:ℝ)^4*(δ/n) = c*(n:ℝ)^3/4 := by rw [hδ]; field_simp; norm_num
    rw [this]; linarith only [hV1]
  · have h1 : 1 ≤ δ * Real.sqrt c * S := by
      have h2 : δ * Real.sqrt c * S = Real.sqrt (δ^2*c*n) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0.le]
      rw [h2, Real.one_le_sqrt]
      have h3 := e6.trans hSn
      rw [div_le_iff₀ (by positivity)] at h3; linarith only [h3]
    calc (1:ℝ) ≤ δ * Real.sqrt c * S := h1
      _ = δ/n * (Real.sqrt c * S^3) := by rw [← hSS]; field_simp
      _ ≤ _ := by gcongr
  · rw [div_le_iff₀ (by positivity)] at e7
    calc 10*(n:ℝ)^4 ≤ (S * (c1*(c*Real.sqrt c))) * (n:ℝ)^4 := by gcongr
      _ = c1 * ((c*(n:ℝ)^3) * (Real.sqrt c * S^3)) := by rw [← hSS]; ring
      _ ≤ _ := by gcongr
  · intro θ h1 h2
    by_cases h3 : D/n ≤ |θ|
    · refine (e1 s hs hn hgood.2 (η*n) hgood.1 (by positivity) ?_ k (by omega) hco t θ ht0 htA h3 h2).trans
        (mul_le_mul_of_nonneg_right hg1 hP.le)
      have h4 : η * D ≤ 1/2 := le_trans (by gcongr) hη2
      nlinarith only [h4, hn0]
    · push Not at h3
      rw [lt_div_iff₀ hn0] at h3
      rw [div_le_iff₀ hn0] at h1
      have h5 : (n:ℝ)*|θ| ≤ D' := by linarith only [h3, hD'0]
      have hHθ : η*n*|θ| ≤ η*D' := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h5 hη0.le
      have hHθ0 : 0 ≤ η*n*|θ| := by positivity
      have h6 := center_ratio s _ (geo_NN s _ (eval_hook s hs).choose_spec) (Real.exp_pos (-t)) θ (η*n) κ hgood.1
        (by linarith only [hHθ, hη2]) hκ0.le (fun j h1' h2' => by
          rw [hn] at h1' h2'
          exact hκ n j (-t) θ e3 e4 h1' h2' htx (by linarith only [h1]) h5) hκ1.le
      rw [hn, NN_norm s (Real.exp_pos (-t)), hκg, ← Real.exp_nat_mul] at h6
      have h7 : Real.exp (-(g/8*n)) ≤ (1 - η*n*|θ|)^n := by
        have h8 : Real.exp (-(g/8)) ≤ 1 - η*n*|θ| := by
          have h9 : Real.exp (-(g/8)) ≤ Real.exp (-(2*(η*n*|θ|))) := Real.exp_le_exp.2 (by linarith only [hHθ, hη3])
          refine h9.trans ?_
          rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _)]
          have h10 := Real.add_one_le_exp (2*(η*n*|θ|))
          have h11 : 0 ≤ 1 - η*n*|θ| := by linarith only [hHθ, hη2]
          have h12 := mul_le_mul_of_nonneg_left h10 h11
          nlinarith only [h12, hHθ0, hHθ, hη2]
        have := pow_le_pow_left₀ (Real.exp_pos _).le h8 n
        rw [← Real.exp_nat_mul] at this
        refine le_trans (le_of_eq ?_) this
        congr 1; ring
      have h8 : Real.exp (((n/2:ℕ):ℝ) * -g) ≤ Real.exp (-(g/4*n)) := by
        rw [Real.exp_le_exp]
        have : (n:ℝ) ≤ 4 * ((n/2:ℕ):ℝ) := by exact_mod_cast (by omega : n ≤ 4 * (n/2))
        nlinarith only [this, hg0]
      have h9 := (mul_le_mul_of_nonneg_left h7 (norm_nonneg _)).trans (h6.trans (mul_le_mul_of_nonneg_right h8 hP.le))
      have h10 : Real.exp (-(g/8*n)) ≤ Real.exp (-(g'*n)) := by
        rw [Real.exp_le_exp]
        have : g' ≤ g/8 := min_le_right _ _
        nlinarith only [this, hn0]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right h10 hP.le)
      refine le_of_mul_le_mul_right ?_ (Real.exp_pos (-(g/8*n)))
      refine h9.trans (le_of_eq ?_)
      rw [show -(g/4*n) = -(g/8*n) + -(g/8*(n:ℝ)) by ring, Real.exp_add]; ring
  · have h3 : V * Real.sqrt V ≤ S^9 := by
      have h4 : V ≤ S^6 := hV2.trans (le_of_eq (by rw [← hSS]; ring))
      have h5 : Real.sqrt V ≤ S^3 := by
        rw [Real.sqrt_le_left (by positivity)]
        exact h4.trans (le_of_eq (by ring))
      calc V * Real.sqrt V ≤ S^6 * S^3 := by gcongr
        _ = _ := by ring
    rw [le_div_iff₀ (by positivity)]
    calc Real.exp (-(g'*n)) * (V * Real.sqrt V) ≤ Real.exp (-(g'*S)) * S^9 := by
          refine mul_le_mul (Real.exp_le_exp.2 ?_) h3 (by positivity) (Real.exp_pos _).le
          have := mul_le_mul_of_nonneg_left hSn hg'0.le
          linarith only [this]
      _ ≤ Real.exp (-(g'*S)) * (c1 * Real.exp (g'*S)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have := mul_le_mul_of_nonneg_left e8 hc1.le
          have h7 : c1 * (1/c1 * S^9) = S^9 := by field_simp
          rw [h7] at this; exact this
      _ = c1 := by rw [mul_left_comm, ← Real.exp_add]; simp


theorem low_alg (ε W κ A0 A1 A2 U0 U1 U2 : ℝ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hW : 1 ≤ W) (h0 : |A0 - U0| ≤ ε) (h1 : |A1 - U1| ≤ ε)
    (h2 : |A2 - U2| ≤ ε) (u0 : 0 ≤ U0) (u1 : 0 ≤ U1) (u2 : 0 ≤ U2) (w0 : U0 ≤ W) (w1 : U1 ≤ W) (w2 : U2 ≤ W)
    (a0 : 0 ≤ A0) (a1 : 0 ≤ A1) (a2 : 0 ≤ A2)
    (hk : κ ≤ U1^2 - U0*U2) (hκ : 5*W*ε < κ) : A0*A2 < A1^2 := by
  rw [abs_le] at h0 h1 h2
  have e1 : U1^2 - 2*W*ε ≤ A1^2 := by
    have : U1 ≤ A1 + ε := by linarith only [h1.1]
    have h3 : U1^2 ≤ (A1+ε)*U1 := by nlinarith only [this, u1]
    have h4 : A1*U1 ≤ A1*(A1+ε) := by nlinarith only [this, a1]
    have h5 : A1 ≤ W + ε := by linarith only [h1.2, w1]
    by_cases hc : U1 ≤ A1
    · nlinarith only [hc, u1, hε, hW]
    · push Not at hc
      nlinarith only [h3, h4, hc, w1, hε, mul_le_mul_of_nonneg_left w1 hε]
  have e2 : A0*A2 ≤ U0*U2 + 3*W*ε := by
    have h3 : A0*A2 ≤ (U0+ε)*(U2+ε) := mul_le_mul (by linarith only [h0.2]) (by linarith only [h2.2]) a2 (by linarith only [u0, hε])
    nlinarith only [h3, mul_le_mul_of_nonneg_left w0 hε, mul_le_mul_of_nonneg_left w2 hε, mul_le_mul_of_nonneg_left hε1 hε, mul_le_mul_of_nonneg_left hW hε]
  linarith only [e1, e2, hk, hκ]

theorem low_case (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (J : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ s : Finset (ℕ × ℕ),
    straight s → s.card = n → (a * Real.sqrt n ≤ mult s 1) → ∀ (b : ℕ) (G : Polynomial ℂ),
    (∀ k, (coeff s k : ℂ) = if b ≤ k then G.coeff (k-b) else 0) →
    (∀ q : ℂ, G.eval q * ∏ p ∈ s, (1 - q^(hk s p)) = ∏ j ∈ Finset.range s.card, (1 - q^(j+1))) →
    ∀ k, 0 < coeff s k → (k:ℝ) + 1 ≤ b + J → (coeff s k:ℝ) * coeff s (k+2) < (coeff s (k+1):ℝ)^2 := by
  set κ : ℝ := (a^J/J.factorial)^2*a^2/((J:ℝ)+2)^3 with hκ
  have hJf : (0:ℝ) < J.factorial := by exact_mod_cast Nat.factorial_pos J
  have hκ0 : 0 < κ := by positivity
  set W : ℝ := 2^(J+2) with hW
  have hW1 : 1 ≤ W := one_le_pow₀ (by norm_num)
  filter_upwards [sqrt_ge_ev 1000, sqrt_ge_ev (5000*W/κ + 1)] with n e1 e2 s hs hn hm b G hc hG k hk0 hkJ
  set S := Real.sqrt n with hS
  have hS0 : 0 < S := by linarith only [e1]
  have hSS : S * S = s.card := by rw [hn]; exact Real.mul_self_sqrt (Nat.cast_nonneg n)
  have hbk : b ≤ k := by
    by_contra h
    have h1 := hc k
    rw [if_neg h] at h1
    have : coeff s k = 0 := by exact_mod_cast h1
    omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hbk
  have hjJ : j + 1 ≤ J := by push_cast at hkJ; exact_mod_cast (by linarith only [hkJ] : (j:ℝ)+1 ≤ J)
  set m : ℝ := (mult s 1 : ℝ) with hmdef
  set u : ℝ := m/S with hu
  have hua : a ≤ u := by rw [hu, le_div_iff₀ hS0]; exact hm
  have hu2 : u ≤ 2 := by
    rw [hu, div_le_iff₀ hS0]
    have h1 : m * m ≤ 2 * s.card := by rw [hmdef]; exact_mod_cast mult_sq hs 1
    rw [← hSS] at h1
    by_contra hc; push Not at hc
    nlinarith only [h1, hc, hS0]
  have hu0 : 0 < u := lt_of_lt_of_le ha hua
  have est : ∀ i, |(coeff s (b+i):ℝ)/S^i - u^i/i.factorial| ≤ 1000/S := fun i => by
    have h1 := low_coef G (mult s 1 : ℂ) S (1000/S) hS0 i (low_est s hs G hG S (by linarith only [e1]) hSS)
    have h2 := hc (b+i)
    rw [if_pos (Nat.le_add_right b i), Nat.add_sub_cancel_left] at h2
    rw [← h2] at h1
    have h3 : (coeff s (b+i):ℂ) - (mult s 1 : ℂ)^i/i.factorial = (((coeff s (b+i):ℝ) - m^i/i.factorial : ℝ) : ℂ) := by
      rw [hmdef]; push_cast; rfl
    rw [h3, Complex.norm_real, Real.norm_eq_abs] at h1
    have h4 : (coeff s (b+i):ℝ)/S^i - u^i/i.factorial = ((coeff s (b+i):ℝ) - m^i/i.factorial)/S^i := by
      rw [hu, div_pow]; field_simp
    rw [h4, abs_div, abs_of_pos (pow_pos hS0 i), div_le_iff₀ (pow_pos hS0 i)]; exact h1
  have ub : ∀ i, i ≤ J+2 → u^i/i.factorial ≤ W := fun i hi => by
    have h1 : (1:ℝ) ≤ i.factorial := by exact_mod_cast Nat.factorial_pos i
    calc u^i/i.factorial ≤ u^i := div_le_self (by positivity) h1
      _ ≤ 2^i := pow_le_pow_left₀ hu0.le hu2 i
      _ ≤ W := pow_le_pow_right₀ (by norm_num) hi
  have hκ2 : κ ≤ (u^(j+1)/(j+1).factorial)^2 - u^j/j.factorial * (u^(j+2)/(j+2).factorial) := by
    have hjf : (0:ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    have e : (u^(j+1)/(j+1).factorial)^2 - u^j/j.factorial * (u^(j+2)/(j+2).factorial) =
        (u^j/j.factorial)^2*u^2/(((j:ℝ)+1)^2*((j:ℝ)+2)) := by
      rw [show j+2 = (j+1)+1 from rfl, Nat.factorial_succ (j+1), Nat.factorial_succ j]; push_cast; field_simp; ring
    rw [e, hκ]
    have h1 : a^J/J.factorial ≤ u^j/j.factorial := by
      have h2 : a^J ≤ u^j := (pow_le_pow_of_le_one ha.le ha1 (by omega : j ≤ J)).trans (pow_le_pow_left₀ ha.le hua j)
      have h3 : (j.factorial:ℝ) ≤ J.factorial := by exact_mod_cast Nat.factorial_le (by omega : j ≤ J)
      exact div_le_div₀ (by positivity) h2 hjf h3
    have h4 : (j:ℝ) ≤ J := by exact_mod_cast (by omega : j ≤ J)
    have h5 : ((j:ℝ)+1)^2*((j:ℝ)+2) ≤ ((J:ℝ)+2)^3 := by
      calc _ ≤ ((J:ℝ)+2)^2*((J:ℝ)+2) := by gcongr; norm_num
        _ = _ := by ring
    exact div_le_div₀ (by positivity) (by gcongr) (by positivity) h5
  have key := low_alg (1000/S) W κ _ _ _ _ _ _ (by positivity) (by rw [div_le_one hS0]; exact e1) hW1 (est j) (est (j+1)) (est (j+2))
    (by positivity) (by positivity) (by positivity) (ub _ (by omega)) (ub _ (by omega)) (ub _ (by omega))
    (by positivity) (by positivity) (by positivity) hκ2 (by
      have h1 : 5000*W/κ < S := by linarith only [e2]
      rw [div_lt_iff₀ hκ0] at h1
      rw [mul_div_assoc', div_lt_iff₀ hS0]; linarith only [h1])
  rw [div_mul_div_comm, div_pow, show S^j*S^(j+2) = (S^(j+1))^2 by ring, div_lt_div_iff_of_pos_right (by positivity)] at key
  exact key

theorem low_tilt (c0 c1 c2 : ℝ) (k : ℕ) (h0 : 0 < c0) (h2 : 0 < c2) (h1 : 0 ≤ c1) (h : c0*c2 < c1^2) :
    ∃ r : ℝ, 0 < r ∧ 0 < 2*(c1*r^(k+1)) - c0*r^k - c2*r^(k+2) := by
  refine ⟨Real.sqrt (c0/c2), by positivity, ?_⟩
  set r := Real.sqrt (c0/c2) with hr
  have hr0 : 0 < r := by positivity
  have hr2 : r^2 = c0/c2 := Real.sq_sqrt (by positivity)
  have hr3 : c2*r^2 = c0 := by rw [hr2]; field_simp
  have h3 : c2*r < c1 := by
    refine lt_of_pow_lt_pow_left₀ 2 h1 ?_
    calc (c2*r)^2 = c2*(c2*r^2) := by ring
      _ = c0*c2 := by rw [hr3]; ring
      _ < _ := h
  have e : 2*(c1*r^(k+1)) - c0*r^k - c2*r^(k+2) = r^k*r*(2*(c1 - c2*r)) := by rw [← hr3]; ring
  rw [e]
  have : 0 < c1 - c2*r := by linarith only [h3]
  positivity

theorem shape_test (a : ℝ) (ha : 0 < a) : ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∀ s ∈ shapes n, good a η n s → ¬ fails s := by
  set a' := min a 1 with ha'
  have ha0 : 0 < a' := lt_min ha one_pos
  have ha1 : a' ≤ 1 := min_le_right _ _
  obtain ⟨A, hA, hmid⟩ := tail_mid a' ha0 ha1
  obtain ⟨η, hη, hcen⟩ := center_case a' A ha0 hA
  obtain ⟨J, htop⟩ := tail_top a' ha0
  refine ⟨η, hη, ?_⟩
  filter_upwards [hmid, hcen, htop, low_case a' ha0 ha1 J, sqrt_ge_ev 1] with n q1 q2 q3 q4 q5 s hsh hgood
  obtain ⟨hs, hn⟩ := shapes_iff.1 hsh
  have hm : ∀ h : ℕ, 1 ≤ h → (h : ℝ) ≤ Real.sqrt n → a' * Real.sqrt n ≤ mult s h := fun h h1 h2 =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans (hgood.2 h h1 h2)
  have hm1 : a' * Real.sqrt n ≤ mult s 1 := hm 1 le_rfl (by simpa using q5)
  obtain ⟨b, G, hb, hcG, hG⟩ := low_poly s hs
  obtain ⟨E, H, hsym⟩ := coeff_symm s hs
  have hdg : ∀ i, 0 < coeff s i → i < dgr s := fun i hi => by
    by_contra h; have := coeff_dgr (not_lt.1 h); omega
  have hsupp : ∀ i, 0 < coeff s i → i + H ≤ E ∧ coeff s (E-H-i) = coeff s i := fun i hi => by
    have h := hsym i
    by_cases h1 : i + H ≤ E
    · rw [if_pos h1] at h; exact ⟨h1, h.symm⟩
    · rw [if_neg h1] at h; omega
  have main : ∀ k, 0 < coeff s k → 0 < coeff s (k+2) → 2*(k+1) ≤ E - H → ∃ r : ℝ, 0 < r ∧
      0 < 2 * ((coeff s (k+1) : ℝ) * r^(k+1)) - coeff s k * r^k - coeff s (k+2) * r^(k+2) := by
    intro k h0 h2 hkM
    have hD := hdg _ h2
    have hsum : 0 ≤ ∑ i ∈ Finset.range (dgr s), ((i:ℝ) - ((k:ℝ)+1)) * (coeff s i:ℝ) := by
      set T := (Finset.range (dgr s)).filter (fun i => 0 < coeff s i) with hT
      have hTT : ∀ f : ℕ → ℝ, ∑ i ∈ Finset.range (dgr s), f i * (coeff s i:ℝ) = ∑ i ∈ T, f i * (coeff s i:ℝ) := fun f => by
        rw [hT, Finset.sum_filter_of_ne]
        intro i _ h
        by_contra hc
        have : coeff s i = 0 := by omega
        rw [this] at h; simp at h
      have hmem : ∀ i ∈ T, E-H-i ∈ T := fun i hi => by
        have h3 := (Finset.mem_filter.1 hi).2
        have h4 := (hsupp i h3).2
        have h5 : 0 < coeff s (E-H-i) := by rw [h4]; exact h3
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (hdg _ h5), h5⟩
      have hle : ∀ i ∈ T, i + (E-H-i) = E-H := fun i hi => by
        have := (hsupp i (Finset.mem_filter.1 hi).2).1; omega
      have hrefl : ∑ i ∈ T, ((i:ℝ) - ((k:ℝ)+1)) * (coeff s i:ℝ) = ∑ i ∈ T, (((E-H-i:ℕ):ℝ) - ((k:ℝ)+1)) * (coeff s i:ℝ) := by
        refine Finset.sum_nbij' (fun i => E-H-i) (fun i => E-H-i) hmem hmem ?_ ?_ ?_
        · intro i hi; have := hle i hi; show E-H-(E-H-i) = i; omega
        · intro i hi; have := hle i hi; show E-H-(E-H-i) = i; omega
        · intro i hi
          have h3 := hle i hi
          have h4 := (hsupp i (Finset.mem_filter.1 hi).2).2
          rw [h4, show E-H-(E-H-i) = i by omega]
      rw [hTT]
      have h5 : 0 ≤ ∑ i ∈ T, ((i:ℝ) - ((k:ℝ)+1)) * (coeff s i:ℝ) + ∑ i ∈ T, (((E-H-i:ℕ):ℝ) - ((k:ℝ)+1)) * (coeff s i:ℝ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_nonneg fun i hi => ?_
        have h6 : (i:ℝ) + ((E-H-i:ℕ):ℝ) = ((E-H:ℕ):ℝ) := by exact_mod_cast hle i hi
        have h7 : 2*((k:ℝ)+1) ≤ ((E-H:ℕ):ℝ) := by exact_mod_cast hkM
        rw [← add_mul]
        exact mul_nonneg (by linarith only [h6, h7]) (Nat.cast_nonneg _)
      rw [← hrefl] at h5; linarith only [h5]
    obtain ⟨t, ht0, htz⟩ := exists_tilt (dgr s) (fun i => (coeff s i:ℝ)) (fun i => Nat.cast_nonneg _) ((k:ℝ)+1) k
      (Finset.mem_range.2 (hdg _ h0)) (by linarith) (by exact_mod_cast h0) hsum
    by_cases c1 : t * n ≤ A
    · exact ⟨_, Real.exp_pos (-t), q2 s hs hn ⟨hgood.1, hm⟩ k t ht0 c1 hD h0 htz⟩
    · push Not at c1
      by_cases c2 : t ≤ 1/8
      · exact ⟨_, Real.exp_pos (-t), q1 s hs hn hm k t c1.le c2 hD h0 htz⟩
      · push Not at c2
        by_cases c3 : (b:ℝ) + J < k + 1
        · exact ⟨_, Real.exp_pos (-t), q3 s hs hn hm1 b hb k t c2.le hD h0 c3 htz⟩
        · push Not at c3
          exact low_tilt _ _ _ k (by exact_mod_cast h0) (by exact_mod_cast h2) (Nat.cast_nonneg _)
            (q4 s hs hn hm1 b G hcG hG k h0 c3)
  refine not_fails_of_tilt s fun k h0 h2 => ?_
  by_cases hkM : 2*(k+1) ≤ E - H
  · exact main k h0 h2 hkM
  · obtain ⟨g1, g2⟩ := hsupp _ h2
    obtain ⟨g3, g4⟩ := hsupp _ h0
    set k' := E - H - (k+2) with hk'
    have e2 : k' + 2 = E - H - k := by omega
    have e1 : k' + 1 = E - H - (k+1) := by omega
    have g5 : coeff s (k'+1) = coeff s (k+1) := by
      have := hsym (k+1)
      rw [if_pos (by omega)] at this; rw [e1, this]
    rw [← e2] at g4
    obtain ⟨r, hr, h⟩ := main k' (by rw [g2]; exact h2) (by rw [g4]; exact h0) (by omega)
    rw [g2, g4, g5] at h
    refine ⟨r⁻¹, inv_pos.2 hr, ?_⟩
    have e : 2 * ((coeff s (k+1) : ℝ) * r⁻¹^(k+1)) - coeff s k * r⁻¹^k - coeff s (k+2) * r⁻¹^(k+2) =
        (2 * ((coeff s (k+1) : ℝ) * r^(k'+1)) - coeff s (k+2) * r^k' - coeff s k * r^(k'+2)) * (r⁻¹^k' * r⁻¹^(k+2)) := by
      have e3 : ∀ i, r^i * r⁻¹^i = 1 := fun i => by rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
      have e4 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr.ne'
      rw [pow_succ r k', pow_add r k' 2, pow_add r⁻¹ k 2, pow_add r⁻¹ k 1]
      linear_combination (-(2 * (coeff s (k+1):ℝ) * r⁻¹^k * r * r⁻¹^2 - coeff s (k+2) * r⁻¹^k * r⁻¹^2 - coeff s k * r^2 * r⁻¹^k * r⁻¹^2)) * e3 k' - (2 * (coeff s (k+1):ℝ) * r⁻¹^k * r⁻¹ - coeff s k * r⁻¹^k * (r * r⁻¹ + 1)) * e4
    rw [e]; positivity

theorem downclosed_count (P : ℕ → Prop) (n : ℕ) (h1 : ∀ i, P i → i < n)
    (h2 : ∀ i j, j ≤ i → P i → P j) (i : ℕ) :
    P i ↔ i < ((Finset.range n).filter P).card := by
  have hex : ∃ k, ¬ P k := ⟨n, fun h => lt_irrefl _ (h1 n h)⟩
  have : (Finset.range n).filter P = Finset.range (Nat.find hex) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨_, hk⟩
      by_contra hc
      exact Nat.find_spec hex (h2 _ _ (not_lt.1 hc) hk)
    · intro hk
      have := not_not.1 (Nat.find_min hex hk)
      exact ⟨h1 _ this, this⟩
  rw [this, Finset.card_range]
  constructor
  · intro hk
    by_contra hc
    exact Nat.find_spec hex (h2 _ _ (not_lt.1 hc) hk)
  · intro hk
    exact not_not.1 (Nat.find_min hex hk)

/-- cells on diagonal `d` -/
noncomputable def cP (n : ℕ) (s : Finset (ℕ × ℕ)) (d : ℕ) : ℕ :=
  ((Finset.range n).filter (fun i => (i, i + d) ∈ s)).card

noncomputable def AA (n : ℕ) (s : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.range n).filter (fun d => cP n s d ≠ cP n s (d+1))

theorem shapes_mem {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ∈ shapes n) :
    straight s ∧ s.card = n ∧ ∀ p ∈ s, p.1 < n ∧ p.2 < n := by
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hs
  obtain ⟨h3, h4⟩ := Finset.mem_powersetCard.1 h1
  refine ⟨h2, h4, fun p hp => ?_⟩
  have := h3 hp
  simpa using this

theorem mem_iff_cP {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ∈ shapes n) (i d : ℕ) :
    (i, i + d) ∈ s ↔ i < cP n s d := by
  obtain ⟨h1, h2, h3⟩ := shapes_mem hs
  have := downclosed_count (fun i => (i, i + d) ∈ s) n (fun i hi => (h3 _ hi).1)
    (fun i j hj hi => h1 _ hi _ (Prod.mk_le_mk.2 ⟨hj, by omega⟩)) i
  unfold cP
  convert this

theorem cP_step {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ∈ shapes n) (d : ℕ) :
    cP n s (d+1) ≤ cP n s d ∧ cP n s d ≤ cP n s (d+1) + 1 := by
  obtain ⟨h1, h2, h3⟩ := shapes_mem hs
  constructor
  · by_contra h
    have := (mem_iff_cP hs (cP n s d) (d+1)).2 (by omega)
    have := (mem_iff_cP hs (cP n s d) d).1 (h1 _ this _ (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩))
    omega
  · by_contra h
    have := (mem_iff_cP hs (cP n s (d+1) + 1) d).2 (by omega)
    have := (mem_iff_cP hs (cP n s (d+1)) (d+1)).1
      (h1 _ this _ (Prod.mk_le_mk.2 ⟨by omega, by omega⟩))
    omega

theorem cP_top {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ∈ shapes n) {d : ℕ} (hd : n ≤ d) :
    cP n s d = 0 := by
  by_contra h
  have := (shapes_mem hs).2.2 _ ((mem_iff_cP hs 0 d).2 (by omega))
  simp only at this
  omega

theorem cP_eq {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ∈ shapes n) (d : ℕ) :
    cP n s d = ((AA n s).filter (fun a => d ≤ a)).card := by
  rcases le_total n d with h | h
  · rw [cP_top hs h, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro a ha
    have := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
    omega
  · induction h using Nat.decreasingInduction with
    | self =>
      rw [cP_top hs le_rfl, eq_comm, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro a ha
      have := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      omega
    | of_succ d hd ih =>
      have hst := cP_step hs d
      by_cases hc : cP n s d = cP n s (d+1)
      · rw [hc, ih]
        congr 1
        apply Finset.filter_congr
        intro a ha
        have : a ≠ d := by rintro rfl; exact (Finset.mem_filter.1 ha).2 hc
        omega
      · have hdA : d ∈ AA n s := Finset.mem_filter.2 ⟨Finset.mem_range.2 hd, hc⟩
        have : (AA n s).filter (fun a => d ≤ a) = insert d ((AA n s).filter (fun a => d + 1 ≤ a)) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨h1, h2⟩
            rcases h2.eq_or_lt with h | h
            · exact Or.inl h.symm
            · exact Or.inr ⟨h1, h⟩
          · rintro (rfl | ⟨h1, h2⟩)
            · exact ⟨hdA, le_rfl⟩
            · exact ⟨h1, by omega⟩
        rw [this, Finset.card_insert_of_notMem (by simp), ← ih]
        omega

theorem sum_AA {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ∈ shapes n) :
    ∑ a ∈ AA n s, (a + 1) = ∑ d ∈ Finset.range n, cP n s d := by
  rw [Finset.sum_congr rfl (fun d _ => cP_eq hs d)]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  have := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
  rw [← Finset.card_filter]
  have : (Finset.range n).filter (fun d => d ≤ a) = Finset.range (a+1) := by
    ext d; simp; omega
  rw [this, Finset.card_range]

theorem sum_AA_le {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ∈ shapes n) :
    ∑ a ∈ AA n s, (a + 1) ≤ n := by
  rw [sum_AA hs]
  conv_rhs => rw [← (shapes_mem hs).2.1]
  unfold cP
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun x => (x.2, x.2 + x.1))
  · rintro ⟨d, i⟩ hx
    have := (Finset.mem_sigma.1 hx).2
    exact (Finset.mem_filter.1 this).2
  · rintro ⟨d, i⟩ _ ⟨d', i'⟩ _ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    have : d = d' := by omega
    subst this; rfl

theorem swap_shapes {n : ℕ} {s : Finset (ℕ × ℕ)} (hs : s ∈ shapes n) :
    s.image Prod.swap ∈ shapes n := by
  obtain ⟨h1, h2, h3⟩ := shapes_mem hs
  refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    have := h3 q hq
    simp [this.1, this.2]
  · rw [Finset.card_image_of_injective _ Prod.swap_injective, h2]
  · intro p hp q hq
    obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
    refine Finset.mem_image.2 ⟨q.swap, h1 _ hp' _ ?_, by simp⟩
    exact ⟨hq.2, hq.1⟩

theorem shape_ext {n : ℕ} {s t : Finset (ℕ × ℕ)} (hs : s ∈ shapes n) (ht : t ∈ shapes n)
    (h1 : AA n s = AA n t) (h2 : AA n (s.image Prod.swap) = AA n (t.image Prod.swap)) : s = t := by
  have up : ∀ {s t : Finset (ℕ × ℕ)}, s ∈ shapes n → t ∈ shapes n → AA n s = AA n t →
      ∀ i d, (i, i+d) ∈ s ↔ (i, i+d) ∈ t := by
    intro s t hs ht h i d
    rw [mem_iff_cP hs, mem_iff_cP ht, cP_eq hs, cP_eq ht, h]
  ext ⟨i, j⟩
  rcases le_total i j with h | h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    exact up hs ht h1 i d
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    have := up (swap_shapes hs) (swap_shapes ht) h2 j d
    have e : ∀ s : Finset (ℕ × ℕ), (j, j + d) ∈ s.image Prod.swap ↔ (j + d, j) ∈ s := by
      intro s
      simp [Finset.mem_image, Prod.swap]
    rwa [e, e] at this

theorem count_sets (n : ℕ) (hn : 0 < n) :
    ((((Finset.range n).powerset).filter (fun A => ∑ a ∈ A, (a+1) ≤ n)).card : ℝ) ≤
      Real.exp (2 * Real.sqrt n) := by
  set r := Real.sqrt n with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hrn : r * r = n := Real.mul_self_sqrt (by positivity)
  set x := Real.exp (-(1/r)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [hx, Real.exp_lt_one_iff]; have := one_div_pos.2 hr0; linarith
  have hxn : x ^ n * Real.exp r = 1 := by
    rw [hx, ← Real.exp_nat_mul, ← Real.exp_add, ← hrn, Real.exp_eq_one_iff]
    field_simp; ring
  have h1 : ((((Finset.range n).powerset).filter (fun A => ∑ a ∈ A, (a+1) ≤ n)).card : ℝ) * x ^ n ≤
      ∏ d ∈ Finset.range n, (1 + x^(d+1)) := by
    rw [Finset.prod_one_add, ← nsmul_eq_mul, ← Finset.sum_const]
    refine le_trans (Finset.sum_le_sum ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun A _ _ => Finset.prod_nonneg (fun a _ => by positivity)))
    intro A hA
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one hx0.le hx1.le (Finset.mem_filter.1 hA).2
  have h2 : ∏ d ∈ Finset.range n, (1 + x^(d+1)) ≤ Real.exp r := by
    calc _ ≤ ∏ d ∈ Finset.range n, Real.exp (x^(d+1)) :=
          Finset.prod_le_prod (fun _ _ => by positivity) (fun d _ => by
            have := Real.add_one_le_exp (x^(d+1)); linarith)
      _ = Real.exp (∑ d ∈ Finset.range n, x^(d+1)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp r := by
        apply Real.exp_le_exp.2
        have hg : (∑ d ∈ Finset.range n, x^d) * (1 - x) = 1 - x^n := by
          have := geom_sum_mul x n; linarith
        have hs : ∑ d ∈ Finset.range n, x^(d+1) = x * ∑ d ∈ Finset.range n, x^d := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun d _ => by ring)
        rw [hs]
        have hkey : x ≤ r * (1 - x) := by
          have h3 := Real.add_one_le_exp (1/r)
          have h4 : x * Real.exp (1/r) = 1 := by
            rw [hx, ← Real.exp_add]; simp
          have h5 : x * (1/r + 1) ≤ 1 := by
            calc x * (1/r+1) ≤ x * Real.exp (1/r) := by gcongr
              _ = 1 := h4
          have h6 : x * (1/r+1) * r ≤ 1 * r := by gcongr
          have h7 : x * (1/r+1) * r = x + x * r := by field_simp
          nlinarith
        have hG : 0 ≤ ∑ d ∈ Finset.range n, x^d := Finset.sum_nonneg (fun _ _ => by positivity)
        have hxn0 : 0 < x^n := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hkey hG]
  have h3 := Real.exp_pos r
  calc _ = (_ * x^n) * Real.exp r := by rw [mul_assoc, hxn, mul_one]
    _ ≤ Real.exp r * Real.exp r := by gcongr; exact h1.trans h2
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem shapes_card_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ((shapes n).card : ℝ) ≤ Real.exp (C * Real.sqrt n) := by
  refine ⟨4, by norm_num, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  set T := ((Finset.range n).powerset).filter (fun A => ∑ a ∈ A, (a+1) ≤ n) with hT
  have h1 : (shapes n).card ≤ (T ×ˢ T).card := by
    apply Finset.card_le_card_of_injOn (fun s => (AA n s, AA n (s.image Prod.swap)))
    · intro s hs
      have hs : s ∈ shapes n := hs
      have m : ∀ {s : Finset (ℕ × ℕ)}, s ∈ shapes n → AA n s ∈ T := fun h =>
        Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), sum_AA_le h⟩
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨m hs, m (swap_shapes hs)⟩)
    · intro s hs t ht h
      simp only [Prod.mk.injEq] at h
      exact shape_ext hs ht h.1 h.2
  rw [Finset.card_product] at h1
  have h2 := count_sets n hn
  calc ((shapes n).card : ℝ) ≤ (T.card : ℝ) * T.card := by exact_mod_cast h1
    _ ≤ Real.exp (2 * Real.sqrt n) * Real.exp (2 * Real.sqrt n) := by gcongr
    _ = _ := by rw [← Real.exp_add]; ring_nf

def hsh (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m).image (fun j => ((0:ℕ), j)) ∪ {(1,0),(2,0)}

theorem mem_hsh {m : ℕ} {p : ℕ × ℕ} :
    p ∈ hsh m ↔ (p.1 = 0 ∧ p.2 < m) ∨ p = (1,0) ∨ p = (2,0) := by
  obtain ⟨x, y⟩ := p
  simp only [hsh, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
    Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro (⟨j, hj, rfl, rfl⟩ | h)
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨y, h2, h1.symm, rfl⟩
    · exact Or.inr h

theorem card_hsh (m : ℕ) : (hsh m).card = m + 2 := by
  unfold hsh
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective, Finset.card_range]
  · rfl
  · intro a b h; simpa using h
  · rw [Finset.disjoint_left]
    intro p hp
    simp only [Finset.mem_image] at hp
    obtain ⟨j, _, rfl⟩ := hp
    simp

theorem m10 (m : ℕ) : ((1,0) : ℕ × ℕ) ∈ hsh m := mem_hsh.2 (Or.inr (Or.inl rfl))
theorem m20 (m : ℕ) : ((2,0) : ℕ × ℕ) ∈ hsh m := mem_hsh.2 (Or.inr (Or.inr rfl))

theorem tabs_lt {s : Finset (ℕ × ℕ)} {f : Filling s} (hf : f ∈ tabs s) {p q : ↥s}
    (h : p.val < q.val) : f.symm p < f.symm q := by
  have h1 := (Finset.mem_filter.1 hf).2 (f.symm p) (f.symm q) (by simpa using h.le)
  refine lt_of_le_of_ne h1 (fun h2 => ?_)
  have := f.symm.injective h2
  rw [this] at h
  exact lt_irrefl _ h

theorem hsh_major {m : ℕ} (hm : 0 < m) {f : Filling (hsh m)} (hf : f ∈ tabs (hsh m)) :
    major f = (f.symm ⟨(1,0), m10 m⟩).val + (f.symm ⟨(2,0), m20 m⟩).val ∧
    1 ≤ (f.symm ⟨(1,0), m10 m⟩).val ∧
      (f.symm ⟨(1,0), m10 m⟩).val < (f.symm ⟨(2,0), m20 m⟩).val := by
  set A := f.symm ⟨(1,0), m10 m⟩ with hA
  set B := f.symm ⟨(2,0), m20 m⟩ with hB
  have h00 : ((0,0) : ℕ × ℕ) ∈ hsh m := mem_hsh.2 (Or.inl ⟨rfl, hm⟩)
  have hfA : f A = ⟨(1,0), m10 m⟩ := by simp [hA]
  have hfB : f B = ⟨(2,0), m20 m⟩ := by simp [hB]
  have h1 : f.symm ⟨(0,0), h00⟩ < A := tabs_lt hf (by
    show ((0,0) : ℕ × ℕ) < (1,0)
    exact Prod.mk_lt_mk_iff_left.2 one_pos)
  have h2 : A < B := tabs_lt hf (by
    show ((1,0) : ℕ × ℕ) < (2,0)
    exact Prod.mk_lt_mk_iff_left.2 (by norm_num))
  have h1' : 1 ≤ A.val := by
    have : (f.symm ⟨(0,0), h00⟩).val < A.val := h1
    omega
  have h2' : A.val < B.val := h2
  refine ⟨?_, h1', h2'⟩
  have key : ∀ j : Fin (hsh m).card, (∑ i : Fin (hsh m).card,
      if j.val = i.val + 1 ∧ (f i).val.1 < (f j).val.1 then i.val + 1 else 0) =
      (if j = A then A.val else 0) + (if j = B then B.val else 0) := by
    intro j
    by_cases hjA : j = A
    · subst hjA
      have hne : A ≠ B := ne_of_lt h2
      rw [if_pos rfl, if_neg hne]
      rw [Finset.sum_eq_single (⟨A.val - 1, by omega⟩ : Fin (hsh m).card)]
      · rw [if_pos]
        · simp only; omega
        · refine ⟨by simp only; omega, ?_⟩
          rw [hfA]
          rcases mem_hsh.1 (f ⟨A.val - 1, by omega⟩).2 with h | h | h
          · rw [h.1]; norm_num
          · exfalso
            have : f ⟨A.val - 1, by omega⟩ = f A := by rw [hfA]; exact Subtype.ext h
            have := congrArg Fin.val (f.injective this)
            simp only at this; omega
          · exfalso
            have : f ⟨A.val - 1, by omega⟩ = f B := by rw [hfB]; exact Subtype.ext h
            have := congrArg Fin.val (f.injective this)
            simp only at this; omega
      · intro i _ hi
        rw [if_neg]
        rintro ⟨h, _⟩
        apply hi; ext; simp only; omega
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hjB : j = B
      · subst hjB
        rw [if_neg hjA, if_pos rfl]
        rw [Finset.sum_eq_single (⟨B.val - 1, by omega⟩ : Fin (hsh m).card)]
        · rw [if_pos]
          · simp only; omega
          · refine ⟨by simp only; omega, ?_⟩
            rw [hfB]
            rcases mem_hsh.1 (f ⟨B.val - 1, by omega⟩).2 with h | h | h
            · rw [h.1]; norm_num
            · rw [h]; norm_num
            · exfalso
              have : f ⟨B.val - 1, by omega⟩ = f B := by rw [hfB]; exact Subtype.ext h
              have := congrArg Fin.val (f.injective this)
              simp only at this; omega
        · intro i _ hi
          rw [if_neg]
          rintro ⟨h, _⟩
          apply hi; ext; simp only; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hjA, if_neg hjB]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        rintro ⟨_, h⟩
        rcases mem_hsh.1 (f j).2 with h' | h' | h'
        · omega
        · exact hjA (f.injective (by rw [hfA]; exact Subtype.ext h'))
        · exact hjB (f.injective (by rw [hfB]; exact Subtype.ext h'))
  unfold major
  rw [Finset.sum_comm, Finset.sum_congr rfl (fun j _ => key j), Finset.sum_add_distrib]
  simp

theorem hsh_unique {m : ℕ} {f g : Filling (hsh m)} (hf : f ∈ tabs (hsh m))
    (hg : g ∈ tabs (hsh m))
    (h1 : f.symm ⟨(1,0), m10 m⟩ = g.symm ⟨(1,0), m10 m⟩)
    (h2 : f.symm ⟨(2,0), m20 m⟩ = g.symm ⟨(2,0), m20 m⟩) : f = g := by
  have hmem : ∀ j : Fin m, ((0, j.val) : ℕ × ℕ) ∈ hsh m := fun j => mem_hsh.2 (Or.inl ⟨rfl, j.2⟩)
  have mono : ∀ {f : Filling (hsh m)}, f ∈ tabs (hsh m) →
      StrictMono (fun j : Fin m => f.symm ⟨(0, j.val), hmem j⟩) := by
    intro f hf i j hij
    apply tabs_lt hf
    show ((0, i.val) : ℕ × ℕ) < (0, j.val)
    exact Prod.mk_lt_mk_iff_right.2 hij
  have rng : ∀ {f : Filling (hsh m)}, f ∈ tabs (hsh m) →
      Set.range (fun j : Fin m => f.symm ⟨(0, j.val), hmem j⟩) =
        {f.symm ⟨(1,0), m10 m⟩, f.symm ⟨(2,0), m20 m⟩}ᶜ := by
    intro f hf
    ext i
    simp only [Set.mem_range, Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨j, rfl⟩
      constructor <;> intro h <;> have := congrArg Subtype.val (f.symm.injective h) <;> simp at this
    · rintro ⟨ha, hb⟩
      rcases mem_hsh.1 (f i).2 with h | h | h
      · refine ⟨⟨(f i).val.2, h.2⟩, ?_⟩
        rw [Equiv.symm_apply_eq]
        exact Subtype.ext (Prod.ext h.1.symm rfl)
      · exact absurd ((Equiv.eq_symm_apply f).2 (Subtype.ext h)) ha
      · exact absurd ((Equiv.eq_symm_apply f).2 (Subtype.ext h)) hb
  have heq := ((mono hf).range_inj (mono hg)).1 (by rw [rng hf, rng hg, h1, h2])
  have : f.symm = g.symm := by
    ext p
    obtain ⟨p, hp⟩ := p
    rcases mem_hsh.1 hp with h | h | h
    · have := congrFun heq ⟨p.2, h.2⟩
      have hpe : (⟨p, hp⟩ : ↥(hsh m)) = ⟨(0, p.2), hmem ⟨p.2, h.2⟩⟩ :=
        Subtype.ext (Prod.ext h.1 rfl)
      rw [hpe]; exact congrArg Fin.val this
    · subst h; rw [h1]
    · subst h; rw [h2]
  have := congrArg Equiv.symm this
  simpa using this

def ps (a b : ℕ) (p : ℕ × ℕ) : ℕ :=
  if p.1 = 1 then a else if p.1 = 2 then b else
    if p.2 < a then p.2 else if p.2 + 1 < b then p.2 + 1 else p.2 + 2

theorem hsh_exists {m a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < m + 2) :
    ∃ f ∈ tabs (hsh m), (f.symm ⟨(1,0), m10 m⟩).val = a ∧ (f.symm ⟨(2,0), m20 m⟩).val = b := by
  have hc := card_hsh m
  have hlt : ∀ p : ↥(hsh m), ps a b p.val < (hsh m).card := by
    rintro ⟨⟨x, y⟩, hp⟩
    rcases mem_hsh.1 hp with h | h | h
    · simp only at h
      unfold ps; simp only [h.1]; split_ifs <;> omega
    · rw [Prod.mk.injEq] at h
      unfold ps; simp only [h.1]; split_ifs <;> omega
    · rw [Prod.mk.injEq] at h
      unfold ps; simp only [h.1]; split_ifs <;> omega
  have hinj : Function.Injective (fun p : ↥(hsh m) => (⟨ps a b p.val, hlt p⟩ : Fin (hsh m).card)) := by
    rintro ⟨⟨x, y⟩, hp⟩ ⟨⟨x', y'⟩, hp'⟩ h
    have h := congrArg Fin.val h
    simp only [ps] at h
    have h1 := mem_hsh.1 hp
    have h2 := mem_hsh.1 hp'
    simp only [Prod.mk.injEq] at h1 h2
    apply Subtype.ext
    simp only [Prod.mk.injEq]
    split_ifs at h <;> omega
  have hbij := (Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp⟩
  refine ⟨(Equiv.ofBijective _ hbij).symm, ?_, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    intro i j
    obtain ⟨p, rfl⟩ := (Equiv.ofBijective _ hbij).surjective i
    obtain ⟨q, rfl⟩ := (Equiv.ofBijective _ hbij).surjective j
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    intro h
    rw [Fin.le_def]
    show ps a b p.val ≤ ps a b q.val
    obtain ⟨⟨x, y⟩, hp⟩ := p
    obtain ⟨⟨x', y'⟩, hp'⟩ := q
    have h1 := mem_hsh.1 hp
    have h2 := mem_hsh.1 hp'
    simp only [Prod.mk.injEq, Prod.mk_le_mk] at h1 h2 h
    simp only [ps]
    split_ifs <;> omega
  · simp [Equiv.ofBijective, ps]
  · simp [Equiv.ofBijective, ps]

theorem exists_fail (n : ℕ) (hn : 5 ≤ n) : ∃ s ∈ shapes n, fails s := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  refine ⟨hsh m, ?_, 3, ?_⟩
  · refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, card_hsh m⟩, ?_⟩
    · rintro ⟨x, y⟩ hp
      have := mem_hsh.1 hp
      simp only [Prod.mk.injEq] at this
      simp only [Finset.mem_product, Finset.mem_range]
      omega
    · rintro ⟨x, y⟩ hp ⟨x', y'⟩ hq
      have := mem_hsh.1 hp
      simp only [Prod.mk.injEq] at this
      rw [Prod.mk_le_mk] at hq
      apply mem_hsh.2
      simp only [Prod.mk.injEq]
      omega
  · have hm : 0 < m := by omega
    have c4 : coeff (hsh m) 4 ≤ 1 := by
      apply Finset.card_le_one.2
      intro f hf g hg
      obtain ⟨hf, hf4⟩ := Finset.mem_filter.1 hf
      obtain ⟨hg, hg4⟩ := Finset.mem_filter.1 hg
      have h1 := hsh_major hm hf
      have h2 := hsh_major hm hg
      exact hsh_unique hf hg (Fin.ext (by omega)) (Fin.ext (by omega))
    have c3 : 1 ≤ coeff (hsh m) 3 := by
      obtain ⟨f, hf, h1, h2⟩ := hsh_exists (m := m) (a := 1) (b := 2) (by omega) (by omega) (by omega)
      apply Finset.card_pos.2
      exact ⟨f, Finset.mem_filter.2 ⟨hf, by rw [(hsh_major hm hf).1, h1, h2]⟩⟩
    have c5 : 2 ≤ coeff (hsh m) 5 := by
      obtain ⟨f, hf, h1, h2⟩ := hsh_exists (m := m) (a := 1) (b := 4) (by omega) (by omega) (by omega)
      obtain ⟨g, hg, h3, h4⟩ := hsh_exists (m := m) (a := 2) (b := 3) (by omega) (by omega) (by omega)
      apply Finset.one_lt_card.2
      refine ⟨f, Finset.mem_filter.2 ⟨hf, by rw [(hsh_major hm hf).1, h1, h2]⟩,
        g, Finset.mem_filter.2 ⟨hg, by rw [(hsh_major hm hg).1, h3, h4]⟩, ?_⟩
      rintro rfl
      omega
    show (coeff (hsh m) 4)^2 < coeff (hsh m) 3 * coeff (hsh m) 5
    nlinarith

end Prove2MeTableauLogConcave.Proof_two_sided

open Prove2MeTableauLogConcave.Proof_two_sided

theorem Prove2MeTableauLogConcave.two_sided :
    ∃ c C : ℝ, 0 < c ∧ c < C ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-C * Real.sqrt n) ≤ rate n ∧ rate n ≤ Real.exp (-c * Real.sqrt n) := by
  obtain ⟨a, ha, hP⟩ := short_hooks
  obtain ⟨η, hη, hT⟩ := shape_test a ha
  obtain ⟨c, hc, hB⟩ := hP η hη
  obtain ⟨C, hC, hL⟩ := shapes_card_le
  refine ⟨c, C + c, hc, by linarith, ?_⟩
  filter_upwards [hT, hB, hL, eventually_ge_atTop 5] with n h1 h2 h3 h5
  obtain ⟨s, hs, hf⟩ := exists_fail n h5
  have hpos : (0:ℝ) < (shapes n).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨s, hs⟩
  have h1f : (1:ℝ) ≤ ((shapes n).filter fails).card := by
    exact_mod_cast Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hs, hf⟩⟩
  have hsq := Real.sqrt_nonneg (n:ℝ)
  unfold rate
  constructor
  · rw [le_div_iff₀ hpos]
    refine le_trans ?_ h1f
    calc Real.exp (-(C + c) * Real.sqrt n) * (shapes n).card
        ≤ Real.exp (-(C + c) * Real.sqrt n) * Real.exp (C * Real.sqrt n) := by gcongr
      _ = Real.exp (-c * Real.sqrt n) := by rw [← Real.exp_add]; ring_nf
      _ ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
  · rw [div_le_iff₀ hpos]
    refine le_trans ?_ h2
    exact_mod_cast Finset.card_le_card (fun t ht => by
      rw [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, fun hg => h1 t ht.1 hg ht.2⟩)
