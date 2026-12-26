-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeTableauLocal.Proof_uniform_bound.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeTableauLocal

open scoped Classical
open Filter Topology

open Prove2MeTableauLocal

namespace Prove2MeTableauLocal.Proof_uniform_bound

def TT (n : ℕ) (s : Finset (ℕ × ℕ)) : Finset (Fin n → ℕ × ℕ) :=
  (Fintype.piFinset fun _ => s).filter fun f => (∀ p ∈ s, ∃ i, f i = p) ∧ ∀ i j, f i ≤ f j → i ≤ j

def mj {n : ℕ} (f : Fin n → ℕ × ℕ) : ℕ :=
  ∑ i : Fin n, ∑ j : Fin n, if j.val = i.val + 1 ∧ (f i).1 < (f j).1 then i.val + 1 else 0

lemma mj_snoc {n : ℕ} (f : Fin n → ℕ × ℕ) (c : ℕ × ℕ) :
    mj (Fin.snoc f c : Fin (n+1) → ℕ × ℕ) = mj f + ∑ i : Fin n, if n = i.val + 1 ∧ (f i).1 < c.1 then i.val + 1 else 0 := by
  unfold mj
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  rw [Finset.sum_add_distrib]
  simp
  intro i hi; have := i.2; omega

lemma mj_snoc_snoc {n : ℕ} (f : Fin n → ℕ × ℕ) (c d : ℕ × ℕ) :
    mj (Fin.snoc (Fin.snoc f c : Fin (n+1) → ℕ × ℕ) d : Fin (n+2) → ℕ × ℕ) =
      mj (Fin.snoc f c : Fin (n+1) → ℕ × ℕ) + if c.1 < d.1 then n + 1 else 0 := by
  rw [mj_snoc (Fin.snoc f c : Fin (n+1) → ℕ × ℕ) d, Fin.sum_univ_castSucc]
  congr 1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
  rw [Finset.sum_eq_zero]
  · simp
  · intro x _; have := x.2; rw [if_neg]; omega

noncomputable def VV (z : ℂ) (n : ℕ) (s : Finset (ℕ × ℕ)) (r : ℕ) : ℂ :=
  ∑ f ∈ TT n s, z ^ mj (Fin.snoc f (r, 0) : Fin (n+1) → ℕ × ℕ)

lemma VV_congr (z : ℂ) (n : ℕ) (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ) :
    ∑ f ∈ TT n s, z ^ mj (Fin.snoc f c : Fin (n+1) → ℕ × ℕ) = VV z n s c.1 := by
  unfold VV; simp only [mj_snoc]

lemma VV_succ (z : ℂ) (n : ℕ) (s : Finset (ℕ × ℕ)) (r : ℕ) :
    VV z (n+1) s r = ∑ c ∈ s.filter (fun c => ∀ p ∈ s, c ≤ p → p = c),
      VV z n (s.erase c) c.1 * (if c.1 < r then z ^ (n+1) else 1) := by
  simp only [← VV_congr, Finset.sum_mul]
  rw [Finset.sum_sigma']
  unfold VV
  symm
  refine Finset.sum_bij' (fun x _ => (Fin.snoc x.2 x.1 : Fin (n+1) → ℕ × ℕ))
    (fun f _ => ⟨f (Fin.last n), Fin.init f⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨c, g⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, TT, Fintype.mem_piFinset, Finset.mem_erase] at h ⊢
    obtain ⟨⟨hc, hm⟩, hg, hsur, hord⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simpa using hc
      · simpa using (hg i).2
    · intro p hp
      by_cases hpc : p = c
      · exact ⟨Fin.last n, by simp [hpc]⟩
      · obtain ⟨i, hi⟩ := hsur p ⟨hpc, hp⟩
        exact ⟨i.castSucc, by simpa using hi⟩
    · intro i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · intro _; exact Fin.le_last i
      · refine Fin.lastCases ?_ (fun i => ?_) i
        · intro h
          simp only [Fin.snoc_castSucc, Fin.snoc_last] at h
          exact absurd (hm _ (hg j).2 h) (hg j).1
        · intro h
          simp only [Fin.snoc_castSucc] at h
          exact Fin.castSucc_le_castSucc_iff.2 (hord _ _ h)
  · intro f h
    simp only [Finset.mem_sigma, Finset.mem_filter, TT, Fintype.mem_piFinset, Finset.mem_erase] at h ⊢
    obtain ⟨hf, hsur, hord⟩ := h
    have hne : ∀ i : Fin n, f i.castSucc ≠ f (Fin.last n) := by
      intro i hi
      have := hord (Fin.last n) i.castSucc hi.ge
      exact absurd this (not_le.2 (Fin.castSucc_lt_last i))
    refine ⟨⟨hf _, ?_⟩, ?_, ?_, ?_⟩
    · intro p hp hle
      obtain ⟨i, rfl⟩ := hsur p hp
      have := hord _ _ hle
      rw [Fin.last_le_iff.1 this]
    · intro i; exact ⟨hne i, hf _⟩
    · rintro p ⟨hpc, hp⟩
      obtain ⟨i, rfl⟩ := hsur p hp
      revert hpc
      refine Fin.lastCases ?_ (fun i => ?_) i
      · intro h; exact absurd rfl h
      · intro _; exact ⟨i, rfl⟩
    · intro i j h
      exact Fin.castSucc_le_castSucc_iff.1 (hord _ _ h)
  · rintro ⟨c, g⟩ h
    simp
  · intro f h
    simp
  · rintro ⟨c, g⟩ h
    dsimp only
    rw [mj_snoc_snoc, pow_add _ (mj _)]
    split_ifs <;> simp only [pow_zero]

lemma VV_zero (z : ℂ) (r : ℕ) : VV z 0 ∅ r = 1 := by
  have : TT 0 ∅ = Finset.univ := by
    ext f; simp [TT]
  simp [VV, this, mj]

lemma tabs_sum (s : Diagram) (z : ℂ) : ∑ f ∈ tabs s, z ^ major f = VV z s.card s 0 := by
  unfold VV
  refine Finset.sum_bij (fun f _ => fun i => (f i).val) ?_ ?_ ?_ ?_
  · intro f h
    simp only [tabs, Finset.mem_filter, Finset.mem_univ, true_and] at h
    simp only [TT, Finset.mem_filter, Fintype.mem_piFinset]
    exact ⟨fun i => (f i).2, fun p hp => ⟨f.symm ⟨p, hp⟩, by simp⟩, h⟩
  · intro f _ g _ h
    ext i : 1
    exact Subtype.ext (congrFun h i)
  · intro g h
    simp only [TT, Finset.mem_filter, Fintype.mem_piFinset] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hb : Function.Bijective (fun i => (⟨g i, h1 i⟩ : ↥s)) := by
      constructor
      · intro i j hij
        have : g i = g j := congrArg Subtype.val hij
        exact le_antisymm (h3 _ _ this.le) (h3 _ _ this.ge)
      · rintro ⟨p, hp⟩
        obtain ⟨i, hi⟩ := h2 p hp
        exact ⟨i, Subtype.ext hi⟩
    refine ⟨Equiv.ofBijective _ hb, ?_, ?_⟩
    · simp only [tabs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    · rfl
  · intro f _
    rw [mj_snoc]
    simp [major, mj]

noncomputable def qp (z : ℂ) (b : ℕ) : ℂ := ∏ x ∈ Finset.range b, (1 - z ^ (x+1))
noncomputable def Tr (z : ℂ) (j b : ℕ) : ℂ := z ^ ((j+1)*b) / qp z b
noncomputable def Sr (z : ℂ) (j b : ℕ) : ℂ := ∑ x ∈ Finset.range b, Tr z j x
noncomputable def ME (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (r : ℕ) : Matrix (Fin l) (Fin l) ℂ :=
  Matrix.of fun i j => if i.val < r then Tr z j (β i) else Sr z j (β i + 1)

lemma qp_succ (z : ℂ) (b : ℕ) : qp z (b+1) = qp z b * (1 - z^(b+1)) := Finset.prod_range_succ _ _
lemma qp_ne {z : ℂ} (hz : ∀ k : ℕ, z^(k+1) ≠ 1) (b : ℕ) : qp z b ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun x _ => sub_ne_zero.2 (hz x).symm

lemma ME_diff (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (r : Fin l) :
    (ME z l β r).det - (ME z l β (r+1)).det =
      ((ME z l β r).updateRow r (fun j => Sr z j (β r))).det := by
  have h1 : ME z l β r = (ME z l β r).updateRow r
      ((fun j : Fin l => Sr z j (β r)) + (fun j : Fin l => Tr z j (β r))) := by
    ext i j
    by_cases h : i = r
    · subst h; simp [ME, Sr, Finset.sum_range_succ]
    · simp [Matrix.updateRow_ne h]
  have h2 : ME z l β (r+1) = (ME z l β r).updateRow r (fun j : Fin l => Tr z j (β r)) := by
    ext i j
    by_cases h : i = r
    · subst h; simp [ME]
    · have h' : i.val ≠ r.val := fun e => h (Fin.ext e)
      have : (i.val < r.val + 1) ↔ i.val < r.val := by omega
      rw [Matrix.updateRow_ne h]
      simp only [ME, Matrix.of_apply, this]
  have h3 := Matrix.det_updateRow_add (ME z l β r) r (fun j : Fin l => Sr z j (β r)) (fun j : Fin l => Tr z j (β r))
  rw [← h1, ← h2] at h3
  rw [h3]; ring

lemma ME_diff_pos (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (r : Fin l) (h : 0 < β r) :
    (ME z l β r).det - (ME z l β (r+1)).det = (ME z l (Function.update β r (β r - 1)) r).det := by
  rw [ME_diff]
  congr 1
  ext i j
  by_cases h' : i = r
  · subst h'; simp [ME, Nat.sub_add_cancel h]
  · have h'' : i.val ≠ r.val := fun e => h' (Fin.ext e)
    simp [Matrix.updateRow_ne h', ME, Function.update_of_ne h'']

lemma ME_diff_zero (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (r : Fin l) (h : β r = 0) :
    (ME z l β r).det - (ME z l β (r+1)).det = 0 := by
  rw [ME_diff]
  apply Matrix.det_eq_zero_of_row_eq_zero r
  intro j; simp [h, Sr]

lemma ME_diff_eq (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (r : Fin l) (h1 : r.val + 1 < l) (h : β r = β (r+1) + 1) :
    (ME z l β r).det - (ME z l β (r+1)).det = 0 := by
  rw [ME_diff]
  have hne : r ≠ ⟨r+1, h1⟩ := by intro e; have := congrArg Fin.val e; simp at this
  apply Matrix.det_zero_of_row_eq hne
  ext j
  rw [Matrix.updateRow_self, Matrix.updateRow_ne hne.symm]
  simp only [ME, Matrix.of_apply, h]
  rw [if_neg (by omega)]

lemma Sr_rec {z : ℂ} (hz : ∀ k : ℕ, z^(k+1) ≠ 1) (j b : ℕ) :
    Sr z (j+1) (b+1) = Sr z j (b+1) - z^(j+1) * Sr z j b := by
  induction b with
  | zero => simp [Sr, Tr]
  | succ b ih =>
    have e : ∀ j b, Sr z j (b+1) = Sr z j b + Tr z j b := fun j b => Finset.sum_range_succ _ _
    rw [e (j+1) (b+1), ih, e j (b+1), e j b]
    have : Tr z (j+1) (b+1) = Tr z j (b+1) - z^(j+1) * Tr z j b := by
      unfold Tr
      rw [qp_succ]
      have h1 := qp_ne hz b
      have h2 : 1 - z^(b+1) ≠ 0 := sub_ne_zero.2 (hz b).symm
      field_simp
      ring
    rw [this]; ring

open Polynomial in
lemma Sr_poly {z : ℂ} (h0 : z ≠ 0) (hz : ∀ k : ℕ, z^(k+1) ≠ 1) (j : ℕ) :
    ∃ p : ℂ[X], p.Monic ∧ p.natDegree = j ∧ ∀ b, Sr z j (b+1) = z^j * p.eval (z^b) / qp z b := by
  induction j with
  | zero =>
    refine ⟨1, monic_one, natDegree_one, ?_⟩
    intro b
    induction b with
    | zero => simp [Sr, Tr]
    | succ b ih =>
      have e : Sr z 0 (b+1+1) = Sr z 0 (b+1) + Tr z 0 (b+1) := Finset.sum_range_succ _ _
      rw [e, ih]
      unfold Tr
      rw [qp_succ]
      have h1 := qp_ne hz b
      have h2 : 1 - z^(b+1) ≠ 0 := sub_ne_zero.2 (hz b).symm
      field_simp
      simp
  | succ j ih =>
    obtain ⟨p, hm, hd, hp⟩ := ih
    have hm1 : (scaleRoots p z * (X - C 1)).Monic := ((monic_scaleRoots_iff z).2 hm).mul (monic_X_sub_C 1)
    have hd1 : (scaleRoots p z * (X - C 1)).natDegree = j + 1 := by
      rw [((monic_scaleRoots_iff z).2 hm).natDegree_mul (monic_X_sub_C 1), natDegree_scaleRoots, hd, natDegree_X_sub_C]
    have hlt : (C z⁻¹ * p).natDegree < (scaleRoots p z * (X - C 1)).natDegree := by
      rw [hd1]
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
    have hlt' : (C z⁻¹ * p).degree < (scaleRoots p z * (X - C 1)).degree := degree_lt_degree hlt
    refine ⟨scaleRoots p z * (X - C 1) + C z⁻¹ * p, hm1.add_of_left hlt', ?_, ?_⟩
    · rw [natDegree_add_eq_left_of_natDegree_lt hlt, hd1]
    · intro b
      rw [Sr_rec hz, hp b]
      have h1 := qp_ne hz b
      cases b with
      | zero =>
        simp [Sr, qp]
        field_simp
        ring
      | succ b =>
        rw [hp b, qp_succ]
        have h1 := qp_ne hz b
        have h2 : 1 - z^(b+1) ≠ 0 := sub_ne_zero.2 (hz b).symm
        have h3 : (scaleRoots p z).eval (z^(b+1)) = z^j * p.eval (z^b) := by
          have := scaleRoots_eval₂_mul (p := p) (RingHom.id ℂ) (z^b) z
          simp only [RingHom.id_apply, hd, eval₂_id] at this
          rw [pow_succ', this]
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, h3]
        field_simp
        ring

lemma ME_zero_det {z : ℂ} (h0 : z ≠ 0) (hz : ∀ k : ℕ, z^(k+1) ≠ 1) (l : ℕ) (β : ℕ → ℕ) :
    (ME z l β 0).det = (∏ j : Fin l, z^(j:ℕ)) * ((∏ i : Fin l, (qp z (β i))⁻¹) *
      (Matrix.vandermonde fun i : Fin l => z^(β i)).det) := by
  choose p hm hd hp using Sr_poly h0 hz
  rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ (fun j : Fin l => p j) (fun j => hd j) (fun j => hm j),
    ← Matrix.det_mul_column, ← Matrix.det_mul_row]
  congr 1
  ext i j
  simp [ME, hp]
  ring

lemma ME_top_det (z : ℂ) (l : ℕ) (β : ℕ → ℕ) :
    (ME z l β l).det = (∏ j : Fin l, z^(β j)) * ((∏ i : Fin l, (qp z (β i))⁻¹) *
      (Matrix.vandermonde fun i : Fin l => z^(β i)).det) := by
  rw [← Matrix.det_mul_column, ← Matrix.det_mul_column]
  congr 1
  ext i j
  simp [ME, Tr, Matrix.vandermonde]
  ring

def Shp (l : ℕ) (lam : ℕ → ℕ) (s : Finset (ℕ × ℕ)) : Prop := ∀ i j, (i, j) ∈ s ↔ i < l ∧ j < lam i
def bt (l : ℕ) (lam : ℕ → ℕ) (i : ℕ) : ℕ := lam i + (l - 1 - i)

lemma Shp_card {l : ℕ} {lam : ℕ → ℕ} {s : Finset (ℕ × ℕ)} (h : Shp l lam s) :
    s.card = ∑ i ∈ Finset.range l, lam i := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range l)]
  · apply Finset.sum_congr rfl
    intro i hi
    have : (s.filter fun a => a.1 = i) = (Finset.range (lam i)).image (fun j => (i, j)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, h a b, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨b, h2, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨⟨Finset.mem_range.1 hi, hj⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Finset.card_range]
  · rintro ⟨a, b⟩ hab
    simpa using ((h a b).1 hab).1

lemma sum_weight (E : ℕ → ℂ) (w : ℂ) (r l : ℕ) (hr : r ≤ l) :
    ∑ x ∈ Finset.range l, (E x - E (x+1)) * (if x < r then w else 1) = w * (E 0 - E r) + (E r - E l) := by
  induction l, hr using Nat.le_induction with
  | base =>
    rw [Finset.sum_congr rfl (g := fun x => (E x - E (x+1)) * w)
      (fun x hx => by rw [if_pos (Finset.mem_range.1 hx)]), ← Finset.sum_mul, Finset.sum_range_sub']
    ring
  | succ l hl ih =>
    rw [Finset.sum_range_succ, ih, if_neg (by omega)]; ring

lemma ME_base (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (hβ : ∀ i < l, β i = l - 1 - i) (r : ℕ) (hr : r ≤ l) :
    (ME z l β r).det = (ME z l β 0).det := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [← ih (by omega)]
    symm
    rw [← sub_eq_zero]
    by_cases h : r + 1 < l
    · exact ME_diff_eq z l β ⟨r, by omega⟩ h (by simp only [hβ r (by omega), hβ (r+1) h]; omega)
    · exact ME_diff_zero z l β ⟨r, by omega⟩ (by simp only [hβ r (by omega)]; omega)

lemma ME_top {z : ℂ} (h0 : z ≠ 0) (hz : ∀ k : ℕ, z^(k+1) ≠ 1) {l : ℕ} {lam : ℕ → ℕ} {s : Finset (ℕ × ℕ)}
    (h : Shp l lam s) : (ME z l (bt l lam) l).det = z ^ s.card * (ME z l (bt l lam) 0).det := by
  rw [ME_top_det, ME_zero_det h0 hz, ← mul_assoc (z ^ s.card)]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, ← pow_add, Shp_card h]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => bt l lam j) l, Fin.sum_univ_eq_sum_range (fun j => j) l]
  unfold bt
  rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun j => j) l]

lemma VV_closed {z : ℂ} (h0 : z ≠ 0) (hz : ∀ k : ℕ, z^(k+1) ≠ 1) (l : ℕ) : ∀ (n : ℕ) (s : Finset (ℕ × ℕ)) (lam : ℕ → ℕ),
    Shp l lam s → (∀ i j, i ≤ j → j < l → lam j ≤ lam i) → s.card = n → ∀ r ≤ l,
    VV z n s r * (ME z l (bt l 0) 0).det = qp z n * (ME z l (bt l lam) r).det := by
  intro n
  induction n with
  | zero =>
    intro s lam hs hl hc r hr
    have hse : s = ∅ := Finset.card_eq_zero.1 hc
    subst hse
    have hlam : ∀ i < l, lam i = 0 := by
      intro i hi
      by_contra hne
      have := (hs i 0).2 ⟨hi, by omega⟩
      simp at this
    have hb : ∀ i < l, bt l lam i = l - 1 - i := by intro i hi; simp [bt, hlam i hi]
    rw [VV_zero, ME_base z l _ hb r hr]
    have : ME z l (bt l lam) 0 = ME z l (bt l 0) 0 := by
      ext i j; simp [ME, bt, hlam i i.2]
    simp [this, qp]
  | succ n ih =>
    intro s lam hs hl hc r hr
    rw [VV_succ, Finset.sum_mul]
    have key : ∑ c ∈ s.filter (fun c => ∀ p ∈ s, c ≤ p → p = c),
        VV z n (s.erase c) c.1 * (if c.1 < r then z ^ (n+1) else 1) * (ME z l (bt l 0) 0).det =
        ∑ x ∈ Finset.range l, qp z n * (((ME z l (bt l lam) x).det - (ME z l (bt l lam) (x+1)).det) *
          (if x < r then z^(n+1) else 1)) := by
      have hcor : ∀ c ∈ s.filter (fun c => ∀ p ∈ s, c ≤ p → p = c), c.1 < l ∧ lam c.1 = c.2 + 1 ∧
          (c.1 + 1 < l → lam (c.1+1) ≤ c.2) := by
        rintro ⟨a, b⟩ hcc
        simp only [Finset.mem_filter] at hcc
        obtain ⟨h1, h2⟩ := hcc
        have h3 := (hs a b).1 h1
        refine ⟨h3.1, ?_, ?_⟩
        · by_contra hne
          have h4 := h2 (a, b+1) ((hs _ _).2 ⟨h3.1, by dsimp only at hne; omega⟩) (Prod.mk_le_mk.2 ⟨le_rfl, by omega⟩)
          simp at h4
        · intro h5
          by_contra hne
          have h4 := h2 (a+1, b) ((hs _ _).2 ⟨h5, by dsimp only at hne; omega⟩) (Prod.mk_le_mk.2 ⟨by omega, le_rfl⟩)
          simp at h4
      refine Finset.sum_of_injOn Prod.fst ?_ ?_ ?_ ?_
      · intro c h1 d h2 hcd
        have h3 := hcor c h1
        have h4 := hcor d h2
        have hcd' : c.1 = d.1 := hcd
        refine Prod.ext hcd' ?_
        rw [hcd'] at h3
        omega
      · intro c h1
        simpa using (hcor c h1).1
      · intro x hx hnot
        have hx := Finset.mem_range.1 hx
        have hz0 : (ME z l (bt l lam) x).det - (ME z l (bt l lam) (x+1)).det = 0 := by
          by_cases hx1 : x + 1 < l
          · refine ME_diff_eq z l (bt l lam) ⟨x, hx⟩ hx1 ?_
            have hle := hl x (x+1) (by omega) hx1
            have : lam (x+1) = lam x := by
              by_contra hne
              apply hnot
              refine ⟨(x, lam x - 1), ?_, rfl⟩
              simp only [Finset.coe_filter, Set.mem_setOf_eq]
              refine ⟨(hs _ _).2 ⟨hx, by omega⟩, ?_⟩
              rintro ⟨a, b⟩ hab hle2
              have hab := (hs _ _).1 hab
              obtain ⟨h6, h7⟩ := Prod.mk_le_mk.1 hle2
              by_cases hax : a = x
              · subst hax; exact Prod.ext rfl (by dsimp only; omega)
              · have := hl (x+1) a (by omega) hab.1
                omega
            simp only [bt, this]; omega
          · refine ME_diff_zero z l (bt l lam) ⟨x, hx⟩ ?_
            have : lam x = 0 := by
              by_contra hne
              apply hnot
              refine ⟨(x, lam x - 1), ?_, rfl⟩
              simp only [Finset.coe_filter, Set.mem_setOf_eq]
              refine ⟨(hs _ _).2 ⟨hx, by omega⟩, ?_⟩
              rintro ⟨a, b⟩ hab hle2
              have hab := (hs _ _).1 hab
              obtain ⟨h6, h7⟩ := Prod.mk_le_mk.1 hle2
              have hax : a = x := by omega
              subst hax; exact Prod.ext rfl (by dsimp only; omega)
            simp only [bt, this]; omega
        rw [hz0]; ring
      · intro c hc1
        obtain ⟨h1, h2, h3⟩ := hcor c hc1
        have hcs : c ∈ s := (Finset.mem_filter.1 hc1).1
        have hsh : Shp l (Function.update lam c.1 (lam c.1 - 1)) (s.erase c) := by
          intro i j
          rw [Finset.mem_erase, hs i j]
          by_cases hi : i = c.1
          · subst hi
            rw [Function.update_self]
            have : (c.1, j) ≠ c ↔ j ≠ c.2 := by
              constructor
              · intro h e; exact h (Prod.ext rfl e)
              · intro h e; exact h (congrArg Prod.snd e)
            rw [this]; omega
          · rw [Function.update_of_ne hi]
            have : (i, j) ≠ c := fun e => hi (congrArg Prod.fst e)
            simp [this]
        have hanti : ∀ i j, i ≤ j → j < l → Function.update lam c.1 (lam c.1 - 1) j ≤ Function.update lam c.1 (lam c.1 - 1) i := by
          intro i j hij hj
          have hh := hl i j hij hj
          by_cases hi : i = c.1
          · by_cases hj' : j = c.1
            · rw [hi, hj']
            · rw [hi, Function.update_self, Function.update_of_ne hj']
              have := hl (c.1+1) j (by omega) hj
              have := h3 (by omega)
              omega
          · rw [Function.update_of_ne hi]
            by_cases hj' : j = c.1
            · rw [hj', Function.update_self]; rw [hj'] at hh; omega
            · rwa [Function.update_of_ne hj']
        have := ih (s.erase c) _ hsh hanti (by rw [Finset.card_erase_of_mem hcs, hc]; rfl) c.1 h1.le
        have hbt : bt l (Function.update lam c.1 (lam c.1 - 1)) = Function.update (bt l lam) c.1 (bt l lam c.1 - 1) := by
          ext i
          by_cases hi : i = c.1
          · subst hi; simp only [bt, Function.update_self]; omega
          · simp only [bt, Function.update_of_ne hi]
        have h5 := ME_diff_pos z l (bt l lam) ⟨c.1, h1⟩ (by simp only [bt]; omega)
        dsimp only at h5
        rw [hbt, ← h5] at this
        rw [mul_right_comm, this]; ring
    rw [key, ← Finset.mul_sum, sum_weight _ _ _ _ hr, ME_top h0 hz hs, hc, qp_succ]
    ring

def hk (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : ℕ :=
  (s.filter fun q => (q.1 = p.1 ∧ p.2 < q.2) ∨ (q.2 = p.2 ∧ p.1 < q.1)).card + 1

lemma lower_range (S : Finset ℕ) (h : ∀ a ∈ S, ∀ b ≤ a, b ∈ S) : ∃ c, S = Finset.range c := by
  have hex : ∃ c, c ∉ S := Infinite.exists_notMem_finset S
  refine ⟨Nat.find hex, ?_⟩
  ext a
  rw [Finset.mem_range]
  constructor
  · intro ha
    by_contra hlt
    exact Nat.find_spec hex (h a ha _ (not_lt.1 hlt))
  · intro ha
    by_contra hna
    exact Nat.find_min hex ha hna

lemma shape_data (s : Finset (ℕ × ℕ)) (hs : straight s) : ∃ (l : ℕ) (lam cn : ℕ → ℕ), Shp l lam s ∧
    (∀ i j, i ≤ j → j < l → lam j ≤ lam i) ∧ (∀ i j, (i, j) ∈ s ↔ i < cn j) ∧ (∀ i j, i ≤ j → cn j ≤ cn i) := by
  have h1 : ∀ i, ∃ c, (s.filter (fun p => p.1 = i)).image Prod.snd = Finset.range c := by
    intro i
    apply lower_range
    intro a ha b hb
    simp only [Finset.mem_image, Finset.mem_filter] at ha ⊢
    obtain ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩ := ha
    dsimp only at h2 h3
    subst h2 h3
    exact ⟨(x, b), ⟨hs _ h1 _ (Prod.mk_le_mk.2 ⟨le_rfl, hb⟩), rfl⟩, rfl⟩
  have h2 : ∀ i, ∃ c, (s.filter (fun p => p.2 = i)).image Prod.fst = Finset.range c := by
    intro i
    apply lower_range
    intro a ha b hb
    simp only [Finset.mem_image, Finset.mem_filter] at ha ⊢
    obtain ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩ := ha
    dsimp only at h2 h3
    subst h2 h3
    exact ⟨(b, y), ⟨hs _ h1 _ (Prod.mk_le_mk.2 ⟨hb, le_rfl⟩), rfl⟩, rfl⟩
  choose lam hlam using h1
  choose cn hcn using h2
  have h3 : ∀ i j, (i, j) ∈ s ↔ j < lam i := by
    intro i j
    rw [← Finset.mem_range, ← hlam]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h; exact ⟨(i, j), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩
      dsimp only at h2 h3
      subst h2 h3; exact h1
  have h4 : ∀ i j, (i, j) ∈ s ↔ i < cn j := by
    intro i j
    rw [← Finset.mem_range, ← hcn]
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · intro h; exact ⟨(i, j), ⟨h, rfl⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨h1, h2⟩, h3⟩
      dsimp only at h2 h3
      subst h2 h3; exact h1
  refine ⟨s.sup Prod.fst + 1, lam, cn, ?_, ?_, h4, ?_⟩
  · intro i j
    rw [h3]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    have := Finset.le_sup (f := Prod.fst) ((h3 i j).2 h)
    exact Nat.lt_succ_of_le this
  · intro i j hij _
    by_contra hlt
    have := hs _ ((h3 j (lam i)).2 (by omega)) (i, lam i) (Prod.mk_le_mk.2 ⟨hij, le_rfl⟩)
    rw [h3] at this; omega
  · intro i j hij
    by_contra hlt
    have := hs _ ((h4 (cn i) j).2 (by omega)) (cn i, i) (Prod.mk_le_mk.2 ⟨le_rfl, hij⟩)
    rw [h4] at this; omega

lemma hk_eq {l : ℕ} {lam cn : ℕ → ℕ} {s : Finset (ℕ × ℕ)} (h : Shp l lam s) (hc : ∀ i j, (i, j) ∈ s ↔ i < cn j)
    {i j : ℕ} (hp : (i, j) ∈ s) : hk s (i, j) = (lam i - j - 1) + (cn j - i - 1) + 1 := by
  have e : (s.filter fun q => (q.1 = i ∧ j < q.2) ∨ (q.2 = j ∧ i < q.1)) =
      (Finset.Ioo j (lam i)).image (fun b => (i, b)) ∪ (Finset.Ioo i (cn j)).image (fun a => (a, j)) := by
    have hp' := (h i j).1 hp
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq]
    constructor
    · rintro ⟨h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
      · left; exact ⟨b, ⟨h2, ((h _ _).1 h1).2⟩, rfl, rfl⟩
      · right; exact ⟨a, ⟨h2, (hc _ _).1 h1⟩, rfl, rfl⟩
    · rintro (⟨x, ⟨h1, h2⟩, rfl, rfl⟩ | ⟨x, ⟨h1, h2⟩, rfl, rfl⟩)
      · exact ⟨(h _ _).2 ⟨hp'.1, h2⟩, Or.inl ⟨rfl, h1⟩⟩
      · exact ⟨(hc _ _).2 h2, Or.inr ⟨rfl, h1⟩⟩
  unfold hk
  dsimp only
  rw [e, Finset.card_union_of_disjoint, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2),
    Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1), Nat.card_Ioo, Nat.card_Ioo]
  rw [Finset.disjoint_left]
  rintro ⟨a, b⟩ h1 h2
  simp only [Finset.mem_image, Finset.mem_Ioo, Prod.mk.injEq] at h1 h2
  obtain ⟨x, h1, h3, h4⟩ := h1
  obtain ⟨y, h5, h6, h7⟩ := h2
  omega

lemma row_hooks_gen {M : Type} [CommMonoid M] (f : ℕ → M) {l : ℕ} {lam cn : ℕ → ℕ} {s : Finset (ℕ × ℕ)} (h : Shp l lam s)
    (hl : ∀ i j, i ≤ j → j < l → lam j ≤ lam i)
    (hc : ∀ i j, (i, j) ∈ s ↔ i < cn j) (hca : ∀ i j, i ≤ j → cn j ≤ cn i) {i : ℕ} (hi : i < l) :
    (∏ j ∈ Finset.range (lam i), f (hk s (i, j))) * ∏ k ∈ Finset.Ioo i l, f (bt l lam i - bt l lam k) =
      ∏ x ∈ Finset.range (bt l lam i), f (x+1) := by
  have hcl : ∀ i j, i < cn j ↔ i < l ∧ j < lam i := fun i j => (hc i j).symm.trans (h i j)
  have hAinj : Set.InjOn (fun j => hk s (i, j) - 1) (Finset.range (lam i)) := by
    intro a ha b hb hab
    have ha := Finset.mem_range.1 ha
    have hb := Finset.mem_range.1 hb
    dsimp only at hab
    rw [hk_eq h hc ((h i a).2 ⟨hi, ha⟩), hk_eq h hc ((h i b).2 ⟨hi, hb⟩)] at hab
    have h1 := (hcl i a).2 ⟨hi, ha⟩
    have h2 := (hcl i b).2 ⟨hi, hb⟩
    rcases le_total a b with h3 | h3
    · have := hca _ _ h3; omega
    · have := hca _ _ h3; omega
  have hB : ∀ k ∈ Finset.Ioo i l, bt l lam k < bt l lam i ∧ lam k ≤ lam i ∧ i < k ∧ k < l := by
    intro k hk
    have := Finset.mem_Ioo.1 hk
    have h1 := hl i k this.1.le this.2
    unfold bt; omega
  have hBinj : Set.InjOn (fun k => bt l lam i - bt l lam k - 1) (Finset.Ioo i l) := by
    intro a ha b hb hab
    have h1 := hB a ha
    have h2 := hB b hb
    dsimp only at hab
    unfold bt at hab h1 h2
    rcases le_total a b with h3 | h3
    · have := hl _ _ h3 h2.2.2.2; omega
    · have := hl _ _ h3 h1.2.2.2; omega
  have hdisj : Disjoint ((Finset.range (lam i)).image (fun j => hk s (i, j) - 1))
      ((Finset.Ioo i l).image (fun k => bt l lam i - bt l lam k - 1)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨j, hj, h1⟩ := Finset.mem_image.1 h1
    obtain ⟨k, hk', h2⟩ := Finset.mem_image.1 h2
    have hj := Finset.mem_range.1 hj
    have h3 := hB k hk'
    rw [hk_eq h hc ((h i j).2 ⟨hi, hj⟩)] at h1
    have h4 := (hcl i j).2 ⟨hi, hj⟩
    have h5 := hcl k j
    unfold bt at h2 h3
    by_cases h6 : j < lam k
    · have := h5.2 ⟨h3.2.2.2, h6⟩; omega
    · have : ¬ (k < cn j) := fun h => h6 (h5.1 h).2
      omega
  have hun : (Finset.range (lam i)).image (fun j => hk s (i, j) - 1) ∪
      (Finset.Ioo i l).image (fun k => bt l lam i - bt l lam k - 1) = Finset.range (bt l lam i) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_range]
      rcases Finset.mem_union.1 hx with hx | hx
      · obtain ⟨j, hj, h1⟩ := Finset.mem_image.1 hx
        have hj := Finset.mem_range.1 hj
        rw [hk_eq h hc ((h i j).2 ⟨hi, hj⟩)] at h1
        have h4 := (hcl i j).2 ⟨hi, hj⟩
        have h5 : cn j ≤ l := by
          by_contra hlt
          have := (hcl l j).1 (by omega)
          omega
        unfold bt; omega
      · obtain ⟨k, hk', h2⟩ := Finset.mem_image.1 hx
        have := hB k hk'
        omega
    · rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hAinj, Finset.card_image_of_injOn hBinj]
      simp [bt]; omega
  rw [← hun, Finset.prod_union hdisj, Finset.prod_image hAinj, Finset.prod_image hBinj]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk'
  have := hB k hk'
  rw [Nat.sub_add_cancel (by omega)]

lemma row_hooks (z : ℂ) {l : ℕ} {lam cn : ℕ → ℕ} {s : Finset (ℕ × ℕ)} (h : Shp l lam s)
    (hl : ∀ i j, i ≤ j → j < l → lam j ≤ lam i)
    (hc : ∀ i j, (i, j) ∈ s ↔ i < cn j) (hca : ∀ i j, i ≤ j → cn j ≤ cn i) {i : ℕ} (hi : i < l) :
    (∏ j ∈ Finset.range (lam i), (1 - z ^ hk s (i, j))) * ∏ k ∈ Finset.Ioo i l, (1 - z ^ (bt l lam i - bt l lam k)) =
      qp z (bt l lam i) := row_hooks_gen (fun j => 1 - z^j) h hl hc hca hi

lemma vdm_eq (z : ℂ) (l : ℕ) (β : ℕ → ℕ) (hβ : ∀ i j, i < j → j < l → β j ≤ β i) :
    (Matrix.vandermonde fun i : Fin l => z^(β i)).det =
      (∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (z^(β k))) * ∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (1 - z^(β i - β k)) := by
  rw [Matrix.det_vandermonde, ← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_mul_distrib]
  have : Finset.Ioo i.val l = (Finset.Ioi i).map Fin.valEmbedding := by
    ext x
    simp only [Finset.mem_Ioo, Finset.mem_map, Finset.mem_Ioi, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
    · rintro ⟨y, h1, rfl⟩; exact ⟨h1, y.2⟩
  rw [this, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro k hk'
  have hik : i < k := Finset.mem_Ioi.1 hk'
  have := hβ i k hik k.2
  simp only [Fin.valEmbedding_apply]
  have e : z^(β i) = z^(β k) * z^(β i - β k) := by rw [← pow_add]; congr 1; omega
  rw [e]; ring

lemma hook_formula_gen (s : Finset (ℕ × ℕ)) (hs : straight s) : ∃ b : ℕ, ∀ z : ℂ, z ≠ 0 → (∀ k : ℕ, z^(k+1) ≠ 1) →
    VV z s.card s 0 * ∏ p ∈ s, (1 - z ^ hk s p) = z ^ b * qp z s.card := by
  obtain ⟨l, lam, cn, h, hl, hc, hca⟩ := shape_data s hs
  refine ⟨∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i l, lam k, ?_⟩
  intro z h0 hz
  have h1 := VV_closed h0 hz l s.card s lam h hl rfl 0 (Nat.zero_le _)
  have hp : ∏ p ∈ s, (1 - z ^ hk s p) = ∏ i ∈ Finset.range l, ∏ j ∈ Finset.range (lam i), (1 - z ^ hk s (i, j)) := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij' (fun p _ => ⟨p.1, p.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨a, b⟩ hab; simpa using (h a b).1 hab
    · rintro ⟨a, b⟩ hab; simpa [h a b] using hab
    · intros; rfl
    · intros; rfl
    · intros; rfl
  have hr : (∏ i ∈ Finset.range l, ∏ j ∈ Finset.range (lam i), (1 - z ^ hk s (i, j))) *
      ∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (1 - z ^ (bt l lam i - bt l lam k)) = ∏ i ∈ Finset.range l, qp z (bt l lam i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i hi => row_hooks z h hl hc hca (Finset.mem_range.1 hi)
  have hb1 : ∀ i j, i < j → j < l → bt l lam j ≤ bt l lam i := by
    intro i j hij hj; have := hl i j hij.le hj; unfold bt; omega
  have hb0 : ∀ i j, i < j → j < l → bt l 0 j ≤ bt l 0 i := by
    intro i j hij hj; unfold bt; simp; omega
  have hr0 : ∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (1 - z ^ (bt l 0 i - bt l 0 k)) = ∏ i ∈ Finset.range l, qp z (bt l 0 i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hsh : Shp l 0 ∅ := by intro i j; simp
    have := row_hooks z (cn := 0) hsh (by simp) (by simp) (by simp) (Finset.mem_range.1 hi)
    simpa using this
  have hq : ∀ β : ℕ → ℕ, ∏ i ∈ Finset.range l, qp z (β i) ≠ 0 := fun β => Finset.prod_ne_zero_iff.2 fun i _ => qp_ne hz _
  have hinv : ∀ β : ℕ → ℕ, ∏ i : Fin l, (qp z (β i))⁻¹ = (∏ i ∈ Finset.range l, qp z (β i))⁻¹ := by
    intro β
    rw [Finset.prod_inv_distrib, Fin.prod_univ_eq_prod_range (fun i => qp z (β i)) l]
  rw [ME_zero_det h0 hz, ME_zero_det h0 hz, vdm_eq z l _ hb1, vdm_eq z l _ hb0, hinv, hinv, hr0] at h1
  have hq0 := hq (bt l 0)
  have hq1 := hq (bt l lam)
  rw [← hr] at hq1 h1
  rw [hp]
  have hpow : ∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (z^(bt l lam k)) =
      z ^ (∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i l, lam k) * ∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (z^(bt l 0 k)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    simp only [bt, Pi.zero_apply, zero_add, pow_add]
  rw [hpow] at h1
  have hN : (∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (z^(bt l 0 k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun k _ => pow_ne_zero _ h0
  have hZ : (∏ j : Fin l, z^(j:ℕ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ h0
  obtain ⟨hA, hB⟩ := mul_ne_zero_iff.1 hq1
  generalize (∏ i ∈ Finset.range l, ∏ j ∈ Finset.range (lam i), (1 - z ^ hk s (i, j))) = A at *
  generalize (∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (1 - z ^ (bt l lam i - bt l lam k))) = B at *
  generalize (∏ i ∈ Finset.range l, ∏ k ∈ Finset.Ioo i l, (z^(bt l 0 k))) = N at *
  generalize (∏ j : Fin l, z^(j:ℕ)) = Z at *
  generalize (∏ i ∈ Finset.range l, qp z (bt l 0 i)) = Q at *
  generalize z ^ (∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i l, lam k) = P at *
  field_simp at h1
  linear_combination h1

lemma dir_id (x v : ℝ) (N : ℕ) :
    Real.sin x * ∑ j ∈ Finset.range N, Real.cos (j * (2*x) + v) = Real.sin (N * x) * Real.cos ((N:ℝ) * x - x + v) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    have e1 : ((N:ℝ)+1)*x = N*x + x := by ring
    have e2 : (N:ℝ)*x - x + v = (N*x+v) - x := by ring
    have e3 : (N:ℝ)*x + x - x + v = N*x+v := by ring
    have e4 : (N:ℝ)*(2*x) + v = N*x + (N*x+v) := by ring
    rw [e1, e2, e3, e4]
    have key : ∀ a b : ℝ, Real.sin a * Real.cos (b - x) + Real.sin x * Real.cos (a + b) = Real.sin (a + x) * Real.cos b := by
      intro a b; rw [Real.sin_add, Real.cos_sub, Real.cos_add]; ring
    exact key _ _

lemma sin_nat_le (x : ℝ) (N : ℕ) : |Real.sin (N * x)| ≤ N * |Real.sin x| := by
  induction N with
  | zero => simp
  | succ N ih =>
    push_cast
    rw [add_mul, one_mul, Real.sin_add]
    calc _ ≤ |Real.sin (N*x) * Real.cos x| + |Real.cos (N*x) * Real.sin x| := abs_add_le _ _
      _ ≤ |Real.sin (N*x)| * 1 + 1 * |Real.sin x| := by
          rw [abs_mul, abs_mul]
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ _ := by linarith

lemma dir_ratio (d : ℝ) (hd : 0 < d) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (N : ℕ) (x : ℝ), 2 ≤ N → 0 < x → x ≤ Real.pi / 2 →
    d ≤ N * x → |Real.sin (N * x)| ≤ (1 - c) * (N * Real.sin x) := by
  set e := min (d/3) (Real.pi/2) with he
  have hpi := Real.pi_pos
  have he0 : 0 < e := lt_min (by linarith) (by linarith)
  have hcos : Real.cos e < 1 := by
    rw [← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by have := min_le_right (d/3) (Real.pi/2); linarith) he0
  refine ⟨min (1/2) ((2/3) * (1 - Real.cos e)), lt_min (by norm_num) (by linarith), (min_le_left _ _).trans (by norm_num), ?_⟩
  intro N x hN hx hx2 hdN
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith)
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNs : 0 < (N:ℝ) * Real.sin x := by positivity
  by_cases hbig : Real.pi ≤ N * x
  · have h1 : 2 / Real.pi * x ≤ Real.sin x := Real.mul_le_sin hx.le hx2
    have h2 : 2 ≤ N * Real.sin x := by
      calc (2:ℝ) = 2/Real.pi * Real.pi := by field_simp
        _ ≤ 2/Real.pi * (N*x) := by gcongr
        _ = N * (2/Real.pi*x) := by ring
        _ ≤ _ := by gcongr
    have h3 := Real.abs_sin_le_one (N*x)
    have h4 := min_le_left (1/2:ℝ) ((2/3) * (1 - Real.cos e))
    nlinarith
  · push Not at hbig
    have key : ∀ k : ℕ, e ≤ k * x → (k:ℝ) * x ≤ Real.pi/2 → |Real.sin ((2*k:ℕ) * x)| ≤ 2 * k * Real.sin x * Real.cos e := by
      intro k h1 h2
      have : ((2*k:ℕ):ℝ) * x = 2 * (k*x) := by push_cast; ring
      rw [this, Real.sin_two_mul, abs_mul, abs_mul]
      have h3 := sin_nat_le x k
      rw [abs_of_pos hs] at h3
      have h5 : 0 ≤ Real.cos (k*x) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) h2
      have h4 : |Real.cos (k*x)| ≤ Real.cos e := by
        rw [abs_of_nonneg h5]
        exact Real.cos_le_cos_of_nonneg_of_le_pi he0.le (by linarith) h1
      have : |(2:ℝ)| = 2 := by norm_num
      rw [this]
      calc _ ≤ 2 * (k * Real.sin x) * Real.cos e := by gcongr
        _ = _ := by ring
    have hc0 : 0 ≤ Real.cos e := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (min_le_right _ _)
    have h4 := min_le_right (1/2:ℝ) ((2/3) * (1 - Real.cos e))
    have hed : e ≤ d/3 := min_le_left _ _
    rcases Nat.even_or_odd' N with ⟨k, hk | hk⟩
    · have hkr : (N:ℝ) = 2*k := by rw [hk]; push_cast; ring
      have h1 := key k (by nlinarith) (by nlinarith)
      rw [← hk, ← hkr] at h1
      nlinarith
    · have hkr : (N:ℝ) = 2*k+1 := by rw [hk]; push_cast; ring
      have hk1 : (1:ℝ) ≤ k := by
        have : 1 ≤ k := by omega
        exact_mod_cast this
      have h1 := key k (by nlinarith) (by nlinarith)
      have h2 : (N:ℝ)*x = (2*k:ℕ)*x + x := by rw [hkr]; push_cast; ring
      rw [h2, Real.sin_add]
      have h3 : |Real.sin ((2*k:ℕ)*x) * Real.cos x + Real.cos ((2*k:ℕ)*x) * Real.sin x| ≤
          2 * k * Real.sin x * Real.cos e + Real.sin x := by
        calc _ ≤ |Real.sin ((2*k:ℕ)*x) * Real.cos x| + |Real.cos ((2*k:ℕ)*x) * Real.sin x| := abs_add_le _ _
          _ ≤ |Real.sin ((2*k:ℕ)*x)| * 1 + 1 * |Real.sin x| := by
            rw [abs_mul, abs_mul]
            gcongr
            · exact Real.abs_cos_le_one _
            · exact Real.abs_cos_le_one _
          _ ≤ _ := by rw [abs_of_pos hs]; linarith
      refine h3.trans ?_
      have h5 : 2 * k * Real.cos e + 1 ≤ (1 - min (1/2:ℝ) ((2/3) * (1 - Real.cos e))) * N := by
        have : min (1/2:ℝ) ((2/3) * (1 - Real.cos e)) * N ≤ (2/3) * (1 - Real.cos e) * N := by gcongr
        rw [hkr] at this ⊢
        nlinarith
      calc _ = (2 * k * Real.cos e + 1) * Real.sin x := by ring
        _ ≤ (1 - min (1/2:ℝ) ((2/3) * (1 - Real.cos e))) * N * Real.sin x := by gcongr
        _ = _ := by ring

lemma cos_sum (d : ℝ) (hd : 0 < d) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (N : ℕ) (θ v : ℝ), 2 ≤ N → 0 < θ → θ ≤ Real.pi →
    d ≤ N * θ → c * N ≤ ∑ j ∈ Finset.range N, (1 - Real.cos (j * θ + v)) := by
  obtain ⟨c, hc, hc1, h⟩ := dir_ratio (d/2) (by linarith)
  refine ⟨c, hc, hc1, ?_⟩
  intro N θ v hN h0 h1 hdN
  have h2 := h N (θ/2) hN (by linarith) (by linarith) (by linarith)
  have h3 := dir_id (θ/2) v N
  have hs : 0 < Real.sin (θ/2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have e : 2 * (θ/2) = θ := by ring
  rw [e] at h3
  have h4 : Real.sin (θ/2) * ∑ j ∈ Finset.range N, Real.cos (j * θ + v) ≤ Real.sin (θ/2) * ((1-c) * N) := by
    rw [h3]
    calc _ ≤ |Real.sin (N * (θ/2)) * Real.cos ((N:ℝ) * (θ/2) - θ/2 + v)| := le_abs_self _
      _ ≤ |Real.sin (N * (θ/2))| * 1 := by
        rw [abs_mul]; gcongr; exact Real.abs_cos_le_one _
      _ ≤ _ := by linarith
  have h5 := le_of_mul_le_mul_left h4 hs
  linarith

noncomputable def RR (u w : ℝ) : ℝ := Real.log (1 + Real.sin u ^ 2 / Real.sinh w ^ 2) / 2

lemma RR_nonneg (u w : ℝ) : 0 ≤ RR u w := by
  unfold RR
  have : 0 ≤ Real.sin u ^ 2 / Real.sinh w ^ 2 := by positivity
  have := Real.log_nonneg (by linarith : 1 ≤ 1 + Real.sin u ^ 2 / Real.sinh w ^ 2)
  linarith

lemma norm_RR (u w : ℝ) (hw : 0 < w) :
    ‖1 - Complex.exp (((-(2*w) : ℝ) : ℂ) + ((2*u : ℝ) : ℂ) * Complex.I)‖ = (1 - Real.exp (-(2*w))) * Real.exp (RR u w) := by
  have hsh : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
  have h1 : 0 < 1 - Real.exp (-(2*w)) := by
    have : Real.exp (-(2*w)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
    linarith
  have h2 : Real.exp (RR u w) ^ 2 = 1 + Real.sin u ^ 2 / Real.sinh w ^ 2 := by
    rw [← Real.exp_nat_mul]
    unfold RR
    have : ((2:ℕ):ℝ) * (Real.log (1 + Real.sin u ^ 2 / Real.sinh w ^ 2) / 2) = Real.log (1 + Real.sin u ^ 2 / Real.sinh w ^ 2) := by
      push_cast; ring
    rw [this, Real.exp_log (by positivity)]
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, h2, ← Complex.normSq_eq_norm_sq, Complex.exp_add,
    ← Complex.ofReal_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have e : Real.exp (-(2*w)) = Real.exp (-w) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
  have e2 : 1 - Real.exp (-w)^2 = 2 * Real.exp (-w) * Real.sinh w := by
    rw [Real.sinh_eq]; linear_combination -e3
  rw [e] at *
  rw [e2]
  have : (2 * Real.exp (-w) * Real.sinh w) ^ 2 * (1 + Real.sin u ^ 2 / Real.sinh w ^ 2) =
      (2 * Real.exp (-w) * Real.sinh w) ^ 2 + 4 * Real.exp (-w)^2 * Real.sin u ^ 2 := by
    field_simp
    ring
  rw [this, ← e2, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [Real.sin_two_mul, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq u
  have h5 : Real.cos u ^ 2 = 1 - Real.sin u ^ 2 := by linarith
  ring_nf
  rw [show Real.cos u ^ 4 = (Real.cos u ^ 2)^2 by ring, h5]
  ring

lemma RR_le_log (u w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) : RR u w ≤ Real.log (2 / w) := by
  unfold RR
  have hsh : w ≤ Real.sinh w := Real.self_le_sinh_iff.2 hw.le
  have h1 : 1 + Real.sin u ^ 2 / Real.sinh w ^ 2 ≤ (2/w)^2 := by
    have : Real.sin u ^ 2 / Real.sinh w ^ 2 ≤ 1 / w^2 := by
      gcongr
      exact Real.sin_sq_le_one u
    have h2 : 1 ≤ 1 / w^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    have h3 : (2/w)^2 = 4 * (1/w^2) := by field_simp; norm_num
    rw [h3]; linarith
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  push_cast at h2
  linarith

lemma RR_le_ratio (u w : ℝ) (hw : 0 < w) : RR u w ≤ Real.log (1 + (u/w)^2) / 2 := by
  unfold RR
  have hsh : w ≤ Real.sinh w := Real.self_le_sinh_iff.2 hw.le
  have h0 : Real.sin u ^ 2 ≤ u ^ 2 := sq_le_sq.2 Real.abs_sin_le_abs
  have h1 : Real.sin u ^ 2 / Real.sinh w ^ 2 ≤ (u/w)^2 := by
    rw [div_pow]
    gcongr
  have := Real.log_le_log (by positivity) (by linarith : 1 + Real.sin u ^ 2 / Real.sinh w ^ 2 ≤ 1 + (u/w)^2)
  linarith

lemma sin_exp (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖Complex.sin w - (w - w^3/6)‖ ≤ ‖w‖^5 := by
  have h1 := Complex.exp_bound (x := w * Complex.I) (by simpa using hw) (n := 5) (by norm_num)
  have h2 := Complex.exp_bound (x := -w * Complex.I) (by simpa using hw) (n := 5) (by norm_num)
  have h3 : Complex.sin w - (w - w^3/6) = (Complex.I/2) * ((Complex.exp (-w * Complex.I) - ∑ m ∈ Finset.range 5, (-w * Complex.I)^m / (m.factorial : ℂ)) -
      (Complex.exp (w * Complex.I) - ∑ m ∈ Finset.range 5, (w * Complex.I)^m / (m.factorial : ℂ))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    unfold Complex.sin
    push_cast
    ring_nf
    simp only [show Complex.I^4 = 1 from Complex.I_pow_four, Complex.I_sq]
    ring
  rw [h3, norm_mul]
  have h4 : ‖Complex.I/2‖ = 1/2 := by simp
  rw [h4]
  have h5 : ‖w * Complex.I‖ = ‖w‖ := by simp
  have h6 : ‖-w * Complex.I‖ = ‖w‖ := by simp
  rw [h5] at h1
  rw [h6] at h2
  norm_num [Nat.factorial] at h1 h2
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)).trans ?_
  norm_num [Nat.factorial]
  have : 0 ≤ ‖w‖^5 := by positivity
  linarith

lemma one_sub_exp (w : ℂ) (hw : ‖w‖ ≤ 1) : ∃ e : ℂ, ‖e‖ ≤ ‖w‖^4 ∧
    1 - Complex.exp (Complex.I * w) = -Complex.I * w * Complex.exp (Complex.I * w / 2) * Complex.exp (-w^2/24 + e) := by
  by_cases h0 : w = 0
  · exact ⟨0, by simp, by simp [h0]⟩
  set x : ℂ := Complex.sin (w/2) / (w/2) - 1 with hx
  have hn : ‖w/2‖ = ‖w‖/2 := by simp
  have hw0 : 0 < ‖w‖ := norm_pos_iff.2 h0
  have h1 := sin_exp (w/2) (by rw [hn]; linarith)
  rw [hn] at h1
  have h2 : ‖x + w^2/24‖ ≤ ‖w‖^4/16 := by
    have : x + w^2/24 = (Complex.sin (w/2) - (w/2 - (w/2)^3/6)) / (w/2) := by
      rw [hx]; field_simp; ring
    rw [this, norm_div, hn, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h1
      _ = _ := by ring
  have h24 : ‖w^2/24‖ = ‖w‖^2/24 := by simp
  have hw2 : ‖w‖^4 ≤ ‖w‖^2 := pow_le_pow_of_le_one hw0.le hw (by norm_num)
  have hw3 : ‖w‖^2 ≤ 1 := pow_le_one₀ hw0.le hw
  have hw4 : 0 ≤ ‖w‖^2 := by positivity
  have h3 : ‖x‖ ≤ ‖w‖^2/4 := by
    calc ‖x‖ = ‖(x + w^2/24) - w^2/24‖ := by ring_nf
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by rw [h24]; linarith
  have h4 : ‖x‖ < 1 := by linarith
  have h5 := Complex.norm_log_one_add_sub_self_le h4
  refine ⟨Complex.log (1 + x) + w^2/24, ?_, ?_⟩
  · have e : Complex.log (1+x) + w^2/24 = (Complex.log (1+x) - x) + (x + w^2/24) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h6 : (1 - ‖x‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have h7 : ‖x‖^2 ≤ ‖w‖^4/16 := by
      calc ‖x‖^2 ≤ (‖w‖^2/4)^2 := by gcongr
        _ = _ := by ring
    have h8 : ‖x‖ ^ 2 * (1 - ‖x‖)⁻¹ / 2 ≤ (‖w‖^4/16) * 2 / 2 := by gcongr
    have : 0 ≤ ‖w‖^4 := by positivity
    linarith
  · have h1x : 1 + x ≠ 0 := by
      intro h
      have : x = -1 := by linear_combination h
      rw [this] at h4; simp at h4
    have : -w^2/24 + (Complex.log (1 + x) + w^2/24) = Complex.log (1+x) := by ring
    rw [this, Complex.exp_log h1x]
    have h9 : 1 + x = Complex.sin (w/2) / (w/2) := by rw [hx]; ring
    rw [h9]
    have e1 : Complex.exp (Complex.I * w) = Complex.exp (Complex.I * w/2) * Complex.exp (Complex.I * w/2) := by
      rw [← Complex.exp_add]; ring_nf
    have e2 : Complex.exp (Complex.I * w/2) * Complex.exp (-(w/2) * Complex.I) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    have e3 : Complex.exp (w/2 * Complex.I) = Complex.exp (Complex.I * w/2) := by ring_nf
    unfold Complex.sin
    rw [e3, e1]
    generalize Complex.exp (Complex.I * w/2) = E at *
    generalize Complex.exp (-(w/2) * Complex.I) = E' at *
    have : -Complex.I * w * E * ((E' - E) * Complex.I / 2 / (w/2)) = -(Complex.I * Complex.I) * (E * E' - E * E) := by
      field_simp
    rw [this, Complex.I_mul_I, e2]; ring

lemma contour (W : ℂ → ℂ) (hd : Differentiable ℂ W) (hper : ∀ z, W (z + 2 * Real.pi) = W z) (a H J K : ℝ)
    (ha : 0 < a) (hapi : a < Real.pi) (hH : 0 < H)
    (hJ : ∫ x in a..(2*Real.pi - a), ‖W (x + H * Complex.I)‖ ≤ J)
    (hK1 : ∀ y ∈ Set.Icc 0 H, ‖W (a + y * Complex.I)‖ ≤ K) (hK2 : ∀ y ∈ Set.Icc 0 H, ‖W (-a + y * Complex.I)‖ ≤ K) :
    ‖(∫ x in (-Real.pi)..Real.pi, W x) - ∫ x in (-a)..a, W x‖ ≤ J + 2 * (H * K) := by
  have hc : Continuous fun x : ℝ => W x := hd.continuous.comp Complex.continuous_ofReal
  have hi : ∀ p q : ℝ, IntervalIntegrable (fun x : ℝ => W x) MeasureTheory.volume p q := fun p q => hc.intervalIntegrable p q
  have hP : Function.Periodic (fun x : ℝ => W x) (2 * Real.pi) := by
    intro x; have := hper x; push_cast; exact this
  have h1 : (∫ x in (-Real.pi)..Real.pi, W x) = ∫ x in (-a)..(2*Real.pi - a), W x := by
    have := hP.intervalIntegral_add_eq (-Real.pi) (-a)
    have e1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have e2 : -a + 2 * Real.pi = 2*Real.pi - a := by ring
    rwa [e1, e2] at this
  rw [h1, ← intervalIntegral.integral_add_adjacent_intervals (hi (-a) a) (hi a _), add_sub_cancel_left]
  have h2 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn W (a:ℂ) ((2*Real.pi - a : ℝ) + H * Complex.I) hd.differentiableOn
  simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add, Complex.ofReal_zero] at h2
  have h3 : ‖∫ y in (0:ℝ)..H, W (((2*Real.pi - a : ℝ):ℂ) + y * Complex.I)‖ ≤ K * |H - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [Set.uIoc_of_le hH.le] at hy
    have := hK2 y ⟨hy.1.le, hy.2⟩
    rw [← hper] at this
    have e : (((2*Real.pi - a : ℝ):ℂ) + y * Complex.I) = -(a:ℂ) + y * Complex.I + 2 * Real.pi := by push_cast; ring
    rw [e]; exact this
  have h4 : ‖∫ y in (0:ℝ)..H, W ((a:ℂ) + y * Complex.I)‖ ≤ K * |H - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [Set.uIoc_of_le hH.le] at hy
    exact hK1 y ⟨hy.1.le, hy.2⟩
  have h5 : ‖∫ x in a..(2*Real.pi - a), W (x + H * Complex.I)‖ ≤ J :=
    (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans hJ
  rw [sub_zero, abs_of_pos hH] at h3 h4
  have h6 : (∫ x in a..(2*Real.pi - a), W x) = (∫ x in a..(2*Real.pi - a), W (x + H * Complex.I)) -
      Complex.I • (∫ y in (0:ℝ)..H, W (((2*Real.pi - a : ℝ):ℂ) + y * Complex.I)) + Complex.I • ∫ y in (0:ℝ)..H, W ((a:ℂ) + y * Complex.I) := by
    linear_combination h2
  rw [h6]
  refine (norm_add_le _ _).trans ?_
  have h7 := norm_sub_le (∫ x in a..(2*Real.pi - a), W (x + H * Complex.I)) (Complex.I • (∫ y in (0:ℝ)..H, W (((2*Real.pi - a : ℝ):ℂ) + y * Complex.I)))
  rw [norm_smul, Complex.norm_I, one_mul] at h7 ⊢
  linarith

lemma gauss_int (b : ℝ) (hb : 0 < b) (t : ℝ) : ∫ x : ℝ, Complex.exp (-(b:ℂ) * x^2) * Complex.exp (-Complex.I * t * x) =
    ((Real.sqrt (Real.pi / b) * Real.exp (-t^2/(4*b)) : ℝ) : ℂ) := by
  have h := fourierIntegral_gaussian (b := (b:ℂ)) (by simpa using hb) (-(t:ℂ))
  have e : (fun x : ℝ => Complex.exp (-(b:ℂ) * x^2) * Complex.exp (-Complex.I * t * x)) =
      fun x : ℝ => Complex.exp (Complex.I * (-(t:ℂ)) * x) * Complex.exp (-(b:ℂ) * x^2) := by
    ext x; rw [mul_comm]; congr 2; ring
  rw [e, h]
  push_cast
  congr 1
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  · congr 1; ring

lemma gauss_tail (b a : ℝ) (hb : 0 < b) (ha : 0 < a) (t : ℝ) :
    ‖(∫ x : ℝ, Complex.exp (-(b:ℂ) * x^2) * Complex.exp (-Complex.I * t * x)) -
      ∫ x in (-a)..a, Complex.exp (-(b:ℂ) * x^2) * Complex.exp (-Complex.I * t * x)‖ ≤ 2/(b*a^2) * Real.sqrt (Real.pi / (b/2)) := by
  set F : ℝ → ℂ := fun x => Complex.exp (-(b:ℂ) * x^2) * Complex.exp (-Complex.I * t * x) with hF
  have hn : ∀ x, ‖F x‖ = Real.exp (-b * x^2) := by
    intro x
    rw [hF]; dsimp only
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    have e1 : (-(b:ℂ) * x^2).re = -b*x^2 := by
      have : (-(b:ℂ) * x^2) = ((-b*x^2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    have e2 : (-Complex.I * t * x).re = 0 := by simp
    rw [e1, e2]; simp
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hint : MeasureTheory.Integrable F := by
    rw [← MeasureTheory.integrable_norm_iff hFc.aestronglyMeasurable]
    simp only [hn]
    exact integrable_exp_neg_mul_sq hb
  rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_add_compl (s := Set.Ioc (-a) a) measurableSet_Ioc hint, add_sub_cancel_left]
  have hg : MeasureTheory.Integrable (fun x : ℝ => 2/(b*a^2) * Real.exp (-(b/2) * x^2)) :=
    (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  calc _ ≤ ∫ x in (Set.Ioc (-a) a)ᶜ, ‖F x‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ x in (Set.Ioc (-a) a)ᶜ, 2/(b*a^2) * Real.exp (-(b/2) * x^2) := by
      apply MeasureTheory.setIntegral_mono_on hint.norm.integrableOn hg.integrableOn measurableSet_Ioc.compl
      intro x hx
      rw [hn]
      have hx2 : a^2 ≤ x^2 := by
        rw [Set.mem_compl_iff, Set.mem_Ioc, not_and_or] at hx
        rcases hx with h | h
        · nlinarith
        · nlinarith
      have h1 : b/2*x^2 + 1 ≤ Real.exp (b/2*x^2) := Real.add_one_le_exp _
      have h2 : Real.exp (-b*x^2) = Real.exp (-(b/2)*x^2) * Real.exp (-(b/2)*x^2) := by rw [← Real.exp_add]; congr 1; ring
      have h3 : Real.exp (-(b/2)*x^2) * Real.exp (b/2*x^2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
      have h4 : Real.exp (-(b/2)*x^2) ≤ 2/(b*a^2) := by
        rw [le_div_iff₀ (by positivity)]
        have hp := Real.exp_pos (-(b/2)*x^2)
        have : b/2*a^2 ≤ Real.exp (b/2*x^2) := by nlinarith
        nlinarith
      rw [h2]
      gcongr
    _ ≤ ∫ x : ℝ, 2/(b*a^2) * Real.exp (-(b/2) * x^2) := by
      apply MeasureTheory.setIntegral_le_integral hg
      exact Filter.Eventually.of_forall fun x => by positivity
    _ = _ := by rw [MeasureTheory.integral_const_mul, integral_gaussian]

lemma quart_int (B c a : ℝ) (hB : 0 ≤ B) (hc : 0 < c) (ha : 0 < a) :
    ∫ x in (-a)..a, B * x^4 * Real.exp (-c * x^2) ≤ B * (8/c^2) * Real.sqrt (Real.pi / (c/2)) := by
  have hg : MeasureTheory.Integrable (fun x : ℝ => B * (8/c^2) * Real.exp (-(c/2) * x^2)) :=
    (integrable_exp_neg_mul_sq (by linarith)).const_mul _
  rw [intervalIntegral.integral_of_le (by linarith)]
  calc _ ≤ ∫ x in Set.Ioc (-a) a, B * (8/c^2) * Real.exp (-(c/2) * x^2) := by
        apply MeasureTheory.setIntegral_mono_on _ hg.integrableOn measurableSet_Ioc
        · intro x _
          have h1 := Real.quadratic_le_exp_of_nonneg (x := c/2*x^2) (by positivity)
          have h2 : Real.exp (-c*x^2) = Real.exp (-(c/2)*x^2) * Real.exp (-(c/2)*x^2) := by rw [← Real.exp_add]; congr 1; ring
          have h3 : Real.exp (-(c/2)*x^2) * Real.exp (c/2*x^2) = 1 := by rw [← Real.exp_add]; ring_nf; simp
          have h4 : x^4 * Real.exp (-(c/2)*x^2) ≤ 8/c^2 := by
            rw [le_div_iff₀ (by positivity)]
            have hp := Real.exp_pos (-(c/2)*x^2)
            have : c^2*x^4 ≤ 8 * Real.exp (c/2*x^2) := by
              have : 0 ≤ c/2*x^2 := by positivity
              nlinarith
            nlinarith
          rw [h2]
          calc _ = B * (x^4 * Real.exp (-(c/2)*x^2)) * Real.exp (-(c/2)*x^2) := by ring
            _ ≤ _ := by gcongr
        · exact (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioc_subset_Icc_self
    _ ≤ ∫ x : ℝ, B * (8/c^2) * Real.exp (-(c/2) * x^2) := by
      apply MeasureTheory.setIntegral_le_integral hg
      exact Filter.Eventually.of_forall fun x => by positivity
    _ = _ := by rw [MeasureTheory.integral_const_mul, integral_gaussian]

lemma master_t (Φ : ℂ → ℂ) (hd : Differentiable ℂ Φ) (t : ℝ) (ht : t ≤ 0)
    (hper : ∀ z : ℂ, Φ (z + 2 * Real.pi) * Complex.exp (-Complex.I * t * (z + 2 * Real.pi)) = Φ z * Complex.exp (-Complex.I * t * z))
    (b c a H J K B : ℝ) (hb : 0 < b) (hc : 0 < c) (ha : 0 < a) (hapi : a < Real.pi) (hH : 0 < H) (hB : 0 ≤ B)
    (hJ : ∫ x in a..(2*Real.pi - a), ‖Φ (x + H * Complex.I)‖ ≤ J)
    (hK1 : ∀ y ∈ Set.Icc 0 H, ‖Φ (a + y * Complex.I)‖ ≤ K) (hK2 : ∀ y ∈ Set.Icc 0 H, ‖Φ (-a + y * Complex.I)‖ ≤ K)
    (hS : ∀ x : ℝ, |x| ≤ a → ‖Φ x - Complex.exp (-(b:ℂ) * x^2)‖ ≤ B * x^4 * Real.exp (-c * x^2)) :
    ‖(∫ x in (-Real.pi)..Real.pi, Φ x * Complex.exp (-Complex.I * t * x)) - ((Real.sqrt (Real.pi / b) * Real.exp (-t^2/(4*b)) : ℝ) : ℂ)‖ ≤
      J + 2 * (H * K) + B * (8/c^2) * Real.sqrt (Real.pi / (c/2)) + 2/(b*a^2) * Real.sqrt (Real.pi / (b/2)) := by
  have hE : ∀ x y : ℝ, 0 ≤ y → ‖Complex.exp (-Complex.I * t * (x + y * Complex.I))‖ ≤ 1 := by
    intro x y hy
    rw [Complex.norm_exp]
    have : (-Complex.I * t * (x + y * Complex.I)).re = t * y := by simp
    rw [this, Real.exp_le_one_iff]
    nlinarith
  have hW : Differentiable ℂ fun z => Φ z * Complex.exp (-Complex.I * t * z) := hd.mul (by fun_prop)
  have hb1 : ∀ x y : ℝ, 0 ≤ y → ‖Φ (x + y * Complex.I) * Complex.exp (-Complex.I * t * (x + y * Complex.I))‖ ≤ ‖Φ (x + y * Complex.I)‖ := by
    intro x y hy
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hE x y hy)
  have hΦc : Continuous Φ := hd.continuous
  have h1 := contour (fun z => Φ z * Complex.exp (-Complex.I * t * z)) hW hper a H J K ha hapi hH
    ((intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x _ => hb1 x H hH.le)).trans hJ)
    (fun y hy => (hb1 a y hy.1).trans (hK1 y hy))
    (fun y hy => by have := hb1 (-a) y hy.1; push_cast at this; exact this.trans (hK2 y hy))
  have h2 := gauss_tail b a hb ha t
  rw [gauss_int b hb t] at h2
  have h3 : ‖(∫ x in (-a)..a, Φ x * Complex.exp (-Complex.I * t * x)) - ∫ x in (-a)..a, Complex.exp (-(b:ℂ) * x^2) * Complex.exp (-Complex.I * t * x)‖ ≤
      B * (8/c^2) * Real.sqrt (Real.pi / (c/2)) := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    refine le_trans ?_ (quart_int B c a hB hc ha)
    refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans ?_
    apply intervalIntegral.integral_mono_on (by linarith) (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    rw [← sub_mul, norm_mul]
    have := hE x 0 le_rfl
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at this
    exact (mul_le_of_le_one_right (norm_nonneg _) this).trans (hS x (abs_le.2 hx))
  generalize (∫ x in (-Real.pi)..Real.pi, Φ x * Complex.exp (-Complex.I * t * x)) = I1 at *
  generalize (∫ x in (-a)..a, Φ x * Complex.exp (-Complex.I * t * x)) = I2 at *
  generalize (∫ x in (-a)..a, Complex.exp (-(b:ℂ) * x^2) * Complex.exp (-Complex.I * t * x)) = I3 at *
  generalize ((Real.sqrt (Real.pi / b) * Real.exp (-t^2/(4*b)) : ℝ) : ℂ) = I4 at *
  have : I1 - I4 = (I1 - I2) + (I2 - I3) - (I4 - I3) := by ring
  rw [this]
  have h4 := norm_sub_le ((I1 - I2) + (I2 - I3)) (I4 - I3)
  have h5 := norm_add_le (I1 - I2) (I2 - I3)
  linarith

structure SD (s : Finset (ℕ × ℕ)) (l : ℕ) (lam cn : ℕ → ℕ) : Prop where
  shp : Shp l lam s
  anti : ∀ i j, i ≤ j → j < l → lam j ≤ lam i
  col : ∀ i j, (i, j) ∈ s ↔ i < cn j
  canti : ∀ i j, i ≤ j → cn j ≤ cn i
  zero : (0, 0) ∈ s
  long : cn 0 ≤ lam 0

lemma longest_eq {s : Finset (ℕ × ℕ)} {l : ℕ} {lam cn : ℕ → ℕ} (h : Shp l lam s)
    (hl : ∀ i j, i ≤ j → j < l → lam j ≤ lam i) (hc : ∀ i j, (i, j) ∈ s ↔ i < cn j) (hca : ∀ i j, i ≤ j → cn j ≤ cn i)
    (h0 : (0, 0) ∈ s) : longest s = max (lam 0) (cn 0) := by
  have hr : ∀ i, i < l → (s.filter fun q => q.1 = i).card = lam i := by
    intro i hi
    have : (s.filter fun a => a.1 = i) = (Finset.range (lam i)).image (fun j => (i, j)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, h a b, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨h1, h2⟩, rfl⟩; exact ⟨b, h2, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨⟨hi, hj⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Finset.card_range]
  have hcc : ∀ j, (s.filter fun q => q.2 = j).card = cn j := by
    intro j
    have : (s.filter fun a => a.2 = j) = (Finset.range (cn j)).image (fun i => (i, j)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, hc a b, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨a, h1, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hj, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1), Finset.card_range]
  unfold longest
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨a, b⟩ hab
    have h1 := ((h a b).1 hab).1
    dsimp only
    rw [hr a h1, hcc b]
    exact max_le_max (hl 0 a (Nat.zero_le _) h1) (hca 0 b (Nat.zero_le _))
  · have := Finset.le_sup (f := fun p : ℕ × ℕ => max (s.filter fun q => q.1 = p.1).card (s.filter fun q => q.2 = p.2).card) h0
    dsimp only at this
    rwa [hr 0 ((h 0 0).1 h0).1, hcc 0] at this

lemma exists_SD (s : Finset (ℕ × ℕ)) (hs : straight s) (hne : s.Nonempty) : ∃ (s' : Finset (ℕ × ℕ)) (l : ℕ) (lam cn : ℕ → ℕ),
    SD s' l lam cn ∧ s'.card = s.card ∧ longest s = lam 0 ∧
      ∀ z : ℂ, ∏ p ∈ s', (1 - z ^ hk s' p) = ∏ p ∈ s, (1 - z ^ hk s p) := by
  obtain ⟨p, hp⟩ := hne
  have h0 : (0, 0) ∈ s := hs p hp _ (Prod.mk_le_mk.2 ⟨Nat.zero_le _, Nat.zero_le _⟩)
  obtain ⟨l, lam, cn, h, hl, hc, hca⟩ := shape_data s hs
  have hlong := longest_eq h hl hc hca h0
  rcases le_total (cn 0) (lam 0) with hle | hle
  · exact ⟨s, l, lam, cn, ⟨h, hl, hc, hca, h0, hle⟩, rfl, by rw [hlong, max_eq_left hle], fun z => rfl⟩
  · have hmem : ∀ a b, (a, b) ∈ s.image Prod.swap ↔ (b, a) ∈ s := by
      intro a b
      simp only [Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨x, y, h1, rfl, rfl⟩; exact h1
      · intro h; exact ⟨b, a, h, rfl, rfl⟩
    have hs' : straight (s.image Prod.swap) := by
      rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
      rw [hmem] at hab ⊢
      exact hs _ hab _ (Prod.mk_le_mk.2 (Prod.mk_le_mk.1 hcd).symm)
    obtain ⟨l', lam', cn', h', hl', hc', hca'⟩ := shape_data _ hs'
    have h0' : (0, 0) ∈ s.image Prod.swap := (hmem 0 0).2 h0
    have e1 : cn' 0 = lam 0 := by
      have hA : ∀ i, i < cn' 0 ↔ i < lam 0 := by
        intro i; rw [← hc', hmem, h]; have := ((h 0 0).1 h0).1; tauto
      have h1 := hA (cn' 0); have h2 := hA (lam 0); omega
    have e2 : lam' 0 = cn 0 := by
      have hA : ∀ i, i < lam' 0 ↔ i < cn 0 := by
        intro i; rw [← hc, ← hmem, h']; have := ((h' 0 0).1 h0').1; tauto
      have h1 := hA (lam' 0); have h2 := hA (cn 0); omega
    refine ⟨s.image Prod.swap, l', lam', cn', ⟨h', hl', hc', hca', h0', by omega⟩,
      Finset.card_image_of_injective _ Prod.swap_injective, by rw [hlong, max_eq_right hle, e2], ?_⟩
    intro z
    rw [Finset.prod_image (fun a _ b _ hab => Prod.swap_injective hab)]
    apply Finset.prod_congr rfl
    rintro ⟨a, b⟩ hab
    congr 2
    unfold hk
    congr 1
    rw [← Finset.card_image_of_injective _ Prod.swap_injective]
    congr 1
    ext ⟨c, d⟩
    simp only [Finset.mem_image, Finset.mem_filter, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨x, y, ⟨⟨x', y', h1, rfl, rfl⟩, h2⟩, rfl, rfl⟩; exact ⟨h1, h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨d, c, ⟨⟨c, d, h1, rfl, rfl⟩, h2.symm⟩, rfl, rfl⟩

def SS (s : Finset (ℕ × ℕ)) (L : ℕ) : Finset ℕ := (Finset.range s.card).image (· + 1) \ (Finset.range L).image (fun j => hk s (0, j))
def nu (s : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) := s.filter fun p => p.1 ≠ 0

lemma SD.mem0 {s l lam cn} (h : SD s l lam cn) (j : ℕ) : (0, j) ∈ s ↔ j < lam 0 := by
  rw [h.shp]; have := ((h.shp 0 0).1 h.zero).1; tauto

lemma SD.hk0 {s l lam cn} (h : SD s l lam cn) {j : ℕ} (hj : j < lam 0) :
    hk s (0, j) = (lam 0 - j) + (cn j - 1) ∧ 1 ≤ cn j := by
  have hm := (h.mem0 j).2 hj
  have h1 := (h.col 0 j).1 hm
  rw [hk_eq h.shp h.col hm]; omega

lemma SD.colcard {s l lam cn} (h : SD s l lam cn) : s.card = ∑ j ∈ Finset.range (lam 0), cn j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.range (lam 0))]
  · apply Finset.sum_congr rfl
    intro i hi
    have : (s.filter fun a => a.2 = i) = (Finset.range (cn i)).image (fun j => (j, i)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, h.col a b, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, rfl⟩; exact ⟨a, h1, rfl, rfl⟩
      · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨hj, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).1), Finset.card_range]
  · rintro ⟨a, b⟩ hab
    have h1 := (h.col a b).1 hab
    have h2 := (h.col 0 b).2 (by omega)
    simpa using (h.mem0 b).1 h2

lemma SD.legsum {s l lam cn} (h : SD s l lam cn) : s.card = lam 0 + ∑ j ∈ Finset.range (lam 0), (cn j - 1) := by
  rw [h.colcard]
  have : ∑ j ∈ Finset.range (lam 0), cn j = ∑ j ∈ Finset.range (lam 0), (1 + (cn j - 1)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have := (h.hk0 (Finset.mem_range.1 hj)).2
    omega
  rw [this, Finset.sum_add_distrib]; simp

lemma SD.hkinj {s l lam cn} (h : SD s l lam cn) : Set.InjOn (fun j => hk s (0, j)) (Finset.range (lam 0)) := by
  intro a ha b hb hab
  have ha := Finset.mem_range.1 ha
  have hb := Finset.mem_range.1 hb
  dsimp only at hab
  have h1 := h.hk0 ha
  have h2 := h.hk0 hb
  rcases le_total a b with h3 | h3
  · have := h.canti _ _ h3; omega
  · have := h.canti _ _ h3; omega

lemma SD.hkle {s l lam cn} (h : SD s l lam cn) {j : ℕ} (hj : j < lam 0) : hk s (0, j) ≤ s.card := by
  have h1 := h.hk0 hj
  have h2 := h.legsum
  have h3 := Finset.single_le_sum (f := fun j => cn j - 1) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hj)
  omega

lemma SD.sub {s l lam cn} (h : SD s l lam cn) :
    (Finset.range (lam 0)).image (fun j => hk s (0, j)) ⊆ (Finset.range s.card).image (· + 1) := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  have h1 := h.hkle (Finset.mem_range.1 hj)
  have h2 := h.hk0 (Finset.mem_range.1 hj)
  have := Finset.mem_range.1 hj
  exact Finset.mem_image.2 ⟨hk s (0, j) - 1, Finset.mem_range.2 (by omega), by omega⟩

lemma SD.cardS {s l lam cn} (h : SD s l lam cn) : (SS s (lam 0)).card = s.card - lam 0 := by
  unfold SS
  rw [Finset.card_sdiff_of_subset h.sub, Finset.card_image_of_injOn h.hkinj,
    Finset.card_image_of_injective _ (add_left_injective 1), Finset.card_range, Finset.card_range]

lemma SD.row0 {s l lam cn} (h : SD s l lam cn) : s.filter (fun p => ¬ p.1 ≠ 0) = (Finset.range (lam 0)).image (fun j => (0, j)) := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_range, Prod.mk.injEq, not_not]
  constructor
  · rintro ⟨h1, rfl⟩; exact ⟨b, (h.mem0 b).1 h1, rfl, rfl⟩
  · rintro ⟨j, hj, rfl, rfl⟩; exact ⟨(h.mem0 _).2 hj, rfl⟩

lemma SD.cardnu {s l lam cn} (h : SD s l lam cn) : (nu s).card = s.card - lam 0 := by
  have h1 := Finset.card_filter_add_card_filter_not (s := s) (fun p => p.1 ≠ 0)
  rw [h.row0, Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Finset.card_range] at h1
  unfold nu; omega

lemma SD.sumS {s l lam cn} (h : SD s l lam cn) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range s.card, f (j+1) - ∑ p ∈ s, f (hk s p) = ∑ j ∈ SS s (lam 0), f j - ∑ p ∈ nu s, f (hk s p) := by
  have h1 := Finset.sum_sdiff (f := f) h.sub
  rw [Finset.sum_image h.hkinj, Finset.sum_image (fun a _ b _ hab => add_left_injective 1 hab)] at h1
  have h2 := Finset.sum_filter_add_sum_filter_not s (fun p => p.1 ≠ 0) (fun p => f (hk s p))
  rw [h.row0, Finset.sum_image (fun a _ b _ hab => (Prod.mk.inj hab).2)] at h2
  unfold SS nu
  linarith

lemma SD.prodS {s l lam cn} (h : SD s l lam cn) (f : ℕ → ℂ) :
    (∏ j ∈ Finset.range s.card, f (j+1)) * ∏ p ∈ nu s, f (hk s p) = (∏ j ∈ SS s (lam 0), f j) * ∏ p ∈ s, f (hk s p) := by
  have h1 := Finset.prod_sdiff (f := f) h.sub
  rw [Finset.prod_image h.hkinj, Finset.prod_image (fun a _ b _ hab => add_left_injective 1 hab)] at h1
  have h2 := Finset.prod_filter_mul_prod_filter_not s (fun p => p.1 ≠ 0) (fun p => f (hk s p))
  rw [h.row0, Finset.prod_image (fun a _ b _ hab => (Prod.mk.inj hab).2)] at h2
  unfold SS nu
  rw [← h1, ← h2]; ring

lemma SD.Sle {s l lam cn} (_h : SD s l lam cn) {j : ℕ} (hj : j ∈ SS s (lam 0)) : 1 ≤ j ∧ j ≤ s.card := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_sdiff.1 hj).1
  have := Finset.mem_range.1 hi
  omega

lemma hk_pos (s : Finset (ℕ × ℕ)) (p : ℕ × ℕ) : 1 ≤ hk s p := by unfold hk; omega

lemma hk_le_two {s l lam cn} (h : SD s l lam cn) {p : ℕ × ℕ} (hp : p ∈ s) : hk s p ≤ 2 * lam 0 ∧ hk s p ≤ lam p.1 + cn p.2 := by
  obtain ⟨i, j⟩ := p
  have h1 := (h.shp i j).1 hp
  have h2 := (h.col i j).1 hp
  rw [hk_eq h.shp h.col hp]
  have h3 := h.anti 0 i (Nat.zero_le _) h1.1
  have h4 := h.canti 0 j (Nat.zero_le _)
  have h5 := h.long
  dsimp only
  omega

noncomputable def rk (A : Finset (ℕ ×ₗ ℕ)) (p : ℕ ×ₗ ℕ) : ℕ := (A.filter fun q => p ≤ q).card

lemma rk_sum (A : Finset (ℕ ×ₗ ℕ)) : ∑ p ∈ A, (rk A p)^2 = ∑ j ∈ Finset.range A.card, (j+1)^2 := by
  induction A using Finset.induction_on_min with
  | empty => simp
  | insert a A ha ih =>
    have hna : a ∉ A := fun h => lt_irrefl _ (ha a h)
    rw [Finset.sum_insert hna, Finset.card_insert_of_notMem hna, Finset.sum_range_succ, ← ih, add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro p hp
      unfold rk
      rw [Finset.filter_insert, if_neg (not_le.2 (ha p hp))]
    · unfold rk
      rw [Finset.filter_true_of_mem, Finset.card_insert_of_notMem hna]
      intro q hq
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact le_rfl
      · exact (ha q hq).le

lemma nu_hk (s : Finset (ℕ × ℕ)) {p : ℕ × ℕ} (hp : p ∈ nu s) : hk s p ≤ rk ((nu s).map toLex.toEmbedding) (toLex p) := by
  unfold hk rk
  have hp' := Finset.mem_filter.1 hp
  rw [← Finset.card_insert_of_notMem (a := p) (by simp)]
  apply Finset.card_le_card_of_injOn toLex
  · intro q hq
    have hq := Finset.mem_insert.1 (Finset.mem_coe.1 hq)
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_map, Equiv.coe_toEmbedding]
    rcases hq with rfl | hq
    · exact ⟨⟨q, hp, rfl⟩, le_rfl⟩
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hq
      refine ⟨⟨q, Finset.mem_filter.2 ⟨h1, ?_⟩, rfl⟩, ?_⟩
      · have := hp'.2
        omega
      · rw [Prod.Lex.toLex_le_toLex]
        omega
  · intro a _ b _ hab; exact toLex.injective hab

lemma nu_sq (s : Finset (ℕ × ℕ)) : ∑ p ∈ nu s, (hk s p)^2 ≤ ∑ j ∈ Finset.range (nu s).card, (j+1)^2 := by
  have := rk_sum ((nu s).map toLex.toEmbedding)
  rw [Finset.card_map, Finset.sum_map] at this
  rw [← this]
  apply Finset.sum_le_sum
  intro p hp
  exact Nat.pow_le_pow_left (nu_hk s hp) 2

lemma nu_le (s : Finset (ℕ × ℕ)) {p : ℕ × ℕ} (hp : p ∈ nu s) : hk s p ≤ (nu s).card := by
  refine (nu_hk s hp).trans ?_
  unfold rk
  exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_map])

lemma sq_sum (n : ℕ) : ∑ j ∈ Finset.range n, ((j:ℝ)+1)^2 = (n:ℝ)*(n+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

noncomputable def Dl (s : Finset (ℕ × ℕ)) (L : ℕ) : ℝ := ∑ j ∈ SS s L, (j:ℝ)^2 - ∑ p ∈ nu s, (hk s p : ℝ)^2

lemma Dl_upper {s l lam cn} (h : SD s l lam cn) : Dl s (lam 0) ≤ ((s.card - lam 0 : ℕ):ℝ) * (s.card:ℝ)^2 := by
  unfold Dl
  have h1 : ∑ j ∈ SS s (lam 0), (j:ℝ)^2 ≤ (SS s (lam 0)).card • (s.card:ℝ)^2 := by
    apply Finset.sum_le_card_nsmul
    intro j hj
    have := (h.Sle hj).2
    gcongr
  rw [h.cardS, nsmul_eq_mul] at h1
  have h2 : 0 ≤ ∑ p ∈ nu s, (hk s p : ℝ)^2 := Finset.sum_nonneg fun _ _ => by positivity
  linarith

lemma Dl_lower {s l lam cn} (h : SD s l lam cn) (hn : 16 ≤ s.card) :
    ((s.card - lam 0 : ℕ):ℝ) * (s.card:ℝ)^2 / 12 ≤ Dl s (lam 0) := by
  have hn' : (16:ℝ) ≤ s.card := by exact_mod_cast hn
  have hle : lam 0 ≤ s.card := by have := h.legsum; omega
  have hD := h.sumS (fun j => (j:ℝ)^2)
  have hsq := sq_sum s.card
  push_cast at hD
  rw [hsq] at hD
  have hm : ((s.card - lam 0 : ℕ):ℝ) = s.card - lam 0 := by push_cast [hle]; ring
  unfold Dl
  by_cases hc : 4 * lam 0 ≤ s.card
  · have hc' : 4 * (lam 0:ℝ) ≤ s.card := by exact_mod_cast hc
    have h1 : ∑ p ∈ s, (hk s p : ℝ)^2 ≤ s.card • (2*(lam 0:ℝ))^2 := by
      apply Finset.sum_le_card_nsmul
      intro p hp
      have : (hk s p : ℝ) ≤ 2 * lam 0 := by exact_mod_cast (hk_le_two h hp).1
      gcongr
    rw [nsmul_eq_mul] at h1
    have h2 : (2*(lam 0:ℝ))^2 ≤ (s.card/2:ℝ)^2 := by gcongr; linarith
    have h3 : (s.card:ℝ) * (2*(lam 0:ℝ))^2 ≤ s.card * (s.card/2:ℝ)^2 := by gcongr
    rw [← hD, hm]
    have h4 : 0 ≤ (lam 0:ℝ) * (s.card:ℝ)^2 := by positivity
    nlinarith
  · have hc' : (s.card:ℝ) ≤ 4 * (lam 0:ℝ) := by exact_mod_cast (not_le.1 hc).le
    have hnu : ∑ p ∈ nu s, (hk s p : ℝ)^2 ≤ ∑ j ∈ Finset.range (s.card - lam 0), ((j:ℝ)+1)^2 := by
      have := nu_sq s
      rw [h.cardnu] at this
      exact_mod_cast this
    rw [sq_sum, hm] at hnu
    have h1 := Finset.sum_sdiff (f := fun j : ℕ => (j:ℝ)^2) h.sub
    rw [Finset.sum_image h.hkinj, Finset.sum_image (fun a _ b _ hab => add_left_injective 1 hab)] at h1
    push_cast at h1
    rw [hsq] at h1
    have h2 : ∑ j ∈ Finset.range (lam 0), (hk s (0, j) : ℝ)^2 ≤ ∑ j ∈ Finset.range (lam 0), ((((lam 0 - 1 - j : ℕ):ℝ)+1)^2 + 2 * s.card * ((cn j - 1 : ℕ):ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj := Finset.mem_range.1 hj
      have h3 := h.hkle hj
      have h4 := (h.hk0 hj).1
      have h5 : hk s (0, j) = (lam 0 - 1 - j) + 1 + (cn j - 1) := by omega
      have h6 : ((lam 0 - 1 - j : ℕ):ℝ) + 1 + ((cn j - 1 : ℕ):ℝ) ≤ s.card := by exact_mod_cast h5 ▸ h3
      have h7 : (hk s (0, j):ℝ) = ((lam 0 - 1 - j : ℕ):ℝ) + 1 + ((cn j - 1 : ℕ):ℝ) := by exact_mod_cast h5
      rw [h7]
      have h8 : (0:ℝ) ≤ ((cn j - 1 : ℕ):ℝ) := Nat.cast_nonneg _
      have h9 : (0:ℝ) ≤ ((lam 0 - 1 - j : ℕ):ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_range_reflect (fun j => ((j:ℝ)+1)^2) (lam 0), sq_sum, ← Finset.mul_sum] at h2
    have h3 : ∑ j ∈ Finset.range (lam 0), ((cn j - 1 : ℕ):ℝ) = s.card - lam 0 := by
      have := h.legsum
      have h' : (s.card:ℝ) = lam 0 + ∑ j ∈ Finset.range (lam 0), ((cn j - 1 : ℕ):ℝ) := by exact_mod_cast this
      linarith
    rw [h3] at h2
    have hS : ∑ j ∈ SS s (lam 0), (j:ℝ)^2 = ∑ x ∈ (Finset.range s.card).image (· + 1) \ (Finset.range (lam 0)).image (fun j => hk s (0, j)), (x:ℝ)^2 := rfl
    rw [hm, hS]
    have hle' : (lam 0:ℝ) ≤ s.card := by exact_mod_cast hle
    generalize (lam 0:ℝ) = L at *
    generalize (s.card:ℝ) = n at *
    obtain ⟨m, hm'⟩ : ∃ m, m = n - L := ⟨_, rfl⟩
    have hL : L = n - m := by linarith
    subst hL
    have hm0 : 0 ≤ m := by linarith
    have h5 : m * n^2/12 ≤ m*(n-m)*(n+1) - 2*n*m := by
      have h6 : n/4*(n+1) ≤ (n-m)*(n+1) := by gcongr; linarith
      have h7 : n^2/12 ≤ n/4*(n+1) - 2*n := by nlinarith
      have := mul_le_mul_of_nonneg_left (h7.trans (sub_le_sub_right h6 _)) hm0
      linarith
    nlinarith

lemma generic_dense : Dense {w : ℂ | w ≠ 0 ∧ ∀ k : ℕ, w^(k+1) ≠ 1} := by
  have hc : Set.Countable ({0} ∪ ⋃ k : ℕ, {w : ℂ | w^(k+1) = 1}) := by
    apply Set.Countable.union (Set.countable_singleton 0)
    apply Set.countable_iUnion
    intro k
    apply Set.Finite.countable
    apply Set.Finite.subset (Multiset.finite_toSet (Polynomial.nthRoots (k+1) (1:ℂ)))
    intro w hw
    exact (Polynomial.mem_nthRoots (Nat.succ_pos k)).2 hw
  have := hc.dense_compl ℝ
  convert this using 1
  ext w
  simp

noncomputable def FF (s : Diagram) (w : ℂ) : ℂ := ∑ f ∈ tabs s, w ^ major f

lemma hook_all (s : Diagram) (hs : straight s) : ∃ b : ℕ, ∀ w : ℂ,
    FF s w * ∏ p ∈ s, (1 - w ^ hk s p) = w ^ b * ∏ j ∈ Finset.range s.card, (1 - w^(j+1)) := by
  obtain ⟨b, hb⟩ := hook_formula_gen s hs
  refine ⟨b, fun w => ?_⟩
  have := Continuous.ext_on generic_dense (f := fun w => FF s w * ∏ p ∈ s, (1 - w ^ hk s p))
    (g := fun w => w ^ b * ∏ j ∈ Finset.range s.card, (1 - w^(j+1)))
    (by unfold FF; fun_prop) (by fun_prop) (by
      intro w hw
      have := hb w hw.1 hw.2
      rw [← tabs_sum] at this
      exact this)
  exact congrFun this w

lemma hook_red {s0 : Diagram} {s l lam cn} (h0 : straight s0) (h : SD s l lam cn) (hc : s.card = s0.card)
    (hp : ∀ z : ℂ, ∏ p ∈ s, (1 - z ^ hk s p) = ∏ p ∈ s0, (1 - z ^ hk s0 p)) : ∃ b : ℕ,
    (∀ w : ℂ, FF s0 w * ∏ p ∈ s, (1 - w ^ hk s p) = w ^ b * ∏ j ∈ Finset.range s.card, (1 - w^(j+1))) ∧
    ∀ w : ℂ, FF s0 w * ∏ p ∈ nu s, (1 - w ^ hk s p) = w ^ b * ∏ j ∈ SS s (lam 0), (1 - w^j) := by
  obtain ⟨b, hb⟩ := hook_all s0 h0
  have hb' : ∀ w : ℂ, FF s0 w * ∏ p ∈ s, (1 - w ^ hk s p) = w ^ b * ∏ j ∈ Finset.range s.card, (1 - w^(j+1)) := by
    intro w; rw [hp, hc]; exact hb w
  refine ⟨b, hb', fun w => ?_⟩
  have := Continuous.ext_on generic_dense (f := fun w => FF s0 w * ∏ p ∈ nu s, (1 - w ^ hk s p))
    (g := fun w => w ^ b * ∏ j ∈ SS s (lam 0), (1 - w^j))
    (by unfold FF; fun_prop) (by fun_prop) (by
      intro w hw
      have hne : ∏ p ∈ s, (1 - w ^ hk s p) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro p _
        have := hw.2 (hk s p - 1)
        rw [Nat.sub_add_cancel (hk_pos s p)] at this
        exact sub_ne_zero.2 this.symm
      apply mul_right_cancel₀ hne
      have h1 := h.prodS (fun j => 1 - w^j)
      have h2 := hb' w
      dsimp only at h1 ⊢
      linear_combination (∏ p ∈ nu s, (1 - w ^ hk s p)) * h2 + w^b * h1)
  exact congrFun this w

lemma prod_rep {ι : Type} (A : Finset ι) (g : ι → ℕ) (n : ℕ) (hg : ∀ a ∈ A, g a ≤ n) (z : ℂ) (hz : ‖z‖ * n ≤ 1) :
    ∃ E : ℂ, ‖E‖ ≤ A.card * (n:ℝ)^4 * ‖z‖^4 ∧ ∏ a ∈ A, (1 - Complex.exp (Complex.I * z) ^ g a) =
      (-Complex.I * z)^A.card * ((∏ a ∈ A, (g a:ℝ) : ℝ):ℂ) * Complex.exp (Complex.I * z * ((∑ a ∈ A, (g a:ℝ) : ℝ):ℂ) / 2) *
        Complex.exp (-((∑ a ∈ A, (g a:ℝ)^2 : ℝ):ℂ) * z^2/24 + E) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a A ha ih =>
    obtain ⟨E, hE, hA⟩ := ih (fun x hx => hg x (Finset.mem_insert_of_mem hx))
    have hga : (g a:ℝ) ≤ n := by exact_mod_cast hg a (Finset.mem_insert_self _ _)
    have hn : ‖(g a:ℂ) * z‖ ≤ n * ‖z‖ := by
      rw [norm_mul, Complex.norm_natCast]; gcongr
    obtain ⟨e, he, h1⟩ := one_sub_exp ((g a:ℂ) * z) (by linarith)
    refine ⟨E + e, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha]
      have : ‖(g a:ℂ) * z‖^4 ≤ (n * ‖z‖)^4 := by gcongr
      have h3 := norm_add_le E e
      push_cast
      rw [mul_pow] at this
      linarith
    · rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, hA]
      have e1 : Complex.exp (Complex.I * z) ^ g a = Complex.exp (Complex.I * ((g a:ℂ) * z)) := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      rw [e1, h1]
      push_cast
      have e2 : Complex.exp (Complex.I * z * ((g a:ℂ) + ∑ x ∈ A, (g x:ℂ)) / 2) = Complex.exp (Complex.I * ((g a:ℂ) * z)/2) * Complex.exp (Complex.I * z * (∑ x ∈ A, (g x:ℂ)) / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      have e3 : Complex.exp (-((g a:ℂ)^2 + ∑ x ∈ A, (g x:ℂ)^2) * z^2/24 + (E + e)) = Complex.exp (-((g a:ℂ) * z)^2/24 + e) * Complex.exp (-(∑ x ∈ A, (g x:ℂ)^2) * z^2/24 + E) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [e2, e3, pow_succ]
      ring

lemma lim0 {A : ℂ} {K τ : ℝ} (hτ : 0 < τ) (h : ∀ t : ℝ, 0 < t → t ≤ τ → ‖A‖ ≤ K * t) : A = 0 := by
  by_contra hA
  have h0 : 0 < ‖A‖ := norm_pos_iff.2 hA
  have h1 := h τ hτ le_rfl
  have hK : 0 < K := by
    by_contra hK
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hK) hτ.le
    linarith
  have h2 := h (min τ (‖A‖/(2*K))) (lt_min hτ (by positivity)) (min_le_left _ _)
  have h3 : K * min τ (‖A‖/(2*K)) ≤ K * (‖A‖/(2*K)) := by gcongr; exact min_le_right _ _
  have h4 : K * (‖A‖/(2*K)) = ‖A‖/2 := by field_simp
  linarith

lemma poly3 {A B C : ℂ} {K τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 < t → t ≤ τ → ‖A + B * t + C * t^2‖ ≤ K * t^3) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have hnt : ∀ t : ℝ, 0 < t → ‖(t:ℂ)‖ = t := fun t ht => by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
  have hA : A = 0 := by
    apply lim0 (K := K + ‖B‖ + ‖C‖) hτ
    intro t ht ht1
    have h1 := h t ht ht1
    have h2 : A = (A + B * t + C * t^2) - B * t - C * t^2 := by ring
    have h3 : ‖A‖ ≤ K*t^3 + ‖B‖*t + ‖C‖*t^2 := by
      calc ‖A‖ = ‖(A + B * t + C * t^2) - B * t - C * t^2‖ := by rw [← h2]
        _ ≤ ‖A + B * t + C * t^2‖ + ‖B*t‖ + ‖C*t^2‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ _ := by rw [norm_mul, norm_mul, norm_pow, hnt t ht]; linarith
    have h4 : t^2 ≤ t := by nlinarith
    have h5 : t^3 ≤ t := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hK
    have h7 := mul_le_mul_of_nonneg_left h4 (norm_nonneg C)
    linarith
  subst hA
  have hB : B = 0 := by
    apply lim0 (K := K + ‖C‖) hτ
    intro t ht ht1
    have h1 := h t ht ht1
    have h2 : B * t = (0 + B * t + C * t^2) - C * t^2 := by ring
    have h3 : ‖B‖ * t ≤ K*t^3 + ‖C‖*t^2 := by
      calc ‖B‖ * t = ‖B * t‖ := by rw [norm_mul, hnt t ht]
        _ = ‖(0 + B * t + C * t^2) - C * t^2‖ := by rw [← h2]
        _ ≤ ‖0 + B * t + C * t^2‖ + ‖C*t^2‖ := norm_sub_le _ _
        _ ≤ _ := by rw [norm_mul, norm_pow, hnt t ht]; linarith
    have h4 : ‖B‖ * t ≤ (K + ‖C‖) * t * t := by
      have : t^3 ≤ t^2 := by nlinarith [sq_nonneg t]
      have h6 := mul_le_mul_of_nonneg_left this hK
      nlinarith
    exact le_of_mul_le_mul_right h4 ht
  subst hB
  refine ⟨rfl, rfl, ?_⟩
  apply lim0 (K := K) hτ
  intro t ht ht1
  have h1 := h t ht ht1
  have h3 : ‖C‖ * t^2 ≤ K*t^3 := by
    calc ‖C‖ * t^2 = ‖C * t^2‖ := by rw [norm_mul, norm_pow, hnt t ht]
      _ = ‖0 + 0 * (t:ℂ) + C * t^2‖ := by congr 1; ring
      _ ≤ _ := h1
  have h4 : ‖C‖ * t^2 ≤ (K * t) * t^2 := by nlinarith
  exact le_of_mul_le_mul_right h4 (by positivity)

lemma exp_two (a : ℝ) : ∃ K τ : ℝ, 0 ≤ K ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ τ →
    ‖Complex.exp (Complex.I * a * t) - (1 + Complex.I * a * t - a^2 * t^2/2)‖ ≤ K * t^3 := by
  refine ⟨|a|^3, 1/(|a|+1), by positivity, by positivity, ?_, ?_⟩
  · rw [div_le_one (by positivity)]; linarith [abs_nonneg a]
  · intro t ht ht1
    have hn : ‖Complex.I * a * t‖ = |a| * t := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le, Real.norm_eq_abs]
    have h1 : ‖Complex.I * a * t‖ ≤ 1 := by
      rw [hn]
      rw [le_div_iff₀ (by positivity)] at ht1
      nlinarith
    have h2 := Complex.exp_bound h1 (n := 3) (by norm_num)
    have e : ∑ m ∈ Finset.range 3, (Complex.I * a * t)^m / (m.factorial : ℂ) = 1 + Complex.I * a * t - a^2 * t^2/2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
      push_cast
      ring_nf
      rw [Complex.I_sq]; ring
    rw [e, hn] at h2
    refine h2.trans ?_
    rw [mul_pow]
    norm_num [Nat.factorial]
    have : 0 ≤ |a|^3 * t^3 := by positivity
    linarith

lemma exp_two_sum {ι : Type} (A : Finset ι) (X : ι → ℝ) : ∃ K τ : ℝ, 0 ≤ K ∧ 0 < τ ∧ τ ≤ 1 ∧ ∀ t : ℝ, 0 < t → t ≤ τ →
    ‖∑ a ∈ A, Complex.exp (Complex.I * X a * t) - ((A.card:ℂ) + Complex.I * ((∑ a ∈ A, X a : ℝ):ℂ) * t - ((∑ a ∈ A, X a^2 : ℝ):ℂ) * t^2/2)‖ ≤ K * t^3 := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, 1, le_rfl, one_pos, le_rfl, by simp⟩
  | insert a A ha ih =>
    obtain ⟨K, τ, h1, h2, h3, h4⟩ := ih
    obtain ⟨K', τ', h1', h2', h3', h4'⟩ := exp_two (X a)
    refine ⟨K + K', min τ τ', by positivity, lt_min h2 h2', (min_le_left _ _).trans h3, ?_⟩
    intro t ht ht1
    have h5 := h4 t ht (ht1.trans (min_le_left _ _))
    have h6 := h4' t ht (ht1.trans (min_le_right _ _))
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine le_trans (le_of_eq ?_) ((norm_add_le _ _).trans ((add_le_add h5 h6).trans (le_of_eq (by ring))))
    congr 1
    push_cast; ring

noncomputable def Ph (s : Diagram) (z : ℂ) : ℂ := (∑ f ∈ tabs s, Complex.exp (Complex.I * ((major f : ℂ) - avg s) * z)) / (tabs s).card

set_option maxHeartbeats 1600000 in
lemma small_arc {s0 : Diagram} {s l lam cn} (h0 : straight s0) (h : SD s l lam cn) (hc : s.card = s0.card)
    (hp : ∀ z : ℂ, ∏ p ∈ s, (1 - z ^ hk s p) = ∏ p ∈ s0, (1 - z ^ hk s0 p)) :
    0 < (tabs s0).card ∧ (sd s0)^2 = Dl s (lam 0) / 12 ∧ (∀ z : ℂ, ‖z‖ * s.card ≤ 1 → ∃ E : ℂ,
      ‖E‖ ≤ 2 * ((s.card - lam 0 : ℕ):ℝ) * (s.card:ℝ)^4 * ‖z‖^4 ∧ Ph s0 z = Complex.exp (-((sd s0)^2 : ℝ) * z^2/2 + E)) ∧
      ∃ b : ℕ, (∀ w : ℂ, FF s0 w * ∏ p ∈ nu s, (1 - w ^ hk s p) = w ^ b * ∏ j ∈ SS s (lam 0), (1 - w^j)) ∧
        avg s0 = b + (∑ j ∈ SS s (lam 0), (j:ℝ) - ∑ p ∈ nu s, (hk s p : ℝ))/2 := by
  obtain ⟨b, _, hb⟩ := hook_red h0 h hc hp
  set n := s.card with hn
  set m := s.card - lam 0 with hm
  have hnpos : 0 < n := Finset.card_pos.2 ⟨_, h.zero⟩
  have hnr : (0:ℝ) < n := by exact_mod_cast hnpos
  set R : ℝ := (∏ j ∈ SS s (lam 0), (j:ℝ)) / ∏ p ∈ nu s, (hk s p : ℝ) with hR
  have hR1 : 0 < ∏ j ∈ SS s (lam 0), (j:ℝ) := Finset.prod_pos fun j hj => by exact_mod_cast (h.Sle hj).1
  have hR2 : 0 < ∏ p ∈ nu s, (hk s p : ℝ) := Finset.prod_pos fun p _ => by exact_mod_cast hk_pos s p
  have hR0 : 0 < R := div_pos hR1 hR2
  set κ : ℝ := b + (∑ j ∈ SS s (lam 0), (j:ℝ) - ∑ p ∈ nu s, (hk s p : ℝ))/2 with hκ
  have hnule : ∀ p ∈ nu s, hk s p ≤ n := fun p hp => (nu_le s hp).trans (by rw [h.cardnu]; omega)
  have rep : ∀ z : ℂ, z ≠ 0 → ‖z‖ * n ≤ 1 → ∃ E : ℂ, ‖E‖ ≤ 2 * (m:ℝ) * (n:ℝ)^4 * ‖z‖^4 ∧
      FF s0 (Complex.exp (Complex.I * z)) = R * Complex.exp (Complex.I * κ * z) * Complex.exp (-((Dl s (lam 0) : ℝ):ℂ) * z^2/24 + E) := by
    intro z hz0 hz
    obtain ⟨E1, hE1, h1⟩ := prod_rep (SS s (lam 0)) (fun j => j) n (fun j hj => (h.Sle hj).2) z hz
    obtain ⟨E2, hE2, h2⟩ := prod_rep (nu s) (fun p => hk s p) n hnule z hz
    refine ⟨E1 - E2, ?_, ?_⟩
    · rw [h.cardS] at hE1
      rw [h.cardnu] at hE2
      have := norm_sub_le E1 E2
      linarith
    · have h3 := hb (Complex.exp (Complex.I * z))
      rw [h1, h2, h.cardS, h.cardnu] at h3
      have hz1 : (-Complex.I * z)^m ≠ 0 := pow_ne_zero _ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hz0)
      have hR2' : ((∏ p ∈ nu s, (hk s p : ℝ) : ℝ):ℂ) ≠ 0 := by exact_mod_cast hR2.ne'
      have e0 : Complex.exp (Complex.I * z)^b = Complex.exp (Complex.I * z * b) := by rw [← Complex.exp_nat_mul]; congr 1; ring
      have e1 : Complex.exp (Complex.I * κ * z) * Complex.exp (-((Dl s (lam 0) : ℝ):ℂ) * z^2/24 + (E1 - E2)) *
          (Complex.exp (Complex.I * z * ((∑ p ∈ nu s, (hk s p:ℝ) : ℝ):ℂ) / 2) * Complex.exp (-((∑ p ∈ nu s, (hk s p:ℝ)^2 : ℝ):ℂ) * z^2/24 + E2)) =
          Complex.exp (Complex.I * z * b) * (Complex.exp (Complex.I * z * ((∑ j ∈ SS s (lam 0), (j:ℝ) : ℝ):ℂ) / 2) * Complex.exp (-((∑ j ∈ SS s (lam 0), (j:ℝ)^2 : ℝ):ℂ) * z^2/24 + E1)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [hκ]; unfold Dl; push_cast; ring
      have hexp : Complex.exp (Complex.I * z * ((∑ p ∈ nu s, (hk s p:ℝ) : ℝ):ℂ) / 2) * Complex.exp (-((∑ p ∈ nu s, (hk s p:ℝ)^2 : ℝ):ℂ) * z^2/24 + E2) ≠ 0 :=
        mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hz1 hR2') hexp)
      have e2 : (R:ℂ) * ((∏ p ∈ nu s, (hk s p : ℝ) : ℝ):ℂ) = ((∏ j ∈ SS s (lam 0), (j:ℝ) : ℝ):ℂ) := by
        rw [← Complex.ofReal_mul]; congr 1; rw [hR]; field_simp
      rw [e0] at h3
      linear_combination h3 - (-Complex.I * z)^m * (R:ℂ) * ((∏ p ∈ nu s, (hk s p : ℝ) : ℝ):ℂ) * e1 - (-Complex.I * z)^m * (Complex.exp (Complex.I * z * b) * (Complex.exp (Complex.I * z * ((∑ j ∈ SS s (lam 0), (j:ℝ) : ℝ):ℂ) / 2) * Complex.exp (-((∑ j ∈ SS s (lam 0), (j:ℝ)^2 : ℝ):ℂ) * z^2/24 + E1))) * e2
  have hFF : ∀ (c : ℝ) (z : ℂ), FF s0 (Complex.exp (Complex.I * z)) * Complex.exp (-(Complex.I * c * z)) = ∑ f ∈ tabs s0, Complex.exp (Complex.I * (((major f:ℝ) - c : ℝ):ℂ) * z) := by
    intro c z
    unfold FF
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro f _
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  obtain ⟨K, τ, hK, hτ, hτ1, hT⟩ := exp_two_sum (tabs s0) (fun f => (major f:ℝ) - κ)
  -- Taylor comparison
  set D := Dl s (lam 0) with hD
  set Q : ℝ := |D|/24 + 2*m*(n:ℝ)^4 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hcmp := poly3 (A := ((tabs s0).card:ℂ) - R) (B := Complex.I * ((∑ f ∈ tabs s0, ((major f:ℝ) - κ) : ℝ):ℂ))
    (C := -((∑ f ∈ tabs s0, ((major f:ℝ) - κ)^2 : ℝ):ℂ)/2 + R * D/24) (K := K + R * (Q^2 + 2*m*(n:ℝ)^4)) (τ := min τ (min (1/n) (1/(Q+1))))
    (lt_min hτ (lt_min (by positivity) (by positivity))) ((min_le_left _ _).trans hτ1) (by positivity) (by
      intro t ht ht1
      have h1 := hT t ht (ht1.trans (min_le_left _ _))
      have h2 : t ≤ 1/n := ht1.trans ((min_le_right _ _).trans (min_le_left _ _))
      have h3 : t ≤ 1/(Q+1) := ht1.trans ((min_le_right _ _).trans (min_le_right _ _))
      have ht11 : t ≤ 1 := ht1.trans ((min_le_left _ _).trans hτ1)
      have hnt : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
      obtain ⟨E, hE, h4⟩ := rep t (by exact_mod_cast ht.ne') (by rw [hnt]; rwa [le_div_iff₀ hnr] at h2)
      rw [hnt] at hE
      have h5 := hFF κ t
      rw [h4] at h5
      have h6 : (R:ℂ) * Complex.exp (Complex.I * κ * t) * Complex.exp (-(D:ℂ) * (t:ℂ)^2/24 + E) * Complex.exp (-(Complex.I * κ * t)) =
          R * Complex.exp (-(D:ℂ) * (t:ℂ)^2/24 + E) := by
        have : Complex.exp (Complex.I * κ * t) * Complex.exp (-(Complex.I * κ * t)) = 1 := by rw [← Complex.exp_add]; simp
        linear_combination (R:ℂ) * Complex.exp (-(D:ℂ) * (t:ℂ)^2/24 + E) * this
      rw [h6] at h5
      rw [← h5] at h1
      set x : ℂ := -(D:ℂ) * (t:ℂ)^2/24 + E with hx
      have ht4 : t^4 ≤ t^3 := by nlinarith [pow_pos ht 3]
      have ht42 : t^4 ≤ t^2 := by nlinarith [pow_pos ht 2, pow_pos ht 3]
      have hxn : ‖x‖ ≤ Q * t^2 := by
        have e1 : ‖-(D:ℂ) * (t:ℂ)^2/24‖ = |D|/24*t^2 := by
          rw [norm_div, norm_mul, norm_neg, norm_pow, hnt, Complex.norm_real, Real.norm_eq_abs]; norm_num; ring
        have := norm_add_le (-(D:ℂ) * (t:ℂ)^2/24) E
        rw [e1] at this
        have h7 : 2 * (m:ℝ) * (n:ℝ)^4 * t^4 ≤ 2 * (m:ℝ) * (n:ℝ)^4 * t^2 := by gcongr
        rw [hQ, add_mul]; linarith
      have hx1 : ‖x‖ ≤ 1 := by
        refine hxn.trans ?_
        rw [le_div_iff₀ (by positivity)] at h3
        have : Q * t^2 ≤ Q * t := by gcongr; nlinarith
        nlinarith
      have h7 := Complex.norm_exp_sub_one_sub_id_le hx1
      have h8 : ‖x‖^2 ≤ Q^2 * t^3 := by
        calc ‖x‖^2 ≤ (Q*t^2)^2 := by gcongr
          _ = Q^2*t^4 := by ring
          _ ≤ _ := by gcongr
      have h9 : ‖E‖ ≤ 2*(m:ℝ)*(n:ℝ)^4*t^3 := hE.trans (by gcongr)
      have e9 : ((tabs s0).card:ℂ) - R + Complex.I * ((∑ f ∈ tabs s0, ((major f:ℝ) - κ) : ℝ):ℂ) * t + (-((∑ f ∈ tabs s0, ((major f:ℝ) - κ)^2 : ℝ):ℂ)/2 + R * D/24) * (t:ℂ)^2 =
          -(R * Complex.exp x - (((tabs s0).card:ℂ) + Complex.I * ((∑ f ∈ tabs s0, ((major f:ℝ) - κ) : ℝ):ℂ) * t - ((∑ f ∈ tabs s0, ((major f:ℝ) - κ)^2 : ℝ):ℂ) * (t:ℂ)^2/2)) + R * ((Complex.exp x - 1 - x) + E) := by
        rw [hx]; ring
      rw [e9]
      refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le]
      have h10 := norm_add_le (Complex.exp x - 1 - x) E
      have h11 : R * ‖(Complex.exp x - 1 - x) + E‖ ≤ R * (Q^2*t^3 + 2*(m:ℝ)*(n:ℝ)^4*t^3) := mul_le_mul_of_nonneg_left (by linarith) hR0.le
      calc _ ≤ K * t^3 + R * (Q^2*t^3 + 2*(m:ℝ)*(n:ℝ)^4*t^3) := add_le_add h1 h11
        _ = _ := by ring)
  obtain ⟨hA, hB, hC⟩ := hcmp
  have hNR : ((tabs s0).card:ℝ) = R := by
    have := sub_eq_zero.1 hA
    exact_mod_cast this
  have hNpos : (0:ℝ) < (tabs s0).card := by rw [hNR]; exact hR0
  have hav : avg s0 = κ := by
    have h1 : (∑ f ∈ tabs s0, ((major f:ℝ) - κ)) = 0 := by
      have := (mul_eq_zero.1 hB).resolve_left Complex.I_ne_zero
      exact_mod_cast this
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    unfold avg
    rw [div_eq_iff hNpos.ne']; linarith
  have hsd : (sd s0)^2 = D/12 := by
    unfold sd
    rw [Real.sq_sqrt (by positivity), hav, div_eq_iff hNpos.ne', hNR]
    have : (-(∑ f ∈ tabs s0, ((major f:ℝ) - κ)^2)/2 + R * D/24 : ℝ) = 0 := by exact_mod_cast hC
    linarith
  refine ⟨by exact_mod_cast hNpos, hsd, ?_, b, hb, hav⟩
  intro z hz
  by_cases hz0 : z = 0
  · subst hz0
    refine ⟨0, by simp, ?_⟩
    unfold Ph
    have : ((tabs s0).card:ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
    simp [this]
  · obtain ⟨E, hE, h1⟩ := rep z hz0 hz
    refine ⟨E, hE, ?_⟩
    have h2 := hFF κ z
    unfold Ph
    have e : ∑ f ∈ tabs s0, Complex.exp (Complex.I * ((major f:ℂ) - avg s0) * z) = ∑ f ∈ tabs s0, Complex.exp (Complex.I * (((major f:ℝ) - κ : ℝ):ℂ) * z) := by
      rw [hav]; push_cast; rfl
    rw [e, ← h2, h1, hsd]
    have hNC : ((tabs s0).card:ℂ) = R := by exact_mod_cast hNR
    have hRC : (R:ℂ) ≠ 0 := by exact_mod_cast hR0.ne'
    rw [hNC, div_eq_iff hRC]
    have h3 : Complex.exp (Complex.I * κ * z) * Complex.exp (-(Complex.I * κ * z)) = 1 := by rw [← Complex.exp_add]; simp
    have h4 : -((D/12 : ℝ):ℂ) * z^2/2 + E = -(D:ℂ) * z^2/24 + E := by push_cast; ring
    rw [h4]
    linear_combination (R:ℂ) * Complex.exp (-(D:ℂ) * z^2/24 + E) * h3

lemma row_sum {l : ℕ} {lam cn : ℕ → ℕ} {s : Finset (ℕ × ℕ)} (h : SD s l lam cn) (f : ℕ → ℂ) {i : ℕ} (hi : i < l) :
    (∑ j ∈ Finset.range (lam i), f (hk s (i, j))) + ∑ k ∈ Finset.Ioo i l, f (bt l lam i - bt l lam k) =
      ∑ x ∈ Finset.range (bt l lam i), f (x+1) := by
  have := row_hooks_gen (M := Multiplicative ℂ) (fun j => Multiplicative.ofAdd (f j)) h.shp h.anti h.col h.canti hi
  simp only [← ofAdd_sum, ← ofAdd_add] at this
  exact Multiplicative.ofAdd.injective this

lemma SD.byrow {s l lam cn} (h : SD s l lam cn) {M : Type} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    ∑ p ∈ s, f p = ∑ i ∈ Finset.range l, ∑ j ∈ Finset.range (lam i), f (i, j) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.1, p.2⟩) (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab; simpa using (h.shp a b).1 hab
  · rintro ⟨a, b⟩ hab; simpa [h.shp a b] using hab
  · intros; rfl
  · intros; rfl
  · intros; rfl

lemma SD.bycol {s l lam cn} (h : SD s l lam cn) {M : Type} [AddCommMonoid M] (f : ℕ × ℕ → M) :
    ∑ p ∈ s, f p = ∑ j ∈ Finset.range (lam 0), ∑ i ∈ Finset.range (cn j), f (i, j) := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    have h1 := (h.col a b).1 hab
    have h2 := (h.mem0 b).1 ((h.col 0 b).2 (by omega))
    simpa using ⟨h2, h1⟩
  · rintro ⟨a, b⟩ hab
    have h1 := Finset.mem_sigma.1 hab
    exact (h.col b a).2 (Finset.mem_range.1 h1.2)
  · intros; rfl
  · intros; rfl
  · intros; rfl

lemma prod_split (a b : ℕ → ℂ) (l : ℕ) : (∑ i ∈ Finset.range l, a i) * (∑ i ∈ Finset.range l, b i) =
    ∑ i ∈ Finset.range l, a i * b i + ∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i l, (a i * b k + a k * b i) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 : ∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i (l+1), (a i * b k + a k * b i) =
        ∑ i ∈ Finset.range l, ((a i * b l + a l * b i) + ∑ k ∈ Finset.Ioo i l, (a i * b k + a k * b i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hi := Finset.mem_range.1 hi
      have : Finset.Ioo i (l+1) = insert l (Finset.Ioo i l) := by ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]
    have h2 : Finset.Ioo l (l+1) = ∅ := by ext x; simp only [Finset.mem_Ioo, Finset.notMem_empty, iff_false]; omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, h1, h2, Finset.sum_add_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_empty]
    linear_combination ih

noncomputable def CT (s : Finset (ℕ × ℕ)) (q : ℂ) : ℂ := ∑ p ∈ s, q ^ p.2 * q⁻¹ ^ p.1

lemma geom_aux (q : ℂ) (hq : q ≠ 1) (b : ℕ) : ∑ x ∈ Finset.range b, q^x = (q^b - 1)/(q-1) := geom_sum_eq hq b

lemma CT_eq {s l lam cn} (h : SD s l lam cn) (q : ℂ) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    CT s q = q * q⁻¹^l * ((∑ i ∈ Finset.range l, q ^ bt l lam i) - (q^l-1)/(q-1)) / (q-1) := by
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 h1
  unfold CT
  rw [h.byrow, ← geom_aux q h1 l, ← Finset.sum_range_reflect (fun j => q^j) l, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi := Finset.mem_range.1 hi
  dsimp only
  rw [← Finset.sum_mul, geom_aux q h1]
  have e1 : q ^ bt l lam i = q^lam i * q^(l-1-i) := by unfold bt; rw [pow_add]
  have e2 : q⁻¹^i = q * q⁻¹^l * q^(l-1-i) := by
    have : q⁻¹^l = q⁻¹^i * q⁻¹^(l-1-i) * q⁻¹ := by rw [← pow_add, ← pow_succ]; congr 1; omega
    rw [this]
    have h3 : q⁻¹^(l-1-i) * q^(l-1-i) = 1 := by rw [← mul_pow, inv_mul_cancel₀ h0, one_pow]
    have h4 : q * q⁻¹ = 1 := mul_inv_cancel₀ h0
    linear_combination (-(q * q⁻¹ * q⁻¹^i)) * h3 - q⁻¹^i * h4
  rw [e1, e2]; ring

lemma content_id {s l lam cn} (h : SD s l lam cn) (q : ℂ) (h0 : q ≠ 0) (h1 : q ≠ 1) :
    ∑ p ∈ s, (q ^ hk s p + q⁻¹ ^ hk s p) = CT s q + CT s q⁻¹ - (2 - q - q⁻¹) * (CT s q * CT s q⁻¹) := by
  have hi0 : q⁻¹ ≠ 0 := inv_ne_zero h0
  have hi1 : q⁻¹ ≠ 1 := fun e => h1 (inv_eq_one.1 e)
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 h1
  have hrow : ∀ i ∈ Finset.range l, (∑ j ∈ Finset.range (lam i), (q ^ hk s (i, j) + q⁻¹ ^ hk s (i, j))) =
      (q * q^bt l lam i - q⁻¹^bt l lam i)/(q-1) - 1 - ∑ k ∈ Finset.Ioo i l, (q^(bt l lam i - bt l lam k) + q⁻¹^(bt l lam i - bt l lam k)) := by
    intro i hi
    have := row_sum h (fun j => q^j + q⁻¹^j) (Finset.mem_range.1 hi)
    rw [eq_sub_iff_add_eq, this, Finset.sum_add_distrib]
    simp only [pow_succ]
    rw [← Finset.sum_mul, ← Finset.sum_mul, geom_aux q h1, geom_aux _ hi1]
    have : q⁻¹ - 1 = -(q-1)/q := by field_simp; ring
    rw [this]
    field_simp
    ring
  have hPP := prod_split (fun i => q^bt l lam i) (fun i => q⁻¹^bt l lam i) l
  have e1 : ∑ i ∈ Finset.range l, q^bt l lam i * q⁻¹^bt l lam i = l := by
    rw [Finset.sum_congr rfl (g := fun _ => (1:ℂ))]
    · simp
    · intro i _; rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  have e2 : ∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i l, (q^bt l lam i * q⁻¹^bt l lam k + q^bt l lam k * q⁻¹^bt l lam i) =
      ∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i l, (q^(bt l lam i - bt l lam k) + q⁻¹^(bt l lam i - bt l lam k)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k hk'
    have hk' := Finset.mem_Ioo.1 hk'
    have hle : bt l lam k ≤ bt l lam i := by have := h.anti i k hk'.1.le hk'.2; unfold bt; omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    rw [hd, Nat.add_sub_cancel_left, pow_add, pow_add]
    have h3 : q^bt l lam k * q⁻¹^bt l lam k = 1 := by rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
    linear_combination (q^d + q⁻¹^d) * h3
  rw [e1, e2] at hPP
  rw [h.byrow, Finset.sum_congr rfl hrow, Finset.sum_sub_distrib, Finset.sum_sub_distrib, CT_eq h q h0 h1, CT_eq h q⁻¹ hi0 hi1]
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, inv_inv]
  generalize (∑ i ∈ Finset.range l, ∑ k ∈ Finset.Ioo i l, (q^(bt l lam i - bt l lam k) + q⁻¹^(bt l lam i - bt l lam k))) = Z at *
  have hZ : Z = (∑ i ∈ Finset.range l, q^bt l lam i) * (∑ i ∈ Finset.range l, q⁻¹^bt l lam i) - l := by linear_combination -hPP
  rw [hZ]
  generalize (∑ i ∈ Finset.range l, q^bt l lam i) = P at *
  generalize (∑ i ∈ Finset.range l, q⁻¹^bt l lam i) = P' at *
  rw [inv_pow]
  have hu : q^l ≠ 0 := pow_ne_zero _ h0
  generalize q^l = u at *
  have e3 : q⁻¹ - 1 = -(q-1)/q := by field_simp; ring
  rw [e3]
  field_simp
  ring

lemma content_cos {s l lam cn} (h : SD s l lam cn) (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ Real.pi) :
    ∃ C : ℂ, C.re = ∑ p ∈ s, Real.cos (((p.2:ℝ) - p.1) * θ) ∧ ∑ p ∈ s, Real.cos (hk s p * θ) = C.re - 2 * Real.sin (θ/2)^2 * ‖C‖^2 := by
  set q : ℂ := Complex.exp (θ * Complex.I) with hq
  have hpw : ∀ k : ℕ, q^k = Complex.exp (((k * θ : ℝ):ℂ) * Complex.I) := by
    intro k; rw [hq, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hinv : q⁻¹ = Complex.exp (((-θ : ℝ):ℂ) * Complex.I) := by rw [hq, ← Complex.exp_neg]; congr 1; push_cast; ring
  have hpwi : ∀ k : ℕ, q⁻¹^k = Complex.exp (((-(k * θ) : ℝ):ℂ) * Complex.I) := by
    intro k; rw [hinv, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hconj : ∀ k : ℕ, (starRingEnd ℂ) (q^k) = q⁻¹^k := by
    intro k; rw [hpw, hpwi, ← Complex.exp_conj]; congr 1; simp
  have hconji : ∀ k : ℕ, (starRingEnd ℂ) (q⁻¹^k) = q^k := by intro k; rw [← hconj, Complex.conj_conj]
  have hq1 : q ≠ 1 := by
    intro e
    have h2 := congrArg Complex.re e
    rw [hq, Complex.exp_ofReal_mul_I_re, Complex.one_re] at h2
    have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h1 h0
    rw [Real.cos_zero] at this; linarith
  have h3 := content_id h q (Complex.exp_ne_zero _) hq1
  have h4 : CT s q⁻¹ = (starRingEnd ℂ) (CT s q) := by
    unfold CT
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [map_mul, hconj, hconji, inv_inv]
  refine ⟨CT s q, ?_, ?_⟩
  · unfold CT
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [hpw, hpwi, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.exp_ofReal_mul_I_re]
    congr 1; ring
  · have h5 := congrArg Complex.re h3
    rw [h4, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.re_sum] at h5
    have h6 : ∀ p ∈ s, (q ^ hk s p + q⁻¹ ^ hk s p).re = 2 * Real.cos (hk s p * θ) := by
      intro p _
      rw [hpw, hpwi, Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]; ring
    have h7 : (2 - q - q⁻¹) = ((4 * Real.sin (θ/2)^2 : ℝ):ℂ) := by
      rw [hinv, hq, Complex.exp_mul_I, Complex.exp_mul_I]
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      have : Real.cos θ = 1 - 2 * Real.sin (θ/2)^2 := by
        have h8 := Real.cos_two_mul (θ/2)
        have h9 := Real.sin_sq_add_cos_sq (θ/2)
        rw [show 2*(θ/2) = θ by ring] at h8
        linarith
      rw [this]; push_cast; ring
    rw [Finset.sum_congr rfl h6, ← Finset.mul_sum, h7, ← Complex.ofReal_mul, Complex.sub_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re] at h5
    linarith

noncomputable def ro (n : ℕ) (T θ : ℝ) (j : ℕ) : ℝ := RR (j * θ / 2) (T * j / (2 * n))
noncomputable def Ex (s : Finset (ℕ × ℕ)) (T θ : ℝ) : ℝ := ∑ j ∈ Finset.range s.card, ro s.card T θ (j+1) - ∑ p ∈ s, ro s.card T θ (hk s p)

lemma sinh_le {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) : Real.sinh w ≤ w * (1 + w) := by
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := w) (by rw [abs_of_nonneg h0]; exact h1)
  have h3 := Real.add_one_le_exp (-w)
  have h4 := (abs_le.1 h2).2
  rw [Real.sinh_eq]
  nlinarith

lemma RR_ge (u w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (b : ℝ) (hb : 0 < b) (h : b ≤ |Real.sin u|) : Real.log (b / (2*w)) ≤ RR u w := by
  unfold RR
  have hsh : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw
  have h1 : Real.sinh w ≤ 2 * w := (sinh_le hw.le hw1).trans (by nlinarith)
  have h2 : (b/(2*w))^2 ≤ 1 + Real.sin u ^ 2 / Real.sinh w ^ 2 := by
    rw [div_pow]
    have h3 : b^2 ≤ Real.sin u^2 := by rw [← sq_abs (Real.sin u)]; gcongr
    have : b^2/(2*w)^2 ≤ Real.sin u ^ 2 / Real.sinh w ^ 2 := by gcongr
    linarith
  have h3 := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at h3
  push_cast at h3
  linarith

lemma log_sum (n : ℕ) (hn : 0 < n) : ∑ j ∈ Finset.range n, Real.log ((n:ℝ)/((j:ℝ)+1)) ≤ n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_prod (fun j _ => by positivity)]
  have h1 : ∏ j ∈ Finset.range n, ((n:ℝ)/((j:ℝ)+1)) = (n:ℝ)^n / (n.factorial:ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← Finset.prod_range_add_one_eq_factorial]; push_cast; rfl
  rw [h1, Real.log_le_iff_le_exp (by positivity)]
  exact Real.pow_div_factorial_le_exp _ hn'.le _

lemma ro_le_log {n : ℕ} {T θ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) {j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) :
    ro n T θ j ≤ Real.log (4/T) + Real.log ((n:ℝ)/j) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjn' : (j:ℝ) ≤ n := by exact_mod_cast hjn
  have hn' : (0:ℝ) < n := by linarith
  unfold ro
  refine (RR_le_log _ _ (by positivity) ?_).trans ?_
  · rw [div_le_one (by positivity)]; nlinarith
  · rw [← Real.log_mul (by positivity) (by positivity)]
    apply le_of_eq; congr 1; field_simp; norm_num

lemma num_le {n : ℕ} (hn : 0 < n) {T θ : ℝ} (hT : 0 < T) (hT1 : T ≤ 1) :
    ∑ j ∈ Finset.range n, ro n T θ (j+1) ≤ n * (Real.log (4/T) + 1) := by
  have h1 : ∑ j ∈ Finset.range n, ro n T θ (j+1) ≤ ∑ j ∈ Finset.range n, (Real.log (4/T) + Real.log ((n:ℝ)/((j:ℝ)+1))) := by
    apply Finset.sum_le_sum
    intro j hj
    have := ro_le_log (θ := θ) hT hT1 (Nat.succ_pos j) (Nat.succ_le_of_lt (Finset.mem_range.1 hj))
    push_cast at this
    exact this
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
  have := log_sum n hn
  linarith

lemma sin_lt_ratio (d : ℝ) (hd : 0 < d) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ u, d ≤ u → |Real.sin u| ≤ ρ * u := by
  have hpi := Real.pi_gt_three
  set e := min d 2 / 2 with he
  have he0 : 0 < e := by have : 0 < min d 2 := lt_min hd (by norm_num); positivity
  have he1 : e ≤ 1 := by have := min_le_right d 2; rw [he]; linarith
  have hcos : Real.cos e < 1 := by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) he0
  refine ⟨max (1/2) (Real.cos e), lt_max_of_lt_left (by norm_num), max_lt (by norm_num) hcos, ?_⟩
  intro u hu
  have hu0 : 0 < u := by linarith
  by_cases h : 2 ≤ u
  · have := Real.abs_sin_le_one u
    have h2 := le_max_left (1/2) (Real.cos e)
    nlinarith
  · push Not at h
    have h1 : Real.sin u = 2 * Real.sin (u/2) * Real.cos (u/2) := by rw [← Real.sin_two_mul]; congr 1; ring
    have h2 : 0 ≤ Real.sin (u/2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have h3 : 0 ≤ Real.cos (u/2) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have h4 : Real.cos (u/2) ≤ Real.cos e := Real.cos_le_cos_of_nonneg_of_le_pi he0.le (by linarith) (by rw [he]; have := min_le_left d 2; linarith)
    have h5 : Real.sin (u/2) ≤ u/2 := Real.sin_le (by linarith)
    have h6 := le_max_right (1/2) (Real.cos e)
    rw [h1, abs_of_nonneg (by positivity)]
    calc 2 * Real.sin (u/2) * Real.cos (u/2) ≤ 2 * (u/2) * max (1/2) (Real.cos e) := by gcongr; exact h4.trans h6
      _ = _ := by ring

set_option maxHeartbeats 2000000 in
lemma lowA (δ : ℝ) (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ T X : ℝ, 0 < T → T ≤ 1 → 0 < X → ∃ η : ℝ, 0 < η ∧
    ∀ s l lam cn, SD s l lam cn → (lam 0 : ℝ) ≤ η * s.card → ∀ θ : ℝ, 0 < θ → δ ≤ s.card * θ → s.card * θ ≤ X → Ex s T θ ≤ -c * s.card := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := sin_lt_ratio (δ/4) (by linarith)
  have hρ2 : ρ^2 < 1 := by nlinarith
  set c0 : ℝ := Real.log ((1+δ^2)/(1+ρ^2*δ^2)) / 2 with hc0
  have hδ2 : 0 < δ^2 := by positivity
  have hc0p : 0 < c0 := by
    have : 1 < (1+δ^2)/(1+ρ^2*δ^2) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    have := Real.log_pos this
    positivity
  refine ⟨c0/4, by positivity, ?_⟩
  intro T X hT hT1 hX
  set κ := Real.exp (-(c0/2)) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκ1 : κ < 1 := by rw [hκ, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  refine ⟨(1-κ)/(2*(X+1)), div_pos (by linarith) (by positivity), ?_⟩
  intro s l lam cn h hL θ hθ h1 h2
  set n := s.card with hn
  have hnpos : 0 < n := Finset.card_pos.2 ⟨_, h.zero⟩
  have hnr : (0:ℝ) < n := by exact_mod_cast hnpos
  set y : ℝ := n * θ / T with hy
  have hyδ : δ ≤ y := by rw [hy, le_div_iff₀ hT]; nlinarith
  have hy0 : 0 < y := by linarith
  set B : ℝ := Real.log (1+y^2)/2 with hB
  have huw : ∀ j : ℕ, 1 ≤ j → ((j:ℝ) * θ/2) / (T * j/(2*n)) = y := by
    intro j hj
    have : (0:ℝ) < j := by exact_mod_cast hj
    rw [hy]; field_simp
  have hB1 : ∀ j ∈ Finset.range n, ro n T θ (j+1) ≤ B - c0 * (if n ≤ 2*(j+1) then 1 else 0) := by
    intro j _
    have hjr : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
    have hw : 0 < T * ((j+1:ℕ):ℝ)/(2*n) := by positivity
    split_ifs with hj
    · have hj' : (n:ℝ) ≤ 2 * ((j+1:ℕ):ℝ) := by exact_mod_cast hj
      have hu := hρ (((j+1:ℕ):ℝ) * θ/2) (by nlinarith)
      have hsh : T * ((j+1:ℕ):ℝ)/(2*n) ≤ Real.sinh (T * ((j+1:ℕ):ℝ)/(2*n)) := Real.self_le_sinh_iff.2 hw.le
      have h3 : 1 + Real.sin (((j+1:ℕ):ℝ) * θ/2)^2 / Real.sinh (T * ((j+1:ℕ):ℝ)/(2*n))^2 ≤ 1 + ρ^2*y^2 := by
        have : Real.sin (((j+1:ℕ):ℝ) * θ/2)^2 / Real.sinh (T * ((j+1:ℕ):ℝ)/(2*n))^2 ≤ (ρ * (((j+1:ℕ):ℝ) * θ/2))^2/(T * ((j+1:ℕ):ℝ)/(2*n))^2 := by
          rw [← sq_abs (Real.sin _)]
          gcongr
        have e : (ρ * (((j+1:ℕ):ℝ) * θ/2))^2/(T * ((j+1:ℕ):ℝ)/(2*n))^2 = ρ^2*y^2 := by
          rw [← huw (j+1) (Nat.succ_pos j)]; field_simp
        linarith
      have h4 : (1+ρ^2*y^2) * ((1+δ^2)/(1+ρ^2*δ^2)) ≤ 1+y^2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        have : δ^2 ≤ y^2 := by gcongr
        nlinarith
      have h5 := Real.log_le_log (by positivity) h4
      rw [Real.log_mul (by positivity) (by positivity)] at h5
      have h6 := Real.log_le_log (by positivity) h3
      unfold ro RR
      rw [hB]; linarith
    · have := RR_le_ratio (((j+1:ℕ):ℝ) * θ/2) (T * ((j+1:ℕ):ℝ)/(2*n)) hw
      rw [huw (j+1) (Nat.succ_pos j)] at this
      unfold ro; rw [hB]; linarith
  have hcount : (n:ℝ) ≤ 2 * ∑ j ∈ Finset.range n, (if n ≤ 2*(j+1) then (1:ℝ) else 0) := by
    have h3 := Finset.sum_range_reflect (fun j => if n ≤ 2*(j+1) then (1:ℝ) else 0) n
    have h4 : ∑ j ∈ Finset.range n, (1:ℝ) ≤ ∑ j ∈ Finset.range n, ((if n ≤ 2*(n-1-j+1) then (1:ℝ) else 0) + (if n ≤ 2*(j+1) then (1:ℝ) else 0)) := by
      apply Finset.sum_le_sum
      intro j hj
      have := Finset.mem_range.1 hj
      by_cases h5 : n ≤ 2*(j+1)
      · rw [if_pos h5]; split_ifs <;> norm_num
      · rw [if_pos (by omega)]; split_ifs <;> norm_num
    rw [Finset.sum_add_distrib] at h4
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h4 h3
    linarith
  have hnum := Finset.sum_le_sum hB1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hnum
  have hhook : ∀ p ∈ s, B - c0/4 ≤ ro n T θ (hk s p) := by
    intro p hp
    have hh1 : (hk s p:ℝ) ≤ 2 * lam 0 := by exact_mod_cast (hk_le_two h hp).1
    have hh0 : (0:ℝ) < hk s p := by exact_mod_cast hk_pos s p
    have hX1 : (1-κ)/(2*(X+1)) * (X+1) = (1-κ)/2 := by field_simp
    have hη0 : 0 < (1-κ)/(2*(X+1)) := div_pos (by linarith) (by positivity)
    set η := (1-κ)/(2*(X+1)) with hη
    set u := (hk s p:ℝ)*θ/2 with hu
    set w := T*(hk s p:ℝ)/(2*n) with hw
    have hu0 : 0 < u := by positivity
    have hw0 : 0 < w := by positivity
    have hule : u ≤ η * X := by
      calc u ≤ (2*(lam 0:ℝ))*θ/2 := by rw [hu]; gcongr
        _ = lam 0 * θ := by ring
        _ ≤ η*n*θ := by gcongr
        _ = η*(n*θ) := by ring
        _ ≤ _ := by gcongr
    have hwle : w ≤ η := by
      rw [hw, div_le_iff₀ (by positivity)]
      have : T*(hk s p:ℝ) ≤ 1*(2*lam 0) := by gcongr
      nlinarith
    have huwle : u + w ≤ (1-κ)/2 := by nlinarith
    have hs1 := Real.sin_gt_sub_cube hu0
    have hs2 : u*(1-u) ≤ Real.sin u := by nlinarith [pow_le_pow_of_le_one hu0.le (by linarith : u ≤ 1) (by norm_num : 2 ≤ 3), sq_nonneg u]
    have hs3 := sinh_le hw0.le (by linarith)
    have hshp : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw0
    have hyuw : u / w = y := huw _ (hk_pos s p)
    have h3 : κ * y^2 ≤ Real.sin u^2 / Real.sinh w^2 := by
      have h4 : y*(1-u-w) ≤ Real.sin u / Real.sinh w := by
        rw [← hyuw, le_div_iff₀ hshp]
        have h5 : 0 ≤ 1-u-w := by linarith
        calc u/w*(1-u-w) * Real.sinh w ≤ u/w*(1-u-w)*(w*(1+w)) := by gcongr
          _ = u*((1-u-w)*(1+w)) := by field_simp
          _ ≤ u*(1-u) := by gcongr; nlinarith [mul_pos hu0 hw0]
          _ ≤ _ := hs2
      rw [← div_pow]
      have h5 : 0 ≤ y*(1-u-w) := mul_nonneg hy0.le (by linarith)
      calc κ*y^2 ≤ (y*(1-u-w))^2 := by
            rw [mul_pow, mul_comm]
            gcongr
            nlinarith [sq_nonneg (u+w)]
        _ ≤ _ := by gcongr
    have h6 : κ*(1+y^2) ≤ 1 + Real.sin u^2 / Real.sinh w^2 := by linarith
    have h7 := Real.log_le_log (by positivity) h6
    rw [Real.log_mul (by positivity) (by positivity), hκ, Real.log_exp] at h7
    unfold ro RR
    rw [hB]
    linarith
  have hden := Finset.sum_le_sum hhook
  rw [Finset.sum_const, nsmul_eq_mul] at hden
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hnum
  unfold Ex
  rw [← hn] at *
  have := mul_le_mul_of_nonneg_left hcount hc0p.le
  linarith

set_option maxHeartbeats 2000000 in
lemma lowB (T : ℝ) (hT : 0 < T) (hT1 : T ≤ 1) : ∃ X η : ℝ, 0 < X ∧ 0 < η ∧
    ∀ s l lam cn, SD s l lam cn → (lam 0 : ℝ) ≤ η * s.card → ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → X ≤ s.card * θ → Ex s T θ ≤ -s.card := by
  obtain ⟨c1, hc1, hc11, hcs⟩ := cos_sum (1/2) (by norm_num)
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  set K := Real.log (4/T) + 2 with hK
  have hK0 : 0 < K := by
    have : 1 ≤ 4/T := by rw [le_div_iff₀ hT]; linarith
    have := Real.log_nonneg this
    linarith
  set e := c1/8 with he
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1/8 := by rw [he]; linarith
  set b := e/2 with hb
  have hb0 : 0 < b := by positivity
  set η := min (1/128) ((b/2) * Real.exp (-(K/(e/4)))) with hη
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  refine ⟨Real.pi * T * Real.exp (2*K), η, by positivity, hη0, ?_⟩
  intro s l lam cn h hL θ hθ hθ1 hX
  set n := s.card with hn
  have hnpos : 0 < n := Finset.card_pos.2 ⟨_, h.zero⟩
  have hnr : (0:ℝ) < n := by exact_mod_cast hnpos
  have hL1 : (1:ℝ) ≤ lam 0 := by exact_mod_cast ((h.shp 0 0).1 h.zero).2
  have hn64 : (128:ℝ) ≤ n := by
    have : η ≤ 1/128 := min_le_left _ _
    nlinarith
  suffices hS : n * K ≤ ∑ p ∈ s, ro n T θ (hk s p) by
    have := num_le (θ := θ) hnpos hT hT1
    unfold Ex
    rw [← hn]; rw [hK] at hS; linarith
  by_contra hcon
  push Not at hcon
  have hro0 : ∀ p ∈ s, 0 ≤ ro n T θ (hk s p) := fun p _ => RR_nonneg _ _
  have hwle : ∀ p ∈ s, 0 < T*(hk s p:ℝ)/(2*n) ∧ T*(hk s p:ℝ)/(2*n) ≤ η := by
    intro p hp
    have hh1 : (hk s p:ℝ) ≤ 2 * lam 0 := by exact_mod_cast (hk_le_two h hp).1
    have hh0 : (0:ℝ) < hk s p := by exact_mod_cast hk_pos s p
    refine ⟨by positivity, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    have : T*(hk s p:ℝ) ≤ 1*(2*lam 0) := by gcongr
    nlinarith
  have hη1 : η ≤ 1 := (min_le_left _ _).trans (by norm_num)
  -- step 1
  set G := s.filter fun p => b ≤ |Real.sin ((hk s p:ℝ)*θ/2)| with hG
  have hG1 : (G.card:ℝ) ≤ e/4*n := by
    by_contra hc
    push Not at hc
    have h1 : ∑ p ∈ G, K/(e/4) ≤ ∑ p ∈ G, ro n T θ (hk s p) := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hps, hpb⟩ := Finset.mem_filter.1 hp
      obtain ⟨hw0, hw1⟩ := hwle p hps
      refine le_trans ?_ (RR_ge _ _ hw0 (hw1.trans hη1) b hb0 hpb)
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
      have h2 : T*(hk s p:ℝ)/(2*n) ≤ (b/2) * Real.exp (-(K/(e/4))) := hw1.trans (min_le_right _ _)
      have h3 : Real.exp (K/(e/4)) * Real.exp (-(K/(e/4))) = 1 := by rw [← Real.exp_add]; simp
      calc _ ≤ Real.exp (K/(e/4)) * (2*((b/2) * Real.exp (-(K/(e/4))))) := by gcongr
        _ = b * (Real.exp (K/(e/4)) * Real.exp (-(K/(e/4)))) := by ring
        _ = b := by rw [h3, mul_one]
    have h2 : ∑ p ∈ G, ro n T θ (hk s p) ≤ ∑ p ∈ s, ro n T θ (hk s p) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun p hp _ => hro0 p hp)
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have h3 : (e/4*n) * (K/(e/4)) ≤ G.card * (K/(e/4)) := by gcongr
    have h4 : (e/4*n) * (K/(e/4)) = n*K := by field_simp
    linarith
  -- step 2
  have h2 : ∑ p ∈ s, (1 - Real.cos ((hk s p:ℝ)*θ)) ≤ e*n := by
    have h3 : ∀ p ∈ s, 1 - Real.cos ((hk s p:ℝ)*θ) ≤ 2 * (if b ≤ |Real.sin ((hk s p:ℝ)*θ/2)| then 1 else 0) + 2*b^2 := by
      intro p _
      have h8 := Real.cos_two_mul ((hk s p:ℝ)*θ/2)
      have h9 := Real.sin_sq_add_cos_sq ((hk s p:ℝ)*θ/2)
      rw [show 2*((hk s p:ℝ)*θ/2) = (hk s p:ℝ)*θ by ring] at h8
      split_ifs with h10
      · nlinarith [sq_nonneg (Real.cos ((hk s p:ℝ)*θ/2)), sq_nonneg b]
      · push Not at h10
        have : Real.sin ((hk s p:ℝ)*θ/2)^2 ≤ b^2 := by rw [← sq_abs]; gcongr
        linarith
    have h4 := Finset.sum_le_sum h3
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul] at h4
    rw [← hG, ← hn] at h4
    have h5 : b^2 ≤ e/32 := by rw [hb]; nlinarith
    have h6 : (n:ℝ)*(2*b^2) ≤ n*(2*(e/32)) := by gcongr
    nlinarith
  obtain ⟨C, hC1, hC2⟩ := content_cos h θ hθ hθ1
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hn, hC2] at h2
  have hCle : C.re ≤ n := by
    rw [hC1]
    calc _ ≤ ∑ p ∈ s, (1:ℝ) := Finset.sum_le_sum fun p _ => Real.cos_le_one _
      _ = n := by simp [hn]
  have hsq0 : 0 ≤ 2 * Real.sin (θ/2)^2 * ‖C‖^2 := by positivity
  have h3 : ∑ p ∈ s, (1 - Real.cos (((p.2:ℝ)-p.1)*θ)) ≤ e*n := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hn, ← hC1]; linarith
  have hθs : θ < 1/4 := by
    have h4 : 2 * Real.sin (θ/2)^2 * ‖C‖^2 ≤ e*n := by linarith
    have h5 : (n:ℝ)/2 ≤ ‖C‖ := by
      have h51 := Complex.re_le_norm C
      have h52 := mul_le_mul_of_nonneg_right he1 hnr.le
      linarith
    have h6 : 2 * Real.sin (θ/2)^2 * (n/2)^2 ≤ e*n := by
      refine le_trans ?_ h4
      gcongr
    have h7 : Real.sin (θ/2)^2 * n ≤ 2*e := by
      have : (Real.sin (θ/2)^2 * n) * n ≤ (2*e) * n := by
        calc _ = 2 * (2 * Real.sin (θ/2)^2 * (n/2)^2) := by ring
          _ ≤ 2 * (e*n) := by linarith
          _ = _ := by ring
      exact le_of_mul_le_mul_right this hnr
    have h8 : 2/Real.pi*(θ/2) ≤ Real.sin (θ/2) := Real.mul_le_sin (by linarith) (by linarith)
    have h9 : θ/4 ≤ Real.sin (θ/2) := by
      refine le_trans ?_ h8
      have : 1/4 ≤ 1/Real.pi := by gcongr
      calc θ/4 = 1/4*θ := by ring
        _ ≤ 1/Real.pi*θ := by gcongr
        _ = _ := by ring
    by_contra hc
    push Not at hc
    have h10 : (1/16:ℝ)^2 ≤ Real.sin (θ/2)^2 := by gcongr; linarith
    nlinarith
  -- step 4
  have hrow : c1 * ∑ p ∈ s, (if 1/2 ≤ (lam p.1:ℝ)*θ then (1:ℝ) else 0) ≤ e*n := by
    refine le_trans ?_ h3
    rw [h.byrow, h.byrow, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp only
    split_ifs with hbig
    · have h2l : 2 ≤ lam i := by
        by_contra hc
        have : (lam i:ℝ) ≤ 1 := by exact_mod_cast (by omega : lam i ≤ 1)
        nlinarith
      have := hcs (lam i) θ (-(i*θ)) h2l hθ hθ1 hbig
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      refine this.trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro j _
      congr 2; ring
    · simp only [Finset.sum_const_zero, mul_zero]
      exact Finset.sum_nonneg fun j _ => by linarith [Real.cos_le_one (((j:ℝ)-i)*θ)]
  have hcol : c1 * ∑ p ∈ s, (if 1/2 ≤ (cn p.2:ℝ)*θ then (1:ℝ) else 0) ≤ e*n := by
    refine le_trans ?_ h3
    rw [h.bycol, h.bycol, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp only
    split_ifs with hbig
    · have h2l : 2 ≤ cn i := by
        by_contra hc
        have : (cn i:ℝ) ≤ 1 := by exact_mod_cast (by omega : cn i ≤ 1)
        nlinarith
      have := hcs (cn i) θ (-(i*θ)) h2l hθ hθ1 hbig
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      refine this.trans (le_of_eq ?_)
      apply Finset.sum_congr rfl
      intro j _
      rw [← Real.cos_neg]
      congr 2; ring
    · simp only [Finset.sum_const_zero, mul_zero]
      exact Finset.sum_nonneg fun j _ => by linarith [Real.cos_le_one (((i:ℝ)-j)*θ)]
  have h5 : ∀ p ∈ s, 2*K*(1 - (if 1/2 ≤ (lam p.1:ℝ)*θ then (1:ℝ) else 0) - (if 1/2 ≤ (cn p.2:ℝ)*θ then (1:ℝ) else 0)) ≤ ro n T θ (hk s p) := by
    intro p hp
    have hr0 := hro0 p hp
    by_cases ha : 1/2 ≤ (lam p.1:ℝ)*θ
    · rw [if_pos ha]; split_ifs <;> nlinarith
    · by_cases hb' : 1/2 ≤ (cn p.2:ℝ)*θ
      · rw [if_pos hb', if_neg ha]; nlinarith
      · rw [if_neg ha, if_neg hb']
        push Not at ha hb'
        have hh0 : (0:ℝ) < hk s p := by exact_mod_cast hk_pos s p
        have hh : (hk s p:ℝ) ≤ lam p.1 + cn p.2 := by exact_mod_cast (hk_le_two h hp).2
        have hh1 : (hk s p:ℝ)*θ < 1 := by nlinarith
        obtain ⟨hw0, hw1⟩ := hwle p hp
        have h6 : (hk s p:ℝ)*θ/Real.pi ≤ |Real.sin ((hk s p:ℝ)*θ/2)| := by
          refine le_trans ?_ (le_abs_self _)
          have := Real.mul_le_sin (x := (hk s p:ℝ)*θ/2) (by positivity) (by linarith)
          refine le_trans (le_of_eq ?_) this
          field_simp
        refine le_trans ?_ (RR_ge _ _ hw0 (hw1.trans hη1) _ (by positivity) h6)
        have h7 : (hk s p:ℝ)*θ/Real.pi/(2*(T*(hk s p:ℝ)/(2*n))) = n*θ/(Real.pi*T) := by field_simp
        rw [h7, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
        have : 2*K*(1-0-0) = 2*K := by ring
        rw [this]; linarith
  have h6 := Finset.sum_le_sum h5
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← hn] at h6
  have h7 : ∑ p ∈ s, (if 1/2 ≤ (lam p.1:ℝ)*θ then (1:ℝ) else 0) ≤ n/8 := by
    have : c1 * ∑ p ∈ s, (if 1/2 ≤ (lam p.1:ℝ)*θ then (1:ℝ) else 0) ≤ c1*(n/8) := by rw [he] at hrow; linarith
    exact le_of_mul_le_mul_left this hc1
  have h8 : ∑ p ∈ s, (if 1/2 ≤ (cn p.2:ℝ)*θ then (1:ℝ) else 0) ≤ n/8 := by
    have : c1 * ∑ p ∈ s, (if 1/2 ≤ (cn p.2:ℝ)*θ then (1:ℝ) else 0) ≤ c1*(n/8) := by rw [he] at hcol; linarith
    exact le_of_mul_le_mul_left this hc1
  have h9 : 2*K*((n:ℝ)*(3/4)) ≤ 2*K*(n - ∑ p ∈ s, (if 1/2 ≤ (lam p.1:ℝ)*θ then (1:ℝ) else 0) - ∑ p ∈ s, (if 1/2 ≤ (cn p.2:ℝ)*θ then (1:ℝ) else 0)) := by
    gcongr; linarith
  nlinarith [mul_pos hnr hK0]

lemma low (δ : ℝ) (hδ : 0 < δ) : ∃ c : ℝ, 0 < c ∧ ∀ T : ℝ, 0 < T → T ≤ 1 → ∃ η : ℝ, 0 < η ∧
    ∀ s l lam cn, SD s l lam cn → (lam 0 : ℝ) ≤ η * s.card → ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → δ ≤ s.card * θ → Ex s T θ ≤ -c * s.card := by
  obtain ⟨c, hc, hA⟩ := lowA δ hδ
  refine ⟨min c 1, lt_min hc one_pos, ?_⟩
  intro T hT hT1
  obtain ⟨X, η1, hX, hη1, hB⟩ := lowB T hT hT1
  obtain ⟨η2, hη2, hA⟩ := hA T X hT hT1 hX
  refine ⟨min η1 η2, lt_min hη1 hη2, ?_⟩
  intro s l lam cn h hL θ h0 h1 h2
  have hn : (0:ℝ) ≤ s.card := Nat.cast_nonneg _
  rcases le_total (s.card * θ) X with h3 | h3
  · have := hA s l lam cn h (hL.trans (by gcongr; exact min_le_right _ _)) θ h0 h2 h3
    have h4 : min c 1 * s.card ≤ c * s.card := by gcongr; exact min_le_left _ _
    linarith
  · have := hB s l lam cn h (hL.trans (by gcongr; exact min_le_left _ _)) θ h0 h1 h3
    have h4 : min c 1 * s.card ≤ 1 * s.card := by gcongr; exact min_le_right _ _
    linarith

lemma norm_one_sub {n : ℕ} (hn : 0 < n) {T θ : ℝ} (hT : 0 < T) {j : ℕ} (hj : 1 ≤ j) :
    ‖1 - Complex.exp (((-(T/n) : ℝ):ℂ) + (θ:ℂ) * Complex.I)^j‖ = (1 - Real.exp (-(T/n))^j) * Real.exp (ro n T θ j) := by
  have hj' : (0:ℝ) < j := by exact_mod_cast hj
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have := norm_RR (j*θ/2) (T*j/(2*n)) (by positivity)
  unfold ro
  rw [← Complex.exp_nat_mul, ← Real.exp_nat_mul]
  have e1 : (j:ℂ) * (((-(T/n) : ℝ):ℂ) + (θ:ℂ) * Complex.I) = ((-(2*(T*j/(2*n))) : ℝ):ℂ) + ((2*(j*θ/2) : ℝ):ℂ) * Complex.I := by
    push_cast; field_simp
  have e2 : (j:ℝ) * (-(T/n)) = -(2*(T*j/(2*n))) := by field_simp
  rw [e1, e2, this]

lemma FF_mod {s0 : Diagram} {s : Finset (ℕ × ℕ)} {b : ℕ} (hN : 0 < (tabs s0).card)
    (hb : ∀ w : ℂ, FF s0 w * ∏ p ∈ s, (1 - w ^ hk s p) = w ^ b * ∏ j ∈ Finset.range s.card, (1 - w^(j+1)))
    {n : ℕ} (hn : 0 < n) {T θ : ℝ} (hT : 0 < T) :
    0 < ‖FF s0 ((Real.exp (-(T/n)) : ℝ):ℂ)‖ ∧ ‖FF s0 (Complex.exp (((-(T/n) : ℝ):ℂ) + (θ:ℂ) * Complex.I))‖ ≤ ‖FF s0 ((Real.exp (-(T/n)) : ℝ):ℂ)‖ ∧
    ‖FF s0 (Complex.exp (((-(T/n) : ℝ):ℂ) + (θ:ℂ) * Complex.I))‖ = ‖FF s0 ((Real.exp (-(T/n)) : ℝ):ℂ)‖ *
      Real.exp (∑ j ∈ Finset.range s.card, ro n T θ (j+1) - ∑ p ∈ s, ro n T θ (hk s p)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set r := Real.exp (-(T/n)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_neg_of_pos (by positivity))
  have hrj : ∀ j : ℕ, 1 ≤ j → 0 < 1 - r^j := fun j hj => by
    have := pow_lt_one₀ hr0.le hr1 (by omega : j ≠ 0); linarith
  have hw : ‖Complex.exp (((-(T/n) : ℝ):ℂ) + (θ:ℂ) * Complex.I)‖ = r := by rw [Complex.norm_exp]; simp [hr]
  have hFr : ‖FF s0 (r:ℂ)‖ = ∑ f ∈ tabs s0, r^major f := by
    have : FF s0 (r:ℂ) = ((∑ f ∈ tabs s0, r^major f : ℝ):ℂ) := by unfold FF; push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hFr]; exact Finset.sum_pos (fun _ _ => by positivity) (Finset.card_pos.1 hN)
  · rw [hFr]
    unfold FF
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro f _
    rw [norm_pow, hw]
  · have h1 := congrArg norm (hb (Complex.exp (((-(T/n) : ℝ):ℂ) + (θ:ℂ) * Complex.I)))
    have h2 := congrArg norm (hb (r:ℂ))
    rw [norm_mul, norm_mul, norm_prod, norm_prod, norm_pow, hw, Finset.prod_congr rfl (fun p _ => norm_one_sub hn hT (hk_pos s p)),
      Finset.prod_congr rfl (fun j _ => norm_one_sub hn hT (Nat.succ_pos j)), Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      ← Real.exp_sum, ← Real.exp_sum] at h1
    have e : ∀ j : ℕ, 1 ≤ j → ‖1 - (r:ℂ)^j‖ = 1 - r^j := by
      intro j hj
      have : 1 - (r:ℂ)^j = ((1 - r^j : ℝ):ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_of_nonneg (hrj j hj).le]
    rw [norm_mul, norm_mul, norm_prod, norm_prod, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
      Finset.prod_congr rfl (fun p _ => e _ (hk_pos s p)), Finset.prod_congr rfl (fun j _ => e _ (Nat.succ_pos j))] at h2
    have hP : 0 < ∏ p ∈ s, (1 - r^hk s p) := Finset.prod_pos fun p _ => hrj _ (hk_pos s p)
    rw [Real.exp_sub]
    rw [← hr] at h1
    generalize (∏ p ∈ s, (1 - r^hk s p)) = P at *
    have hE := Real.exp_pos (∑ p ∈ s, ro n T θ (hk s p))
    generalize Real.exp (∑ p ∈ s, ro n T θ (hk s p)) = E at *
    rw [mul_div_assoc', eq_div_iff hE.ne']
    apply mul_right_cancel₀ hP.ne'
    linear_combination h1 - Real.exp (∑ j ∈ Finset.range s.card, ro n T θ (j+1)) * h2

lemma nu_ineq {s l lam cn} (h : SD s l lam cn) (hs : straight s) {n : ℕ} (hn : 0 < n) {T θ : ℝ} (hT : 0 < T) :
    ∑ j ∈ Finset.range (nu s).card, ro n T θ (j+1) ≤ ∑ p ∈ nu s, ro n T θ (hk s p) := by
  set g : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 - 1, p.2) with hg
  have hinj : Set.InjOn g (nu s) := by
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc hac
    have h1 := (Finset.mem_filter.1 ha).2
    have h2 := (Finset.mem_filter.1 hc).2
    have h3 := Prod.mk.inj hac
    dsimp only at h1 h2 h3
    exact Prod.ext (by dsimp only; omega) h3.2
  have hmem : ∀ a b, (a, b) ∈ (nu s).image g ↔ (a+1, b) ∈ s := by
    intro a b
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨⟨c, d⟩, h1, h2⟩
      have h3 := Finset.mem_filter.1 h1
      have h4 := Prod.mk.inj h2
      dsimp only at h3 h4
      have : (a+1, b) = (c, d) := Prod.ext (by dsimp only; omega) h4.2.symm
      rw [this]; exact h3.1
    · intro h1; exact ⟨(a+1, b), Finset.mem_filter.2 ⟨h1, by simp⟩, rfl⟩
  have hst : straight ((nu s).image g) := by
    rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
    rw [hmem] at hab ⊢
    have := Prod.mk_le_mk.1 hcd
    exact hs _ hab _ (Prod.mk_le_mk.2 ⟨by omega, this.2⟩)
  have hhk : ∀ p ∈ nu s, hk ((nu s).image g) (g p) = hk s p := by
    rintro ⟨a, b⟩ hab
    have h1 := (Finset.mem_filter.1 hab).2
    dsimp only at h1
    unfold hk
    congr 1
    apply Finset.card_bij (fun q _ => (q.1+1, q.2))
    · rintro ⟨c, d⟩ hcd
      have h2 := Finset.mem_filter.1 hcd
      rw [hmem] at h2
      refine Finset.mem_filter.2 ⟨h2.1, ?_⟩
      have := h2.2
      dsimp only [g] at this ⊢
      omega
    · rintro ⟨c, d⟩ _ ⟨c', d'⟩ _ h2
      have h3 := Prod.mk.inj h2
      dsimp only at h3
      exact Prod.ext (by dsimp only; omega) h3.2
    · rintro ⟨c, d⟩ hcd
      have h2 := Finset.mem_filter.1 hcd
      have h3 := h2.2
      dsimp only at h3
      refine ⟨(c-1, d), Finset.mem_filter.2 ⟨?_, ?_⟩, Prod.ext (by dsimp only; omega) rfl⟩
      · rw [hmem, Nat.sub_add_cancel (by omega)]; exact h2.1
      · dsimp only [g]; omega
  by_cases hne : (nu s).card = 0
  · rw [hne, Finset.card_eq_zero.1 hne]; simp
  have hne' : ((nu s).image g).Nonempty := (Finset.card_pos.1 (Nat.pos_of_ne_zero hne)).image g
  obtain ⟨s', l', lam', cn', hSD, hc', _, hp'⟩ := exists_SD _ hst hne'
  have hN := (small_arc hst hSD hc' hp').1
  obtain ⟨b, hb⟩ := hook_all _ hst
  obtain ⟨h1, h2, h3⟩ := FF_mod hN hb hn (T := T) (θ := θ) hT
  rw [h3] at h2
  have h4 : Real.exp _ ≤ 1 := le_of_mul_le_mul_left (h2.trans (le_of_eq (mul_one _).symm)) h1
  have h5 : ∑ p ∈ nu s, ro n T θ (hk ((nu s).image g) (g p)) = ∑ p ∈ nu s, ro n T θ (hk s p) :=
    Finset.sum_congr rfl (fun p hp => by rw [hhk p hp])
  rw [Real.exp_le_one_iff, Finset.sum_image hinj, Finset.card_image_of_injOn hinj, h5] at h4
  linarith

noncomputable def BB (n : ℕ) (T θ : ℝ) : ℝ := Real.log (1 + (n*θ/T)^2)/2

set_option maxHeartbeats 1000000 in
lemma roUL (δ : ℝ) (hδ : 0 < δ) : ∃ c0 κ : ℝ, 0 < c0 ∧ 0 < κ ∧ κ ≤ 1 ∧ ∀ (n : ℕ) (T θ : ℝ) (j : ℕ), 0 < n → 0 < T → T ≤ 1 → 0 < θ → δ ≤ n*θ → 1 ≤ j →
    (n ≤ 2*j → ro n T θ j ≤ BB n T θ - c0) ∧ ((j:ℝ)*θ/2 + T*j/(2*n) ≤ κ → BB n T θ - c0/4 ≤ ro n T θ j) := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := sin_lt_ratio (δ/4) (by linarith)
  have hρ2 : ρ^2 < 1 := by nlinarith
  set c0 : ℝ := Real.log ((1+δ^2)/(1+ρ^2*δ^2)) / 2 with hc0
  have hδ2 : 0 < δ^2 := by positivity
  have hc0p : 0 < c0 := by
    have : 1 < (1+δ^2)/(1+ρ^2*δ^2) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    have := Real.log_pos this
    positivity
  set κ := Real.exp (-(c0/2)) with hκ
  have hκ0 : 0 < κ := Real.exp_pos _
  have hκ1 : κ < 1 := by rw [hκ, ← Real.exp_zero]; exact Real.exp_lt_exp.2 (by linarith)
  refine ⟨c0, (1-κ)/2, hc0p, by linarith, by linarith, ?_⟩
  intro n T θ j hnpos hT hT1 hθ h1 hj
  have hnr : (0:ℝ) < n := by exact_mod_cast hnpos
  have hjr : (0:ℝ) < (j:ℝ) := by exact_mod_cast hj
  set y : ℝ := n * θ / T with hy
  have hyδ : δ ≤ y := by rw [hy, le_div_iff₀ hT]; nlinarith
  have hy0 : 0 < y := by linarith
  have huw : ((j:ℝ) * θ/2) / (T * j/(2*n)) = y := by rw [hy]; field_simp
  have hw0 : 0 < T * (j:ℝ)/(2*n) := by positivity
  have hu0 : 0 < (j:ℝ) * θ/2 := by positivity
  constructor
  · intro hj2
    have hj' : (n:ℝ) ≤ 2 * (j:ℝ) := by exact_mod_cast hj2
    have hu := hρ ((j:ℝ) * θ/2) (by nlinarith)
    have hsh : T * (j:ℝ)/(2*n) ≤ Real.sinh (T * (j:ℝ)/(2*n)) := Real.self_le_sinh_iff.2 hw0.le
    have h3 : 1 + Real.sin ((j:ℝ) * θ/2)^2 / Real.sinh (T * (j:ℝ)/(2*n))^2 ≤ 1 + ρ^2*y^2 := by
      have : Real.sin ((j:ℝ) * θ/2)^2 / Real.sinh (T * (j:ℝ)/(2*n))^2 ≤ (ρ * ((j:ℝ) * θ/2))^2/(T * (j:ℝ)/(2*n))^2 := by
        rw [← sq_abs (Real.sin _)]
        gcongr
      have e : (ρ * ((j:ℝ) * θ/2))^2/(T * (j:ℝ)/(2*n))^2 = ρ^2*y^2 := by
        rw [← huw]; field_simp
      linarith
    have h4 : (1+ρ^2*y^2) * ((1+δ^2)/(1+ρ^2*δ^2)) ≤ 1+y^2 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have : δ^2 ≤ y^2 := by gcongr
      nlinarith
    have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_mul (by positivity) (by positivity)] at h5
    have h6 := Real.log_le_log (by positivity) h3
    unfold ro RR BB
    linarith
  · intro huwle
    unfold ro BB
    rw [← hy]
    generalize (j:ℝ) * θ/2 = u at *
    generalize T * (j:ℝ)/(2*n) = w at *
    have hs1 := Real.sin_gt_sub_cube hu0
    have hs2 : u*(1-u) ≤ Real.sin u := by nlinarith [pow_le_pow_of_le_one hu0.le (by linarith : u ≤ 1) (by norm_num : 2 ≤ 3), sq_nonneg u]
    have hs3 := sinh_le hw0.le (by linarith)
    have hshp : 0 < Real.sinh w := Real.sinh_pos_iff.2 hw0
    have h3 : κ * y^2 ≤ Real.sin u^2 / Real.sinh w^2 := by
      have h4 : y*(1-u-w) ≤ Real.sin u / Real.sinh w := by
        rw [← huw, le_div_iff₀ hshp]
        have h5 : 0 ≤ 1-u-w := by linarith
        calc u/w*(1-u-w) * Real.sinh w ≤ u/w*(1-u-w)*(w*(1+w)) := by gcongr
          _ = u*((1-u-w)*(1+w)) := by field_simp
          _ ≤ u*(1-u) := by gcongr; nlinarith [mul_pos hu0 hw0]
          _ ≤ _ := hs2
      rw [← div_pow]
      have h5 : 0 ≤ y*(1-u-w) := mul_nonneg hy0.le (by linarith)
      calc κ*y^2 ≤ (y*(1-u-w))^2 := by
            rw [mul_pow, mul_comm]
            gcongr
            nlinarith [sq_nonneg (u+w)]
        _ ≤ _ := by gcongr
    have h6 : κ*(1+y^2) ≤ 1 + Real.sin u^2 / Real.sinh w^2 := by linarith
    have h7 := Real.log_le_log (by positivity) h6
    rw [Real.log_mul (by positivity) (by positivity), hκ, Real.log_exp] at h7
    unfold RR
    linarith

lemma S_big {s l lam cn} (h : SD s l lam cn) {j : ℕ} (hj : j ∈ SS s (lam 0)) : s.card < j + 2*(s.card - lam 0) := by
  by_contra hc
  push Not at hc
  have h1 := h.Sle hj
  have h2 := (Finset.mem_sdiff.1 hj).2
  have hle : lam 0 ≤ s.card := by have := h.legsum; omega
  apply h2
  have hlt : lam 0 - j < lam 0 := by omega
  refine Finset.mem_image.2 ⟨lam 0 - j, Finset.mem_range.2 hlt, ?_⟩
  have h3 := h.hk0 hlt
  have h4 : cn (lam 0 - j) = 1 := by
    by_contra hne
    have h5 : (Finset.range (lam 0 - j + 1)).image (fun x => (1, x)) ⊆ nu s := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      have hx := Finset.mem_range.1 hx
      refine Finset.mem_filter.2 ⟨(h.col 1 x).2 ?_, by simp⟩
      have := h.canti x (lam 0 - j) (by omega)
      omega
    have h6 := Finset.card_le_card h5
    rw [Finset.card_image_of_injective _ (fun a b hab => (Prod.mk.inj hab).2), Finset.card_range, h.cardnu] at h6
    omega
  omega

lemma Ex_eq {s l lam cn} (h : SD s l lam cn) (T θ : ℝ) : Ex s T θ = ∑ j ∈ SS s (lam 0), ro s.card T θ j - ∑ p ∈ nu s, ro s.card T θ (hk s p) :=
  h.sumS (fun j => ro s.card T θ j)

set_option maxHeartbeats 1000000 in
lemma thin (δ : ℝ) (hδ : 0 < δ) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ T : ℝ, 0 < T → T ≤ 1 → ∃ (η : ℝ) (M : ℕ), 0 < η ∧
    ∀ s l lam cn, SD s l lam cn → straight s → ((s.card - lam 0 : ℕ) : ℝ) ≤ η * s.card → M ≤ s.card - lam 0 → ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → δ ≤ s.card * θ →
      Real.exp (Ex s T θ) ≤ C * Real.exp (-c * ((s.card - lam 0 : ℕ) : ℝ)) * (1/(s.card*θ)^2 + 1/s.card) := by
  obtain ⟨c0, κ, hc0, hκ0, hκ1, hUL⟩ := roUL δ hδ
  obtain ⟨c1, hc1, hc11, hcs⟩ := cos_sum κ hκ0
  refine ⟨min (c0/2) 1, 64 * Real.exp (2*c0) + 1, lt_min (by linarith) one_pos, by positivity, ?_⟩
  intro T hT hT1
  set K := Real.log (8/T) + 2 + (c1/4) * Real.log (2/c1) with hK
  refine ⟨min (κ/2) (min (1/4) (Real.exp (-(K*(8/c1))))), max 2 (Nat.ceil (8/c1)), lt_min (by linarith) (lt_min (by norm_num) (Real.exp_pos _)), ?_⟩
  intro s l lam cn h hs hη hM θ hθ hθ1 hδθ
  have hScard := h.cardS
  have hnucard := h.cardnu
  have hSbig : ∀ j ∈ SS s (lam 0), s.card < j + 2*(s.card - lam 0) := fun j hj => S_big h hj
  have hSle : ∀ j ∈ SS s (lam 0), 1 ≤ j ∧ j ≤ s.card := fun j hj => h.Sle hj
  have hnule : ∀ p ∈ nu s, hk s p ≤ (nu s).card := fun p hp => nu_le s hp
  have hnuin := nu_ineq h hs (Finset.card_pos.2 ⟨_, h.zero⟩ : 0 < s.card) (T := T) (θ := θ) hT
  have hnpos : 0 < s.card := Finset.card_pos.2 ⟨_, h.zero⟩
  rw [Ex_eq h]
  rw [hnucard] at hnule hnuin
  generalize hn : s.card = n at *
  generalize hmm : n - lam 0 = m at *
  have hnr : (0:ℝ) < n := by exact_mod_cast hnpos
  have hm2 : 2 ≤ m := (le_max_left _ _).trans hM
  have hm8 : 8/c1 ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hM)
  have hmr : (2:ℝ) ≤ m := by exact_mod_cast hm2
  have hη1 : (m:ℝ) ≤ κ/2*n := hη.trans (by gcongr; exact min_le_left _ _)
  have hη2 : (m:ℝ) ≤ 1/4*n := hη.trans (by gcongr; exact (min_le_right _ _).trans (min_le_left _ _))
  have hη3 : (m:ℝ) ≤ Real.exp (-(K*(8/c1)))*n := hη.trans (by gcongr; exact (min_le_right _ _).trans (min_le_right _ _))
  have h4m : 4*m ≤ n := by have : 4*(m:ℝ) ≤ n := by linarith
                           exact_mod_cast this
  have hSn : ∀ j ∈ SS s (lam 0), n ≤ 2*j := fun j hj => by have := hSbig j hj; omega
  have hSlog : ∀ j ∈ SS s (lam 0), ro n T θ j ≤ Real.log (8/T) := by
    intro j hj
    have hj2 : (n:ℝ) ≤ 2*j := by exact_mod_cast hSn j hj
    have hj3 : (j:ℝ) ≤ n := by exact_mod_cast (hSle j hj).2
    have hj0 : (0:ℝ) < j := by linarith
    refine (RR_le_log _ _ (by positivity) ?_).trans ?_
    · rw [div_le_one (by positivity)]; nlinarith
    · apply Real.log_le_log (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 8 * (T*j/(2*n)) = T*(4*j/n) := by field_simp; norm_num
      rw [this]
      have : 2 ≤ 4*(j:ℝ)/n := by rw [le_div_iff₀ hnr]; linarith
      nlinarith
  rcases le_total (m*θ) κ with hθm | hθm
  · -- inner arc
    have h1 : ∑ p ∈ nu s, (BB n T θ - c0/4) ≤ ∑ p ∈ nu s, ro n T θ (hk s p) := by
      apply Finset.sum_le_sum
      intro p hp
      apply (hUL n T θ (hk s p) hnpos hT hT1 hθ hδθ (hk_pos s p)).2
      have h2 : (hk s p:ℝ) ≤ m := by exact_mod_cast hnule p hp
      have h3 : T*(hk s p:ℝ)/(2*n) ≤ κ/4 := by
        rw [div_le_iff₀ (by positivity)]
        have : T*(hk s p:ℝ) ≤ 1*m := by gcongr
        nlinarith
      have h4 : (hk s p:ℝ)*θ ≤ m*θ := by gcongr
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, hnucard] at h1
    -- pick two elements
    obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (hScard ▸ hm2 : 2 ≤ (SS s (lam 0)).card)
    have h2 : ∑ j ∈ SS s (lam 0) \ A, ro n T θ j ≤ ∑ j ∈ SS s (lam 0) \ A, (BB n T θ - c0) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj := (Finset.mem_sdiff.1 hj).1
      exact (hUL n T θ j hnpos hT hT1 hθ hδθ (hSle j hj).1).1 (hSn j hj)
    have hy : Real.log (n*θ/T) ≤ BB n T θ := by
      unfold BB
      have : (n*θ/T)^2 ≤ 1 + (n*θ/T)^2 := by linarith
      have := Real.log_le_log (by positivity) this
      rw [Real.log_pow] at this
      push_cast at this; linarith
    have h3 : ∑ j ∈ A, ro n T θ j ≤ ∑ j ∈ A, (BB n T θ + Real.log (8/(n*θ))) := by
      apply Finset.sum_le_sum
      intro j hj
      have h5 := hSlog j (hA hj)
      have h6 : Real.log (8/T) = Real.log (n*θ/T) + Real.log (8/(n*θ)) := by
        rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      linarith
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hA, hScard, hAc, Nat.cast_sub hm2] at h2
    rw [Finset.sum_const, nsmul_eq_mul, hAc] at h3
    have h4 := Finset.sum_sdiff (f := fun j => ro n T θ j) hA
    push_cast at h2 h3
    have h5 : ∑ j ∈ SS s (lam 0), ro n T θ j - ∑ p ∈ nu s, ro n T θ (hk s p) ≤ -(c0/2)*m + 2*c0 + 2*Real.log (8/(n*θ)) := by
      nlinarith
    refine (Real.exp_le_exp.2 h5).trans ?_
    rw [Real.exp_add, Real.exp_add]
    have h6 : Real.exp (2*Real.log (8/(n*θ))) = 64 * (1/(n*θ)^2) := by
      have : 2*Real.log (8/(n*θ)) = Real.log ((8/(n*θ))^2) := by rw [Real.log_pow]; push_cast; ring
      rw [this, Real.exp_log (by positivity)]; field_simp; norm_num
    rw [h6]
    have h7 : Real.exp (-(c0/2)*m) ≤ Real.exp (-min (c0/2) 1*m) := by
      apply Real.exp_le_exp.2
      have : min (c0/2) 1 * m ≤ c0/2*m := by gcongr; exact min_le_left _ _
      linarith
    have h8 : 0 ≤ 1/((n:ℝ)*θ)^2 := by positivity
    have h9 : 0 ≤ 1/(n:ℝ) := by positivity
    have h10 := Real.exp_pos (-min (c0/2) 1*m)
    have h11 := Real.exp_pos (2*c0)
    calc _ ≤ Real.exp (-min (c0/2) 1*m) * Real.exp (2*c0) * (64*(1/((n:ℝ)*θ)^2)) := by gcongr
      _ = (64*Real.exp (2*c0)) * Real.exp (-min (c0/2) 1*m) * (1/((n:ℝ)*θ)^2) := by ring
      _ ≤ _ := by gcongr <;> linarith
  · -- outer arc
    have h1 : ∑ j ∈ SS s (lam 0), ro n T θ j ≤ m * Real.log (8/T) := by
      have := Finset.sum_le_sum hSlog
      rwa [Finset.sum_const, nsmul_eq_mul, hScard] at this
    set q := Real.log (n/m) with hq
    have hq1 : K*(8/c1) ≤ q := by
      rw [hq, Real.le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
      calc _ ≤ Real.exp (K*(8/c1)) * (Real.exp (-(K*(8/c1)))*n) := by gcongr
        _ = (Real.exp (K*(8/c1)) * Real.exp (-(K*(8/c1))))*n := by ring
        _ = n := by rw [← Real.exp_add]; simp
    have hq0 : 0 ≤ q := Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith)
    have h2 := hcs m θ θ hm2 hθ hθ1 hθm
    set g : ℕ → ℝ := fun j => if c1/2 ≤ |Real.sin (((j+1:ℕ):ℝ)*θ/2)| then 1 else 0 with hg
    have h3 : ∀ j ∈ Finset.range m, 1 - Real.cos (j*θ+θ) ≤ 2 * g j + c1/2 := by
      intro j _
      have h8 := Real.cos_two_mul (((j+1:ℕ):ℝ)*θ/2)
      have h9 := Real.sin_sq_add_cos_sq (((j+1:ℕ):ℝ)*θ/2)
      rw [show 2*(((j+1:ℕ):ℝ)*θ/2) = j*θ+θ by push_cast; ring] at h8
      rw [hg]; dsimp only
      split_ifs with h10
      · nlinarith [sq_nonneg (Real.cos (((j+1:ℕ):ℝ)*θ/2))]
      · push Not at h10
        have : Real.sin (((j+1:ℕ):ℝ)*θ/2)^2 ≤ (c1/2)^2 := by rw [← sq_abs]; gcongr
        nlinarith
    have h4 := h2.trans (Finset.sum_le_sum h3)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h4
    have h5 : ∀ j ∈ Finset.range m, (q - Real.log (2/c1)) * g j ≤ ro n T θ (j+1) := by
      intro j hj
      rw [hg]; dsimp only
      split_ifs with h10
      · have hjm : ((j+1:ℕ):ℝ) ≤ m := by exact_mod_cast Finset.mem_range.1 hj
        have hj0 : (0:ℝ) < ((j+1:ℕ):ℝ) := by positivity
        have hTj : T*((j+1:ℕ):ℝ) ≤ 1*m := by gcongr
        refine le_trans ?_ (RR_ge _ _ (by positivity) ?_ (c1/2) (by positivity) h10)
        · rw [mul_one, hq, ← Real.log_div (by positivity) (by positivity)]
          apply Real.log_le_log (by positivity)
          have e : (n:ℝ)/m/(2/c1) = c1/2/(m/n) := by field_simp
          rw [e]
          gcongr
          have e2 : 2*(T*((j+1:ℕ):ℝ)/(2*n)) = T*((j+1:ℕ):ℝ)/n := by field_simp
          rw [e2]; gcongr; linarith
        · rw [div_le_one (by positivity)]; linarith
      · rw [mul_zero]; exact RR_nonneg _ _
    have h6 := Finset.sum_le_sum h5
    rw [← Finset.mul_sum] at h6
    have hlogc : 0 ≤ Real.log (2/c1) := Real.log_nonneg (by rw [le_div_iff₀ hc1]; linarith)
    have hKq : K ≤ (c1/8)*q := by
      have := mul_le_mul_of_nonneg_left hq1 (by positivity : 0 ≤ c1/8)
      have e : c1/8*(K*(8/c1)) = K := by field_simp
      linarith
    have hlog8 : 0 ≤ Real.log (8/T) := Real.log_nonneg (by rw [le_div_iff₀ hT]; linarith)
    have hK' : Real.log (8/T) + 2 + (c1/4)*Real.log (2/c1) ≤ (c1/8)*q := by rw [← hK]; exact hKq
    have hqc : 0 ≤ q - Real.log (2/c1) := by nlinarith
    have hG : c1/4*m ≤ ∑ j ∈ Finset.range m, g j := by linarith
    have h7 := (mul_le_mul_of_nonneg_left hG hqc).trans (h6.trans hnuin)
    have hc8 : 1 ≤ c1/8*m := by
      rw [div_le_iff₀ hc1] at hm8; linarith
    have hlogn : Real.log n ≤ q + m := by
      have e : Real.log n = q + Real.log m := by
        rw [hq, ← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
      have := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < m)
      linarith
    have h8 : ∑ j ∈ SS s (lam 0), ro n T θ j - ∑ p ∈ nu s, ro n T θ (hk s p) ≤ -m - Real.log n := by
      have h9 := mul_le_mul_of_nonneg_left hK' (by positivity : (0:ℝ) ≤ m)
      have h10 := mul_le_mul_of_nonneg_right hc8 hq0
      nlinarith
    refine (Real.exp_le_exp.2 h8).trans ?_
    rw [Real.exp_sub, Real.exp_log hnr]
    have h9 : Real.exp (-(m:ℝ)) ≤ Real.exp (-min (c0/2) 1*m) := by
      apply Real.exp_le_exp.2
      have : min (c0/2) 1 * m ≤ 1*m := by gcongr; exact min_le_right _ _
      linarith
    have h10 : 0 ≤ 1/((n:ℝ)*θ)^2 := by positivity
    have h11 := Real.exp_pos (-min (c0/2) 1*m)
    have h12 := Real.exp_pos (2*c0)
    calc _ = 1 * Real.exp (-(m:ℝ)) * (1/n) := by ring
      _ ≤ (64*Real.exp (2*c0)+1) * Real.exp (-min (c0/2) 1*m) * (1/((n:ℝ)*θ)^2 + 1/n) := by gcongr <;> linarith

lemma exp_period (m : ℤ) : ∫ x in (-Real.pi)..Real.pi, Complex.exp (Complex.I * m * x) = if m = 0 then ((2 * Real.pi : ℝ):ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
    ring
  · have hc : Complex.I * (m:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hm)
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * m * (Real.pi:ℝ)) = Complex.exp (Complex.I * m * ((-Real.pi : ℝ):ℂ)) := by
      have h1 := (Complex.exp_periodic.int_mul m) (Complex.I * m * ((-Real.pi : ℝ):ℂ))
      rw [← h1]; congr 1; push_cast; ring
    rw [this]; simp

lemma Ph_twist (s : Diagram) (k : ℤ) (z : ℂ) : Ph s z * Complex.exp (-Complex.I * (((k:ℝ) - avg s : ℝ):ℂ) * z) =
    (∑ f ∈ tabs s, Complex.exp (Complex.I * (((major f : ℤ) - k : ℤ):ℂ) * z)) / (tabs s).card := by
  unfold Ph
  rw [div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma prob_int (s : Diagram) (k : ℤ) : ∫ x in (-Real.pi)..Real.pi, Ph s x * Complex.exp (-Complex.I * (((k:ℝ) - avg s : ℝ):ℂ) * x) =
    ((2 * Real.pi * ((((tabs s).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s).card) : ℝ):ℂ) := by
  simp only [Ph_twist]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_finset_sum (fun f _ => Continuous.intervalIntegrable (by fun_prop) _ _),
    Finset.sum_congr rfl (fun f _ => exp_period _)]
  have : ∀ f ∈ tabs s, (if ((major f : ℤ) - k) = 0 then ((2 * Real.pi : ℝ):ℂ) else 0) = ((2 * Real.pi : ℝ):ℂ) * (if (major f : ℤ) = k then 1 else 0) := by
    intro f _
    by_cases h : (major f : ℤ) = k
    · rw [if_pos (by omega), if_pos h, mul_one]
    · rw [if_neg (by omega), if_neg h, mul_zero]
  rw [Finset.sum_congr rfl this, ← Finset.mul_sum, Finset.sum_boole]
  push_cast
  ring

lemma Ph_per (s : Diagram) (k : ℤ) (z : ℂ) :
    Ph s (z + 2 * Real.pi) * Complex.exp (-Complex.I * (((k:ℝ) - avg s : ℝ):ℂ) * (z + 2 * Real.pi)) =
      Ph s z * Complex.exp (-Complex.I * (((k:ℝ) - avg s : ℝ):ℂ) * z) := by
  rw [Ph_twist, Ph_twist]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  have h1 := (Complex.exp_periodic.int_mul ((major f : ℤ) - k)) (Complex.I * (((major f : ℤ) - k : ℤ):ℂ) * z)
  rw [← h1]; congr 1; push_cast; ring

lemma im_dense : Dense {z : ℂ | z.im ≠ 0} := by
  rw [Metric.dense_iff]
  intro z r hr
  by_cases h : z.im = 0
  · refine ⟨z + ((r/2 : ℝ):ℂ) * Complex.I, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    · simp [h]; linarith
  · exact ⟨z, Metric.mem_ball_self hr, h⟩

lemma Ph_FF (s : Diagram) (z : ℂ) : Ph s z = FF s (Complex.exp (Complex.I * z)) * Complex.exp (-(Complex.I * avg s * z)) / (tabs s).card := by
  unfold Ph FF
  rw [Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; ring

lemma Ph_cont (s : Diagram) : Differentiable ℂ (Ph s) := by unfold Ph; fun_prop

lemma inv_prod {ι : Type} (A : Finset ι) (g : ι → ℕ) (z : ℂ) : ∏ a ∈ A, (1 - Complex.exp (Complex.I * -z)^g a) =
    (-1)^A.card * Complex.exp (-(Complex.I * z * ((∑ a ∈ A, (g a:ℝ) : ℝ):ℂ))) * ∏ a ∈ A, (1 - Complex.exp (Complex.I * z)^g a) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ih]
    have e1 : Complex.exp (-(Complex.I * z * (((g a:ℝ) + ∑ x ∈ A, (g x:ℝ) : ℝ):ℂ))) = Complex.exp (Complex.I * -z)^g a * Complex.exp (-(Complex.I * z * ((∑ x ∈ A, (g x:ℝ) : ℝ):ℂ))) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (Complex.I * -z)^g a * Complex.exp (Complex.I * z)^g a = 1 := by
      rw [← mul_pow, ← Complex.exp_add]; simp
    rw [e1, pow_succ]
    linear_combination (-(-1)^A.card * Complex.exp (-(Complex.I * z * ((∑ x ∈ A, (g x:ℝ) : ℝ):ℂ))) * ∏ a ∈ A, (1 - Complex.exp (Complex.I * z)^g a)) * e2

lemma Ph_even {s0 : Diagram} {s l lam cn} (h0 : straight s0) (h : SD s l lam cn) (hc : s.card = s0.card)
    (hp : ∀ z : ℂ, ∏ p ∈ s, (1 - z ^ hk s p) = ∏ p ∈ s0, (1 - z ^ hk s0 p)) (z : ℂ) : Ph s0 (-z) = Ph s0 z := by
  obtain ⟨_, _, _, b, hb, hav⟩ := small_arc h0 h hc hp
  have := Continuous.ext_on im_dense (f := fun z => Ph s0 (-z)) (g := fun z => Ph s0 z)
    ((Ph_cont s0).continuous.comp continuous_neg) (Ph_cont s0).continuous (by
      intro z hz
      dsimp only
      have hne : ∏ p ∈ nu s, (1 - Complex.exp (Complex.I * z) ^ hk s p) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.2
        intro p _ h1
        have h2 := congrArg norm (sub_eq_zero.1 h1)
        rw [norm_pow, norm_one, Complex.norm_exp] at h2
        have h3 : (Complex.I * z).re = -z.im := by simp
        rw [h3] at h2
        have h4 := (pow_eq_one_iff_of_nonneg (Real.exp_pos _).le (by have := hk_pos s p; omega)).1 h2.symm
        rw [Real.exp_eq_one_iff] at h4
        exact hz (by linarith)
      have h1 := hb (Complex.exp (Complex.I * z))
      have h2 := hb (Complex.exp (Complex.I * -z))
      have i1 := inv_prod (nu s) (fun p => hk s p) z
      have i2 := inv_prod (SS s (lam 0)) (fun j => j) z
      rw [h.cardnu] at i1
      rw [h.cardS] at i2
      rw [i1, i2] at h2
      rw [Ph_FF, Ph_FF]
      congr 1
      have hsg : ((-1:ℂ))^(s.card - lam 0) ≠ 0 := pow_ne_zero _ (by norm_num)
      have hE := Complex.exp_ne_zero (-(Complex.I * z * ((∑ p ∈ nu s, (hk s p:ℝ) : ℝ):ℂ)))
      apply mul_right_cancel₀ (mul_ne_zero (mul_ne_zero hsg hE) hne)
      rw [← Complex.exp_nat_mul] at h1 h2
      have e : Complex.exp ((b:ℂ) * (Complex.I * -z)) * Complex.exp (-(Complex.I * z * ((∑ j ∈ SS s (lam 0), (j:ℝ) : ℝ):ℂ))) * Complex.exp (-(Complex.I * avg s0 * -z)) =
          Complex.exp ((b:ℂ) * (Complex.I * z)) * Complex.exp (-(Complex.I * avg s0 * z)) * Complex.exp (-(Complex.I * z * ((∑ p ∈ nu s, (hk s p:ℝ) : ℝ):ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        rw [hav]; push_cast; ring
      linear_combination Complex.exp (-(Complex.I * avg s0 * -z)) * h2 + (-1:ℂ)^(s.card - lam 0) * (∏ j ∈ SS s (lam 0), (1 - Complex.exp (Complex.I * z)^j)) * e -
        (-1:ℂ)^(s.card - lam 0) * Complex.exp (-(Complex.I * z * ((∑ p ∈ nu s, (hk s p:ℝ) : ℝ):ℂ))) * Complex.exp (-(Complex.I * avg s0 * z)) * h1)
  exact congrFun this z

noncomputable def EP (z : ℂ) (n : ℕ) : Polynomial ℂ := ∏ j ∈ Finset.range n, (1 + Polynomial.C (z^(j+1)) * Polynomial.X)

lemma EP_succ (z : ℂ) (n k : ℕ) : (EP z (n+1)).coeff (k+1) = (EP z n).coeff (k+1) + z^(n+1) * (EP z n).coeff k := by
  unfold EP
  rw [Finset.prod_range_succ, mul_add, mul_one, Polynomial.coeff_add]
  congr 1
  rw [← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, mul_comm]

lemma EP_zero (z : ℂ) (n : ℕ) : (EP z n).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]; unfold EP; simp [Polynomial.eval_prod]

lemma EP_prod (z : ℂ) (n : ℕ) : ∀ m, (EP z n).coeff m * ∏ j ∈ Finset.range m, (1 - z^(j+1)) =
    z^(∑ j ∈ Finset.range m, (j+1)) * ∏ j ∈ Finset.range m, (1 - z^(n-j)) := by
  induction n with
  | zero =>
    intro m
    cases m with
    | zero => simp [EP]
    | succ m =>
      rw [Finset.prod_range_succ']
      simp [EP, Polynomial.coeff_one]
  | succ n ih =>
    intro m
    cases m with
    | zero => simp [EP_zero]
    | succ k =>
      have h1 := ih (k+1)
      have h2 := ih k
      rw [EP_succ, add_mul, h1, Finset.prod_range_succ' (fun j => 1 - z^(n+1-j)), Finset.prod_range_succ (fun j => 1 - z^(j+1)),
        Finset.prod_range_succ (fun j => 1 - z^(n-j)), Finset.sum_range_succ]
      have h3 : ∀ j, n + 1 - (j+1) = n - j := by intro j; omega
      simp only [h3, Nat.sub_zero]
      have h4 : (∏ j ∈ Finset.range k, (1 - z^(n-j))) * (z^(k+1) * z^(n-k)) = (∏ j ∈ Finset.range k, (1 - z^(n-j))) * z^(n+1) := by
        by_cases hk : k ≤ n
        · rw [← pow_add]; congr 2; omega
        · have : ∏ j ∈ Finset.range k, (1 - z^(n-j)) = 0 := Finset.prod_eq_zero (Finset.mem_range.2 (by omega : n < k)) (by simp)
          rw [this]; simp
      rw [pow_add]
      linear_combination z^(n+1) * (1 - z^(k+1)) * h2 - z^(∑ j ∈ Finset.range k, (j+1)) * h4

lemma EP_lower (r x : ℝ) (hr : 0 ≤ r) (hx : 0 ≤ x) (n : ℕ) (h : ∀ j < n, x ≤ r^(j+1)) :
    ∀ m, ∃ e : ℝ, (EP (r:ℂ) n).coeff m = e ∧ x^m * (n.choose m) ≤ e := by
  induction n with
  | zero =>
    intro m
    cases m with
    | zero => exact ⟨1, by simp [EP], by simp⟩
    | succ m => exact ⟨0, by simp [EP, Polynomial.coeff_one], by simp⟩
  | succ n ih =>
    intro m
    have ih := ih (fun j hj => h j (by omega))
    cases m with
    | zero => exact ⟨1, by simp [EP_zero], by simp⟩
    | succ k =>
      obtain ⟨e1, h1, h2⟩ := ih k
      obtain ⟨e2, h3, h4⟩ := ih (k+1)
      refine ⟨e2 + r^(n+1)*e1, by rw [EP_succ, h1, h3]; push_cast; ring, ?_⟩
      have h5 := h n (by omega)
      have h6 : 0 ≤ x^k * (n.choose k) := by positivity
      have h7 := mul_le_mul h5 h2 h6 (by positivity)
      rw [Nat.choose_succ_succ]; push_cast
      rw [pow_succ] at h4 ⊢
      nlinarith

lemma coeff_cauchy (P : Polynomial ℂ) (R C : ℝ) (hR : 0 < R) (h : ∀ w : ℂ, ‖w‖ = R → ‖P.eval w‖ ≤ C) (m : ℕ) : ‖P.coeff m‖ * R^m ≤ C := by
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := R) (C := C) (f := fun w => P.eval w) m hR
    (P.differentiable.diffContOnCl) (fun z hz => h z (by simpa using hz))
  have h2 : ∀ k : ℕ, iteratedDeriv k (fun w => P.eval w) = fun w => ((Polynomial.derivative)^[k] P).eval w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, ih]; ext w; rw [Polynomial.deriv, Function.iterate_succ_apply']
  rw [h2] at h1
  dsimp only at h1
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self, nsmul_eq_mul, norm_mul,
    le_div_iff₀ (by positivity)] at h1
  simp only [Complex.norm_natCast] at h1
  have h3 : (0:ℝ) < m.factorial := by positivity
  apply le_of_mul_le_mul_left _ h3
  linarith

lemma choose_max (m L : ℕ) : ((m:ℝ)+L)^(m+L) ≤ (m+L+1) * ((m+L).choose m * (m:ℝ)^m * (L:ℝ)^L) := by
  set a : ℕ → ℕ := fun k => (m+L).choose k * m^k * L^(m+L-k) with ha
  have hstep : ∀ k, k < m + L → (k+1) * L * a (k+1) = (m+L-k) * m * a k := by
    intro k hk
    have h1 := Nat.choose_succ_right_eq (m+L) k
    obtain ⟨d, hd⟩ : ∃ d, m + L = k + 1 + d := ⟨m+L-k-1, by omega⟩
    have h2 : m + L - k = d + 1 := by omega
    have h3 : m + L - (k+1) = d := by omega
    simp only [ha, h3, h2] at h1 ⊢
    rw [pow_succ, pow_succ]
    linear_combination (L * m^k * m * L^d) * h1
  have hup : ∀ k, k < m → a k ≤ a (k+1) := by
    intro k hk
    have h1 := hstep k (by omega)
    by_contra hc
    push Not at hc
    have h2 : (k+1) * L < (m+L-k) * m := by
      have : L + 1 ≤ m + L - k := by omega
      calc (k+1) * L ≤ m * L := by gcongr; omega
        _ < (L+1) * m := by nlinarith
        _ ≤ _ := by gcongr
    have : (k+1) * L * a (k+1) < (m+L-k) * m * a k := by
      calc _ ≤ (k+1)*L * a k := by gcongr
        _ < _ := by apply Nat.mul_lt_mul_of_pos_right h2; omega
    omega
  have hdn : ∀ k, m ≤ k → k < m + L → a (k+1) ≤ a k := by
    intro k hk hk2
    have h1 := hstep k hk2
    by_contra hc
    push Not at hc
    have hL : 0 < L := by omega
    have h2 : (m+L-k) * m ≤ (k+1) * L := by
      calc (m+L-k) * m ≤ L * (k+1) := by apply Nat.mul_le_mul <;> omega
        _ = _ := by ring
    have : (m+L-k) * m * a k < (k+1) * L * a (k+1) := by
      calc _ ≤ (k+1)*L * a k := by gcongr
        _ < _ := by apply Nat.mul_lt_mul_of_pos_left hc; positivity
    omega
  have h1 : ∀ d, d ≤ m → a (m-d) ≤ a m := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih => intro hd; refine le_trans ?_ (ih (by omega)); have := hup (m-(d+1)) (by omega); rwa [show m-(d+1)+1 = m-d by omega] at this
  have h2 : ∀ d, d ≤ L → a (m+d) ≤ a m := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih => intro hd; exact (hdn (m+d) (by omega) (by omega)).trans (ih (by omega))
  have h3 : ∀ k ∈ Finset.range (m+L+1), a k ≤ a m := by
    intro k hk
    have := Finset.mem_range.1 hk
    rcases le_total k m with h | h
    · have := h1 (m-k) (by omega); rwa [show m-(m-k) = k by omega] at this
    · have := h2 (k-m) (by omega); rwa [show m+(k-m) = k by omega] at this
  have h4 : (m+L)^(m+L) = ∑ k ∈ Finset.range (m+L+1), a k := by
    rw [add_pow]; apply Finset.sum_congr rfl; intro k _; simp only [ha, Nat.cast_id]; ring
  have h5 := Finset.sum_le_sum h3
  rw [← h4, Finset.sum_const, Finset.card_range, smul_eq_mul] at h5
  simp only [ha, Nat.add_sub_cancel_left] at h5
  exact_mod_cast h5

lemma fac_bd (a ψ κ : ℝ) (ha : 0 ≤ a) (hκ : κ * (1+a)^2 ≤ a) :
    ‖1 + (a:ℂ) * Complex.exp ((ψ:ℂ) * Complex.I)‖ ≤ (1+a) * Real.exp (-(κ * (1 - Real.cos ψ))) := by
  apply le_of_sq_le_sq _ (by positivity)
  have h1 : ‖1 + (a:ℂ) * Complex.exp ((ψ:ℂ) * Complex.I)‖^2 = (1+a)^2 - 2*a*(1 - Real.cos ψ) := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.add_im, Complex.one_im, Complex.mul_im]
    nlinarith [Real.sin_sq_add_cos_sq ψ]
  have h2 : 0 ≤ 1 - Real.cos ψ := by linarith [Real.cos_le_one ψ]
  have h3 := Real.add_one_le_exp (-(2*(κ * (1 - Real.cos ψ))))
  rw [h1, mul_pow, ← Real.exp_nat_mul]
  have h4 : ((2:ℕ):ℝ) * -(κ * (1 - Real.cos ψ)) = -(2*(κ * (1 - Real.cos ψ))) := by push_cast; ring
  rw [h4]
  have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg (1+a))
  nlinarith [mul_le_mul_of_nonneg_right hκ h2]

lemma EP_upper (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (T θ y : ℝ), 2 ≤ n → 0 < T → T ≤ 1 → 0 < θ → θ ≤ Real.pi → δ ≤ n*θ →
    ε ≤ y → y ≤ 1/ε → ∀ m, ‖(EP (Complex.exp (((-(T/n) : ℝ):ℂ) + (θ:ℂ) * Complex.I)) n).coeff m‖ * y^m ≤ (1+y)^n * Real.exp (-c * n) := by
  obtain ⟨c0, hc0, _, H⟩ := cos_sum δ hδ
  have hκ : 0 < (ε/3)/(1+1/ε)^2 := by positivity
  refine ⟨(ε/3)/(1+1/ε)^2 * c0, by positivity, ?_⟩
  intro n T θ y hn hT hT1 hθ hθ1 hδn hy hy1 m
  have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hy0 : 0 < y := by linarith
  generalize hκe : (ε/3)/(1+1/ε)^2 = κ at *
  apply coeff_cauchy _ _ _ hy0
  intro v hv
  have hv' : v = (y:ℂ) * Complex.exp ((Complex.arg v : ℂ) * Complex.I) := by
    rw [← hv]; exact (Complex.norm_mul_exp_arg_mul_I v).symm
  generalize Complex.arg v = φ at hv'
  unfold EP
  rw [Polynomial.eval_prod, norm_prod]
  have h1 : ∀ j ∈ Finset.range n, ‖Polynomial.eval v (1 + Polynomial.C (Complex.exp (((-(T/n) : ℝ):ℂ) + (θ:ℂ) * Complex.I)^(j+1)) * Polynomial.X)‖ ≤
      (1+y) * Real.exp (-(κ * (1 - Real.cos (j*θ + (θ+φ))))) := by
    intro j hj
    have hj := Finset.mem_range.1 hj
    have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    set a := y * Real.exp (-(T/n) * (j+1)) with ha
    have e1 : Real.exp (-(T/n) * (j+1)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ T/n * (j+1) := by positivity
      linarith
    have e2 : 1/3 ≤ Real.exp (-(T/n) * (j+1)) := by
      have h1 : -1 ≤ -(T/n) * (j+1) := by
        have : T/n*(j+1) ≤ 1 := by
          rw [div_mul_eq_mul_div, div_le_one hn']; nlinarith
        linarith
      refine le_trans ?_ (Real.exp_le_exp.2 h1)
      rw [Real.exp_neg, one_div]
      apply inv_anti₀ (Real.exp_pos _)
      linarith [Real.exp_one_lt_d9]
    have a1 : a ≤ y := by rw [ha]; nlinarith
    have a2 : ε/3 ≤ a := by rw [ha]; nlinarith
    have a0 : 0 ≤ a := by positivity
    have hka : κ * (1+a)^2 ≤ a := by
      refine le_trans ?_ a2
      have : (1+a)^2 ≤ (1+1/ε)^2 := by gcongr; linarith
      calc κ * (1+a)^2 ≤ κ * (1+1/ε)^2 := by gcongr
        _ = ε/3 := by rw [← hκe]; field_simp
    have h2 := fac_bd a (j*θ + (θ+φ)) κ a0 hka
    have h3 : Polynomial.eval v (1 + Polynomial.C (Complex.exp (((-(T/n) : ℝ):ℂ) + (θ:ℂ) * Complex.I)^(j+1)) * Polynomial.X) =
        1 + (a:ℂ) * Complex.exp (((j*θ + (θ+φ) : ℝ):ℂ) * Complex.I) := by
      simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [hv', ha]
      push_cast
      rw [← Complex.exp_nat_mul]
      congr 1
      rw [mul_assoc, ← Complex.exp_add, mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [h3]
    refine h2.trans ?_
    gcongr
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) h1).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum]
  have h2 := H n θ (θ+φ) hn hθ hθ1 hδn
  gcongr
  rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
  nlinarith

lemma qbin (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∀ (n m L : ℕ) (T θ : ℝ), n = m + L → 0 < m → 0 < L → 0 < T → T ≤ 1 →
    0 < θ → θ ≤ Real.pi → δ ≤ n*θ → ε * L ≤ m → ε * m ≤ L →
    ∑ j ∈ Finset.range m, ro n T θ (n-j) - ∑ j ∈ Finset.range m, ro n T θ (j+1) ≤ T*m + Real.log (n+1) - c*n := by
  obtain ⟨c, hc, H⟩ := EP_upper δ ε hδ hε
  refine ⟨c, hc, ?_⟩
  intro n m L T θ hn hm hL hT hT1 hθ hθ1 hδn he1 he2
  have hn0 : 0 < n := by omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hn0
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have hnR : (n:ℝ) = m + L := by exact_mod_cast hn
  have hup := H n T θ (m/L) (by omega) hT hT1 hθ hθ1 hδn (by rw [le_div_iff₀ hL']; exact he1)
    (by rw [div_le_div_iff₀ hL' hε]; linarith) m
  set w := Complex.exp (((-(T/n) : ℝ):ℂ) + (θ:ℂ) * Complex.I) with hw
  set r := Real.exp (-(T/n)) with hr
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := by rw [hr, Real.exp_lt_one_iff]; have : 0 < T/n := by positivity
                         linarith
  have hwr : ‖w‖ = r := by rw [hw, Complex.norm_exp]; simp [hr]
  obtain ⟨e, he, hel⟩ := EP_lower r (Real.exp (-T)) hr0.le (Real.exp_pos _).le n (by
    intro j hj
    have hj' : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    rw [hr, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.2
    push_cast
    have : T/n*(j+1) ≤ T := by rw [div_mul_eq_mul_div, div_le_iff₀ hn']; nlinarith
    linarith) m
  have hch : (0:ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos (by omega)
  have he0 : 0 < e := lt_of_lt_of_le (by positivity) hel
  have hp1 := congrArg norm (EP_prod w n m)
  have hp2 := EP_prod (r:ℂ) n m
  rw [he] at hp2
  have hp2' : e * ∏ j ∈ Finset.range m, (1 - r^(j+1)) = r^(∑ j ∈ Finset.range m, (j+1)) * ∏ j ∈ Finset.range m, (1 - r^(n-j)) := by exact_mod_cast hp2
  rw [norm_mul, norm_mul, norm_pow, hwr, norm_prod, norm_prod,
    Finset.prod_congr rfl (fun j _ => norm_one_sub hn0 hT (θ := θ) (j := j+1) (by omega)),
    Finset.prod_congr rfl (fun j hj => norm_one_sub hn0 hT (θ := θ) (j := n-j) (by have := Finset.mem_range.1 hj; omega)),
    Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum, ← Real.exp_sum, ← mul_assoc, ← mul_assoc, ← hp2'] at hp1
  have hA : 0 < ∏ j ∈ Finset.range m, (1 - r^(j+1)) := by
    apply Finset.prod_pos; intro j _
    have := pow_lt_one₀ hr0.le hr1 (by omega : j+1 ≠ 0)
    linarith
  generalize ∏ j ∈ Finset.range m, (1 - r^(j+1)) = A at *
  generalize ∑ j ∈ Finset.range m, ro n T θ (n-j) = S1 at *
  generalize ∑ j ∈ Finset.range m, ro n T θ (j+1) = S2 at *
  generalize ‖(EP w n).coeff m‖ = E at *
  have h1 : E * Real.exp S2 = e * Real.exp S1 := by
    apply mul_right_cancel₀ hA.ne'
    linarith
  have hcm := choose_max m L
  rw [← hn, ← hnR] at hcm
  have h2 : (1 + (m:ℝ)/L)^n ≤ (n+1) * n.choose m * ((m:ℝ)/L)^m := by
    have hLn : (0:ℝ) < (L:ℝ)^m * (L:ℝ)^L := by positivity
    apply le_of_mul_le_mul_right _ hLn
    calc (1 + (m:ℝ)/L)^n * ((L:ℝ)^m * (L:ℝ)^L) = ((1 + (m:ℝ)/L)*L)^n := by rw [mul_pow, hn, pow_add (L:ℝ)]
      _ = (n:ℝ)^n := by congr 1; rw [hnR]; field_simp; ring
      _ ≤ _ := hcm
      _ = _ := by rw [div_pow]; field_simp
  have hy : 0 < ((m:ℝ)/L)^m := by positivity
  have h3 : E ≤ (n+1) * n.choose m * Real.exp (-c*n) := by
    apply le_of_mul_le_mul_right _ hy
    refine hup.trans ?_
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-c*n)).le
    linarith
  have h4 : e * Real.exp S1 ≤ e * Real.exp (T*m + Real.log (n+1) - c*n + S2) := by
    rw [← h1]
    have h5 : Real.exp (T*m + Real.log (n+1) - c*n + S2) = Real.exp (T*m) * (n+1) * Real.exp (-c*n) * Real.exp S2 := by
      rw [show T*m + Real.log (n+1) - c*n + S2 = T*m + Real.log (n+1) + (-c*n) + S2 by ring, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log (by positivity)]
    rw [h5]
    have h6 : (n.choose m:ℝ) ≤ e * Real.exp (T*m) := by
      have h7 : Real.exp (-T)^m * Real.exp (T*m) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf; simp
      calc (n.choose m:ℝ) = (Real.exp (-T)^m * n.choose m) * Real.exp (T*m) := by linear_combination -(n.choose m:ℝ) * h7
        _ ≤ _ := by gcongr
    calc E * Real.exp S2 ≤ ((n+1) * (e * Real.exp (T*m)) * Real.exp (-c*n)) * Real.exp S2 := by
          gcongr; refine h3.trans ?_; gcongr
      _ = _ := by ring
  have h5 := Real.exp_le_exp.1 (le_of_mul_le_mul_left h4 he0)
  linarith

lemma exch_card {s l lam cn} (h : SD s l lam cn) : ((SS s (lam 0)).filter (· ≤ lam 0)).card ^ 2 ≤ s.card - lam 0 := by
  set H := (Finset.range (lam 0)).image (fun j => hk s (0, j)) with hH
  set J := (Finset.range (lam 0)).filter (fun j => lam 0 < hk s (0, j)) with hJ
  have hHc : H.card = lam 0 := by rw [hH, Finset.card_image_of_injOn h.hkinj, Finset.card_range]
  have h1 : (H.filter (fun x => ¬ x ≤ lam 0)).card ≤ J.card := by
    have : H.filter (fun x => ¬ x ≤ lam 0) ⊆ J.image (fun j => hk s (0, j)) := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx1
      exact Finset.mem_image.2 ⟨j, Finset.mem_filter.2 ⟨hj, by omega⟩, rfl⟩
    exact (Finset.card_le_card this).trans Finset.card_image_le
  have h2 := Finset.card_filter_add_card_filter_not (s := H) (fun x => x ≤ lam 0)
  have h3 : ((SS s (lam 0)).filter (· ≤ lam 0)).card + (H.filter (fun x => x ≤ lam 0)).card ≤ lam 0 := by
    rw [← Finset.card_union_of_disjoint]
    · have : (SS s (lam 0)).filter (· ≤ lam 0) ∪ H.filter (fun x => x ≤ lam 0) ⊆ Finset.Icc 1 (lam 0) := by
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · obtain ⟨a, b⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_Icc.2 ⟨(h.Sle a).1, b⟩
        · obtain ⟨a, b⟩ := Finset.mem_filter.1 hx
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 a
          exact Finset.mem_Icc.2 ⟨hk_pos _ _, b⟩
      simpa using Finset.card_le_card this
    · rw [Finset.disjoint_left]
      intro x hx hx2
      exact (Finset.mem_sdiff.1 (Finset.mem_filter.1 hx).1).2 (Finset.mem_filter.1 hx2).1
  have h4 : ((SS s (lam 0)).filter (· ≤ lam 0)).card ≤ J.card := by omega
  refine (Nat.pow_le_pow_left h4 2).trans ?_
  rcases J.eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp
  have hx := J.max'_mem h0
  set x := J.max' h0 with hxd
  obtain ⟨hx1, hx2⟩ := Finset.mem_filter.1 hx
  have hx1 := Finset.mem_range.1 hx1
  have h5 : J.card ≤ x + 1 := by
    have : J ⊆ Finset.range (x+1) := fun j hj => Finset.mem_range.2 (Nat.lt_succ_of_le (J.le_max' j hj))
    simpa using Finset.card_le_card this
  have h6 := h.hk0 hx1
  have h7 := h.legsum
  have h8 : (x+1)*(x+1) ≤ ∑ j ∈ Finset.range (lam 0), (cn j - 1) := by
    calc (x+1)*(x+1) = ∑ j ∈ Finset.range (x+1), (x+1) := by simp
      _ ≤ ∑ j ∈ Finset.range (x+1), (cn j - 1) := by
        apply Finset.sum_le_sum; intro j hj
        have := h.canti j x (by have := Finset.mem_range.1 hj; omega)
        omega
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have h9 : J.card^2 ≤ (x+1)^2 := Nat.pow_le_pow_left h5 2
  nlinarith [Nat.sub_add_cancel (show lam 0 ≤ s.card by omega)]

lemma exch {s l lam cn} (h : SD s l lam cn) (f : ℕ → ℝ) (B : ℝ) (hB : 0 ≤ B) (hf : ∀ j, 0 ≤ f j) (hfB : ∀ j, 1 ≤ j → j ≤ s.card → f j ≤ B) :
    ∑ j ∈ SS s (lam 0), f j ≤ ∑ j ∈ Finset.range (s.card - lam 0), f (s.card - j) + Real.sqrt ((s.card - lam 0 : ℕ):ℝ) * B := by
  rw [← Finset.sum_filter_add_sum_filter_not (SS s (lam 0)) (· ≤ lam 0), add_comm]
  apply add_le_add
  · rw [← Finset.sum_image (f := f) (g := fun j => s.card - j) (s := Finset.range (s.card - lam 0))]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hj
        have h3 := h.Sle h1
        exact Finset.mem_image.2 ⟨s.card - j, Finset.mem_range.2 (by omega), by omega⟩
      · intro j _ _; exact hf j
    · intro a ha b hb hab
      have ha := Finset.mem_range.1 ha
      have hb := Finset.mem_range.1 hb
      dsimp only at hab
      omega
  · refine (Finset.sum_le_card_nsmul _ _ B ?_).trans ?_
    · intro j hj
      have h3 := h.Sle (Finset.mem_filter.1 hj).1
      exact hfB j h3.1 h3.2
    · rw [nsmul_eq_mul]
      gcongr
      apply Real.le_sqrt_of_sq_le
      exact_mod_cast exch_card h

lemma log_ev (K c : ℝ) (hc : 0 < c) : ∃ M : ℕ, ∀ n : ℕ, M ≤ n → K + Real.log n ≤ c * Real.sqrt n := by
  have h1 := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).bound (show 0 < c/2 by positivity)
  have h2 := Real.tendsto_sqrt_atTop.eventually_ge_atTop (2*K/c)
  have h3 := tendsto_natCast_atTop_atTop (R := ℝ) |>.eventually (h1.and h2)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 h3
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨a, b⟩ := hM n hn
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at a
  have a' := (le_abs_self _).trans a
  rw [div_le_iff₀ hc] at b
  linarith

lemma mid (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) : ∃ c T0 : ℝ, 0 < c ∧ 0 < T0 ∧ ∀ T : ℝ, 0 < T → T ≤ T0 → ∃ M : ℕ,
    ∀ s l lam cn, SD s l lam cn → straight s → ε * s.card ≤ lam 0 → ε * s.card ≤ ((s.card - lam 0 : ℕ):ℝ) → M ≤ s.card - lam 0 →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → δ ≤ s.card * θ → Ex s T θ ≤ -c * s.card := by
  obtain ⟨c, hc, H⟩ := qbin δ ε hδ hε
  refine ⟨c/2, min 1 (c/4), by positivity, by positivity, ?_⟩
  intro T hT hTT
  have hT1 : T ≤ 1 := hTT.trans (min_le_left _ _)
  have hT2 : T ≤ c/4 := hTT.trans (min_le_right _ _)
  obtain ⟨M, hM⟩ := log_ev (Real.log (4/T)) (c/8) (by positivity)
  refine ⟨M+1, ?_⟩
  intro s l lam cn h hs h1 h2 hMm θ hθ hθ1 hδn
  have hn0 : 0 < s.card := by omega
  have hn1 : (1:ℝ) ≤ s.card := by exact_mod_cast hn0
  have hle : lam 0 ≤ s.card := by omega
  have hL : (0:ℝ) < lam 0 := lt_of_lt_of_le (by positivity) h1
  have hmn : ((s.card - lam 0 : ℕ):ℝ) ≤ s.card := by exact_mod_cast Nat.sub_le _ _
  have hq := H s.card (s.card - lam 0) (lam 0) T θ (by omega) (by omega) (by exact_mod_cast hL) hT hT1 hθ hθ1 hδn
    (le_trans (by gcongr) h2) (le_trans (by gcongr) h1)
  have hnu := nu_ineq h hs hn0 (θ := θ) hT
  rw [h.cardnu] at hnu
  have hlog4 : Real.log 2 ≤ Real.log (4/T) := by
    apply Real.log_le_log (by norm_num)
    rw [le_div_iff₀ hT]; linarith
  have hlog0 : 0 ≤ Real.log s.card := Real.log_nonneg hn1
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hex := exch h (ro s.card T θ) (Real.log (4/T) + Real.log s.card) (by linarith) (fun j => RR_nonneg _ _) (by
    intro j hj hjn
    refine (ro_le_log hT hT1 hj hjn).trans ?_
    gcongr
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    exact div_le_self (by linarith) hj')
  rw [Ex_eq h]
  have hB := hM s.card (by omega)
  have hs1 : 1 ≤ Real.sqrt s.card := by rw [Real.one_le_sqrt]; exact hn1
  have hsq := Real.mul_self_sqrt (show (0:ℝ) ≤ s.card by linarith)
  have hsm : Real.sqrt ((s.card - lam 0 : ℕ):ℝ) ≤ Real.sqrt s.card := Real.sqrt_le_sqrt hmn
  have hl1 : Real.log (s.card + 1) ≤ Real.log (4/T) + Real.log s.card := by
    have : Real.log (s.card + 1) ≤ Real.log (2 * s.card) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have hTm : T * ((s.card - lam 0 : ℕ):ℝ) ≤ c/4 * s.card := by gcongr
  have e1 : Real.sqrt ((s.card - lam 0 : ℕ):ℝ) * (Real.log (4/T) + Real.log s.card) ≤ Real.sqrt s.card * (c/8 * Real.sqrt s.card) :=
    mul_le_mul hsm hB (by linarith) (Real.sqrt_nonneg _)
  have e2 : Real.log (4/T) + Real.log s.card ≤ Real.sqrt s.card * (c/8 * Real.sqrt s.card) := by
    refine hB.trans ?_
    have : 0 ≤ c/8 * Real.sqrt s.card := by positivity
    nlinarith
  have e3 : Real.sqrt s.card * (c/8 * Real.sqrt s.card) = c/8 * s.card := by linear_combination c/8 * hsq
  rw [e3] at e1 e2
  linarith

lemma exp_conv {c n m θ E : ℝ} (hc : 0 < c) (hn : 0 < n) (hm : m ≤ n) (h : E ≤ -c*n) :
    Real.exp E ≤ (2/c) * Real.exp (-(c/2)*m) * (1/(n*θ)^2 + 1/n) := by
  have h1 : Real.exp (-(c/2)*n) ≤ 2/c*(1/n) := by
    have h2 := Real.add_one_le_exp (c/2*n)
    have h3 : Real.exp (-(c/2)*n) * Real.exp (c/2*n) = 1 := by rw [← Real.exp_add]; ring_nf; simp
    have h4 : 2/c*(1/n) = 1/(c/2*n) := by field_simp
    rw [h4, le_div_iff₀ (by positivity)]
    have := Real.exp_pos (-(c/2)*n)
    nlinarith
  have h2 : Real.exp (-(c/2)*n) ≤ Real.exp (-(c/2)*m) := by apply Real.exp_le_exp.2; nlinarith
  have h3 : 0 ≤ 1/(n*θ)^2 := by positivity
  calc Real.exp E ≤ Real.exp (-(c/2)*n) * Real.exp (-(c/2)*n) := by rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
    _ ≤ Real.exp (-(c/2)*m) * (2/c*(1/n)) := by gcongr
    _ = (2/c) * Real.exp (-(c/2)*m) * (1/n) := by ring
    _ ≤ _ := by gcongr; linarith

lemma outer (δ : ℝ) (hδ : 0 < δ) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ∃ c C T0 : ℝ, 0 < c ∧ 0 < C ∧ 0 < T0 ∧ ∀ T : ℝ, 0 < T → T ≤ T0 →
    ∃ (η : ℝ) (M : ℕ), 0 < η ∧ ∀ s l lam cn, SD s l lam cn → straight s → |((s.card - lam 0 : ℕ):ℝ) / s.card - a| < η → M ≤ s.card - lam 0 →
      ∀ θ : ℝ, 0 < θ → θ ≤ Real.pi → δ ≤ s.card * θ →
        Real.exp (Ex s T θ) ≤ C * Real.exp (-c * ((s.card - lam 0 : ℕ) : ℝ)) * (1/(s.card*θ)^2 + 1/s.card) := by
  have hbasic : ∀ s l lam cn, SD s l lam cn → (0:ℝ) < s.card ∧ ((s.card - lam 0 : ℕ):ℝ) = s.card - lam 0 := by
    intro s l lam cn h
    have hle : lam 0 ≤ s.card := by have := h.legsum; omega
    exact ⟨by exact_mod_cast Finset.card_pos.2 ⟨_, h.zero⟩, by push_cast [hle]; ring⟩
  rcases eq_or_lt_of_le ha0 with h0 | h0
  · subst h0
    obtain ⟨c, C, hc, hC, hT⟩ := thin δ hδ
    refine ⟨c, C, 1, hc, hC, one_pos, ?_⟩
    intro T hT0 hT1
    obtain ⟨η, M, hη, H⟩ := hT T hT0 hT1
    refine ⟨η, M, hη, ?_⟩
    intro s l lam cn h hs hr hM
    refine H s l lam cn h hs ?_ hM
    have h1 := (hbasic s l lam cn h).1
    rw [sub_zero] at hr
    exact ((div_lt_iff₀ h1).1 (lt_of_abs_lt hr)).le
  rcases eq_or_lt_of_le ha1 with h1 | h1
  · subst h1
    obtain ⟨c, hc, hT⟩ := low δ hδ
    refine ⟨c/2, 2/c, 1, by positivity, by positivity, one_pos, ?_⟩
    intro T hT0 hT1
    obtain ⟨η, hη, H⟩ := hT T hT0 hT1
    refine ⟨η, 0, hη, ?_⟩
    intro s l lam cn h hs hr hM θ hθ hθ1 hd
    obtain ⟨h2, h3⟩ := hbasic s l lam cn h
    refine exp_conv hc h2 (by rw [h3]; linarith [(Nat.cast_nonneg (lam 0) : (0:ℝ) ≤ lam 0)]) (H s l lam cn h ?_ θ hθ hθ1 hd)
    have h4 := (abs_lt.1 hr).1
    rw [h3, sub_div, div_self h2.ne'] at h4
    have : (lam 0:ℝ)/s.card < η := by linarith
    exact ((div_lt_iff₀ h2).1 this).le
  · set ε := min a (1-a)/2 with hε
    have hε0 : 0 < ε := by have : 0 < min a (1-a) := lt_min h0 (by linarith)
                           positivity
    have he1 : 2*ε ≤ a := by have := min_le_left a (1-a); linarith
    have he2 : 2*ε ≤ 1-a := by have := min_le_right a (1-a); linarith
    obtain ⟨c, T0, hc, hT0, hT⟩ := mid δ ε hδ hε0
    refine ⟨c/2, 2/c, T0, by positivity, by positivity, hT0, ?_⟩
    intro T hT1 hT2
    obtain ⟨M, H⟩ := hT T hT1 hT2
    refine ⟨ε, M, hε0, ?_⟩
    intro s l lam cn h hs hr hM θ hθ hθ1 hd
    obtain ⟨h2, h3⟩ := hbasic s l lam cn h
    obtain ⟨h4, h5⟩ := abs_lt.1 hr
    have h6 : ε ≤ ((s.card - lam 0 : ℕ):ℝ)/s.card := by linarith
    have h7 : ((s.card - lam 0 : ℕ):ℝ)/s.card ≤ 1 - ε := by linarith
    rw [le_div_iff₀ h2] at h6
    rw [div_le_iff₀ h2] at h7
    exact exp_conv hc h2 (by rw [h3]; linarith [(Nat.cast_nonneg (lam 0) : (0:ℝ) ≤ lam 0)]) (H s l lam cn h hs (by rw [h3] at h7; linarith) h6 hM θ hθ hθ1 hd)

lemma SD.st {s l lam cn} (h : SD s l lam cn) : straight s := by
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd
  have h1 := Prod.mk_le_mk.1 hcd
  have h2 := (h.col c b).2 (lt_of_le_of_lt h1.1 ((h.col a b).1 hab))
  have h3 := (h.shp c b).1 h2
  exact (h.shp c d).2 ⟨h3.1, lt_of_le_of_lt h1.2 h3.2⟩

lemma Ex_refl (s : Finset (ℕ × ℕ)) (T θ : ℝ) : Ex s T (2*Real.pi - θ) = Ex s T θ := by
  have : ∀ (n j : ℕ), ro n T (2*Real.pi - θ) j = ro n T θ j := by
    intro n j
    unfold ro RR
    have e : (j:ℝ)*(2*Real.pi - θ)/2 = j*Real.pi - j*θ/2 := by ring
    rw [e, Real.sin_nat_mul_pi_sub]
    congr 4
    rw [neg_sq, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
  unfold Ex
  simp only [this]

lemma inv_sq_int (n a b : ℝ) (hn : 0 < n) (ha : 0 < a) (hab : a ≤ b) : ∫ x in a..b, 1/(n*x)^2 ≤ 1/(n^2*a) := by
  have h : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun x : ℝ => -(1/n^2) * x⁻¹) (1/(n*x)^2) x := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have := (hasDerivAt_inv hx0.ne').const_mul (-(1/n^2))
    have e : 1/(n*x)^2 = -(1/n^2) * -(x^2)⁻¹ := by field_simp
    rw [e]; exact this
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h]
  · have : 0 < b := by linarith
    have h1 : 0 < 1/n^2*b⁻¹ := by positivity
    have h2 : 1/(n^2*a) = 1/n^2*a⁻¹ := by field_simp
    rw [h2]; linarith
  · apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    have : (n*x)^2 ≠ 0 := by positivity
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := assumption)

lemma Ph_mod {s0 : Diagram} {s l lam cn} (h0 : straight s0) (h : SD s l lam cn) (hc : s.card = s0.card)
    (hp : ∀ z : ℂ, ∏ p ∈ s, (1 - z ^ hk s p) = ∏ p ∈ s0, (1 - z ^ hk s0 p)) {T : ℝ} (hT : 0 < T) (x : ℝ) :
    ‖Ph s0 (x + ((T/s.card : ℝ):ℂ) * Complex.I)‖ = ‖Ph s0 (((T/s.card : ℝ):ℂ) * Complex.I)‖ * Real.exp (Ex s T x) := by
  obtain ⟨b, hb, _⟩ := hook_red h0 h hc hp
  have hN := (small_arc h0 h hc hp).1
  have h1 := (FF_mod hN hb (Finset.card_pos.2 ⟨_, h.zero⟩) (T := T) (θ := x) hT).2.2
  rw [Ph_FF, Ph_FF, norm_div, norm_div, norm_mul, norm_mul]
  have e1 : Complex.I * ((x:ℂ) + ((T/s.card : ℝ):ℂ) * Complex.I) = ((-(T/s.card) : ℝ):ℂ) + (x:ℂ) * Complex.I := by
    push_cast; linear_combination ((T:ℂ)/s.card) * Complex.I_sq
  have e2 : Complex.I * (((T/s.card : ℝ):ℂ) * Complex.I) = ((-(T/s.card) : ℝ):ℂ) := by
    push_cast; linear_combination ((T:ℂ)/s.card) * Complex.I_sq
  have e3 : ‖Complex.exp (-(Complex.I * avg s0 * ((x:ℂ) + ((T/s.card : ℝ):ℂ) * Complex.I)))‖ = ‖Complex.exp (-(Complex.I * avg s0 * (((T/s.card : ℝ):ℂ) * Complex.I)))‖ := by
    rw [Complex.norm_exp, Complex.norm_exp]; congr 1; simp
  rw [e1, e2, e3, h1, ← Complex.ofReal_exp]
  unfold Ex
  ring

lemma exp_sq_le {c m : ℝ} (hc : 0 < c) (hm : 0 < m) : m * Real.exp (-c*m) ≤ (2/c^2)/m := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := c*m) (by positivity)
  have h2 : Real.exp (-c*m) * Real.exp (c*m) = 1 := by rw [← Real.exp_add]; ring_nf; simp
  have h3 := Real.exp_pos (-c*m)
  rw [div_div, le_div_iff₀ (by positivity)]
  have h4 : (c*m)^2/2 ≤ Real.exp (c*m) := by have : 0 < c*m := by positivity
                                             linarith
  have := mul_le_mul_of_nonneg_left h4 h3.le
  nlinarith

set_option maxHeartbeats 3000000 in
lemma local_bd (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : ∃ (η : ℝ) (M : ℕ) (C : ℝ), 0 < η ∧ 0 < C ∧ ∀ (s0 : Diagram) s l lam cn, straight s0 → SD s l lam cn →
    s.card = s0.card → (∀ z : ℂ, ∏ p ∈ s, (1 - z ^ hk s p) = ∏ p ∈ s0, (1 - z ^ hk s0 p)) → |((s.card - lam 0 : ℕ):ℝ) / s.card - a| < η → M ≤ s.card - lam 0 →
    ∀ k : ℤ, |((((tabs s0).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s0).card) - Real.exp (-(((k : ℝ) - avg s0)^2) / (2 * (sd s0)^2)) /
          (Real.sqrt (2 * Real.pi) * sd s0)| ≤ C / (sd s0 * ((s.card - lam 0 : ℕ) : ℝ)) := by
  obtain ⟨c, C, T0, hc, hC, hT0, hO⟩ := outer (1/40) (by norm_num) a ha0 ha1
  set T := min T0 (min (1/80) (c/6)) with hT
  have hTp : 0 < T := lt_min hT0 (lt_min (by norm_num) (by positivity))
  have hT1 : T ≤ 1/80 := (min_le_right _ _).trans (min_le_left _ _)
  have hT2 : T ≤ c/6 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨η, M, hη, H⟩ := hO T hTp (min_le_left _ _)
  set C1 : ℝ := C*(80+2*Real.pi)*(2/(c/2)^2) with hC1
  set C2 : ℝ := 2*(2/(1/4000000:ℝ)^2) with hC2
  set C3 : ℝ := 256*144^2*Real.sqrt (8*Real.pi) with hC3
  set C4 : ℝ := 4*144*1600*Real.sqrt (4*Real.pi) with hC4
  have hpi := Real.pi_pos
  refine ⟨η, max M 16, C1+C2+C3+C4, hη, by positivity, ?_⟩
  intro s0 s l lam cn h0 h hcard hp hr hM k
  obtain ⟨hN, hsd, hsm, _⟩ := small_arc h0 h hcard hp
  have hmn : s.card - lam 0 ≤ s.card := Nat.sub_le _ _
  have hm16 : 16 ≤ s.card - lam 0 := (le_max_right _ _).trans hM
  have hDl := Dl_lower h (hm16.trans hmn)
  have hDu := Dl_upper h
  have hEx := H s l lam cn h h.st hr ((le_max_left _ _).trans hM)
  have hmod := Ph_mod h0 h hcard hp hTp
  have hexr := Ex_refl s T
  have hev := Ph_even h0 h hcard hp
  generalize hm' : s.card - lam 0 = m' at *
  generalize s.card = n' at *
  have hm : (16:ℝ) ≤ (m':ℝ) := by exact_mod_cast hm16
  have hmn' : (m':ℝ) ≤ n' := by exact_mod_cast hmn
  generalize (m':ℝ) = m at *
  generalize hnn : (n':ℝ) = n at *
  have hm0 : 0 < m := by linarith
  have hn0 : 0 < n := by linarith
  have hσ0 : 0 ≤ sd s0 := Real.sqrt_nonneg _
  generalize sd s0 = σ at *
  have hσ1 : m*n^2/144 ≤ σ^2 := by rw [hsd]; linarith
  have hσ2 : σ^2 ≤ m*n^2/12 := by rw [hsd]; linarith
  have hσ : 0 < σ := by
    rcases eq_or_lt_of_le hσ0 with h1 | h1
    · rw [← h1] at hσ1; have : 0 < m*n^2/144 := by positivity
      norm_num at hσ1; linarith
    · exact h1
  have hσn : σ ≤ n*m := by
    apply le_of_sq_le_sq _ (by positivity)
    have : m*n^2 ≤ m^2*n^2 := by gcongr; nlinarith
    nlinarith
  have hinv : 1/n ≤ m/σ := by rw [div_le_div_iff₀ hn0 hσ]; linarith
  have hn1 : 1 ≤ n := by linarith
  -- core bound for t ≤ 0
  have core : ∀ t : ℝ, t ≤ 0 → (∀ z : ℂ, Ph s0 (z + 2 * Real.pi) * Complex.exp (-Complex.I * t * (z + 2 * Real.pi)) = Ph s0 z * Complex.exp (-Complex.I * t * z)) →
      ‖(∫ x in (-Real.pi)..Real.pi, Ph s0 x * Complex.exp (-Complex.I * t * x)) - ((Real.sqrt (Real.pi / (σ^2/2)) * Real.exp (-t^2/(4*(σ^2/2))) : ℝ) : ℂ)‖ ≤ (C1+C2+C3+C4)/(σ*m) := by
    intro t ht hper
    set H0 : ℝ := T/n with hH0
    have hH0p : 0 < H0 := by positivity
    have hnb : ∀ x y : ℝ, (x^2+y^2)*n^2 ≤ 1 → ‖Ph s0 ((x:ℂ) + y*Complex.I)‖ ≤ Real.exp (-σ^2*(x^2-y^2)/2 + 2*m*n^4*(x^2+y^2)^2) := by
      intro x y hxy
      have hz2 : ‖(x:ℂ) + y*Complex.I‖^2 = x^2+y^2 := by rw [Complex.sq_norm, Complex.normSq_add_mul_I]
      have hz : ‖(x:ℂ) + y*Complex.I‖*n ≤ 1 := by
        apply le_of_sq_le_sq _ (by norm_num)
        rw [mul_pow, hz2]; linarith
      obtain ⟨E, hE, e⟩ := hsm _ hz
      rw [e, Complex.norm_exp]
      apply Real.exp_le_exp.2
      have h4 : ‖(x:ℂ) + y*Complex.I‖^4 = (x^2+y^2)^2 := by rw [← hz2]; ring
      rw [h4] at hE
      have h5 := (Complex.re_le_norm E).trans hE
      have h6 : (-((σ^2 : ℝ):ℂ) * ((x:ℂ) + y*Complex.I)^2/2 + E).re = -σ^2*(x^2-y^2)/2 + E.re := by
        have : -((σ^2 : ℝ):ℂ) * ((x:ℂ) + y*Complex.I)^2/2 = ((-σ^2*(x^2-y^2)/2 : ℝ):ℂ) + ((-σ^2*(x*y) : ℝ):ℂ)*Complex.I := by
          push_cast; linear_combination (-(σ:ℂ)^2*(y:ℂ)^2/2)*Complex.I_sq
        rw [this, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, Complex.ofReal_re]; ring
      rw [h6]; linarith
    have hS : ∀ x : ℝ, |x| ≤ (1/40)/n → ‖Ph s0 x - Complex.exp (-((σ^2/2 : ℝ):ℂ) * x^2)‖ ≤ 2*m*n^4 * x^4 * Real.exp (-(σ^2/4) * x^2) := by
      intro x hx
      have hx2 : x^2*n^2 ≤ 1/1600 := by
        have h1 : |x| * n ≤ 1/40 := (le_div_iff₀ hn0).1 hx
        have h2 : (|x| * n)^2 ≤ (1/40)^2 := by gcongr
        rw [mul_pow, sq_abs] at h2; linarith
      have hxn : ‖(x:ℂ)‖ = |x| := by rw [Complex.norm_real, Real.norm_eq_abs]
      obtain ⟨E, hE, e⟩ := hsm x (by rw [hxn]; have h1 : |x| * n ≤ 1/40 := (le_div_iff₀ hn0).1 hx
                                     linarith)
      rw [hxn, show |x|^4 = (|x|^2)^2 by ring, sq_abs] at hE
      have hE2 : ‖E‖ ≤ σ^2/4*x^2 := by
        refine hE.trans ?_
        have h3 : 2*m*n^4*(x^2)^2 = 2*(m*n^2)*(x^2*n^2)*x^2 := by ring
        rw [h3]
        gcongr
        have : 0 ≤ m*n^2 := by positivity
        nlinarith
      have h4 := Complex.norm_exp_sub_sum_le_norm_mul_exp E 1
      simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one] at h4
      have h5 : Ph s0 x - Complex.exp (-((σ^2/2 : ℝ):ℂ) * x^2) = ((Real.exp (-(σ^2/2)*x^2) : ℝ):ℂ) * (Complex.exp E - 1) := by
        rw [e, Complex.exp_add]
        have : -((σ^2 : ℝ):ℂ) * (x:ℂ)^2/2 = -((σ^2/2 : ℝ):ℂ) * x^2 := by push_cast; ring
        rw [this]; push_cast; ring
      rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc _ ≤ Real.exp (-(σ^2/2)*x^2) * ((2*m*n^4*(x^2)^2) * Real.exp (σ^2/4*x^2)) := by gcongr; exact h4.trans (by gcongr)
        _ = 2*m*n^4*x^4 * (Real.exp (-(σ^2/2)*x^2) * Real.exp (σ^2/4*x^2)) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hK : ∀ x y : ℝ, x^2 = ((1/40)/n)^2 → y ∈ Set.Icc 0 H0 → ‖Ph s0 ((x:ℂ) + y*Complex.I)‖ ≤ Real.exp (-(1/4000000:ℝ)*m) := by
      intro x y hx hy
      have hxn : x^2*n^2 = 1/1600 := by rw [hx]; field_simp; norm_num
      have hyn : y^2*n^2 ≤ 1/6400 := by
        have h1 : y*n ≤ 1/80 := by
          have := mul_le_mul_of_nonneg_right hy.2 hn0.le
          have e : H0*n = T := by rw [hH0]; field_simp
          linarith
        have h2 : (y*n)^2 ≤ (1/80)^2 := by have := hy.1; gcongr
        rw [mul_pow] at h2; linarith
      refine (hnb x y (by linarith)).trans (Real.exp_le_exp.2 ?_)
      have h1 : 2*m*n^4*(x^2+y^2)^2 = 2*m*(x^2*n^2+y^2*n^2)^2 := by ring
      have h2 : (x^2*n^2+y^2*n^2)^2 ≤ (1/1600+1/6400)^2 := by rw [hxn]; gcongr
      have h3 : 2*m*(x^2*n^2+y^2*n^2)^2 ≤ 2*m*(1/1600+1/6400)^2 := by gcongr
      have h4 : m/144*(1/1600-1/6400) ≤ σ^2*(x^2-y^2) := by
        have h5 : 0 ≤ x^2*n^2-y^2*n^2 := by linarith
        have h6 : m/144*(x^2*n^2-y^2*n^2) ≤ σ^2*(x^2-y^2) := by
          have h7 : 0 ≤ x^2-y^2 := by
            by_contra hc
            push Not at hc
            have := mul_neg_of_neg_of_pos hc (by positivity : 0 < n^2)
            linarith
          have := mul_le_mul_of_nonneg_right hσ1 h7
          linarith
        have h8 : m/144*(1/1600-1/6400) ≤ m/144*(x^2*n^2-y^2*n^2) := by gcongr; linarith
        linarith
      rw [h1]; norm_num at h3 h4 ⊢; linarith
    set J : ℝ := Real.exp ((c/2)*m) * (C*Real.exp (-c*m)) * (80/n + 2*Real.pi/n) with hJd
    have ha00 : 0 < (1/40)/n := by positivity
    have hapi : (1/40)/n < Real.pi := by
      have : (1/40)/n ≤ 1/40 := div_le_self (by norm_num) hn1
      linarith [Real.pi_gt_three]
    have hJ : ∫ x in ((1/40)/n)..(2*Real.pi - (1/40)/n), ‖Ph s0 (x + H0 * Complex.I)‖ ≤ J := by
      have hcen : ‖Ph s0 ((H0:ℂ) * Complex.I)‖ ≤ Real.exp ((c/2)*m) := by
        have h1 : H0^2*n^2 = T^2 := by rw [hH0]; field_simp
        have h2 := hnb 0 H0 (by rw [show ((0:ℝ)^2+H0^2)*n^2 = H0^2*n^2 by ring, h1]; nlinarith)
        rw [Complex.ofReal_zero, zero_add] at h2
        refine h2.trans (Real.exp_le_exp.2 ?_)
        have h3 : 2*m*n^4*((0:ℝ)^2+H0^2)^2 = 2*m*(H0^2*n^2)^2 := by ring
        have h4 : σ^2*H0^2 ≤ m/12*(H0^2*n^2) := by
          have := mul_le_mul_of_nonneg_right hσ2 (sq_nonneg H0); linarith
        rw [h3, h1]; rw [h1] at h4
        have h5 : T^2 ≤ c/6 := by nlinarith
        have h61 : T^2 ≤ 1 := by nlinarith
        have h6 : (T^2)^2 ≤ c/6 := by
          calc (T^2)^2 = T^2*T^2 := by ring
            _ ≤ T^2*1 := by gcongr
            _ ≤ c/6 := by linarith
        have h7 := mul_le_mul_of_nonneg_left h5 hm0.le
        have h8 := mul_le_mul_of_nonneg_left h6 hm0.le
        nlinarith [mul_pos hm0 hc]
      have hpt : ∀ x ∈ Set.Icc ((1/40)/n) (2*Real.pi - (1/40)/n), ‖Ph s0 (x + H0 * Complex.I)‖ ≤
          Real.exp ((c/2)*m) * (C*Real.exp (-c*m)) * (1/(n*x)^2 + 1/(n*(2*Real.pi-x))^2 + 1/n) := by
        intro x hx
        have hx0 : 0 < x := lt_of_lt_of_le ha00 hx.1
        have hx1 : 0 < 2*Real.pi - x := by linarith [hx.2]
        rw [hmod x, mul_assoc (Real.exp ((c/2)*m))]
        have p1 : 0 ≤ 1/(n*x)^2 := by positivity
        have p2 : 0 ≤ 1/(n*(2*Real.pi-x))^2 := by positivity
        gcongr
        rcases le_total x Real.pi with h1 | h1
        · refine (hEx x hx0 h1 (by have := (div_le_iff₀ hn0).1 hx.1; linarith)).trans ?_
          gcongr; linarith
        · rw [← hexr x]
          refine (hEx (2*Real.pi-x) hx1 (by linarith) (by have h2 : (1/40)/n ≤ 2*Real.pi-x := by linarith [hx.2]
                                                          have := (div_le_iff₀ hn0).1 h2; linarith)).trans ?_
          gcongr; linarith
      have hle : (1/40)/n ≤ 2*Real.pi - (1/40)/n := by linarith
      have hc1 : ContinuousOn (fun x : ℝ => 1/(n*x)^2) (Set.Icc ((1/40)/n) (2*Real.pi - (1/40)/n)) := by
        intro x hx
        have hx0 : 0 < x := lt_of_lt_of_le ha00 hx.1
        have : (n*x)^2 ≠ 0 := by positivity
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := assumption)
      have hc2 : ContinuousOn (fun x : ℝ => 1/(n*(2*Real.pi-x))^2) (Set.Icc ((1/40)/n) (2*Real.pi - (1/40)/n)) := by
        intro x hx
        have hx0 : 0 < 2*Real.pi - x := by linarith [hx.2]
        have : (n*(2*Real.pi-x))^2 ≠ 0 := by positivity
        apply ContinuousAt.continuousWithinAt
        fun_prop (disch := assumption)
      have i1 : IntervalIntegrable (fun x : ℝ => 1/(n*x)^2) MeasureTheory.volume ((1/40)/n) (2*Real.pi - (1/40)/n) :=
        ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hle]; exact hc1)
      have i2 : IntervalIntegrable (fun x : ℝ => 1/(n*(2*Real.pi-x))^2) MeasureTheory.volume ((1/40)/n) (2*Real.pi - (1/40)/n) :=
        ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hle]; exact hc2)
      have hPc := (Ph_cont s0).continuous
      refine (intervalIntegral.integral_mono_on hle (Continuous.intervalIntegrable (by fun_prop) _ _)
        (((i1.add i2).add intervalIntegrable_const).const_mul _) hpt).trans ?_
      rw [intervalIntegral.integral_const_mul, hJd]
      gcongr
      rw [intervalIntegral.integral_add (i1.add i2) intervalIntegrable_const, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const]
      have h3 := inv_sq_int n _ _ hn0 ha00 hle
      have h4 := intervalIntegral.integral_comp_sub_left (a := (1/40)/n) (b := 2*Real.pi - (1/40)/n) (fun x : ℝ => 1/(n*x)^2) (2*Real.pi)
      rw [sub_sub_cancel] at h4
      rw [h4, smul_eq_mul]
      have h5 : 1/(n^2*((1/40)/n)) = 40/n := by field_simp
      rw [h5] at h3
      have h6 : (2*Real.pi - (1/40)/n - (1/40)/n)*(1/n) ≤ 2*Real.pi/n := by
        rw [mul_one_div]; gcongr; linarith
      have h7 : (80:ℝ)/n = 40/n+40/n := by ring
      rw [h7]; linarith
    have hM := master_t (Ph s0) (Ph_cont s0) t ht hper (σ^2/2) (σ^2/4) ((1/40)/n) H0 J (Real.exp (-(1/4000000:ℝ)*m)) (2*m*n^4)
      (by positivity) (by positivity) ha00 hapi hH0p (by positivity) hJ (fun y hy => hK _ y rfl hy)
      (fun y hy => by have := hK (-((1/40)/n)) y (by ring) hy; push_cast at this ⊢; exact this) hS
    refine hM.trans ?_
    have t1 : J ≤ C1/(σ*m) := by
      have h1 := exp_sq_le (c := c/2) (m := m) (by positivity) hm0
      have h2 : J = C*(80+2*Real.pi)*Real.exp (-(c/2)*m)*(1/n) := by
        have : Real.exp ((c/2)*m) * Real.exp (-c*m) = Real.exp (-(c/2)*m) := by rw [← Real.exp_add]; congr 1; ring
        rw [hJd, ← this]; ring
      rw [h2]
      calc _ ≤ C*(80+2*Real.pi)*Real.exp (-(c/2)*m)*(m/σ) := by gcongr
        _ = C*(80+2*Real.pi)*(m*Real.exp (-(c/2)*m))/σ := by ring
        _ ≤ C*(80+2*Real.pi)*((2/(c/2)^2)/m)/σ := by gcongr
        _ = _ := by rw [hC1]; field_simp
    have t2 : 2*(H0*Real.exp (-(1/4000000:ℝ)*m)) ≤ C2/(σ*m) := by
      have h1 := exp_sq_le (c := (1/4000000:ℝ)) (m := m) (by positivity) hm0
      have h2 : H0 ≤ m/σ := le_trans (by rw [hH0]; gcongr; linarith) hinv
      calc _ ≤ 2*(m/σ*Real.exp (-(1/4000000:ℝ)*m)) := by gcongr
        _ = 2*(m*Real.exp (-(1/4000000:ℝ)*m))/σ := by ring
        _ ≤ 2*((2/(1/4000000:ℝ)^2)/m)/σ := by gcongr
        _ = _ := by rw [hC2]; field_simp
    have hsq : ∀ q : ℝ, 0 < q → Real.sqrt (Real.pi/(σ^2/q)) = Real.sqrt (q*Real.pi)/σ := by
      intro q hq
      have : Real.pi/(σ^2/q) = q*Real.pi/σ^2 := by field_simp
      rw [this, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
    have hnσ : n^2 ≤ 144*σ^2/m := by rw [le_div_iff₀ hm0]; linarith
    have t3 : 2*m*n^4*(8/(σ^2/4)^2)*Real.sqrt (Real.pi/(σ^2/4/2)) ≤ C3/(σ*m) := by
      rw [show σ^2/4/2 = σ^2/8 by ring, hsq 8 (by norm_num)]
      have h1 : n^4 ≤ (144*σ^2/m)^2 := by rw [show n^4 = (n^2)^2 by ring]; gcongr
      calc _ ≤ 2*m*(144*σ^2/m)^2*(8/(σ^2/4)^2)*(Real.sqrt (8*Real.pi)/σ) := by gcongr
        _ = _ := by rw [hC3]; field_simp; norm_num
    have t4 : 2/(σ^2/2*((1/40)/n)^2)*Real.sqrt (Real.pi/(σ^2/2/2)) ≤ C4/(σ*m) := by
      rw [show σ^2/2/2 = σ^2/4 by ring, hsq 4 (by norm_num)]
      have h1 : 2/(σ^2/2*((1/40)/n)^2) = 6400*n^2/σ^2 := by field_simp; norm_num
      rw [h1]
      calc _ ≤ 6400*(144*σ^2/m)/σ^2*(Real.sqrt (4*Real.pi)/σ) := by gcongr
        _ = _ := by rw [hC4]; field_simp; norm_num
    have e : (C1+C2+C3+C4)/(σ*m) = C1/(σ*m)+C2/(σ*m)+C3/(σ*m)+C4/(σ*m) := by ring
    rw [e]; linarith
  have hpk := Ph_per s0 k
  have hpi2 := prob_int s0 k
  have key : ‖(∫ x in (-Real.pi)..Real.pi, Ph s0 x * Complex.exp (-Complex.I * (((k:ℝ) - avg s0 : ℝ):ℂ) * x)) -
      ((Real.sqrt (Real.pi / (σ^2/2)) * Real.exp (-((k:ℝ) - avg s0)^2/(4*(σ^2/2))) : ℝ) : ℂ)‖ ≤ (C1+C2+C3+C4)/(σ*m) := by
    rcases le_total ((k:ℝ) - avg s0) 0 with h1 | h1
    · exact core _ h1 hpk
    · have h2 := core (-((k:ℝ) - avg s0)) (by linarith) (by
        intro z
        have h3 := hpk (-z - 2*Real.pi)
        rw [sub_add_cancel, hev z] at h3
        have h4 : -z - 2*(Real.pi:ℂ) = -(z + 2*Real.pi) := by ring
        rw [h4, hev] at h3
        convert h3.symm using 3 <;> push_cast <;> ring)
      have h5 := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi) (fun x : ℝ => Ph s0 x * Complex.exp (-Complex.I * (((k:ℝ) - avg s0 : ℝ):ℂ) * x))
      rw [neg_neg] at h5
      rw [← h5]
      rw [neg_sq] at h2
      convert h2 using 4
      ext x
      push_cast
      rw [hev]; congr 2; ring
  rw [hpi2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at key
  have e1 : Real.sqrt (Real.pi / (σ^2/2)) = 2*Real.pi/(Real.sqrt (2*Real.pi)*σ) := by
    have h1 : Real.pi/(σ^2/2) = 2*Real.pi/σ^2 := by field_simp
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
    have h2 := Real.mul_self_sqrt (by positivity : 0 ≤ 2*Real.pi)
    have h3 : 0 < Real.sqrt (2*Real.pi) := by positivity
    rw [div_eq_div_iff hσ.ne' (by positivity)]
    linear_combination σ*h2
  rw [e1, show 4*(σ^2/2) = 2*σ^2 by ring] at key
  generalize ((((tabs s0).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s0).card) = P at *
  generalize Real.exp (-((k:ℝ) - avg s0)^2/(2*σ^2)) = G at *
  have e2 : 2*Real.pi*P - 2*Real.pi/(Real.sqrt (2*Real.pi)*σ)*G = 2*Real.pi*(P - G/(Real.sqrt (2*Real.pi)*σ)) := by ring
  rw [e2, abs_mul, abs_of_pos (by positivity : 0 < 2*Real.pi)] at key
  have h9 := abs_nonneg (P - G/(Real.sqrt (2*Real.pi)*σ))
  have := Real.pi_gt_three
  nlinarith

lemma ps_inv (h : ℕ) (hh : 1 ≤ h) : ∃ e : PowerSeries ℝ, e * (1 - PowerSeries.X^h) = 1 ∧ ∀ t, |PowerSeries.coeff t e| ≤ 1 := by
  refine ⟨PowerSeries.mk fun t => if h ∣ t then 1 else 0, ?_, ?_⟩
  · ext t
    rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases ht : h ≤ t
    · rw [if_pos ht, PowerSeries.coeff_mk, if_neg (by omega : t ≠ 0)]
      have : h ∣ t - h ↔ h ∣ t := by
        conv_rhs => rw [← Nat.sub_add_cancel ht]
        simp
      simp [this]
    · rw [if_neg ht]
      by_cases h0 : t = 0
      · subst h0; simp
      · rw [if_neg h0, if_neg (fun h1 => ht (Nat.le_of_dvd (by omega) h1))]; simp
  · intro t; rw [PowerSeries.coeff_mk]; split_ifs <;> simp

lemma ps_den {ι : Type} (A : Finset ι) (g : ι → ℕ) (hg : ∀ a ∈ A, 1 ≤ g a) :
    ∃ U : PowerSeries ℝ, U * ∏ a ∈ A, (1 - PowerSeries.X^(g a)) = 1 ∧ (1 ≤ A.card → ∀ t, |PowerSeries.coeff t U| ≤ ((t:ℝ)+1)^(A.card-1)) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert a A ha ih =>
    obtain ⟨U, h1, h2⟩ := ih (fun b hb => hg b (Finset.mem_insert_of_mem hb))
    obtain ⟨e, h3, h4⟩ := ps_inv (g a) (hg a (Finset.mem_insert_self _ _))
    refine ⟨e * U, ?_, ?_⟩
    · rw [Finset.prod_insert ha]
      calc _ = (e * (1 - PowerSeries.X^(g a))) * (U * ∏ a ∈ A, (1 - PowerSeries.X^(g a))) := by ring
        _ = 1 := by rw [h1, h3, one_mul]
    · intro _ t
      rw [Finset.card_insert_of_notMem ha, Nat.add_sub_cancel]
      by_cases hA : A.card = 0
      · have : A = ∅ := Finset.card_eq_zero.1 hA
        subst this
        have hU : U = 1 := by simpa using h1
        rw [hU, mul_one]; simpa using h4 t
      · rw [PowerSeries.coeff_mul]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal t, |PowerSeries.coeff p.1 e * PowerSeries.coeff p.2 U| ≤ ((t:ℝ)+1)^(A.card-1) := by
          intro p hp
          have hp' := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
          rw [abs_mul]
          have h5 := h2 (by omega) p.2
          have h6 : ((p.2:ℝ)+1)^(A.card-1) ≤ ((t:ℝ)+1)^(A.card-1) := by
            gcongr; omega
          nlinarith [h4 p.1, abs_nonneg (PowerSeries.coeff p.1 e), abs_nonneg (PowerSeries.coeff p.2 U)]
        refine (Finset.sum_le_sum this).trans ?_
        rw [Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero hA
        rw [hc]; simp [pow_succ]; linarith [mul_comm ((t:ℝ)+1) (((t:ℝ)+1)^c)]

lemma ps_num (B : Finset ℕ) (U : PowerSeries ℝ) (a : ℕ) (h : ∀ t, |PowerSeries.coeff t U| ≤ ((t:ℝ)+1)^a) :
    ∀ t, |PowerSeries.coeff t (U * ∏ j ∈ B, (1 - PowerSeries.X^j))| ≤ 2^B.card * ((t:ℝ)+1)^a := by
  induction B using Finset.induction_on with
  | empty => simpa using h
  | insert j B hj ih =>
    intro t
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have : U * ((1 - PowerSeries.X^j) * ∏ j ∈ B, (1 - PowerSeries.X^j)) = U * ∏ j ∈ B, (1 - PowerSeries.X^j) - (U * ∏ j ∈ B, (1 - PowerSeries.X^j)) * PowerSeries.X^j := by ring
    rw [this, map_sub, PowerSeries.coeff_mul_X_pow']
    have h1 := ih t
    have h2 : |if j ≤ t then PowerSeries.coeff (t - j) (U * ∏ j ∈ B, (1 - PowerSeries.X^j)) else 0| ≤ 2^B.card * ((t:ℝ)+1)^a := by
      split_ifs
      · refine (ih (t-j)).trans ?_
        gcongr; omega
      · simp; positivity
    refine (abs_sub _ _).trans ?_
    rw [pow_succ]; linarith

lemma geom_prod {ι : Type} (A : Finset ι) (g : ι → ℕ) : ∏ a ∈ A, (1 - (Polynomial.X : Polynomial ℝ)^(g a)) =
    (1 - Polynomial.X)^A.card * ∏ a ∈ A, ∑ i ∈ Finset.range (g a), Polynomial.X^i := by
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro a _
  exact (mul_neg_geom_sum _ _).symm

lemma one_sub_ne {j : ℕ} (hj : 1 ≤ j) : (1 - (Polynomial.X : Polynomial ℝ)^j) ≠ 0 := by
  intro h
  have := congrArg (Polynomial.eval 0) h
  simp [show j ≠ 0 by omega] at this

lemma poly_bd {ι κ : Type} (T : Finset κ) (mjr : κ → ℕ) (A : Finset ι) (g : ι → ℕ) (B : Finset ℕ) (b m n : ℕ)
    (hA : A.card = m) (hB : B.card = m) (hm : 1 ≤ m)
    (hg : ∀ a ∈ A, 1 ≤ g a ∧ g a ≤ m) (hBn : ∀ j ∈ B, 1 ≤ j ∧ j ≤ n)
    (hBl : ∀ j ∈ B, n ≤ 2 * j)
    (hid : ∀ w : ℂ, (∑ f ∈ T, w ^ mjr f) * ∏ a ∈ A, (1 - w ^ g a) = w ^ b * ∏ j ∈ B, (1 - w^j)) (k : ℕ) :
    ((T.filter fun f => mjr f = k).card : ℝ) * (n:ℝ)^m ≤ T.card * ((2^m * ((m*n:ℝ)+1)^(m-1)) * (2*m)^m) := by
  have hP : (∑ f ∈ T, (Polynomial.X : Polynomial ℝ) ^ mjr f) * ∏ a ∈ A, (1 - Polynomial.X ^ g a) = Polynomial.X ^ b * ∏ j ∈ B, (1 - Polynomial.X^j) := by
    apply Polynomial.funext
    intro r
    simp only [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_finsetSum, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    exact_mod_cast hid (r:ℂ)
  have hco : (∑ f ∈ T, (Polynomial.X : Polynomial ℝ) ^ mjr f).coeff k = ((T.filter fun f => mjr f = k).card : ℝ) := by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl (fun f _ => by simp [eq_comm])
  have hT1 : (T.card:ℝ) * ∏ a ∈ A, (g a:ℝ) = ∏ j ∈ B, (j:ℝ) := by
    have h1 := hP
    rw [geom_prod A g, geom_prod B (fun j => j), hA, hB] at h1
    have h2 : ((1 - Polynomial.X : Polynomial ℝ)^m) ≠ 0 := pow_ne_zero _ (by simpa using one_sub_ne (le_refl 1))
    have h3 : (∑ f ∈ T, (Polynomial.X : Polynomial ℝ) ^ mjr f) * ∏ a ∈ A, ∑ i ∈ Finset.range (g a), Polynomial.X^i =
        Polynomial.X^b * ∏ j ∈ B, ∑ i ∈ Finset.range j, Polynomial.X^i := by
      apply mul_left_cancel₀ h2
      linear_combination h1
    have h4 := congrArg (Polynomial.eval 1) h3
    simpa [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_finsetSum] using h4
  have hn2 : (n:ℝ)^m ≤ T.card * (2*m)^m := by
    have h1 : ((n:ℝ)/2)^m ≤ ∏ j ∈ B, (j:ℝ) := by
      rw [← hB, ← Finset.prod_const]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro j hj
      have : (n:ℝ) ≤ 2*j := by exact_mod_cast hBl j hj
      linarith
    have h2 : ∏ a ∈ A, (g a:ℝ) ≤ (m:ℝ)^m := by
      conv_rhs => rw [← hA, ← Finset.prod_const]
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro a ha
      rw [hA]; exact_mod_cast (hg a ha).2
    calc (n:ℝ)^m = 2^m * ((n:ℝ)/2)^m := by rw [← mul_pow]; congr 1; ring
      _ ≤ 2^m * (T.card * (m:ℝ)^m) := by
        gcongr
        rw [← hT1] at h1
        exact h1.trans (by gcongr)
      _ = _ := by rw [mul_pow]; ring
  have hcount : ((T.filter fun f => mjr f = k).card : ℝ) ≤ 2^m * ((m*n:ℝ)+1)^(m-1) := by
    by_cases h0 : (∑ f ∈ T, (Polynomial.X : Polynomial ℝ) ^ mjr f).coeff k = 0
    · rw [← hco, h0]; positivity
    have hdeg : k ≤ b + m*n := by
      have h1 := Polynomial.le_natDegree_of_ne_zero h0
      have h2 : (∑ f ∈ T, (Polynomial.X : Polynomial ℝ) ^ mjr f) ≠ 0 := by intro h; rw [h] at h0; simp at h0
      have h3 : ∏ a ∈ A, (1 - (Polynomial.X : Polynomial ℝ) ^ g a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a ha => one_sub_ne (hg a ha).1
      have h4 := congrArg Polynomial.natDegree hP
      rw [Polynomial.natDegree_mul h2 h3] at h4
      have h5 : (∏ j ∈ B, (1 - (Polynomial.X : Polynomial ℝ)^j)).natDegree ≤ m*n := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        rw [← hB, ← smul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro j hj
        refine le_trans ?_ (hBn j hj).2
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp
      have h6 := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial ℝ)^b) (q := ∏ j ∈ B, (1 - (Polynomial.X : Polynomial ℝ)^j))
      rw [Polynomial.natDegree_X_pow] at h6
      omega
    obtain ⟨U, hU1, hU2⟩ := ps_den A g (fun a ha => (hg a ha).1)
    rw [hA] at hU2
    have hnum := ps_num B U (m-1) (hU2 hm)
    have hPS : ((∑ f ∈ T, (Polynomial.X : Polynomial ℝ) ^ mjr f : Polynomial ℝ) : PowerSeries ℝ) = (U * ∏ j ∈ B, (1 - PowerSeries.X^j)) * PowerSeries.X^b := by
      have h1 := congrArg (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) hP
      simp only [map_mul, map_prod, map_sub, map_pow, map_one, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X] at h1
      calc _ = ((∑ f ∈ T, (Polynomial.X : Polynomial ℝ) ^ mjr f : Polynomial ℝ) : PowerSeries ℝ) * (U * ∏ a ∈ A, (1 - PowerSeries.X^(g a))) := by rw [hU1, mul_one]
        _ = U * (((∑ f ∈ T, (Polynomial.X : Polynomial ℝ) ^ mjr f : Polynomial ℝ) : PowerSeries ℝ) * ∏ a ∈ A, (1 - PowerSeries.X^(g a))) := by ring
        _ = _ := by rw [h1]; ring
    have h7 := congrArg (PowerSeries.coeff k) hPS
    rw [Polynomial.coeff_coe, PowerSeries.coeff_mul_X_pow'] at h7
    rw [← hco, h7]
    split_ifs with hbk
    · refine (le_abs_self _).trans ((hnum _).trans ?_)
      rw [hB]
      gcongr
      have : k - b ≤ m*n := by omega
      exact_mod_cast this
    · positivity
  calc _ ≤ (2^m * ((m*n:ℝ)+1)^(m-1)) * (T.card * (2*m)^m) := by gcongr
    _ = _ := by ring

lemma bdd (M : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (s0 : Diagram) s l lam cn, straight s0 → SD s l lam cn →
    s.card = s0.card → (∀ z : ℂ, ∏ p ∈ s, (1 - z ^ hk s p) = ∏ p ∈ s0, (1 - z ^ hk s0 p)) → 1 ≤ s.card - lam 0 → s.card - lam 0 ≤ M →
    ∀ k : ℤ, ((((tabs s0).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s0).card) ≤ C / s.card := by
  refine ⟨(2*M:ℝ)^(3*M) + 4*M + 1, by positivity, ?_⟩
  intro s0 s l lam cn h0 h hc hp hm1 hmM k
  obtain ⟨hN, _, _, b, hb, _⟩ := small_arc h0 h hc hp
  have hN' : (0:ℝ) < (tabs s0).card := by exact_mod_cast hN
  have hn0 : 0 < s.card := by omega
  have hn' : (0:ℝ) < s.card := by exact_mod_cast hn0
  have hS := fun j hj => S_big h (j := j) hj
  have hcS := h.cardS
  have hcn := h.cardnu
  have hnl := fun p hp => nu_le s (p := p) hp
  have hSl := fun j hj => h.Sle (j := j) hj
  generalize s.card - lam 0 = m at *
  have hm1' : (1:ℝ) ≤ m := by exact_mod_cast hm1
  have hmM' : (m:ℝ) ≤ M := by exact_mod_cast hmM
  rw [div_le_div_iff₀ hN' hn']
  by_cases h4 : 4*m ≤ s.card
  · have h1 := poly_bd (tabs s0) major (nu s) (hk s) (SS s (lam 0)) b m s.card hcn hcS hm1
      (fun a ha => ⟨hk_pos _ _, by rw [← hcn]; exact hnl a ha⟩) hSl (fun j hj => by have := hS j hj; omega) hb k.toNat
    have h2 : (((tabs s0).filter fun f => (major f : ℤ) = k).card : ℝ) ≤ ((tabs s0).filter fun f => major f = k.toNat).card := by
      exact_mod_cast Finset.card_le_card (Finset.monotone_filter_right _ (fun f _ hf => by omega))
    generalize (((tabs s0).filter fun f => (major f : ℤ) = k).card : ℝ) = x at *
    generalize (((tabs s0).filter fun f => major f = k.toNat).card : ℝ) = x' at *
    generalize ((tabs s0).card:ℝ) = N at *
    have hn1 : (1:ℝ) ≤ s.card := by exact_mod_cast hn0
    generalize (s.card:ℝ) = n at *
    obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m-1, by omega⟩
    rw [Nat.add_sub_cancel] at h1
    have h5 : ((((d+1:ℕ):ℝ))*n+1)^d ≤ (2*(M:ℝ))^d * n^d := by
      rw [← mul_pow]; gcongr; nlinarith
    have h6 : x' * n * n^d ≤ N * (2*(M:ℝ))^(3*M) * n^d := by
      calc x' * n * n^d = x' * n^(d+1) := by ring
        _ ≤ _ := h1
        _ ≤ N * (((2*(M:ℝ))^(d+1) * ((2*(M:ℝ))^d * n^d)) * (2*M)^(d+1)) := by
          gcongr
          linarith
        _ = N * (2*(M:ℝ))^(3*d+2) * n^d := by ring
        _ ≤ _ := by
          gcongr
          · linarith
          · omega
    have h7 : x' * n ≤ N * (2*(M:ℝ))^(3*M) := le_of_mul_le_mul_right h6 (by positivity)
    have h8 : 0 ≤ N * (4*M+1) := by positivity
    nlinarith
  · have h1 : (((tabs s0).filter fun f => (major f : ℤ) = k).card : ℝ) ≤ (tabs s0).card := by
      exact_mod_cast Finset.card_filter_le _ _
    have h2 : (s.card:ℝ) ≤ (2*M:ℝ)^(3*M) + 4*M + 1 := by
      have : (s.card:ℝ) ≤ 4*M := by exact_mod_cast (by omega : s.card ≤ 4*M)
      have h3 : 0 ≤ (2*M:ℝ)^(3*M) := by positivity
      linarith
    calc _ ≤ ((tabs s0).card:ℝ) * ((2*M:ℝ)^(3*M) + 4*M + 1) := by gcongr
      _ = _ := by ring

lemma glob : ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ (s0 : Diagram) s l lam cn, straight s0 → SD s l lam cn →
    s.card = s0.card → (∀ z : ℂ, ∏ p ∈ s, (1 - z ^ hk s p) = ∏ p ∈ s0, (1 - z ^ hk s0 p)) → ((s.card - lam 0 : ℕ):ℝ) / s.card ∈ Set.Icc (0:ℝ) 1 → M ≤ s.card - lam 0 →
    ∀ k : ℤ, |((((tabs s0).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s0).card) - Real.exp (-(((k : ℝ) - avg s0)^2) / (2 * (sd s0)^2)) /
          (Real.sqrt (2 * Real.pi) * sd s0)| ≤ C / (sd s0 * ((s.card - lam 0 : ℕ) : ℝ)) := by
  refine IsCompact.induction_on (s := Set.Icc (0:ℝ) 1) (p := fun S => ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ (s0 : Diagram) s l lam cn, straight s0 → SD s l lam cn →
    s.card = s0.card → (∀ z : ℂ, ∏ p ∈ s, (1 - z ^ hk s p) = ∏ p ∈ s0, (1 - z ^ hk s0 p)) → ((s.card - lam 0 : ℕ):ℝ) / s.card ∈ S → M ≤ s.card - lam 0 →
    ∀ k : ℤ, |((((tabs s0).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s0).card) - Real.exp (-(((k : ℝ) - avg s0)^2) / (2 * (sd s0)^2)) /
          (Real.sqrt (2 * Real.pi) * sd s0)| ≤ C / (sd s0 * ((s.card - lam 0 : ℕ) : ℝ))) isCompact_Icc ?_ ?_ ?_ ?_
  · exact ⟨0, 1, one_pos, fun _ _ _ _ _ _ _ _ _ h => absurd h (Set.notMem_empty _)⟩
  · rintro S S' hSS ⟨M, C, hC, H⟩
    exact ⟨M, C, hC, fun s0 s l lam cn a1 a2 a3 a4 a5 => H s0 s l lam cn a1 a2 a3 a4 (hSS a5)⟩
  · rintro S S' ⟨M, C, hC, H⟩ ⟨M', C', hC', H'⟩
    refine ⟨max M M', max C C', lt_max_of_lt_left hC, ?_⟩
    intro s0 s l lam cn a1 a2 a3 a4 a5 a6 k
    have hs : 0 ≤ sd s0 := Real.sqrt_nonneg _
    rcases a5 with a5 | a5
    · refine (H s0 s l lam cn a1 a2 a3 a4 a5 ((le_max_left _ _).trans a6) k).trans ?_
      gcongr; exact le_max_left _ _
    · refine (H' s0 s l lam cn a1 a2 a3 a4 a5 ((le_max_right _ _).trans a6) k).trans ?_
      gcongr; exact le_max_right _ _
  · intro a ha
    obtain ⟨η, M, C, hη, hC, H⟩ := local_bd a ha.1 ha.2
    refine ⟨Metric.ball a η, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hη), M, C, hC, ?_⟩
    intro s0 s l lam cn a1 a2 a3 a4 a5 a6
    exact H s0 s l lam cn a1 a2 a3 a4 (by rwa [Metric.mem_ball, Real.dist_eq] at a5) a6

end Prove2MeTableauLocal.Proof_uniform_bound

open Prove2MeTableauLocal.Proof_uniform_bound

theorem Prove2MeTableauLocal.uniform_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ s : Diagram, straight s → 0 < sd s → ∀ k : ℤ,
      |((((tabs s).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s).card) -
        Real.exp (-(((k : ℝ) - avg s)^2) / (2 * (sd s)^2)) /
          (Real.sqrt (2 * Real.pi) * sd s)| ≤ C / (sd s * ((s.card - longest s : ℕ) : ℝ)) := by
  obtain ⟨M, C, hC, H⟩ := glob
  obtain ⟨C', hC', H'⟩ := bdd M
  refine ⟨C + (C'*M+1)*M, by positivity, ?_⟩
  intro s0 h0 hsd k
  have hne : s0.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    have : ∀ f : Filling ∅, major f = 0 := by intro f; unfold major; rfl
    unfold sd avg at hsd
    simp [this] at hsd
  obtain ⟨s, l, lam, cn, h, hc, hl, hp⟩ := exists_SD s0 h0 hne
  obtain ⟨hN, hvar, _, _⟩ := small_arc h0 h hc hp
  have hDu := Dl_upper h
  have hnpos : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 ⟨_, h.zero⟩
  rw [hl, ← hc]
  have hm1 : 1 ≤ s.card - lam 0 := by
    by_contra hcon
    have : s.card - lam 0 = 0 := by omega
    rw [this] at hDu
    have : 0 < (sd s0)^2 := by positivity
    rw [hvar] at this
    simp at hDu; linarith
  have hm1' : (1:ℝ) ≤ ((s.card - lam 0 : ℕ):ℝ) := by exact_mod_cast hm1
  by_cases hM : M ≤ s.card - lam 0
  · refine (H s0 s l lam cn h0 h hc hp ⟨by positivity, ?_⟩ hM k).trans ?_
    · rw [div_le_one hnpos]; exact_mod_cast Nat.sub_le _ _
    · gcongr
      have : 0 ≤ (C'*M+1)*(M:ℝ) := by positivity
      linarith
  · have h1 := H' s0 s l lam cn h0 h hc hp hm1 (by omega) k
    have hmM : ((s.card - lam 0 : ℕ):ℝ) ≤ M := by exact_mod_cast (not_le.1 hM).le
    generalize ((s.card - lam 0 : ℕ):ℝ) = m at *
    generalize (s.card:ℝ) = n at *
    have hσn : sd s0 ≤ n*m := by
      apply le_of_sq_le_sq _ (by positivity)
      have : m*n^2 ≤ m^2*n^2 := by gcongr; nlinarith
      nlinarith
    have hm0 : 0 < m := by linarith
    have h2 : C'/n ≤ C'*m/sd s0 := by rw [div_le_div_iff₀ hnpos hsd]; nlinarith
    have h3 : Real.exp (-(((k : ℝ) - avg s0)^2) / (2 * (sd s0)^2)) / (Real.sqrt (2 * Real.pi) * sd s0) ≤ 1/sd s0 := by
      have e1 : Real.exp (-(((k : ℝ) - avg s0)^2) / (2 * (sd s0)^2)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; apply div_nonpos_of_nonpos_of_nonneg <;> [nlinarith [sq_nonneg ((k:ℝ) - avg s0)]; positivity]
      have e2 : 1 ≤ Real.sqrt (2*Real.pi) := by rw [Real.one_le_sqrt]; linarith [Real.pi_gt_three]
      gcongr
      nlinarith
    have h4 : 0 ≤ Real.exp (-(((k : ℝ) - avg s0)^2) / (2 * (sd s0)^2)) / (Real.sqrt (2 * Real.pi) * sd s0) := by positivity
    have h5 : (0:ℝ) ≤ (((tabs s0).filter fun f => (major f : ℤ) = k).card : ℝ) / (tabs s0).card := by positivity
    have h6 : (C'*m+1)/sd s0 ≤ (C + (C'*M+1)*M)/(sd s0*m) := by
      rw [div_le_div_iff₀ hsd (by positivity)]
      have : (C'*m+1)*m ≤ C + (C'*M+1)*M := by
        have : (C'*m+1)*m ≤ (C'*M+1)*M := by gcongr
        linarith
      nlinarith
    have h7 : (C'*m+1)/sd s0 = C'*m/sd s0 + 1/sd s0 := by rw [add_div]
    refine le_trans ?_ h6
    rw [h7, abs_le]
    have h8 : 0 ≤ C'*m/sd s0 := by positivity
    have h9 : 0 ≤ 1/sd s0 := by positivity
    constructor <;> linarith
