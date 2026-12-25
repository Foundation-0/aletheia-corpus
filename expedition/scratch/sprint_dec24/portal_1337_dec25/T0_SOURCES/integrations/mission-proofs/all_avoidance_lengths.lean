-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeBigDescentSchurPositivity.Proof_all_avoidance_lengths.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeBigDescentSchurPositivity

open Prove2MeBigDescentSchurPositivity

open scoped BigOperators

namespace Prove2MeBigDescentSchurPositivity.Proof_all_avoidance_lengths

/-- partitions are finitely supported antitone functions `ℕ →₀ ℕ` -/
def IsPt (l : ℕ →₀ ℕ) : Prop := ∀ r, l (r+1) ≤ l r

def IsHS (u l : ℕ →₀ ℕ) : Prop := ∀ r, u r ≤ l r ∧ l (r+1) ≤ u r

open Classical in
noncomputable def Parts (n : ℕ) : Finset (ℕ →₀ ℕ) :=
  ((Finset.range n).finsuppAntidiag n).filter IsPt

open Classical in
/-- Schur polynomial in the variables `0..q-1` by branching -/
noncomputable def Sch : ℕ → (ℕ →₀ ℕ) → MvPolynomial ℕ ℚ
  | 0, l => if l = 0 then 1 else 0
  | q+1, l => ∑ u ∈ (Finset.Iic l).filter (fun u => IsHS u l),
      Sch q u * MvPolynomial.X q ^ (l.degree - u.degree)

/-- number of standard tableaux -/
noncomputable def fN : ℕ → (ℕ →₀ ℕ) → ℕ
  | 0, l => if l = 0 then 1 else 0
  | n+1, l => ∑ r ∈ Finset.range (n+1),
      if l (r+1) < l r then fN n (l - Finsupp.single r 1) else 0

open Classical in
noncomputable def Gc (m : ℕ) : ℕ → ℕ → (ℕ →₀ ℕ) → ℚ
  | n, 0, l => if l ∈ Parts n ∧ l 0 < m then (fN n l : ℚ) else 0
  | 0, _+1, _ => 0
  | n+1, j+1, u => (1/((j:ℚ)+1)) * ∑ r ∈ Finset.range (n+1),
      if u (r+1) < u r then ((u r : ℚ) - 1 - r) * Gc m n j (u - Finsupp.single r 1) else 0

/-- the derivation `∑ x_i^2 ∂_i` -/
noncomputable def DD : Derivation ℚ (MvPolynomial ℕ ℚ) (MvPolynomial ℕ ℚ) :=
  MvPolynomial.mkDerivation ℚ (fun i => MvPolynomial.X i ^ 2)

/-- embedding into polynomials over ℚ in variables ℕ -/
noncomputable def emb (q : ℕ) : MvPolynomial (Fin q) ℕ →+* MvPolynomial ℕ ℚ :=
  (MvPolynomial.rename (Fin.val : Fin q → ℕ)).toRingHom.comp (MvPolynomial.map (Nat.castRingHom ℚ))

lemma emb_injective (q : ℕ) : Function.Injective (emb q) := by
  unfold emb
  have h1 := MvPolynomial.rename_injective (R := ℚ) (Fin.val : Fin q → ℕ) Fin.val_injective
  have h2 := MvPolynomial.map_injective (σ := Fin q) (Nat.castRingHom ℚ) Nat.cast_injective
  exact h1.comp h2

lemma emb_X (q : ℕ) (i : Fin q) : emb q (MvPolynomial.X i) = MvPolynomial.X i.val := by
  simp [emb]

lemma emb_C (q : ℕ) (c : ℕ) : emb q (MvPolynomial.C c) = MvPolynomial.C (c:ℚ) := by
  simp [emb]

open Classical in
/-- words with no weakly increasing subsequence of length m -/
noncomputable def WW (m q n : ℕ) : MvPolynomial ℕ ℚ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin q =>
      ¬ ∃ pos : Fin m ↪o Fin n, Monotone (fun i => w (pos i))), ∏ i, MvPolynomial.X (w i).val

lemma IsPt.anti {l : ℕ →₀ ℕ} (h : IsPt l) : Antitone l := antitone_nat_of_succ_le h

lemma IsPt.lt_degree {l : ℕ →₀ ℕ} (h : IsPt l) {i : ℕ} (hi : l i ≠ 0) : i < l.degree := by
  have h1 : Finset.range (i+1) ⊆ l.support := by
    intro k hk
    have := h.anti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))
    rw [Finsupp.mem_support_iff]; omega
  have h2 := Finset.card_le_card h1
  rw [Finset.card_range] at h2
  have h3 : l.support.card ≤ l.degree := by
    rw [Finsupp.degree_apply, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun k hk => ?_
    have := Finsupp.mem_support_iff.1 hk
    omega
  omega

lemma mem_Parts {n : ℕ} {l : ℕ →₀ ℕ} : l ∈ Parts n ↔ IsPt l ∧ l.degree = n := by
  classical
  unfold Parts
  rw [Finset.mem_filter, Finset.mem_finsuppAntidiag', and_comm]
  refine and_congr_right fun h => ?_
  constructor
  · rintro ⟨h1, h2⟩
    rw [← h1]; rfl
  · intro h1
    refine ⟨h1, fun i hi => ?_⟩
    rw [Finset.mem_range, ← h1]
    exact h.lt_degree (Finsupp.mem_support_iff.1 hi)

lemma add_box_apply (l : ℕ →₀ ℕ) (r i : ℕ) :
    (l + Finsupp.single r 1 : ℕ →₀ ℕ) i = l i + if r = i then 1 else 0 := by
  simp [Finsupp.single_apply]

lemma sub_box_apply (l : ℕ →₀ ℕ) (r i : ℕ) :
    (l - Finsupp.single r 1 : ℕ →₀ ℕ) i = l i - if r = i then 1 else 0 := by
  simp [Finsupp.single_apply]

lemma sub_add_box (u : ℕ →₀ ℕ) (r : ℕ) (h : 0 < u r) :
    u - Finsupp.single r 1 + Finsupp.single r 1 = u := by
  ext i
  rw [add_box_apply, sub_box_apply]
  split_ifs with hi
  · subst hi; omega
  · omega

open Classical in
lemma box_reindex {M : Type*} [AddCommMonoid M] (n : ℕ) (F : (ℕ →₀ ℕ) → ℕ → M) :
    (∑ l ∈ Parts n, ∑ r ∈ Finset.range (n+1), if IsPt (l + Finsupp.single r 1) then F l r else 0)
    = ∑ u ∈ Parts (n+1), ∑ r ∈ Finset.range (n+1),
        if u (r+1) < u r then F (u - Finsupp.single r 1) r else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun p _ => (p.1 + Finsupp.single p.2 1, p.2))
    (fun p _ => (p.1 - Finsupp.single p.2 1, p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨l, r⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, mem_Parts] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    refine ⟨⟨⟨h4, by simp [h2]⟩, h3⟩, ?_⟩
    have := h1 r
    simp only [add_box_apply]
    simp; omega
  · rintro ⟨u, r⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, mem_Parts] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    have e := sub_add_box u r (by omega)
    refine ⟨⟨⟨?_, ?_⟩, h3⟩, by rw [e]; exact h1⟩
    · intro i
      have := h1 i
      simp only [sub_box_apply]
      split_ifs <;> first | omega | (subst_vars; omega)
    · have := congrArg Finsupp.degree e
      simp at this
      omega
  · rintro ⟨l, r⟩ h
    simp
  · rintro ⟨u, r⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, mem_Parts] at h ⊢
    exact Prod.ext (sub_add_box u r (by omega)) rfl
  · rintro ⟨l, r⟩ h
    simp

open Classical in
noncomputable def PL (N : ℕ) : Finset (ℕ →₀ ℕ) := (Finset.range (N+1)).biUnion Parts

lemma mem_PL {N : ℕ} {l : ℕ →₀ ℕ} : l ∈ PL N ↔ IsPt l ∧ l.degree ≤ N := by
  classical
  unfold PL
  simp only [Finset.mem_biUnion, Finset.mem_range, mem_Parts]
  constructor
  · rintro ⟨a, h, h1, h2⟩; exact ⟨h1, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, by omega, h1, rfl⟩

lemma deg_mono {u l : ℕ →₀ ℕ} (h : u ≤ l) : u.degree ≤ l.degree := by
  have : l = u + (l - u) := by
    ext i; have := h i; simp; omega
  rw [this, map_add]; omega

lemma IsHS.pt {u l : ℕ →₀ ℕ} (h : IsHS u l) : IsPt u := fun r => ((h (r+1)).1).trans (h r).2

open Classical in
lemma hs_filter {l : ℕ →₀ ℕ} {N : ℕ} (h : l.degree ≤ N) :
    (Finset.Iic l).filter (fun u => IsHS u l) = (PL N).filter (fun u => IsHS u l) := by
  ext u
  simp only [Finset.mem_filter, Finset.mem_Iic, mem_PL]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.pt, (deg_mono h1).trans h⟩, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨fun i => (h2 i).1, h2⟩

lemma deg_range (l : ℕ →₀ ℕ) (R : ℕ) (hz : ∀ i, R ≤ i → l i = 0) :
    (l.degree : ℚ) = ∑ i ∈ Finset.range R, (l i : ℚ) := by
  rw [Finsupp.degree_apply, Nat.cast_sum]
  apply Finset.sum_subset
  · intro i hi
    rw [Finset.mem_range]; by_contra hc
    exact (Finsupp.mem_support_iff.1 hi) (hz i (by omega))
  · intro i _ hi; simpa using hi

lemma hs_box (l v : ℕ →₀ ℕ) (r : ℕ) (h : ¬ IsHS v l) :
    ((v (r+1) < v r ∧ IsHS (v - Finsupp.single r 1) l) → v r = l r + 1) ∧
    ((IsPt (l + Finsupp.single r 1) ∧ IsHS v (l + Finsupp.single r 1)) → v r = l r + 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    by_contra hc
    apply h
    intro i
    have := h2 i
    have h4 := h2 r
    simp only [sub_box_apply, if_true] at this h4
    split_ifs at this <;> first | omega | (subst_vars; omega)
  · rintro ⟨h1, h2⟩
    by_contra hc
    apply h
    intro i
    have := h2 i
    have h4 := h2 r
    simp only [add_box_apply, if_true] at this h4
    split_ifs at this <;> first | omega | (subst_vars; omega)

lemma hs_box_iff (l v : ℕ →₀ ℕ) (hl : IsPt l) (hv : IsPt v) (r : ℕ) (h : ¬ IsHS v l) :
    (v (r+1) < v r ∧ IsHS (v - Finsupp.single r 1) l) ↔
        (IsPt (l + Finsupp.single r 1) ∧ IsHS v (l + Finsupp.single r 1)) := by
  constructor
  · intro h12
    have h3 := (hs_box l v r h).1 h12
    obtain ⟨h1, h2⟩ := h12
    constructor
    · intro i
      have := hl i
      have h5 := h2 i
      have h6 := hv i
      simp only [add_box_apply]
      simp only [sub_box_apply] at h5
      split_ifs at h5 ⊢ <;> first | omega | (subst_vars; omega)
    · intro i
      have h5 := h2 i
      have h6 := hv i
      simp only [add_box_apply]
      simp only [sub_box_apply] at h5
      split_ifs at h5 ⊢ <;> first | omega | (subst_vars; omega)
  · intro h12
    have h3 := (hs_box l v r h).2 h12
    obtain ⟨h1, h2⟩ := h12
    have h7 := (h2 (r+1)).1
    have h8 := hl r
    simp only [add_box_apply] at h7
    rw [if_neg (by omega)] at h7
    refine ⟨by omega, ?_⟩
    intro i
    have h5 := h2 i
    have h6 := hl i
    simp only [sub_box_apply]
    simp only [add_box_apply] at h5
    split_ifs at h5 ⊢ <;> first | omega | (subst_vars; omega)

lemma hs_addA (l v : ℕ →₀ ℕ) (hl : IsPt l) (h : IsHS v l) (r : ℕ) :
    (IsPt (l + Finsupp.single (r+1) 1) ∧ IsHS v (l + Finsupp.single (r+1) 1)) ↔ l (r+1) < v r := by
  constructor
  · rintro ⟨_, h2⟩
    have := (h2 r).2
    simp only [add_box_apply, if_true] at this; omega
  · intro h1
    have h3 := (h r).1
    constructor
    · intro i; have := hl i; simp only [add_box_apply]
      split_ifs <;> first | omega | (have : i = r := by omega
                                     subst this; omega)
    · intro i; have := h i; simp only [add_box_apply]
      split_ifs <;> first | omega | (have : i = r := by omega
                                     subst this; omega)

lemma hs_add0 (l v : ℕ →₀ ℕ) (hl : IsPt l) (h : IsHS v l) :
    (IsPt (l + Finsupp.single 0 1) ∧ IsHS v (l + Finsupp.single 0 1)) := by
  constructor
  · intro i; have := hl i; rcases i with _ | i <;> simp [add_box_apply] at this ⊢ <;> omega
  · intro i; have := h i; rcases i with _ | i <;> simp [add_box_apply] at this ⊢ <;> omega

lemma hs_subB (l v : ℕ →₀ ℕ) (h : IsHS v l) (r : ℕ) :
    (v (r+1) < v r ∧ IsHS (v - Finsupp.single r 1) l) ↔ l (r+1) < v r := by
  constructor
  · rintro ⟨h1, h2⟩
    have := (h2 r).2
    simp only [sub_box_apply, if_true] at this; omega
  · intro h1
    have h3 := (h (r+1)).1
    refine ⟨by omega, ?_⟩
    intro i; have := h i; simp only [sub_box_apply]
    split_ifs <;> first | omega | (subst_vars; omega)

open Classical in
lemma tele (l v : ℕ →₀ ℕ) (hl : IsPt l) (hv : IsPt v) (R : ℕ) (hR : l.degree + 1 ≤ R) :
    (∑ r ∈ Finset.range R, if v (r+1) < v r ∧ IsHS (v - Finsupp.single r 1) l then ((v r : ℚ) - 1 - r) else 0)
     + (if IsHS v l then (((l.degree - v.degree : ℕ)) : ℚ) else 0)
    = ∑ r ∈ Finset.range R, if IsPt (l + Finsupp.single r 1) ∧ IsHS v (l + Finsupp.single r 1) then
        ((l r : ℚ) - r) else 0 := by
  by_cases h : IsHS v l
  · obtain ⟨R, rfl⟩ : ∃ k, R = k + 1 := ⟨R-1, by omega⟩
    rw [if_pos h]
    have hz : ∀ i, R ≤ i → l i = 0 := fun i hi => by
      by_contra hc
      have := hl.lt_degree hc
      omega
    have hzv : ∀ i, R ≤ i → v i = 0 := fun i hi => by
      have := (h i).1; have := hz i hi; omega
    rw [Finset.sum_range_succ, Finset.sum_range_succ', if_pos (hs_add0 l v hl h)]
    simp_rw [hs_addA l v hl h, hs_subB l v h]
    rw [if_neg (by rw [hz _ (by omega), hzv _ le_rfl]; omega)]
    rw [Nat.cast_sub (deg_mono fun i => (h i).1), deg_range l (R+1) (fun i hi => hz i (by omega)),
      deg_range v R hzv, Finset.sum_range_succ']
    have : (∑ x ∈ Finset.range R, if l (x + 1) < v x then ((l (x + 1):ℚ) - ((x + 1 : ℕ):ℚ)) else 0)
        = (∑ x ∈ Finset.range R, if l (x + 1) < v x then ((v x:ℚ) - 1 - (x:ℚ)) else 0)
          + ∑ x ∈ Finset.range R, (l (x+1) : ℚ) - ∑ x ∈ Finset.range R, (v x : ℚ) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 := (h x).2
      split_ifs with h2
      · push_cast; ring
      · have : l (x+1) = v x := by omega
        rw [this]; ring
    rw [this]
    push_cast
    ring
  · rw [if_neg h, add_zero]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [hs_box_iff l v hl hv r h]
    split_ifs with h1
    · rw [(hs_box l v r h).2 h1]; push_cast; ring
    · rfl

open Classical in
lemma box_reindex2 {M : Type*} [AddCommMonoid M] (l : ℕ →₀ ℕ) (N R : ℕ) (hN : l.degree + 1 ≤ N)
    (F : (ℕ →₀ ℕ) → ℕ → M) :
    (∑ u ∈ (PL N).filter (fun u => IsHS u l), ∑ r ∈ Finset.range R,
      if IsPt (u + Finsupp.single r 1) then F (u + Finsupp.single r 1) r else 0)
    = ∑ v ∈ PL N, ∑ r ∈ Finset.range R,
        if v (r+1) < v r ∧ IsHS (v - Finsupp.single r 1) l then F v r else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij' (fun p _ => (p.1 + Finsupp.single p.2 1, p.2))
    (fun p _ => (p.1 - Finsupp.single p.2 1, p.2)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u, r⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, mem_PL] at h ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h5⟩, h3⟩, h4⟩ := h
    have h6 := deg_mono (fun i => (h5 i).1)
    refine ⟨⟨⟨h4, by simp; omega⟩, h3⟩, ?_, by simpa using h5⟩
    have := h1 r
    simp only [add_box_apply]
    simp; omega
  · rintro ⟨v, r⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, mem_PL] at h ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := h
    have e := sub_add_box v r (by omega)
    refine ⟨⟨⟨⟨h5.pt, ?_⟩, h5⟩, h3⟩, by rw [e]; exact h1⟩
    have := congrArg Finsupp.degree e
    simp at this
    omega
  · rintro ⟨l, r⟩ h
    simp
  · rintro ⟨u, r⟩ h
    simp only [Finset.mem_filter, Finset.mem_product, mem_PL] at h ⊢
    exact Prod.ext (sub_add_box u r (by omega)) rfl
  · rintro ⟨l, r⟩ h
    simp

lemma DD_X_pow (q d : ℕ) : DD (MvPolynomial.X q ^ d) = (d:ℚ) • MvPolynomial.X q ^ (d+1) := by
  rw [Derivation.leibniz_pow]
  unfold DD
  rw [MvPolynomial.mkDerivation_X]
  cases d with
  | zero => simp
  | succ d =>
    simp only [Nat.add_sub_cancel, smul_eq_mul, ← pow_add, ← Nat.cast_smul_eq_nsmul ℚ]

open Classical in
lemma DD_Sch' (q : ℕ) : ∀ (l : ℕ →₀ ℕ) (R : ℕ), IsPt l → l.degree + 1 ≤ R →
    DD (Sch q l) = ∑ r ∈ Finset.range R,
      if IsPt (l + Finsupp.single r 1) then ((l r : ℚ) - r) • Sch q (l + Finsupp.single r 1) else 0 := by
  induction q with
  | zero =>
    intro l R hl hR
    have e1 : DD (Sch 0 l) = 0 := by
      unfold Sch; split_ifs <;> simp
    rw [e1]
    symm
    refine Finset.sum_eq_zero fun r _ => ?_
    have : l + Finsupp.single r 1 ≠ 0 := by
      intro h
      have := congrArg Finsupp.degree h
      simp at this
    simp [Sch, this]
  | succ q ih =>
    intro l R hl hR
    set N := l.degree + 1 with hN
    set Y : (ℕ →₀ ℕ) → MvPolynomial ℕ ℚ := fun v => Sch q v * MvPolynomial.X q ^ (N - v.degree) with hY
    have e1 : DD (Sch (q+1) l) = ∑ v ∈ PL N, ((∑ r ∈ Finset.range R,
        if v (r+1) < v r ∧ IsHS (v - Finsupp.single r 1) l then ((v r : ℚ) - 1 - r) else 0)
         + (if IsHS v l then (((l.degree - v.degree : ℕ)) : ℚ) else 0)) • Y v := by
      simp_rw [add_smul, Finset.sum_smul]
      rw [Finset.sum_add_distrib]
      have := box_reindex2 l N R le_rfl (fun v r => ((v r : ℚ) - 1 - r) • Y v)
      simp_rw [ite_smul, zero_smul]
      rw [← this, ← Finset.sum_filter (s := PL N) (p := fun v => IsHS v l), ← Finset.sum_add_distrib,
        Sch, hs_filter (N := N) (by omega), map_sum]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.mem_filter, mem_PL] at hu
      have hd := deg_mono (fun i => (hu.2 i).1)
      rw [Derivation.leibniz, DD_X_pow, ih u R hu.1.1 (by omega), add_comm]
      congr 1
      · rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs
        · simp only [hY, add_box_apply, if_true, smul_eq_mul, map_add, Finsupp.degree_single]
          have e : N - (u.degree + 1) = l.degree - u.degree := by omega
          rw [e, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
          push_cast
          rw [add_sub_cancel_right]
          ring
        · simp
      · simp only [hY]
        have e : N - u.degree = l.degree - u.degree + 1 := by omega
        rw [e, smul_eq_mul, mul_smul_comm]
    rw [e1]
    have e2 := fun v (hv : v ∈ PL N) => tele l v hl (mem_PL.1 hv).1 R hR
    rw [Finset.sum_congr rfl fun v hv => by rw [e2 v hv]]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with hp
    · have hd : (l + Finsupp.single r 1).degree = N := by simp [hN]
      rw [Sch, hs_filter (N := N) hd.le, Finset.smul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [hp, true_and, hd]
      split_ifs <;> simp [hY]
    · simp [hp]

def Val (T : ℕ → (ℕ →₀ ℕ)) : Prop := T 0 = 0 ∧ ∀ i, IsHS (T i) (T (i+1))

def rowI (T : ℕ → (ℕ →₀ ℕ)) (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => if i ≤ a then 0 else if T i (rowI T a i) = T (i+1) (rowI T a i) then rowI T a i else rowI T a i + 1

lemma rowI_succ (T : ℕ → (ℕ →₀ ℕ)) (a i : ℕ) (h : ¬ i ≤ a) : rowI T a (i+1) =
    if T i (rowI T a i) = T (i+1) (rowI T a i) then rowI T a i else rowI T a i + 1 := by
  conv_lhs => rw [rowI]
  exact if_neg h

noncomputable def insI (T : ℕ → (ℕ →₀ ℕ)) (a : ℕ) (i : ℕ) : ℕ →₀ ℕ :=
  if i ≤ a then T i else T i + Finsupp.single (rowI T a i) 1

lemma IsHS.pt' {u l : ℕ →₀ ℕ} (h : IsHS u l) : IsPt l := fun r => ((h r).2).trans (h r).1

lemma Val.pt {T : ℕ → (ℕ →₀ ℕ)} (h : Val T) (i : ℕ) : IsPt (T i) := (h.2 i).pt

lemma local_rule {u l : ℕ →₀ ℕ} (h : IsHS u l) (r : ℕ) (hu : IsPt (u + Finsupp.single r 1)) :
    IsHS (u + Finsupp.single r 1) (l + Finsupp.single (if u r = l r then r else r+1) 1) := by
  have h2 := h r
  intro i
  have h1 := h i
  have h3 := hu i
  simp only [add_box_apply] at h3 ⊢
  constructor
  · split_ifs <;> first | omega | (subst_vars; omega)
  · split_ifs at h3 ⊢ <;> first | omega | (subst_vars; omega) | (have : i = r := by omega
                                                                 subst this; omega) | skip
    all_goals
      (have h4 := hu i
       have h5 := h (i+1)
       simp only [add_box_apply] at h4
       subst_vars
       simp at h4
       omega)

lemma ins_val {T : ℕ → (ℕ →₀ ℕ)} (h : Val T) (a : ℕ) : Val (insI T a) := by
  refine ⟨by simp [insI, h.1], ?_⟩
  intro i
  induction i with
  | zero =>
    unfold insI
    rw [if_pos (Nat.zero_le _)]
    split_ifs with h1
    · exact h.2 0
    · have : rowI T a (0+1) = 0 := by simp [rowI]
      rw [this]
      exact (hs_add0 _ _ (h.pt 1) (h.2 0)).2
  | succ i ih =>
    by_cases h1 : i + 1 + 1 ≤ a
    · unfold insI
      rw [if_pos h1, if_pos (by omega)]; exact h.2 _
    · by_cases h2 : i + 1 ≤ a
      · unfold insI
        rw [if_neg h1, if_pos h2]
        have : rowI T a (i+1+1) = 0 := by rw [rowI, if_pos h2]
        rw [this]
        exact (hs_add0 _ _ (h.pt _) (h.2 _)).2
      · have h3 := ih.pt'
        unfold insI at h3 ⊢
        rw [if_neg h2] at h3
        rw [if_neg h1, if_neg h2]
        have := local_rule (h.2 (i+1)) _ h3
        rw [rowI_succ T a (i+1) h2]
        exact this

lemma row0 {T : ℕ → (ℕ →₀ ℕ)} (h : Val T) (a i : ℕ) (hi : a + 1 ≤ i) :
    T (a+1) 0 ≤ T i 0 ∧ (rowI T a i = 0 ↔ T i 0 = T (a+1) 0) := by
  induction i, hi using Nat.le_induction with
  | base => simp [rowI]
  | succ i hi ih =>
    have h1 := (h.2 i 0).1
    refine ⟨by omega, ?_⟩
    rw [rowI, if_neg (by omega)]
    by_cases h2 : rowI T a i = 0
    · rw [h2]
      have := ih.2.1 h2
      split_ifs <;> first | omega | (simp; omega) | simp
    · have : T i 0 ≠ T (a+1) 0 := fun h3 => h2 (ih.2.2 h3)
      split_ifs <;> first | omega | (simp; omega) | simp

lemma ins_first {T : ℕ → (ℕ →₀ ℕ)} (h : Val T) (a i k : ℕ) :
    k ≤ insI T a i 0 ↔ (k ≤ T i 0 ∨ (a < i ∧ k ≤ T (a+1) 0 + 1)) := by
  unfold insI
  split_ifs with h1
  · constructor
    · exact fun h => Or.inl h
    · rintro (h | h)
      · exact h
      · omega
  · have := row0 h a i (by omega)
    rw [add_box_apply]
    split_ifs with h2
    · have := this.2.1 h2; omega
    · have h3 : T i 0 ≠ T (a+1) 0 := fun h3 => h2 (this.2.2 h3)
      omega

lemma row_congr {T1 T2 : ℕ → (ℕ →₀ ℕ)} (a : ℕ) (q : ℕ) (h : ∀ i ≤ q, T1 i = T2 i) :
    rowI T1 a q = rowI T2 a q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [rowI, rowI, ih (fun i hi => h i (by omega)), h q (by omega), h (q+1) le_rfl]

lemma ins_unique (q : ℕ) : ∀ (T1 T2 : ℕ → (ℕ →₀ ℕ)) (a1 a2 : ℕ), Val T1 → Val T2 → a1 < q → a2 < q →
    (∀ i ≤ q, insI T1 a1 i = insI T2 a2 i) → rowI T1 a1 q = rowI T2 a2 q →
    a1 = a2 ∧ ∀ i ≤ q, T1 i = T2 i := by
  induction q with
  | zero => intro _ _ a1 _ _ _ h; omega
  | succ q ih =>
    intro T1 T2 a1 a2 v1 v2 ha1 ha2 he hr
    have htop : T1 (q+1) = T2 (q+1) := by
      have := he (q+1) le_rfl
      unfold insI at this
      rw [if_neg (by omega), if_neg (by omega), hr] at this
      exact add_right_cancel this
    have aux : ∀ (T1 T2 : ℕ → (ℕ →₀ ℕ)) (a2 : ℕ), Val T1 → Val T2 → a2 < q →
        (∀ i ≤ q+1, insI T1 q i = insI T2 a2 i) → rowI T1 q (q+1) = rowI T2 a2 (q+1) →
        T1 (q+1) = T2 (q+1) → False := by
      intro T1 T2 a2 v1 v2 ha he hr ht
      have e1 := he q (by omega)
      unfold insI at e1
      rw [if_pos le_rfl, if_neg (by omega)] at e1
      have h0 : rowI T1 q (q+1) = 0 := by simp [rowI]
      rw [h0, rowI, if_neg (by omega)] at hr
      have h3 := (v1.2 q 0).1
      split_ifs at hr with h1
      rw [← hr] at h1 e1
      rw [e1, add_box_apply, ht] at h3
      simp at h3
      omega
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha1 with h1 | h1
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha2 with h2 | h2
      · have hq := he q (by omega)
        unfold insI at hq
        rw [if_neg (by omega), if_neg (by omega)] at hq
        have hrq : rowI T1 a1 q = rowI T2 a2 q := by
          rw [rowI_succ T1 a1 q (by omega), rowI_succ T2 a2 q (by omega)] at hr
          rw [htop] at hr
          have q1 := (v1.2 q)
          have q2 := (v2.2 q)
          rw [htop] at q1
          generalize rowI T1 a1 q = r1 at *
          generalize rowI T2 a2 q = r2 at *
          have c1 := DFunLike.congr_fun hq r1
          have c2 := DFunLike.congr_fun hq r2
          simp only [add_box_apply, if_true] at c1 c2
          have d1 := q1 r1
          have d2 := q2 r2
          have d3 := q1 r2
          have d4 := q2 r1
          split_ifs at hr c1 c2 <;> omega
        have := ih T1 T2 a1 a2 v1 v2 h1 h2 (fun i hi => he i (by omega)) hrq
        refine ⟨this.1, fun i hi => ?_⟩
        rcases Nat.le_succ_iff.1 hi with h | h
        · exact this.2 i h
        · rw [h]; exact htop
      · subst h2
        exact (aux T2 T1 a1 v2 v1 h1 (fun i hi => (he i hi).symm) hr.symm htop.symm).elim
    · subst h1
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha2 with h2 | h2
      · exact (aux T1 T2 a2 v1 v2 h2 he hr htop).elim
      · subst h2
        refine ⟨rfl, fun i hi => ?_⟩
        rcases Nat.le_succ_iff.1 hi with h | h
        · have := he i hi
          unfold insI at this
          rwa [if_pos h, if_pos h] at this
        · rw [h]; exact htop

lemma sub_pt {u : ℕ →₀ ℕ} (h1 : IsPt u) (r : ℕ) (h4 : u (r+1) < u r) : IsPt (u - Finsupp.single r 1) := by
  intro i
  have := h1 i
  simp only [sub_box_apply]
  split_ifs <;> first | omega | (subst_vars; omega)

lemma ins_exists (q : ℕ) : ∀ (T' : ℕ → (ℕ →₀ ℕ)) (r : ℕ), Val T' → T' q (r+1) < T' q r →
    ∃ (T : ℕ → (ℕ →₀ ℕ)) (a : ℕ), Val T ∧ a < q ∧ (∀ i ≤ q, insI T a i = T' i) ∧ rowI T a q = r ∧
      ∀ i, q ≤ i → T i = T q := by
  induction q with
  | zero => intro T' r v h; rw [v.1] at h; simp at h
  | succ q ih =>
    intro T' r v h
    have hs := v.2 q
    have hpt := v.pt (q+1)
    -- extension of a chain
    have ext : ∀ T : ℕ → (ℕ →₀ ℕ), Val T → IsHS (T q) (T' (q+1) - Finsupp.single r 1) →
        Val (fun i => if i ≤ q then T i else T' (q+1) - Finsupp.single r 1) := by
      intro T vT hT
      refine ⟨by simp [vT.1], fun i => ?_⟩
      by_cases h1 : i + 1 ≤ q
      · simp only [h1, if_true, (by omega : i ≤ q)]; exact vT.2 i
      · by_cases h2 : i ≤ q
        · obtain rfl : i = q := by omega
          simp only [h1, if_false, h2, if_true]; exact hT
        · simp only [h1, if_false, h2]
          exact fun j => ⟨le_rfl, sub_pt hpt r h j⟩
    by_cases hc : r = 0 ∧ T' q 0 < T' (q+1) 0
    · obtain ⟨rfl, hc⟩ := hc
      have hT : IsHS (T' q) (T' (q+1) - Finsupp.single 0 1) := by
        intro i
        have := hs i
        simp only [sub_box_apply]
        split_ifs <;> first | omega | (subst_vars; omega)
      refine ⟨_, q, ext T' v hT, by omega, ?_, by simp [rowI], ?_⟩
      · intro i hi
        unfold insI
        by_cases h1 : i ≤ q
        · simp [h1]
        · obtain rfl : i = q + 1 := by omega
          simp only [h1, if_false]
          have : rowI (fun i => if i ≤ q then T' i else T' (q+1) - Finsupp.single 0 1) q (q+1) = 0 := by
            simp [rowI]
          rw [this]
          exact sub_add_box _ _ (by omega)
      · intro i hi
        simp
        intro h; omega
    · obtain ⟨r1, hr1, hr2⟩ : ∃ r1, T' q (r1+1) < T' q r1 ∧
          ((r1 = r ∧ T' q r = T' (q+1) r) ∨ (r = r1 + 1 ∧ T' q r < T' (q+1) r)) := by
        by_cases h1 : T' q r = T' (q+1) r
        · refine ⟨r, ?_, Or.inl ⟨rfl, h1⟩⟩
          have := (hs (r+1)).1; omega
        · have h2 := (hs r).1
          have h3 : r ≠ 0 := fun h3 => hc ⟨h3, by rw [h3] at h1 h2; omega⟩
          obtain ⟨r1, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h3
          refine ⟨r1, ?_, Or.inr ⟨rfl, by simp only [Nat.succ_eq_add_one] at *; omega⟩⟩
          have := (hs r1).2
          simp only [Nat.succ_eq_add_one] at *; omega
      obtain ⟨T, a, vT, ha, hT, hrow, -⟩ := ih T' r1 v hr1
      have hTq : T q + Finsupp.single r1 1 = T' q := by
        have := hT q le_rfl
        unfold insI at this
        rwa [if_neg (by omega), hrow] at this
      have hTv : ∀ i, T q i + (if r1 = i then 1 else 0) = T' q i := fun i => by
        rw [← hTq, add_box_apply]
      have hT2 : IsHS (T q) (T' (q+1) - Finsupp.single r 1) := by
        intro i
        have h1 := hs i
        have h2 := hTv i
        simp only [sub_box_apply]
        split_ifs at h2 ⊢ <;> first | omega | (subst_vars; omega) | (rcases hr2 with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> subst_vars <;> omega)
      set T2 : ℕ → (ℕ →₀ ℕ) := fun i => if i ≤ q then T i else T' (q+1) - Finsupp.single r 1 with hT2d
      have hT2q : ∀ i ≤ q, T2 i = T i := fun i hi => by simp [hT2d, hi]
      have hrow2 : rowI T2 a (q+1) = r := by
        rw [rowI, if_neg (by omega), row_congr a q hT2q, hrow, hT2q q le_rfl]
        have e : T2 (q+1) = T' (q+1) - Finsupp.single r 1 := by simp [hT2d]
        rw [e, sub_box_apply]
        have h2 := hTv r1
        have h3 := hs r1
        simp only [if_true] at h2
        rcases hr2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · subst h5; rw [if_pos rfl, if_pos (by omega)]
        · subst h5; rw [if_neg (by omega : ¬ (r1 + 1 = r1)), if_neg (by omega)]
      refine ⟨T2, a, ext T vT hT2, by omega, ?_, hrow2, ?_⟩
      · intro i hi
        by_cases h1 : i ≤ q
        · rw [← hT i h1]
          unfold insI
          rw [hT2q i h1, row_congr a i (fun j hj => hT2q j (by omega))]
        · obtain rfl : i = q + 1 := by omega
          unfold insI
          rw [if_neg (by omega), hrow2]
          simp only [hT2d, h1, if_false]
          exact sub_add_box _ _ (by omega)
      · intro i hi
        simp [hT2d]
        intro h; omega

/-- P-tableau of a word -/
noncomputable def PN : ℕ → (ℕ → ℕ) → ℕ → (ℕ →₀ ℕ)
  | 0, _ => fun _ => 0
  | n+1, w => insI (PN n w) (w n)

lemma PN_val (n : ℕ) (w : ℕ → ℕ) : Val (PN n w) := by
  induction n with
  | zero => exact ⟨rfl, fun i r => by simp [PN]⟩
  | succ n ih => exact ins_val ih _

lemma PN_congr (n : ℕ) (w w' : ℕ → ℕ) (h : ∀ i < n, w i = w' i) : PN n w = PN n w' := by
  induction n with
  | zero => rfl
  | succ n ih => rw [PN, PN, ih (fun i hi => h i (by omega)), h n (by omega)]

def LP (n : ℕ) (w : ℕ → ℕ) (i k : ℕ) : Prop := ∃ S ⊆ Finset.range n, S.card = k ∧
  (∀ x ∈ S, ∀ y ∈ S, x < y → w x ≤ w y) ∧ ∀ x ∈ S, w x < i

lemma LP_iff (n : ℕ) (w : ℕ → ℕ) : ∀ i k, LP n w i k ↔ k ≤ PN n w i 0 := by
  induction n with
  | zero =>
    intro i k
    simp only [PN, Finsupp.coe_zero, Pi.zero_apply, Nat.le_zero]
    constructor
    · rintro ⟨S, h, h1, _⟩
      rw [Finset.range_zero, Finset.subset_empty] at h
      rw [← h1, h]; rfl
    · rintro rfl
      exact ⟨∅, by simp, rfl, by simp, by simp⟩
  | succ n ih =>
    intro i k
    rw [PN, ins_first (PN_val n w), ← ih]
    constructor
    · rintro ⟨S, h, h1, h2, h3⟩
      by_cases hn : n ∈ S
      · right
        refine ⟨h3 n hn, ?_⟩
        have : LP n w (w n + 1) (k-1) := by
          refine ⟨S.erase n, ?_, by rw [Finset.card_erase_of_mem hn, h1], ?_, ?_⟩
          · intro x hx
            rw [Finset.mem_erase] at hx
            have := Finset.mem_range.1 (h hx.2)
            rw [Finset.mem_range]; omega
          · intro x hx y hy; exact h2 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
          · intro x hx
            rw [Finset.mem_erase] at hx
            have := Finset.mem_range.1 (h hx.2)
            have := h2 x hx.2 n hn (by omega)
            omega
        rw [ih] at this; omega
      · left
        refine ⟨S, ?_, h1, h2, h3⟩
        intro x hx
        have := Finset.mem_range.1 (h hx)
        have : x ≠ n := fun h => hn (h ▸ hx)
        rw [Finset.mem_range]; omega
    · rintro (⟨S, h, h1, h2, h3⟩ | ⟨h, h1⟩)
      · exact ⟨S, h.trans (Finset.range_subset_range.2 (by omega)), h1, h2, h3⟩
      · rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact ⟨∅, by simp, rfl, by simp, by simp⟩
        obtain ⟨S, h4, h5, h6, h7⟩ := (ih (w n + 1) (k-1)).2 (by omega)
        have hn : n ∉ S := fun hn => by simpa using h4 hn
        refine ⟨insert n S, ?_, by rw [Finset.card_insert_of_notMem hn]; omega, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · simp
          · have := Finset.mem_range.1 (h4 hx)
            rw [Finset.mem_range]; omega
        · intro x hx y hy hxy
          rcases Finset.mem_insert.1 hx with hx' | hx'
          · rcases Finset.mem_insert.1 hy with hy' | hy'
            · omega
            · have := Finset.mem_range.1 (h4 hy'); omega
          · rcases Finset.mem_insert.1 hy with hy' | hy'
            · have := h7 x hx'; rw [hy']; omega
            · exact h6 x hx' y hy' hxy
        · intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact h
          · have := h7 x hx; omega

open Classical in
noncomputable def Ch : ℕ → (ℕ →₀ ℕ) → Finset (ℕ → (ℕ →₀ ℕ))
  | 0, l => if l = 0 then {fun _ => 0} else ∅
  | q+1, l => ((Finset.Iic l).filter (fun u => IsHS u l)).biUnion
      fun u => (Ch q u).image (fun T i => if i ≤ q then T i else l)

lemma mem_Ch (q : ℕ) : ∀ (l : ℕ →₀ ℕ), IsPt l → ∀ T, (T ∈ Ch q l ↔ Val T ∧ ∀ i, q ≤ i → T i = l) := by
  classical
  induction q with
  | zero =>
    intro l hl T
    unfold Ch
    split_ifs with h
    · subst h
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨⟨rfl, fun i r => by simp⟩, fun _ _ => rfl⟩
      · rintro ⟨_, h⟩; funext i; exact h i (Nat.zero_le _)
    · simp only [Finset.notMem_empty, false_iff]
      rintro ⟨h1, h2⟩
      exact h (by rw [← h2 0 le_rfl, h1.1])
  | succ q ih =>
    intro l hl T
    rw [Ch]
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Iic, Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨h1, h2⟩, T0, h3, rfl⟩
      obtain ⟨h4, h5⟩ := (ih u h2.pt T0).1 h3
      refine ⟨⟨by simp [h4.1], fun i => ?_⟩, fun i hi => by simp; intro h; omega⟩
      by_cases h6 : i + 1 ≤ q
      · simp only [h6, if_true, (by omega : i ≤ q)]; exact h4.2 i
      · by_cases h7 : i ≤ q
        · obtain rfl : i = q := by omega
          simp only [h6, if_false, h7, if_true]; rw [h5 _ le_rfl]; exact h2
        · simp only [h6, if_false, h7]
          exact fun j => ⟨le_rfl, hl j⟩
    · rintro ⟨h1, h2⟩
      have h3 := h1.2 q
      rw [h2 (q+1) le_rfl] at h3
      refine ⟨T q, ⟨fun i => (h3 i).1, h3⟩, fun i => if i ≤ q then T i else T q, ?_, ?_⟩
      · rw [ih _ h3.pt]
        refine ⟨⟨by simp [h1.1], fun i => ?_⟩, fun i hi => ?_⟩
        · by_cases h6 : i + 1 ≤ q
          · simp only [h6, if_true, (by omega : i ≤ q)]; exact h1.2 i
          · by_cases h7 : i ≤ q
            · obtain rfl : i = q := by omega
              simp only [h6, if_false, h7, if_true]
              exact fun j => ⟨le_rfl, h3.pt j⟩
            · simp only [h6, if_false, h7]
              exact fun j => ⟨le_rfl, h3.pt j⟩
        · split_ifs with h
          · rw [(by omega : i = q)]
          · rfl
      · funext i
        by_cases h : i ≤ q
        · simp [h]
        · simp only [h, if_false]; exact (h2 i (by omega)).symm

noncomputable def wtC (q : ℕ) (T : ℕ → (ℕ →₀ ℕ)) : MvPolynomial ℕ ℚ :=
  ∏ i ∈ Finset.range q, MvPolynomial.X i ^ ((T (i+1)).degree - (T i).degree)

lemma Sch_Ch (q : ℕ) : ∀ (l : ℕ →₀ ℕ), IsPt l → Sch q l = ∑ T ∈ Ch q l, wtC q T := by
  classical
  induction q with
  | zero =>
    intro l hl
    unfold Sch Ch
    split_ifs <;> simp [wtC]
  | succ q ih =>
    intro l hl
    rw [Sch, Ch, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have h2 := (Finset.mem_filter.1 hu).2
      rw [ih u h2.pt, Finset.sum_mul, Finset.sum_image]
      · refine Finset.sum_congr rfl fun T hT => ?_
        obtain ⟨h4, h5⟩ := (mem_Ch q u h2.pt T).1 hT
        unfold wtC
        rw [Finset.prod_range_succ]
        congr 1
        · refine Finset.prod_congr rfl fun i hi => ?_
          have := Finset.mem_range.1 hi
          simp only [(by omega : i ≤ q), (by omega : i + 1 ≤ q), if_true]
        · simp [h5 q le_rfl]
      · intro T1 h1 T2 h3 he
        have a1 := ((mem_Ch q u h2.pt T1).1 h1).2
        have a2 := ((mem_Ch q u h2.pt T2).1 h3).2
        funext i
        by_cases h : i ≤ q
        · have := congrFun he i
          simpa [h] using this
        · rw [a1 i (by omega), a2 i (by omega)]
    · intro u hu v hv huv
      rw [Function.onFun, Finset.disjoint_left]
      intro T h1 h2
      obtain ⟨T1, h1', rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨T2, h2', h3⟩ := Finset.mem_image.1 h2
      have a1 := ((mem_Ch q u (Finset.mem_filter.1 hu).2.pt T1).1 h1').2 q le_rfl
      have a2 := ((mem_Ch q v (Finset.mem_filter.1 hv).2.pt T2).1 h2').2 q le_rfl
      have := congrFun h3 q
      simp only [le_refl, if_true] at this
      exact huv (by rw [← a1, ← a2, this])

lemma ins_deg (T : ℕ → (ℕ →₀ ℕ)) (a i : ℕ) :
    (insI T a i).degree = (T i).degree + if i ≤ a then 0 else 1 := by
  unfold insI
  split_ifs <;> simp

lemma wt_ins (q : ℕ) {T : ℕ → (ℕ →₀ ℕ)} (h : Val T) (a : ℕ) (ha : a < q) :
    wtC q (insI T a) = wtC q T * MvPolynomial.X a := by
  classical
  unfold wtC
  have : (MvPolynomial.X a : MvPolynomial ℕ ℚ) = ∏ i ∈ Finset.range q, if i = a then MvPolynomial.X i else 1 := by
    rw [Finset.prod_ite_eq' (Finset.range q) a]; simp [ha]
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 := deg_mono (fun r => (h.2 i r).1)
  rw [ins_deg, ins_deg]
  by_cases h2 : i = a
  · subst h2
    rw [if_neg (by omega), if_pos le_rfl, if_pos rfl, ← pow_succ]
    congr 1; omega
  · rw [if_neg h2, mul_one]
    congr 1
    split_ifs <;> omega

lemma PN_wt (q n : ℕ) (w : ℕ → ℕ) (h : ∀ i < n, w i < q) :
    wtC q (PN n w) = ∏ i ∈ Finset.range n, MvPolynomial.X (w i) := by
  induction n with
  | zero => simp [PN, wtC]
  | succ n ih =>
    rw [PN, wt_ins q (PN_val n w) _ (h n (by omega)), ih (fun i hi => h i (by omega)),
      Finset.prod_range_succ]

lemma PN_top (q n : ℕ) (w : ℕ → ℕ) (h : ∀ i < n, w i < q) :
    ∀ i, q ≤ i → PN n w i = PN n w q := by
  induction n with
  | zero => intro i _; rfl
  | succ n ih =>
    have h0 := ih (fun i hi => h i (by omega))
    have hq := h n (by omega)
    have hr : ∀ i, q ≤ i → rowI (PN n w) (w n) i = rowI (PN n w) (w n) q := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => rfl
      | succ i hi ih2 =>
        rw [rowI_succ _ _ _ (by omega), h0 i hi, h0 (i+1) (by omega), if_pos rfl, ih2]
    intro i hi
    rw [PN]
    unfold insI
    rw [if_neg (by omega), if_neg (by omega), hr i hi, h0 i hi]

lemma PN_deg (q n : ℕ) (w : ℕ → ℕ) (h : ∀ i < n, w i < q) : (PN n w q).degree = n := by
  induction n with
  | zero => simp [PN]
  | succ n ih =>
    have := h n (by omega)
    rw [PN, ins_deg, ih (fun i hi => h i (by omega)), if_neg (by omega)]

def extw {n q : ℕ} (w : Fin n → Fin q) (i : ℕ) : ℕ := if h : i < n then (w ⟨i, h⟩).val else 0

lemma extw_lt {n q : ℕ} (w : Fin n → Fin q) (i : ℕ) (h : i < n) : extw w i < q := by
  unfold extw; rw [dif_pos h]; exact (w _).2

lemma PN_snoc {n q : ℕ} (w : Fin n → Fin q) (a : Fin q) :
    PN (n+1) (extw (Fin.snoc (α := fun _ => Fin q) w a : Fin (n+1) → Fin q)) = insI (PN n (extw w)) a.val := by
  rw [PN]
  have e1 : extw (Fin.snoc (α := fun _ => Fin q) w a : Fin (n+1) → Fin q) n = a.val := by
    simp [extw, Fin.snoc]
  rw [e1, PN_congr n _ (extw w)]
  intro i hi
  simp [extw, Fin.snoc, hi, (by omega : i < n + 1)]

lemma sum_snoc {M : Type*} [AddCommMonoid M] (n q : ℕ) (F : (Fin (n+1) → Fin q) → M) :
    ∑ w, F w = ∑ w : Fin n → Fin q, ∑ a : Fin q, F (Fin.snoc (α := fun _ => Fin q) w a) := by
  rw [← (Fin.snocEquiv (fun _ => Fin q)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

open Classical in
lemma cnt (q n : ℕ) : ∀ (l : ℕ →₀ ℕ) (T' : ℕ → (ℕ →₀ ℕ)), l ∈ Parts n → T' ∈ Ch q l →
    (∑ w : Fin n → Fin q, if PN n (extw w) = T' then 1 else 0) = fN n l := by
  induction n with
  | zero =>
    intro l T' hl hT
    have hl0 : l = 0 := by
      ext r
      by_contra h
      have := (mem_Parts.1 hl).1.lt_degree h
      rw [(mem_Parts.1 hl).2] at this; omega
    subst hl0
    have h2 := (mem_Ch q 0 (mem_Parts.1 hl).1 T').1 hT
    have : T' = fun _ => 0 := by
      funext i
      ext r
      have : ∀ k, T' i r ≤ T' (i+k) r := by
        intro k
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact ih.trans (h2.1.2 (i+k) r).1
      have := this q
      rw [h2.2 (i+q) (by omega)] at this
      simpa using this
    rw [this]
    simp [PN, fN]
  | succ n ih =>
    intro l T' hl hT
    obtain ⟨p1, p2⟩ := mem_Parts.1 hl
    obtain ⟨v, vtop⟩ := (mem_Ch q l p1 T').1 hT
    have hq := vtop q le_rfl
    have hex := fun r (h : l (r+1) < l r) => ins_exists q T' r v (by rw [hq]; exact h)
    choose! U al h1 h2 h3 h4 h5 using hex
    have hUq : ∀ r, l (r+1) < l r → U r q = l - Finsupp.single r 1 := by
      intro r h
      have := h3 r h q le_rfl
      unfold insI at this
      rw [if_neg (by have := h2 r h; omega), h4 r h, hq] at this
      rw [← this]; simp
    have hUC : ∀ r, l (r+1) < l r → U r ∈ Ch q (l - Finsupp.single r 1) := by
      intro r h
      rw [mem_Ch q _ (sub_pt p1 r h)]
      exact ⟨h1 r h, fun i hi => by rw [h5 r h i hi, hUq r h]⟩
    rw [sum_snoc]
    have key : ∀ w : Fin n → Fin q,
        (∑ a : Fin q, if PN (n+1) (extw (Fin.snoc (α := fun _ => Fin q) w a : Fin (n+1) → Fin q)) = T' then 1 else 0)
        = ∑ r ∈ Finset.range (n+1), if l (r+1) < l r then (if PN n (extw w) = U r then 1 else 0) else 0 := by
      intro w
      simp_rw [PN_snoc]
      set T := PN n (extw w) with hTd
      have vT : Val T := PN_val _ _
      have Ttop : ∀ i, q ≤ i → T i = T q := PN_top q n _ (extw_lt w)
      simp_rw [← ite_and]
      rw [← Finset.sum_filter, ← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← Finset.card_eq_sum_ones]
      have hrow : ∀ a : Fin q, insI T a.val = T' → T q + Finsupp.single (rowI T a.val q) 1 = l := by
        intro a ha
        have := congrFun ha q
        unfold insI at this
        rwa [if_neg (by have := a.2; omega), hq] at this
      have hrem : ∀ a : Fin q, insI T a.val = T' → l (rowI T a.val q + 1) < l (rowI T a.val q) := by
        intro a ha
        have e := hrow a ha
        have e1 := DFunLike.congr_fun e (rowI T a.val q)
        have e2 := DFunLike.congr_fun e (rowI T a.val q + 1)
        rw [add_box_apply] at e1 e2
        have := vT.pt q (rowI T a.val q)
        simp at e1 e2
        omega
      refine Finset.card_bij (fun a _ => rowI T a.val q) ?_ ?_ ?_
      · intro a ha
        have ha := (Finset.mem_filter.1 ha).2
        have hr := hrem a ha
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, hr, ?_⟩
        · have := p1.lt_degree (i := rowI T a.val q) (by omega)
          omega
        · have hu := ins_unique q T (U _) a.val (al _) vT (h1 _ hr) a.2 (h2 _ hr)
            (fun i hi => by rw [h3 _ hr i hi, ha]) (h4 _ hr).symm
          funext i
          rcases Nat.le_total i q with h | h
          · exact hu.2 i h
          · rw [Ttop i h, h5 _ hr i h]; exact hu.2 q le_rfl
      · intro a ha b hb hab
        have ha := (Finset.mem_filter.1 ha).2
        have hb := (Finset.mem_filter.1 hb).2
        exact Fin.ext (ins_unique q T T a.val b.val vT vT a.2 b.2 (fun i _ => by rw [ha, hb]) hab).1
      · intro r hr
        obtain ⟨-, hr, hU⟩ := Finset.mem_filter.1 hr
        refine ⟨⟨al r, h2 r hr⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          funext i
          rcases Nat.le_total i q with h | h
          · rw [hU]; exact h3 r hr i h
          · have a1 := h3 r hr q le_rfl
            have a2 := h2 r hr
            rw [vtop i h, ← hq, ← a1, hU]
            have : ∀ i, q ≤ i → rowI (U r) (al r) i = rowI (U r) (al r) q := by
              intro i hi
              induction i, hi using Nat.le_induction with
              | base => rfl
              | succ i hi ih2 =>
                rw [rowI_succ _ _ _ (by omega), h5 r hr i hi, h5 r hr (i+1) (by omega), if_pos rfl, ih2]
            unfold insI
            simp only
            rw [if_neg (by omega), if_neg (by omega), this i h, h5 r hr i h]
        · simp only
          rw [hU]; exact h4 r hr
    simp_rw [key]
    rw [Finset.sum_comm, fN]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · refine ih _ _ ?_ (hUC r h)
      rw [mem_Parts]
      refine ⟨sub_pt p1 r h, ?_⟩
      have := congrArg Finsupp.degree (sub_add_box l r (by omega))
      simp at this
      omega
    · simp

lemma avoid_iff (m q n : ℕ) (w : Fin n → Fin q) :
    (¬ ∃ pos : Fin m ↪o Fin n, Monotone (fun i => w (pos i))) ↔ PN n (extw w) q 0 < m := by
  classical
  rw [← not_le, not_iff_not, ← LP_iff]
  constructor
  · rintro ⟨pos, h⟩
    refine ⟨Finset.univ.image (fun i => (pos i).val), ?_, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (pos i).2
    · rw [Finset.card_image_of_injective _ (fun a b h => pos.injective (Fin.ext h))]; simp
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
      have hij : i < j := pos.lt_iff_lt.1 hxy
      have := h hij.le
      simpa [extw] using this
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact extw_lt w _ (pos i).2
  · rintro ⟨S, h1, h2, h3, h4⟩
    have hlt : ∀ i, S.orderEmbOfFin h2 i < n := fun i =>
      Finset.mem_range.1 (h1 (Finset.orderEmbOfFin_mem S h2 i))
    refine ⟨OrderEmbedding.ofStrictMono (fun i => ⟨S.orderEmbOfFin h2 i, hlt i⟩)
      (fun a b hab => (S.orderEmbOfFin h2).strictMono hab), ?_⟩
    intro a b hab
    rcases hab.lt_or_eq with h | rfl
    · have := h3 _ (Finset.orderEmbOfFin_mem S h2 a) _ (Finset.orderEmbOfFin_mem S h2 b)
        ((S.orderEmbOfFin h2).strictMono h)
      simp only [extw, hlt, dif_pos] at this
      exact this
    · exact le_rfl

lemma rsk (m q n : ℕ) (hm : 0 < m) :
    WW m q n = ∑ l ∈ Parts n, Gc m n 0 l • Sch q l := by
  classical
  unfold WW
  have e1 : ∀ w : Fin n → Fin q, (∏ i, (MvPolynomial.X (w i).val : MvPolynomial ℕ ℚ)) = wtC q (PN n (extw w)) := by
    intro w
    rw [PN_wt q n _ (extw_lt w), Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [extw]
  simp_rw [avoid_iff, e1]
  have hP : ∀ w : Fin n → Fin q, PN n (extw w) q ∈ Parts n := fun w =>
    mem_Parts.2 ⟨(PN_val _ _).pt q, PN_deg q n _ (extw_lt w)⟩
  rw [← Finset.sum_fiberwise_of_maps_to (t := Parts n) (g := fun w => PN n (extw w) q) (fun w _ => hP w)]
  refine Finset.sum_congr rfl fun l hl => ?_
  have hpt := (mem_Parts.1 hl).1
  have eG : Gc m n 0 l = if l 0 < m then (fN n l : ℚ) else 0 := by
    rw [Gc]; simp [hl]
  rw [eG, Finset.filter_filter]
  split_ifs with h
  · rw [Sch_Ch q l hpt, Finset.smul_sum]
    have hmaps : ∀ w ∈ Finset.univ.filter (fun w : Fin n → Fin q => PN n (extw w) q 0 < m ∧ PN n (extw w) q = l),
        PN n (extw w) ∈ Ch q l := by
      intro w hw
      rw [mem_Ch q l hpt]
      have := (Finset.mem_filter.1 hw).2.2
      exact ⟨PN_val _ _, fun i hi => by rw [PN_top q n _ (extw_lt w) i hi, this]⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [← cnt q n l T hl hT, Finset.filter_filter]
    have e2 : Finset.univ.filter (fun w : Fin n → Fin q => (PN n (extw w) q 0 < m ∧ PN n (extw w) q = l) ∧ PN n (extw w) = T)
        = Finset.univ.filter (fun w : Fin n → Fin q => PN n (extw w) = T) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact fun h => h.2
      · intro h2
        have := ((mem_Ch q l hpt T).1 hT).2 q le_rfl
        rw [h2, this]
        exact ⟨⟨h, rfl⟩, rfl⟩
    rw [e2, Finset.sum_congr rfl (g := fun _ => wtC q T) (fun w hw => by rw [(Finset.mem_filter.1 hw).2]),
      Finset.sum_const, ← Finset.card_filter, Nat.cast_smul_eq_nsmul]
  · rw [zero_smul]
    apply Finset.sum_eq_zero
    intro w hw
    exfalso
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hw
    rw [h2] at h1
    exact h h1

def SepR (S : Finset ℕ) (x y : ℕ) : Prop := ∃ z, x ≤ z ∧ z < y ∧ z ∉ S

def AV (m n : ℕ) (w : ℕ → ℕ) (S : Finset ℕ) : Prop := ¬ ∃ U ⊆ Finset.range n, U.card = m ∧
  ∀ x ∈ U, ∀ y ∈ U, x < y → w x ≤ w y ∧ SepR S x y

def GoodS (n : ℕ) (w : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  (∀ v ∈ S, v + 1 < n) ∧ ∀ v ∈ S, w v = w (v+1)

def RR (w : ℕ → ℕ) (S : Finset ℕ) (u v : ℕ) : Prop :=
  w u < w v ∨ (w u = w v ∧ ((u < v ∧ SepR S u v) ∨ (v < u ∧ ∀ z, v ≤ z → z < u → z ∈ S)))

lemma RR_trans {w : ℕ → ℕ} {S : Finset ℕ} {u v x : ℕ} (h1 : RR w S u v) (h2 : RR w S v x) :
    RR w S u x := by
  rcases h1 with h1 | ⟨e1, h1⟩
  · left
    rcases h2 with h2 | ⟨e2, _⟩ <;> omega
  · rcases h2 with h2 | ⟨e2, h2⟩
    · left; omega
    · right
      refine ⟨by omega, ?_⟩
      rcases h1 with ⟨a1, z, z1, z2, z3⟩ | ⟨a1, a2⟩
      · rcases h2 with ⟨b1, _⟩ | ⟨b1, b2⟩
        · exact Or.inl ⟨by omega, z, z1, by omega, z3⟩
        · have : z < x := by
            by_contra h
            exact z3 (b2 z (by omega) z2)
          exact Or.inl ⟨by omega, z, z1, this, z3⟩
      · rcases h2 with ⟨b1, z, z1, z2, z3⟩ | ⟨b1, b2⟩
        · have : u ≤ z := by
            by_contra h
            exact z3 (a2 z z1 (by omega))
          exact Or.inl ⟨by omega, z, this, z2, z3⟩
        · refine Or.inr ⟨by omega, fun z z1 z2 => ?_⟩
          rcases Nat.lt_or_ge z v with h | h
          · exact b2 z z1 h
          · exact a2 z h z2

lemma RR_irrefl {w : ℕ → ℕ} {S : Finset ℕ} {u : ℕ} : ¬ RR w S u u := by
  rintro (h | ⟨_, ⟨h, _⟩ | ⟨h, _⟩⟩) <;> omega

lemma RR_total {w : ℕ → ℕ} {S : Finset ℕ} {u v : ℕ} (h : u ≠ v) : RR w S u v ∨ RR w S v u := by
  classical
  rcases Nat.lt_trichotomy (w u) (w v) with h1 | h1 | h1
  · exact Or.inl (Or.inl h1)
  · by_cases h2 : u < v
    · by_cases h3 : SepR S u v
      · exact Or.inl (Or.inr ⟨h1, Or.inl ⟨h2, h3⟩⟩)
      · refine Or.inr (Or.inr ⟨h1.symm, Or.inr ⟨h2, fun z a b => ?_⟩⟩)
        by_contra h4; exact h3 ⟨z, a, b, h4⟩
    · have h2 : v < u := by omega
      by_cases h3 : SepR S v u
      · exact Or.inr (Or.inr ⟨h1.symm, Or.inl ⟨h2, h3⟩⟩)
      · refine Or.inl (Or.inr ⟨h1, Or.inr ⟨h2, fun z a b => ?_⟩⟩)
        by_contra h4; exact h3 ⟨z, a, b, h4⟩
  · exact Or.inr (Or.inl h1)

lemma good_const {n : ℕ} {w : ℕ → ℕ} {S : Finset ℕ} (h : GoodS n w S) (x k : ℕ)
    (hx : ∀ z, x ≤ z → z < x + k → z ∈ S) : w x = w (x+k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih (fun z a b => hx z a (by omega))]
    exact h.2 _ (hx _ (by omega) (by omega))

lemma RR_inc {n : ℕ} {w : ℕ → ℕ} {S : Finset ℕ} (h : GoodS n w S) {x y : ℕ} (hxy : x < y) :
    RR w S x y ↔ w x ≤ w y ∧ SepR S x y := by
  constructor
  · rintro (h1 | ⟨h1, ⟨_, h2⟩ | ⟨h2, _⟩⟩)
    · refine ⟨h1.le, ?_⟩
      by_contra h2
      have := good_const h x (y-x) (fun z a b => by
        by_contra h3; exact h2 ⟨z, a, by omega, h3⟩)
      rw [(by omega : x + (y-x) = y)] at this
      omega
    · exact ⟨h1.le, h2⟩
    · omega
  · rintro ⟨h1, h2⟩
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, Or.inl ⟨hxy, h2⟩⟩

lemma extw_fin {n q : ℕ} (w : Fin n → Fin q) (i : Fin n) : extw w i.val = (w i).val := by
  simp [extw]

/-- position function compatible with RR -/
def Compat {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) (S : Finset ℕ) : Prop :=
  ∀ u v : Fin n, p.symm u < p.symm v ↔ RR w S u.val v.val

lemma compat_exists (n : ℕ) (w : ℕ → ℕ) (S : Finset ℕ) : ∃ p : Equiv.Perm (Fin n), Compat p w S := by
  classical
  let c : Fin n → ℕ := fun v => (Finset.univ.filter (fun u : Fin n => RR w S u.val v.val)).card
  have hc : ∀ v, c v < n := fun v => by
    have : (Finset.univ.filter (fun u : Fin n => RR w S u.val v.val)).card < (Finset.univ : Finset (Fin n)).card := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_univ_iff]
      intro h
      have := Finset.mem_univ v
      rw [← h] at this
      exact RR_irrefl (Finset.mem_filter.1 this).2
    simpa using this
  have hmono : ∀ u v : Fin n, RR w S u.val v.val → c u < c v := by
    intro u v h
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨u, by simpa using h, by simpa using RR_irrefl⟩
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, RR_trans hx.2 h⟩
  have hiff : ∀ u v : Fin n, c u < c v ↔ RR w S u.val v.val := by
    intro u v
    refine ⟨fun h => ?_, hmono u v⟩
    have hne : u.val ≠ v.val := fun h1 => by rw [Fin.ext h1] at h; omega
    rcases RR_total (w := w) (S := S) hne with h1 | h1
    · exact h1
    · have := hmono v u h1; omega
  have hinj : Function.Injective (fun v => (⟨c v, hc v⟩ : Fin n)) := by
    intro u v h
    by_contra hne
    have h : c u = c v := by simpa using h
    rcases RR_total (w := w) (S := S) (fun h1 => hne (Fin.ext h1)) with h1 | h1
    · have := hmono u v h1; omega
    · have := hmono v u h1; omega
  refine ⟨(Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)).symm, fun u v => ?_⟩
  rw [Equiv.symm_symm]
  exact hiff u v

lemma compat_unique {n : ℕ} {p p' : Equiv.Perm (Fin n)} {w : ℕ → ℕ} {S : Finset ℕ}
    (h : Compat p w S) (h' : Compat p' w S) : p = p' := by
  have hs : StrictMono (fun i => p'.symm (p i)) := by
    intro i j hij
    simp only
    rw [h', ← h]; simpa using hij
  have : ∀ i, p'.symm (p i) = i := by
    have h1 := Subsingleton.elim (hs.orderIsoOfSurjective _ (p.trans p'.symm).surjective) (OrderIso.refl (Fin n))
    intro i
    exact DFunLike.congr_fun h1 i
  ext i
  have h2 := this i
  rw [Equiv.symm_apply_eq] at h2
  rw [h2]

def FC {n q : ℕ} (p : Equiv.Perm (Fin n)) (f : Fin n → Fin q) : Prop := Monotone f ∧
      ∀ i j : Fin n, j.val=i.val+1 → (p j).val+1 < (p i).val → f i < f j

open Classical in
noncomputable def SP {n q : ℕ} (p : Equiv.Perm (Fin n)) (w : Fin n → Fin q) : Finset ℕ :=
  (Finset.range n).filter (fun v => ∃ h : v + 1 < n, (p.symm ⟨v+1, h⟩).val + 1 = (p.symm ⟨v, by omega⟩).val ∧
    w ⟨v, by omega⟩ = w ⟨v+1, h⟩)

lemma mem_SP {n q : ℕ} {p : Equiv.Perm (Fin n)} {w : Fin n → Fin q} {v : ℕ} : v ∈ SP p w ↔
    ∃ h : v + 1 < n, (p.symm ⟨v+1, h⟩).val + 1 = (p.symm ⟨v, by omega⟩).val ∧
    w ⟨v, by omega⟩ = w ⟨v+1, h⟩ := by
  classical
  unfold SP
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by obtain ⟨h, _⟩ := h; omega, h⟩

lemma SP_good {n q : ℕ} (p : Equiv.Perm (Fin n)) (w : Fin n → Fin q) : GoodS n (extw w) (SP p w) := by
  constructor
  · intro v hv; exact (mem_SP.1 hv).1
  · intro v hv
    obtain ⟨h, _, h2⟩ := mem_SP.1 hv
    simp only [extw, h, (by omega : v < n), dif_pos, h2]

lemma SP_compat {n q : ℕ} (p : Equiv.Perm (Fin n)) (f : Fin n → Fin q) (hf : FC p f) :
    Compat p (extw (f ∘ p.symm)) (SP p (f ∘ p.symm)) := by
  set w := f ∘ p.symm with hw
  have hdesc : ∀ (k x : ℕ) (h : x + k < n), (∀ z, x ≤ z → z < x + k → z ∈ SP p w) →
      (p.symm ⟨x+k, h⟩).val + k = (p.symm ⟨x, by omega⟩).val := by
    intro k
    induction k with
    | zero => intro x h _; rfl
    | succ k ih =>
      intro x h hz
      have h1 := ih x (by omega) (fun z a b => hz z a (by omega))
      obtain ⟨_, h2, _⟩ := mem_SP.1 (hz (x+k) (by omega) (by omega))
      have h3 : (p.symm ⟨x + (k+1), h⟩).val = (p.symm ⟨x+k+1, by omega⟩).val := rfl
      omega
  have hadj : ∀ i j : Fin n, j.val = i.val + 1 → RR (extw w) (SP p w) (p i).val (p j).val := by
    intro i j hij
    have h1 : f i ≤ f j := hf.1 (by rw [Fin.le_def]; omega)
    have ei : extw w (p i).val = (f i).val := by rw [extw_fin]; simp [hw]
    have ej : extw w (p j).val = (f j).val := by rw [extw_fin]; simp [hw]
    rcases h1.lt_or_eq with h2 | h2
    · left; rw [ei, ej]; exact h2
    · right
      refine ⟨by rw [ei, ej, h2], ?_⟩
      have h3 : ¬ (p j).val + 1 < (p i).val := fun h3 => by
        have := hf.2 i j hij h3
        rw [h2] at this; exact lt_irrefl _ this
      have h4 : (p i).val ≠ (p j).val := fun h4 => by
        have := p.injective (Fin.ext h4)
        rw [this] at hij; omega
      rcases Nat.lt_or_ge (p i).val (p j).val with h5 | h5
      · left
        refine ⟨h5, ?_⟩
        by_contra h6
        have h7 := hdesc ((p j).val - (p i).val) (p i).val (by have := (p j).2; omega) (fun z a b => by
          by_contra h8; exact h6 ⟨z, a, by omega, h8⟩)
        have h8 : (⟨(p i).val + ((p j).val - (p i).val), by have := (p j).2; omega⟩ : Fin n) = p j :=
          Fin.ext (by simp only; omega)
        rw [h8] at h7
        simp at h7
        omega
      · right
        refine ⟨by omega, fun z a b => ?_⟩
        obtain rfl : z = (p j).val := by omega
        have h9 : (p j).val + 1 < n := by have := (p i).2; omega
        have h8 : (⟨(p j).val + 1, h9⟩ : Fin n) = p i := Fin.ext (by simp only; omega)
        rw [mem_SP]
        refine ⟨h9, ?_, ?_⟩
        · rw [h8]; simp; omega
        · rw [h8]; simp [hw, h2]
  have hlt : ∀ (k : ℕ) (i j : Fin n), j.val = i.val + 1 + k → RR (extw w) (SP p w) (p i).val (p j).val := by
    intro k
    induction k with
    | zero => intro i j h; exact hadj i j h
    | succ k ih =>
      intro i j h
      have hj := j.2
      exact RR_trans (ih i ⟨i.val + 1 + k, by omega⟩ rfl) (hadj _ j (by simp only; omega))
  have hfw : ∀ u v : Fin n, p.symm u < p.symm v → RR (extw w) (SP p w) u.val v.val := by
    intro u v h
    have := hlt ((p.symm v).val - (p.symm u).val - 1) (p.symm u) (p.symm v) (by
      have : (p.symm u).val < (p.symm v).val := h
      omega)
    simpa using this
  intro u v
  refine ⟨hfw u v, fun h => ?_⟩
  rcases lt_trichotomy (p.symm u) (p.symm v) with h1 | h1 | h1
  · exact h1
  · rw [p.symm.injective h1] at h; exact (RR_irrefl h).elim
  · exact (RR_irrefl (RR_trans h (hfw v u h1))).elim

lemma compat_FC {n q : ℕ} (p : Equiv.Perm (Fin n)) (w : Fin n → Fin q) (S : Finset ℕ)
    (hS : GoodS n (extw w) S) (hp : Compat p (extw w) S) : FC p (w ∘ p) ∧ SP p w = S := by
  have hR : ∀ i j : Fin n, i < j → RR (extw w) S (p i).val (p j).val := fun i j h => by
    rw [← hp]; simpa using h
  constructor
  · constructor
    · intro i j hij
      rcases hij.lt_or_eq with h | rfl
      · rw [Fin.le_def]
        have := hR i j h
        simp only [Function.comp]
        rw [← extw_fin w (p i), ← extw_fin w (p j)]
        rcases this with h | ⟨h, _⟩ <;> omega
      · exact le_rfl
    · intro i j hij hlt
      have h1 := hR i j (by rw [Fin.lt_def]; omega)
      rcases h1 with h | ⟨h, ⟨h2, _⟩ | ⟨h2, h3⟩⟩
      · rw [extw_fin, extw_fin] at h; exact h
      · omega
      · exfalso
        have h9 : (p j).val + 1 < n := by have := (p i).2; omega
        have e1 := hS.2 _ (h3 (p j).val le_rfl h2)
        have a1 : p.symm (p i) < p.symm ⟨(p j).val + 1, h9⟩ := by
          rw [hp]; exact Or.inr ⟨by simp only; omega, Or.inr ⟨hlt, fun z a b => h3 z (by simp only at a; omega) b⟩⟩
        have a2 : p.symm ⟨(p j).val + 1, h9⟩ < p.symm (p j) := by
          rw [hp]; exact Or.inr ⟨by simp only; omega, Or.inr ⟨by simp only; omega, fun z a b => h3 z a (by simp only at b; omega)⟩⟩
        rw [Fin.lt_def] at a1 a2
        simp only [Equiv.symm_apply_apply] at a1 a2
        omega
  · ext v
    rw [mem_SP]
    constructor
    · rintro ⟨h, h1, h2⟩
      have : p.symm ⟨v+1, h⟩ < p.symm ⟨v, by omega⟩ := by rw [Fin.lt_def]; omega
      rw [hp] at this
      rcases this with h3 | ⟨_, ⟨h3, _⟩ | ⟨_, h3⟩⟩
      · simp only [extw, h, (by omega : v < n), dif_pos, h2] at h3; omega
      · simp only at h3; omega
      · exact h3 v le_rfl (by simp only; omega)
    · intro hv
      have h := hS.1 v hv
      have e := hS.2 v hv
      have h0 : v < n := by omega
      refine ⟨h, ?_, ?_⟩
      · have a1 : p.symm ⟨v+1, h⟩ < p.symm ⟨v, h0⟩ := by
          rw [hp]; refine Or.inr ⟨e.symm, Or.inr ⟨by simp only; omega, fun z a b => ?_⟩⟩
          simp only at a b
          rw [(by omega : z = v)]; exact hv
        rw [Fin.lt_def] at a1
        by_contra hne
        have hlt : (p.symm ⟨v+1, h⟩).val + 1 < n := by have := (p.symm ⟨v, h0⟩).2; omega
        set x := p ⟨(p.symm ⟨v+1, h⟩).val + 1, hlt⟩ with hx
        have b1 : p.symm ⟨v+1, h⟩ < p.symm x := by rw [hx, Fin.lt_def]; simp
        have b2 : p.symm x < p.symm ⟨v, h0⟩ := by rw [hx, Fin.lt_def]; simp; omega
        rw [hp] at b1 b2
        simp only at b1 b2
        rcases b1 with b1 | ⟨b0, b1⟩
        · rcases b2 with b2 | ⟨b3, b2⟩ <;> omega
        · rcases b2 with b2 | ⟨b3, b2⟩
          · omega
          · rcases b1 with ⟨c1, z, z1, z2, z3⟩ | ⟨c1, c2⟩
            · rcases b2 with ⟨d1, _⟩ | ⟨d1, d2⟩
              · omega
              · exact z3 (d2 z (by omega) z2)
            · rcases b2 with ⟨d1, z, z1, z2, z3⟩ | ⟨d1, d2⟩
              · exact z3 (c2 z z1 (by omega))
              · have : x.val = v ∨ x.val = v + 1 := by omega
                omega
      · have := e
        simp only [extw, h, h0, dif_pos] at this
        exact Fin.ext this

lemma avoid_AV {n q m : ℕ} (p : Equiv.Perm (Fin n)) (w : Fin n → Fin q) (S : Finset ℕ)
    (hS : GoodS n (extw w) S) (hp : Compat p (extw w) S) : AvoidsIncreasing p m ↔ AV m n (extw w) S := by
  classical
  unfold AvoidsIncreasing AV
  rw [not_iff_not]
  constructor
  · rintro ⟨pos, h⟩
    refine ⟨Finset.univ.image (fun i => (p (pos i)).val), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (p (pos i)).2
    · rw [Finset.card_image_of_injective _ (fun a b h => pos.injective (p.injective (Fin.ext h)))]; simp
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hy
      have hij : i < j := h.lt_iff_lt.1 hxy
      rw [← RR_inc hS hxy, ← hp]
      simpa using hij
  · rintro ⟨U, h1, h2, h3⟩
    have hlt : ∀ i, U.orderEmbOfFin h2 i < n := fun i =>
      Finset.mem_range.1 (h1 (Finset.orderEmbOfFin_mem U h2 i))
    have hm : StrictMono (fun i => p.symm ⟨U.orderEmbOfFin h2 i, hlt i⟩) := by
      intro a b hab
      have h4 := (U.orderEmbOfFin h2).strictMono hab
      simp only
      rw [hp, RR_inc hS h4]
      exact h3 _ (Finset.orderEmbOfFin_mem U h2 a) _ (Finset.orderEmbOfFin_mem U h2 b) h4
    refine ⟨OrderEmbedding.ofStrictMono _ hm, ?_⟩
    intro a b hab
    have h4 := (U.orderEmbOfFin h2).strictMono hab
    show p (p.symm _) < p (p.symm _)
    simpa using h4

open Classical in
noncomputable def QQ (m q n j : ℕ) : MvPolynomial ℕ ℚ :=
  ∑ w : Fin n → Fin q, ∑ S ∈ (Finset.range n).powerset.filter
    (fun S => GoodS n (extw w) S ∧ AV m n (extw w) S ∧ S.card = j), ∏ i, MvPolynomial.X (w i).val

lemma enum_QQ (m q n : ℕ) : emb q (enumerator n m q) = ∑ j ∈ Finset.range (n+1), QQ m q n j := by
  classical
  have e1 : ∑ j ∈ Finset.range (n+1), QQ m q n j = ∑ x ∈ (Finset.univ : Finset (Fin n → Fin q)).sigma
      (fun w => (Finset.range n).powerset.filter (fun S => GoodS n (extw w) S ∧ AV m n (extw w) S)),
        ∏ i, (MvPolynomial.X (x.1 i).val : MvPolynomial ℕ ℚ) := by
    unfold QQ
    rw [Finset.sum_comm, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (n+1)) (g := Finset.card)]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.filter_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext S; simp only [Finset.mem_filter]; tauto
    · intro S hS
      have := Finset.card_le_card (Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1)
      rw [Finset.card_range] at this
      rw [Finset.mem_range]; omega
  rw [e1]
  unfold enumerator fundamental
  rw [map_sum]
  simp_rw [map_sum, map_prod, emb_X]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun x _ => ⟨x.2 ∘ x.1.symm, SP x.1 (x.2 ∘ x.1.symm)⟩) ?_ ?_ ?_ ?_
  · rintro ⟨p, f⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at h ⊢
    have hg := SP_good p (f ∘ p.symm)
    refine ⟨?_, hg, ?_⟩
    · intro v hv; rw [Finset.mem_range]; have := hg.1 v hv; omega
    · exact (avoid_AV p _ _ hg (SP_compat p f h.2)).1 h.1
  · rintro ⟨p, f⟩ h ⟨p', f'⟩ h' he
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at h h'
    have hc := SP_compat p f h.2
    have hc' := SP_compat p' f' h'.2
    simp only [Sigma.mk.injEq, heq_eq_eq] at he
    rw [he.2, he.1] at hc
    have hpp := compat_unique hc hc'
    subst hpp
    have : f = f' := by
      funext i
      have := congrFun he.1 (p i)
      simpa using this
    rw [this]
  · rintro ⟨w, S⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset] at h
    obtain ⟨p, hp⟩ := compat_exists n (extw w) S
    obtain ⟨h1, h2⟩ := compat_FC p w S h.2.1 hp
    have e : (w ∘ p) ∘ p.symm = w := by funext i; simp
    refine ⟨⟨p, w ∘ p⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(avoid_AV p w S h.2.1 hp).2 h.2.2, h1⟩
    · simp only [e, h2]
  · rintro ⟨p, f⟩ h
    simp only
    exact (Equiv.prod_comp p.symm (fun i => (MvPolynomial.X (f i).val : MvPolynomial ℕ ℚ))).symm

def cc (v i : ℕ) : ℕ := if i ≤ v then i else i - 1
def dd (v i : ℕ) : ℕ := if i ≤ v then i else i + 1
def ee (v s : ℕ) : ℕ := if s < v then s else s + 1

def upS (S : Finset ℕ) (v : ℕ) : Finset ℕ := insert v (S.image (ee v))
def dnS (n : ℕ) (S : Finset ℕ) (v : ℕ) : Finset ℕ := (Finset.range n).filter (fun s => ee v s ∈ S)

lemma mem_upS {S : Finset ℕ} {v s : ℕ} : s ∈ upS S v ↔ s = v ∨ (s < v ∧ s ∈ S) ∨ (v < s ∧ s - 1 ∈ S) := by
  unfold upS ee
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨a, h, rfl⟩)
    · exact Or.inl h
    · split_ifs with h1
      · exact Or.inr (Or.inl ⟨h1, h⟩)
      · exact Or.inr (Or.inr ⟨by omega, by simpa using h⟩)
  · rintro (h | ⟨h, h1⟩ | ⟨h, h1⟩)
    · exact Or.inl h
    · exact Or.inr ⟨s, h1, by rw [if_pos h]⟩
    · exact Or.inr ⟨s-1, h1, by rw [if_neg (by omega)]; omega⟩

lemma card_upS (S : Finset ℕ) (v : ℕ) : (upS S v).card = S.card + 1 := by
  unfold upS
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective]
  · intro a b h
    unfold ee at h
    split_ifs at h <;> omega
  · rw [Finset.mem_image]
    rintro ⟨a, _, h⟩
    unfold ee at h
    split_ifs at h <;> omega

lemma up_dn {n : ℕ} {w : ℕ → ℕ} {S : Finset ℕ} (h : GoodS (n+1) w S) {v : ℕ} (hv : v ∈ S) :
    upS (dnS n S v) v = S := by
  ext s
  rw [mem_upS]
  unfold dnS ee
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro (rfl | ⟨h1, _, h2⟩ | ⟨h1, _, h2⟩)
    · exact hv
    · rwa [if_pos h1] at h2
    · rw [if_neg (by omega), (by omega : s - 1 + 1 = s)] at h2; exact h2
  · intro hs
    have := h.1 s hs
    rcases Nat.lt_trichotomy s v with h1 | h1 | h1
    · exact Or.inr (Or.inl ⟨h1, by omega, by rwa [if_pos h1]⟩)
    · exact Or.inl h1
    · exact Or.inr (Or.inr ⟨h1, by omega, by rwa [if_neg (by omega), (by omega : s - 1 + 1 = s)]⟩)

lemma dn_up {n : ℕ} {S : Finset ℕ} (h : S ⊆ Finset.range n) (v : ℕ) : dnS n (upS S v) v = S := by
  ext s
  unfold dnS
  rw [Finset.mem_filter, mem_upS, Finset.mem_range]
  unfold ee
  constructor
  · rintro ⟨h1, h2⟩
    split_ifs at h2 with h3
    · rcases h2 with h2 | ⟨_, h2⟩ | ⟨h2, _⟩
      · omega
      · exact h2
      · omega
    · rcases h2 with h2 | ⟨h2, _⟩ | ⟨_, h2⟩
      · omega
      · omega
      · simpa using h2
  · intro hs
    refine ⟨Finset.mem_range.1 (h hs), ?_⟩
    split_ifs with h3
    · exact Or.inr (Or.inl ⟨h3, hs⟩)
    · exact Or.inr (Or.inr ⟨by omega, by simpa using hs⟩)

lemma good_up {n v : ℕ} {w w' : ℕ → ℕ} {S : Finset ℕ} (h : GoodS n w S) (hv : v < n)
    (hw : ∀ i < n+1, w' i = w (cc v i)) : GoodS (n+1) w' (upS S v) := by
  constructor
  · intro s hs
    rcases mem_upS.1 hs with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · omega
    · have := h.1 _ h2; omega
    · have := h.1 _ h2; omega
  · intro s hs
    rcases mem_upS.1 hs with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hw _ (by omega), hw _ (by omega)]; subst h1; simp [cc]
    · have := h.1 _ h2
      rw [hw _ (by omega), hw _ (by omega)]
      unfold cc; rw [if_pos (by omega), if_pos (by omega)]; exact h.2 _ h2
    · have := h.1 _ h2
      rw [hw _ (by omega), hw _ (by omega)]
      unfold cc; rw [if_neg (by omega), if_neg (by omega)]
      have := h.2 _ h2
      rw [this]; congr 1; omega

lemma good_dn {n v : ℕ} {w w' : ℕ → ℕ} {S : Finset ℕ} (h : GoodS (n+1) w' S) (hv : v ∈ S)
    (hw : ∀ i < n, w i = w' (dd v i)) : GoodS n w (dnS n S v) := by
  have key : ∀ s ∈ dnS n S v, s + 1 < n ∧ w s = w (s+1) := by
    intro s hs
    unfold dnS at hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨h1, h2⟩ := hs
    have h3 := h.1 _ h2
    have h4 := h.2 _ h2
    have h5 := h.1 _ hv
    have h6 := h.2 _ hv
    unfold ee at h3 h4
    split_ifs at h3 h4 with h7
    · refine ⟨by omega, ?_⟩
      rw [hw _ (by omega), hw _ (by omega)]
      unfold dd; rw [if_pos (by omega), if_pos (by omega)]; exact h4
    · refine ⟨by omega, ?_⟩
      rw [hw _ (by omega), hw _ (by omega)]
      unfold dd; rw [if_neg (by omega : ¬ s + 1 ≤ v)]
      split_ifs with h8
      · rw [(by omega : s = v)] at h4 ⊢; rw [h6]; exact h4
      · exact h4
  exact ⟨fun s hs => (key s hs).1, fun s hs => (key s hs).2⟩

lemma AV_up {m n v : ℕ} {w w' : ℕ → ℕ} {S : Finset ℕ} (hv : v < n)
    (hw : ∀ i < n+1, w' i = w (cc v i)) : AV m n w S ↔ AV m (n+1) w' (upS S v) := by
  classical
  unfold AV
  rw [not_iff_not]
  constructor
  · rintro ⟨U, h1, h2, h3⟩
    refine ⟨U.image (dd v), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := Finset.mem_range.1 (h1 ha)
      rw [Finset.mem_range]; unfold dd; split_ifs <;> omega
    · rw [Finset.card_image_of_injective _ (fun a b h => by unfold dd at h; split_ifs at h <;> omega), h2]
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      have a1 := Finset.mem_range.1 (h1 ha)
      have b1 := Finset.mem_range.1 (h1 hb)
      have hab : a < b := by unfold dd at hxy; split_ifs at hxy <;> omega
      have cd : ∀ i, cc v (dd v i) = i := fun i => by unfold cc dd; split_ifs <;> omega
      have dl : ∀ i < n, dd v i < n + 1 := fun i hi => by unfold dd; split_ifs <;> omega
      obtain ⟨h4, z, z1, z2, z3⟩ := h3 a ha b hb hab
      rw [hw _ (dl a a1), hw _ (dl b b1), cd, cd]
      refine ⟨h4, ee v z, ?_, ?_, ?_⟩
      · unfold dd ee; split_ifs <;> omega
      · unfold dd ee; split_ifs <;> omega
      · rw [mem_upS]
        unfold ee
        split_ifs with h5
        · rintro (h | ⟨_, h⟩ | ⟨h, _⟩)
          · omega
          · exact z3 h
          · omega
        · rintro (h | ⟨h, _⟩ | ⟨_, h⟩)
          · omega
          · omega
          · exact z3 (by simpa using h)
  · rintro ⟨U, h1, h2, h3⟩
    have key : ∀ x ∈ U, ∀ y ∈ U, x < y → cc v x < cc v y ∧ w (cc v x) ≤ w (cc v y) ∧ SepR S (cc v x) (cc v y) := by
      intro x hx y hy hxy
      obtain ⟨h4, z, z1, z2, z3⟩ := h3 x hx y hy hxy
      have a1 := Finset.mem_range.1 (h1 hx)
      have b1 := Finset.mem_range.1 (h1 hy)
      rw [hw _ a1, hw _ b1] at h4
      rw [mem_upS] at z3
      have z4 : z ≠ v := fun h => z3 (Or.inl h)
      have c1 : cc v x ≤ cc v z := by unfold cc; split_ifs <;> omega
      have c2 : cc v z < cc v y := by unfold cc; split_ifs <;> omega
      refine ⟨by omega, h4, cc v z, c1, c2, fun h => z3 ?_⟩
      unfold cc at h
      split_ifs at h with h5
      · exact Or.inr (Or.inl ⟨by omega, h⟩)
      · exact Or.inr (Or.inr ⟨by omega, h⟩)
    refine ⟨U.image (cc v), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      have := Finset.mem_range.1 (h1 ha)
      rw [Finset.mem_range]; unfold cc; split_ifs <;> omega
    · rw [Finset.card_image_of_injOn, h2]
      intro a ha b hb hab
      rcases Nat.lt_trichotomy a b with h | h | h
      · have := (key a ha b hb h).1; omega
      · exact h
      · have := (key b hb a ha h).1; omega
    · intro x hx y hy hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
      have hab : a < b := by unfold cc at hxy; split_ifs at hxy <;> omega
      exact (key a ha b hb hab).2

lemma DD_prod {ι : Type*} (s : Finset ι) (g : ι → ℕ) :
    DD (∏ i ∈ s, MvPolynomial.X (g i)) = ∑ v ∈ s, MvPolynomial.X (g v) * ∏ i ∈ s, MvPolynomial.X (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hX : DD (MvPolynomial.X (g a)) = MvPolynomial.X (g a) ^ 2 := by
      unfold DD; rw [MvPolynomial.mkDerivation_X]
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, hX, Finset.sum_insert ha, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum, add_comm]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun v _ => by ring

lemma QQ_zero (m q n : ℕ) : QQ m q n 0 = WW m q n := by
  classical
  unfold QQ WW
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hAV : AV m n (extw w) ∅ ↔ (¬ ∃ pos : Fin m ↪o Fin n, Monotone (fun i => w (pos i))) := by
    rw [avoid_iff, ← not_le, ← LP_iff]
    unfold AV LP
    rw [not_iff_not]
    constructor
    · rintro ⟨U, h1, h2, h3⟩
      exact ⟨U, h1, h2, fun x hx y hy h => (h3 x hx y hy h).1,
        fun x hx => extw_lt w x (Finset.mem_range.1 (h1 hx))⟩
    · rintro ⟨U, h1, h2, h3, _⟩
      exact ⟨U, h1, h2, fun x hx y hy h => ⟨h3 x hx y hy h, x, le_rfl, h, by simp⟩⟩
  have : (Finset.range n).powerset.filter
      (fun S => GoodS n (extw w) S ∧ AV m n (extw w) S ∧ S.card = 0) =
      if AV m n (extw w) ∅ then {∅} else ∅ := by
    ext S
    rw [Finset.mem_filter, Finset.card_eq_zero]
    split_ifs with h
    · rw [Finset.mem_singleton]
      constructor
      · exact fun h => h.2.2.2
      · rintro rfl; exact ⟨by simp, ⟨by simp, by simp⟩, h, rfl⟩
    · simp only [Finset.notMem_empty, iff_false]
      rintro ⟨_, _, h1, rfl⟩; exact h h1
  rw [this]
  by_cases h : AV m n (extw w) ∅
  · rw [if_pos h, if_pos (hAV.1 h)]; simp
  · rw [if_neg h, if_neg (fun h1 => h (hAV.2 h1))]; simp

def upW {n q : ℕ} (w : Fin n → Fin q) (v : Fin n) : Fin (n+1) → Fin q :=
  fun i => w ⟨cc v.val i.val, by have := i.2; have := v.2; unfold cc; split_ifs <;> omega⟩

def dnW {n q : ℕ} (w : Fin (n+1) → Fin q) (v : ℕ) : Fin n → Fin q :=
  fun i => w ⟨dd v i.val, by have := i.2; unfold dd; split_ifs <;> omega⟩

lemma extw_up {n q : ℕ} (w : Fin n → Fin q) (v : Fin n) : ∀ i < n+1, extw (upW w v) i = extw w (cc v.val i) := by
  intro i hi
  have : cc v.val i < n := by have := v.2; unfold cc; split_ifs <;> omega
  simp [extw, hi, this, upW]

lemma extw_dn {n q : ℕ} (w : Fin (n+1) → Fin q) (v : ℕ) : ∀ i < n, extw (dnW w v) i = extw w (dd v i) := by
  intro i hi
  have : dd v i < n + 1 := by unfold dd; split_ifs <;> omega
  simp [extw, hi, this, dnW]

lemma dn_upW {n q : ℕ} (w : Fin n → Fin q) (v : Fin n) : dnW (upW w v) v.val = w := by
  funext i
  unfold dnW upW
  congr 1
  apply Fin.ext
  simp only
  unfold cc dd; split_ifs <;> omega

lemma up_dnW {n q : ℕ} (w : Fin (n+1) → Fin q) (v : Fin n) (h : extw w v.val = extw w (v.val+1)) :
    upW (dnW w v.val) v = w := by
  have hv := v.2
  have gen : ∀ a b (ha : a < n+1) (hb : b < n+1), extw w a = extw w b → w ⟨a, ha⟩ = w ⟨b, hb⟩ := by
    intro a b ha hb h
    apply Fin.ext
    simpa [extw, ha, hb] using h
  funext i
  refine gen (dd v.val (cc v.val i.val)) i.val ?_ i.2 ?_
  · by_cases hi : i.val = v.val + 1
    · have e : dd v.val (cc v.val i.val) = v.val := by unfold cc dd; split_ifs <;> omega
      rw [e, hi]; exact h
    · have e : dd v.val (cc v.val i.val) = i.val := by unfold cc dd; split_ifs <;> omega
      rw [e]

lemma wt_up {n q : ℕ} (w : Fin n → Fin q) (v : Fin n) :
    (∏ i, (MvPolynomial.X (upW w v i).val : MvPolynomial ℕ ℚ)) =
      MvPolynomial.X (w v).val * ∏ i, MvPolynomial.X (w i).val := by
  rw [Fin.prod_univ_succAbove _ v.succ]
  congr 1
  · have : upW w v v.succ = w v := by
      unfold upW; congr 1; apply Fin.ext; simp [cc]
    rw [this]
  · refine Finset.prod_congr rfl fun i _ => ?_
    have : upW w v (v.succ.succAbove i) = w i := by
      unfold upW; congr 1; apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, cc]
      split_ifs <;> simp at * <;> omega
    rw [this]

lemma QQ_succ (m q n j : ℕ) : ((j:ℚ)+1) • QQ m q (n+1) (j+1) = DD (QQ m q n j) := by
  classical
  have e1 : ((j:ℚ)+1) • QQ m q (n+1) (j+1) = ∑ w : Fin (n+1) → Fin q, ∑ S ∈ (Finset.range (n+1)).powerset.filter
    (fun S => GoodS (n+1) (extw w) S ∧ AV m (n+1) (extw w) S ∧ S.card = j+1), ∑ v ∈ S,
      ∏ i, (MvPolynomial.X (w i).val : MvPolynomial ℕ ℚ) := by
    unfold QQ
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [Finset.sum_const, (Finset.mem_filter.1 hS).2.2.2, ← Nat.cast_smul_eq_nsmul ℚ]
    push_cast; rfl
  rw [e1]
  unfold QQ
  rw [map_sum]
  simp_rw [map_sum, DD_prod]
  rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
  symm
  refine Finset.sum_bij'
    (fun x _ => ⟨⟨upW x.1.1 x.2, upS x.1.2 x.2.val⟩, x.2.val⟩)
    (fun x hx => ⟨⟨dnW x.1.1 x.2, dnS n x.1.2 x.2⟩, ⟨x.2, by
      simp only [Finset.mem_sigma, Finset.mem_filter] at hx
      have := hx.1.2.2.1.1 _ hx.2
      omega⟩⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨w, S⟩, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_powerset] at h ⊢
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hg := good_up h2 v.2 (extw_up w v)
    refine ⟨⟨?_, hg, (AV_up v.2 (extw_up w v)).1 h3, by rw [card_upS, h4]⟩, mem_upS.2 (Or.inl rfl)⟩
    intro s hs; have := hg.1 s hs; rw [Finset.mem_range]; omega
  · rintro ⟨⟨w, S⟩, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_powerset] at h ⊢
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    have hv : v < n := by have := h2.1 v h5; omega
    have hu := up_dn h2 h5
    have huw := up_dnW w ⟨v, hv⟩ (h2.2 v h5)
    refine ⟨Finset.filter_subset _ _, good_dn h2 h5 (extw_dn w v), ?_, ?_⟩
    · rw [AV_up (v := v) hv (extw_up (dnW w v) ⟨v, hv⟩), hu, huw]; exact h3
    · have := card_upS (dnS n S v) v
      rw [hu, h4] at this; omega
  · rintro ⟨⟨w, S⟩, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_powerset] at h
    simp only [dn_upW, dn_up h.1]
  · rintro ⟨⟨w, S⟩, v⟩ h
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_powerset] at h
    have hv : v < n := by have := h.1.2.1.1 v h.2; omega
    have huw := up_dnW w ⟨v, hv⟩ (h.1.2.1.2 v h.2)
    simp only at huw
    simp only [up_dn h.1.2.1 h.2, huw]
  · rintro ⟨⟨w, S⟩, v⟩ h
    exact (wt_up w v).symm

lemma runs (m q : ℕ) (hm : 0 < m) : ∃ Q : ℕ → ℕ → MvPolynomial ℕ ℚ,
    (∀ n, emb q (enumerator n m q) = ∑ j ∈ Finset.range (n+1), Q n j) ∧
    (∀ n, Q n 0 = WW m q n) ∧ (∀ j, Q 0 (j+1) = 0) ∧
    (∀ n j : ℕ, ((j:ℚ)+1) • Q (n+1) (j+1) = DD (Q n j)) := by
  classical
  refine ⟨QQ m q, enum_QQ m q, QQ_zero m q, ?_, QQ_succ m q⟩
  intro j
  unfold QQ
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun S hS => ?_
  rw [Finset.mem_filter, Finset.mem_powerset, Finset.range_zero, Finset.subset_empty] at hS
  have := hS.2.2.2
  rw [hS.1] at this
  simp at this

open Classical in
/-- (3) content rule -/
lemma DD_Sch (q n : ℕ) (l : ℕ →₀ ℕ) (hl : l ∈ Parts n) :
    DD (Sch q l) = ∑ r ∈ Finset.range (n+1),
      if IsPt (l + Finsupp.single r 1) then ((l r : ℚ) - r) • Sch q (l + Finsupp.single r 1) else 0 := by
  obtain ⟨h1, h2⟩ := mem_Parts.1 hl
  exact DD_Sch' q l (n+1) h1 (by omega)

abbrev VV := (ℕ →₀ ℕ) → ℚ

open Classical in
noncomputable def Op (h : ℕ → ℕ → ℚ) : Module.End ℚ VV where
  toFun φ u := if IsPt u then ∑ r ∈ u.support, if u (r+1) < u r then
    h r (u r - 1) * φ (u - Finsupp.single r 1) else 0 else 0
  map_add' φ ψ := by
    funext u
    simp only [Pi.add_apply]
    split_ifs
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    · simp
  map_smul' a φ := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    · simp

lemma Op_eq (h : ℕ → ℕ → ℚ) (φ : VV) (u : ℕ →₀ ℕ) (hu : IsPt u) (R : Finset ℕ) (hR : u.support ⊆ R) :
    Op h φ u = ∑ r ∈ R, if u (r+1) < u r then h r (u r - 1) * φ (u - Finsupp.single r 1) else 0 := by
  classical
  show (if IsPt u then _ else _) = _
  rw [if_pos hu]
  apply Finset.sum_subset hR
  intro r _ hr
  rw [Finsupp.notMem_support_iff] at hr
  rw [if_neg (by omega)]

lemma Op_npt (h : ℕ → ℕ → ℚ) (φ : VV) (u : ℕ →₀ ℕ) (hu : ¬ IsPt u) : Op h φ u = 0 := by
  classical
  show (if IsPt u then _ else _) = _
  rw [if_neg hu]

lemma Op_add (h g : ℕ → ℕ → ℚ) : Op (fun r c => h r c + g r c) = Op h + Op g := by
  classical
  ext1 φ; funext u
  by_cases hu : IsPt u
  · rw [LinearMap.add_apply, Pi.add_apply, Op_eq _ _ _ hu _ subset_rfl, Op_eq _ _ _ hu _ subset_rfl,
      Op_eq _ _ _ hu _ subset_rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  · rw [LinearMap.add_apply, Pi.add_apply, Op_npt _ _ _ hu, Op_npt _ _ _ hu, Op_npt _ _ _ hu]; simp

lemma Op_nonneg (h : ℕ → ℕ → ℚ) (hh : ∀ r c, 0 ≤ h r c) (φ : VV) (hφ : ∀ u, IsPt u → 0 ≤ φ u) (u : ℕ →₀ ℕ) :
    0 ≤ Op h φ u := by
  by_cases hu : IsPt u
  · rw [Op_eq _ _ _ hu _ subset_rfl]
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs with h1
    · exact mul_nonneg (hh _ _) (hφ _ (sub_pt hu r h1))
    · exact le_rfl
  · rw [Op_npt _ _ _ hu]

lemma Op_comm (h g : ℕ → ℕ → ℚ) (h1 : ∀ r c, h r (c+1) * g r c = 0) (h2 : ∀ r c, g r (c+1) * h r c = 0)
    (h3 : ∀ r c, h (r+1) c * g r c = 0) (h4 : ∀ r c, g (r+1) c * h r c = 0) : Op h * Op g = Op g * Op h := by
  classical
  ext1 φ; funext u
  rw [Module.End.mul_apply, Module.End.mul_apply]
  by_cases hu : IsPt u
  · have hsub : ∀ r, (u - Finsupp.single r 1).support ⊆ u.support := by
      intro r x hx
      rw [Finsupp.mem_support_iff] at hx ⊢
      rw [sub_box_apply] at hx
      omega
    have exp : ∀ h g : ℕ → ℕ → ℚ, Op h (Op g φ) u = ∑ r ∈ u.support, ∑ s ∈ u.support,
        if u (r+1) < u r ∧ (u - Finsupp.single r 1 : ℕ →₀ ℕ) (s+1) < (u - Finsupp.single r 1 : ℕ →₀ ℕ) s then
          h r (u r - 1) * (g s ((u - Finsupp.single r 1 : ℕ →₀ ℕ) s - 1) * φ (u - Finsupp.single r 1 - Finsupp.single s 1)) else 0 := by
      intro h g
      rw [Op_eq _ _ _ hu _ subset_rfl]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h1 : u (r+1) < u r
      · rw [if_pos h1, Op_eq _ _ _ (sub_pt hu r h1) _ (hsub r), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [h1, true_and]
        split_ifs <;> simp
      · rw [if_neg h1]
        symm
        refine Finset.sum_eq_zero fun s _ => ?_
        rw [if_neg (fun h => h1 h.1)]
    rw [exp h g, exp g h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ => ?_
    have ecomm : u - Finsupp.single r 1 - Finsupp.single s 1 = u - Finsupp.single s 1 - Finsupp.single r 1 :=
      tsub_right_comm
    by_cases hrs : r = s
    · subst hrs
      by_cases hc : u (r+1) < u r ∧ (u - Finsupp.single r 1 : ℕ →₀ ℕ) (r+1) < (u - Finsupp.single r 1 : ℕ →₀ ℕ) r
      · rw [if_pos hc, if_pos hc]
        have hc2 := hc.2
        simp only [sub_box_apply, if_true] at hc2 ⊢
        obtain ⟨c, hc⟩ : ∃ c, u r = c + 2 := ⟨u r - 2, by omega⟩
        rw [hc]
        have a1 := h1 r c
        have a2 := h2 r c
        simp only [Nat.add_sub_cancel, (by omega : c + 2 - 1 = c + 1)]
        rw [← mul_assoc, ← mul_assoc, a1, a2]
      · rw [if_neg hc, if_neg hc]
    · have hsr : ¬ s = r := fun h => hrs h.symm
      simp only [sub_box_apply, if_neg hrs, if_neg hsr, Nat.sub_zero, ecomm]
      by_cases c1 : s + 1 = r
      · subst c1
        have hu' := hu s
        have e1 : ¬ s = s + 1 + 1 := by omega
        rw [if_pos rfl, if_neg e1]
        by_cases c2 : u (s+1) = u s
        · rw [if_neg (by omega : ¬ (u (s+1) < u s ∧ _))]
          have := h3 s (u s - 1)
          rw [c2, ← mul_assoc, this]; simp
        · by_cases c3 : u (s+1+1) < u (s+1)
          · rw [if_pos (by omega), if_pos (by omega)]; ring
          · rw [if_neg (by omega), if_neg (by omega)]
      · by_cases c1' : r + 1 = s
        · subst c1'
          have hu' := hu r
          have e1 : ¬ r = r + 1 + 1 := by omega
          rw [if_pos rfl, if_neg e1]
          by_cases c2 : u (r+1) = u r
          · rw [if_neg (by omega : ¬ (u (r+1) < u r ∧ _))]
            have := h4 r (u r - 1)
            rw [c2, ← mul_assoc, this]; simp
          · by_cases c3 : u (r+1+1) < u (r+1)
            · rw [if_pos (by omega), if_pos (by omega)]; ring
            · rw [if_neg (by omega), if_neg (by omega)]
        · rw [if_neg (by omega : ¬ r = s + 1), if_neg (by omega : ¬ s = r + 1)]
          by_cases c3 : u (r+1) < u r ∧ u (s+1) < u s
          · rw [if_pos (by omega), if_pos (by omega)]; ring
          · rw [if_neg (by omega), if_neg (by omega)]
  · rw [Op_npt _ _ _ hu, Op_npt _ _ _ hu]

def EEP (l u : ℕ →₀ ℕ) : Prop := IsHS l u ∧ ∀ r, u r = l r ∨ u r ≤ r

open Classical in
noncomputable def EE (k : ℕ) : Module.End ℚ VV where
  toFun φ u := ∑ l ∈ (Finset.Iic u).filter (fun l => EEP l u ∧ u.degree = l.degree + k), φ l
  map_add' φ ψ := by funext u; simp [Finset.sum_add_distrib]
  map_smul' a φ := by funext u; simp [Finset.mul_sum]

open Classical in
lemma EE_apply (k : ℕ) (φ : VV) (u : ℕ →₀ ℕ) : EE k φ u =
    ∑ l ∈ (Finset.Iic u).filter (fun l => EEP l u ∧ u.degree = l.degree + k), φ l := rfl

lemma EE_nonneg (k : ℕ) (φ : VV) (hφ : ∀ u, IsPt u → 0 ≤ φ u) (u : ℕ →₀ ℕ) : 0 ≤ EE k φ u := by
  classical
  rw [EE_apply]
  exact Finset.sum_nonneg fun l hl => hφ l (Finset.mem_filter.1 hl).2.1.1.pt

lemma EE_zero (φ : VV) (u : ℕ →₀ ℕ) : (IsPt u → EE 0 φ u = φ u) ∧ (¬ IsPt u → EE 0 φ u = 0) := by
  classical
  rw [EE_apply]
  constructor
  · intro hu
    have : (Finset.Iic u).filter (fun l => EEP l u ∧ u.degree = l.degree + 0) = {u} := by
      ext l
      rw [Finset.mem_filter, Finset.mem_Iic, Finset.mem_singleton]
      constructor
      · rintro ⟨h1, _, h2⟩
        have h4 : u = l + (u - l) := by
          ext i; have := h1 i; simp; omega
        have h5 := congrArg Finsupp.degree h4
        rw [map_add] at h5
        have h6 : (u - l).degree = 0 := by omega
        rw [Finsupp.degree_eq_zero_iff] at h6
        rw [h6, add_zero] at h4; exact h4.symm
      · rintro rfl
        exact ⟨le_rfl, ⟨fun r => ⟨le_rfl, hu r⟩, fun r => Or.inl rfl⟩, rfl⟩
    rw [this, Finset.sum_singleton]
  · intro hu
    apply Finset.sum_eq_zero
    intro l hl
    exact (hu (Finset.mem_filter.1 hl).2.1.1.pt').elim

lemma Op_EE0 (h : ℕ → ℕ → ℚ) : Op h * EE 0 = EE 0 * Op h := by
  classical
  ext1 φ; funext u
  rw [Module.End.mul_apply, Module.End.mul_apply]
  by_cases hu : IsPt u
  · rw [(EE_zero _ u).1 hu, Op_eq _ _ _ hu _ subset_rfl, Op_eq _ _ _ hu _ subset_rfl]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h1
    · rw [(EE_zero _ _).1 (sub_pt hu r h1)]
    · rfl
  · rw [(EE_zero _ u).2 hu, Op_npt _ _ _ hu]

noncomputable def hM (r c : ℕ) : ℚ := if c < r then (r:ℚ) - c else 0
noncomputable def hP (r c : ℕ) : ℚ := if r < c then (c:ℚ) - r else 0
noncomputable def hB (r c : ℕ) : ℚ := if c < r then 1 - ((r:ℚ) - c) else 0
noncomputable def hL (r c : ℕ) : ℚ := if c < r then 1 else 0
noncomputable def hZ (m r c : ℕ) : ℚ := if c = r ∧ (r = 0 → c + 1 < m) then 1 else 0
noncomputable def hA (m r c : ℕ) : ℚ := if r < c ∧ (r = 0 → c + 1 < m) then 1 else 0

open Classical in
/-- pointwise identity behind the strip relation -/
lemma strip_pt (l u : ℕ →₀ ℕ) (hl : IsPt l) (hu : IsPt u) (hlu : l ≤ u) (r : ℕ) (k : ℕ)
    (hd : u.degree = l.degree + (k+1)) (h : EEP l u) :
    ((if u (r+1) < u r ∧ EEP l (u - Finsupp.single r 1) then hB r (u r - 1) else 0)
     + (if l r < u r ∧ IsPt (l + Finsupp.single r 1) ∧ EEP (l + Finsupp.single r 1) u then hM r (l r) else 0))
    = (u r : ℚ) - l r := by
  obtain ⟨h1, h2⟩ := h
  by_cases hr : l r < u r
  · have c1 : u (r+1) < u r ∧ EEP l (u - Finsupp.single r 1) := by
      have := h1 r
      refine ⟨by omega, fun i => ?_, fun i => ?_⟩
      · have := h1 i
        simp only [sub_box_apply]
        split_ifs <;> first | omega | (subst_vars; omega)
      · have := h2 i
        simp only [sub_box_apply]
        split_ifs <;> first | omega | (subst_vars; omega)
    have c2 : l r < u r ∧ IsPt (l + Finsupp.single r 1) ∧ EEP (l + Finsupp.single r 1) u := by
      refine ⟨hr, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · have := hl i
        have := h1 i
        simp only [add_box_apply]
        split_ifs <;> first | omega | (subst_vars; omega)
      · have := h1 i
        simp only [add_box_apply]
        split_ifs <;> first | omega | (subst_vars; omega)
      · have := h2 i
        simp only [add_box_apply]
        split_ifs <;> first | omega | (subst_vars; omega)
    rw [if_pos c1, if_pos c2]
    have h3 := h2 r
    unfold hB hM
    rw [if_pos (by omega), if_pos (by omega), Nat.cast_sub (by omega)]
    push_cast; ring
  · have h3 := (h1 r).1
    rw [if_neg, if_neg (fun h => hr h.1)]
    · rw [(by omega : u r = l r)]; ring
    · rintro ⟨h4, h5, _⟩
      have := (h5 r).1
      rw [sub_box_apply, if_pos rfl] at this
      omega

open Classical in
lemma strip_npt (l u : ℕ →₀ ℕ) (hl : IsPt l) (hu : IsPt u) (h : ¬ EEP l u) (R : ℕ) (hR : ∀ i, R ≤ i → u i = 0) :
    (∑ r ∈ Finset.range R, if u (r+1) < u r ∧ EEP l (u - Finsupp.single r 1) then hB r (u r - 1) else 0)
     + (∑ r ∈ Finset.range R, if l r < u r ∧ IsPt (l + Finsupp.single r 1) ∧ EEP (l + Finsupp.single r 1) u then hM r (l r) else 0)
    = 0 := by
  -- first show: removal at row 0 contributes 0, removal at r+1 cancels adding at r
  have h0 : ∀ r, (u (r+1) < u r ∧ EEP l (u - Finsupp.single r 1)) → u r ≤ r → 0 < r ∧ u r = l (r-1) + 1 := by
    rintro r ⟨a1, a2, a3⟩ a4
    have hr : 0 < r := by omega
    refine ⟨hr, ?_⟩
    by_contra hne
    apply h
    have b := a2 (r-1)
    simp only [sub_box_apply] at b
    rw [(by omega : r - 1 + 1 = r), if_pos rfl, if_neg (by omega)] at b
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := a2 i
      simp only [sub_box_apply] at this
      by_cases hi : i + 1 = r
      · subst hi; simp at b hne; omega
      · split_ifs at this <;> first | omega | (subst_vars; omega)
    · have := a3 i
      simp only [sub_box_apply] at this
      split_ifs at this <;> first | omega | (subst_vars; omega)
  have key : ∀ r, (if u (r+1+1) < u (r+1) ∧ EEP l (u - Finsupp.single (r+1) 1) then hB (r+1) (u (r+1) - 1) else 0)
     + (if l r < u r ∧ IsPt (l + Finsupp.single r 1) ∧ EEP (l + Finsupp.single r 1) u then hM r (l r) else 0) = 0 := by
    intro r
    by_cases hc : u (r+1) = l r + 1 ∧ l r < r
    · -- both or neither
      obtain ⟨hc, hc2⟩ := hc
      have hiff : (u (r+1+1) < u (r+1) ∧ EEP l (u - Finsupp.single (r+1) 1)) ↔
          (l r < u r ∧ IsPt (l + Finsupp.single r 1) ∧ EEP (l + Finsupp.single r 1) u) := by
        constructor
        · rintro ⟨a1, a2, a3⟩
          have b1 := hu r
          refine ⟨by omega, fun i => ?_, fun i => ?_, fun i => ?_⟩
          · have := a2 i
            have := hl i
            have := hu i
            simp only [add_box_apply]
            simp only [sub_box_apply] at *
            split_ifs at * <;> first | omega | (subst_vars; omega)
          · have := a2 i
            have := hu i
            simp only [add_box_apply]
            simp only [sub_box_apply] at *
            split_ifs at * <;> first | omega | (subst_vars; omega)
          · have := a3 i
            have := a3 r
            have := a2 r
            simp only [add_box_apply]
            simp only [sub_box_apply] at *
            split_ifs at * <;> first | omega | (subst_vars; omega)
        · rintro ⟨a0, a1, a2, a3⟩
          have b1 := a2 (r+1)
          have b2 := hl r
          simp only [add_box_apply] at b1
          rw [if_neg (by omega)] at b1
          refine ⟨by omega, fun i => ?_, fun i => ?_⟩
          · have := a2 i
            have := hl i
            simp only [add_box_apply] at *
            simp only [sub_box_apply]
            split_ifs at * <;> first | omega | (subst_vars; omega)
          · have := a3 i
            simp only [add_box_apply] at *
            simp only [sub_box_apply]
            split_ifs at * <;> first | omega | (subst_vars; omega)
      simp only [hiff]
      split_ifs
      · unfold hB hM
        rw [if_pos (by omega), if_pos hc2, hc]
        push_cast [Nat.add_sub_cancel]; ring
      · simp
    · have t1 : (if u (r+1+1) < u (r+1) ∧ EEP l (u - Finsupp.single (r+1) 1) then hB (r+1) (u (r+1) - 1) else 0) = 0 := by
        split_ifs with a
        · unfold hB
          split_ifs with b
          · have := h0 (r+1) a (by omega)
            simp only [Nat.add_sub_cancel] at this
            have e : l r = r := by omega
            rw [this.2, e]; push_cast [Nat.add_sub_cancel]; ring
          · rfl
        · rfl
      have t2 : (if l r < u r ∧ IsPt (l + Finsupp.single r 1) ∧ EEP (l + Finsupp.single r 1) u then hM r (l r) else 0) = 0 := by
        split_ifs with a
        · unfold hM
          split_ifs with b
          · exfalso
            obtain ⟨a0, a1, a2, a3⟩ := a
            apply h
            have h9 : u (r+1) ≠ l r + 1 := fun h => hc ⟨h, b⟩
            have b1 := a2 r
            have b2 := a3 r
            simp only [add_box_apply, if_true] at b1 b2
            refine ⟨fun i => ?_, fun i => ?_⟩
            · have := a2 i
              simp only [add_box_apply] at this
              split_ifs at this <;> first | omega | (subst_vars; omega)
            · have := a3 i
              simp only [add_box_apply] at this
              split_ifs at this <;> first | omega | (subst_vars; omega)
          · rfl
        · rfl
      rw [t1, t2, add_zero]
  cases R with
  | zero => simp
  | succ R =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have z1 : (if u (0+1) < u 0 ∧ EEP l (u - Finsupp.single 0 1) then hB 0 (u 0 - 1) else 0) = 0 := by
      simp [hB]
    have z2 : (if l R < u R ∧ IsPt (l + Finsupp.single R 1) ∧ EEP (l + Finsupp.single R 1) u then hM R (l R) else 0) = 0 := by
      have := key R
      rw [if_neg (by rw [hR (R+1) le_rfl]; omega), zero_add] at this
      exact this
    rw [z1, z2, add_zero, add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => key r

open Classical in
lemma strip_rel (k : ℕ) : ((k:ℚ)+1) • EE (k+1) = Op hB * EE k + EE k * Op hM := by
  ext1 φ; funext u
  rw [LinearMap.smul_apply, LinearMap.add_apply, Pi.add_apply, Pi.smul_apply, Module.End.mul_apply, Module.End.mul_apply]
  by_cases hu : IsPt u
  swap
  · rw [Op_npt _ _ _ hu, EE_apply, EE_apply, Finset.sum_eq_zero, Finset.sum_eq_zero]
    · simp
    · intro l hl; exact (hu (Finset.mem_filter.1 hl).2.1.1.pt').elim
    · intro l hl; exact (hu (Finset.mem_filter.1 hl).2.1.1.pt').elim
  obtain ⟨R, hR⟩ : ∃ R, ∀ i, R ≤ i → u i = 0 := by
    refine ⟨u.degree, fun i hi => ?_⟩
    by_contra h; have := hu.lt_degree h; omega
  have hsupp : ∀ l : ℕ →₀ ℕ, l ≤ u → l.support ⊆ Finset.range R := by
    intro l hl i hi
    rw [Finset.mem_range]; by_contra h
    have := hl i
    rw [hR i (by omega)] at this
    exact (Finsupp.mem_support_iff.1 hi) (by omega)
  set J := (Finset.Iic u).filter (fun l => IsPt l ∧ u.degree = l.degree + (k+1)) with hJ
  have e1 : Op hB (EE k φ) u = ∑ l ∈ J, (∑ r ∈ Finset.range R,
      if u (r+1) < u r ∧ EEP l (u - Finsupp.single r 1) then hB r (u r - 1) else 0) * φ l := by
    rw [Op_eq _ _ _ hu _ (hsupp u le_rfl)]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h1
    · have hdeg : u.degree = (u - Finsupp.single r 1).degree + 1 := by
        have := congrArg Finsupp.degree (sub_add_box u r (by omega))
        simp at this; omega
      rw [EE_apply, Finset.mul_sum]
      simp only [h1, true_and, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext l
      simp only [hJ, Finset.mem_filter, Finset.mem_Iic]
      constructor
      · rintro ⟨a1, a2, a3⟩
        exact ⟨⟨a1.trans (tsub_le_self), a2.1.pt, by omega⟩, a2⟩
      · rintro ⟨⟨a1, a2, a3⟩, a4⟩
        exact ⟨fun i => (a4.1 i).1, a4, by omega⟩
    · symm; apply Finset.sum_eq_zero; intro l _; rw [if_neg (fun h => h1 h.1), zero_mul]
  have e2 : EE k (Op hM φ) u = ∑ l ∈ J, (∑ r ∈ Finset.range R,
      if l r < u r ∧ IsPt (l + Finsupp.single r 1) ∧ EEP (l + Finsupp.single r 1) u then hM r (l r) else 0) * φ l := by
    rw [EE_apply]
    have : ∀ l ∈ (Finset.Iic u).filter (fun l => EEP l u ∧ u.degree = l.degree + k), Op hM φ l =
        ∑ r ∈ Finset.range R, if l (r+1) < l r then hM r (l r - 1) * φ (l - Finsupp.single r 1) else 0 := by
      intro l hl
      have := Finset.mem_filter.1 hl
      exact Op_eq _ _ _ this.2.1.1.pt _ (hsupp l (Finset.mem_Iic.1 this.1))
    rw [Finset.sum_congr rfl this]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_product', ← Finset.sum_product']
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, ← Finset.sum_filter]
    refine Finset.sum_bij' (fun p _ => (p.1 - Finsupp.single p.2 1, p.2))
      (fun p _ => (p.1 + Finsupp.single p.2 1, p.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨l, r⟩ h
      simp only [hJ, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at h ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩ := h
      have e := sub_add_box l r (by omega)
      have hdeg := congrArg Finsupp.degree e
      simp at hdeg
      rw [e]
      refine ⟨⟨⟨(tsub_le_self).trans h1, sub_pt h2.1.pt r h5, by omega⟩, h4⟩, ?_, h2.1.pt, h2⟩
      have := h1 r
      rw [sub_box_apply, if_pos rfl]; omega
    · rintro ⟨l, r⟩ h
      simp only [hJ, Finset.mem_filter, Finset.mem_product, Finset.mem_Iic] at h ⊢
      obtain ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6, h7⟩ := h
      refine ⟨⟨⟨fun i => (h7.1 i).1, h7, by simp; omega⟩, h4⟩, ?_⟩
      have := h2 r
      simp only [add_box_apply, if_true]
      rw [if_neg (by omega)]; omega
    · rintro ⟨l, r⟩ h
      simp only [Finset.mem_filter] at h
      exact Prod.ext (sub_add_box l r (by omega)) rfl
    · rintro ⟨l, r⟩ h
      simp
    · rintro ⟨l, r⟩ h
      simp only [sub_box_apply, if_true]
  have e3 : EE (k+1) φ u = ∑ l ∈ J, (if EEP l u then 1 else 0) * φ l := by
    rw [EE_apply]
    simp only [ite_mul, zero_mul, one_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext l
    simp only [hJ, Finset.mem_filter, Finset.mem_Iic]
    constructor
    · rintro ⟨a1, a2, a3⟩; exact ⟨⟨a1, a2.1.pt, a3⟩, a2⟩
    · rintro ⟨⟨a1, a2, a3⟩, a4⟩; exact ⟨a1, a4, a3⟩
  rw [e1, e2, e3, ← Finset.sum_add_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [hJ, Finset.mem_filter, Finset.mem_Iic] at hl
  obtain ⟨hlu, hl, hd⟩ := hl
  rw [← add_mul, smul_eq_mul, ← mul_assoc]
  congr 1
  by_cases h : EEP l u
  · rw [if_pos h, ← Finset.sum_add_distrib, Finset.sum_congr rfl (fun r _ => strip_pt l u hl hu hlu r k hd h),
      Finset.sum_sub_distrib, ← deg_range u R hR, ← deg_range l R (fun i hi => by
        have := hlu i; rw [hR i hi] at this; omega), hd]
    push_cast; ring
  · rw [if_neg h, strip_npt l u hl hu h R hR, mul_zero]

abbrev EN := Module.End ℚ VV

noncomputable def dv (x : EN) (k : ℕ) : EN := ((k.factorial : ℚ)⁻¹) • x ^ k

lemma dv_zero (x : EN) : dv x 0 = 1 := by simp [dv]

lemma dv_succ (x : EN) (k : ℕ) : ((k:ℚ)+1) • dv x (k+1) = x * dv x k := by
  unfold dv
  rw [smul_smul, mul_smul_comm, ← pow_succ', Nat.factorial_succ]
  congr 1
  have : (k.factorial : ℚ) ≠ 0 := by positivity
  have : ((k:ℚ)+1) ≠ 0 := by positivity
  push_cast
  field_simp

lemma dv_comm {x y : EN} (h : x * y = y * x) (k : ℕ) : dv x k * y = y * dv x k := by
  unfold dv
  rw [smul_mul_assoc, mul_smul_comm]
  congr 1
  exact ((show Commute x y from h).pow_left k)

lemma nmE (a b : EN) : (-a) * b = -(a * b) := neg_mul a b
lemma mnE (a b : EN) : a * (-b) = -(a * b) := mul_neg a b
lemma anE (a b : EN) : a + b + -b = a := add_neg_cancel_right a b

lemma conv_rel (E : ℕ → EN) (B M : EN) (h : ∀ k : ℕ, ((k:ℚ)+1) • E (k+1) = B * E k + E k * M) (K : ℕ) :
    ((K:ℚ)+1) • ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (K+1), E p.1 * dv (-M) p.2 =
      B * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, E p.1 * dv (-M) p.2 := by
  have e : ((K:ℚ)+1) • ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (K+1), E p.1 * dv (-M) p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (K+1), ((p.1:ℚ) • E p.1) * dv (-M) p.2 +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (K+1), E p.1 * ((p.2:ℚ) • dv (-M) p.2) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [smul_mul_assoc, mul_smul_comm, ← add_smul]
    congr 1
    exact_mod_cast hp.symm
  rw [e, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, zero_smul, zero_mul, mul_zero, zero_add, add_zero]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 := h p.1
  have h2 := dv_succ (-M) p.2
  push_cast
  rw [h1, h2]
  rw [nmE, mnE, add_mul, mul_assoc (E p.1) M, anE, mul_assoc]

lemma assoc3 (f g h : ℕ → EN) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, f p.1 * (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.2, g q.1 * h q.2) =
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (∑ q ∈ Finset.HasAntidiagonal.antidiagonal p.1, f q.1 * g q.2) * h p.2 := by
  have := congrArg (PowerSeries.coeff n) (mul_assoc (PowerSeries.mk f) (PowerSeries.mk g) (PowerSeries.mk h))
  simpa only [PowerSeries.coeff_mul, PowerSeries.coeff_mk] using this.symm

noncomputable def hU (m r c : ℕ) : ℚ := if (r = 0 → c + 1 < m) then 1 else 0
noncomputable def hD (r c : ℕ) : ℚ := (c:ℚ) - r

lemma op_BL : Op hL = Op hB + Op hM := by
  rw [← Op_add]; congr 1; funext r c
  unfold hL hB hM; split_ifs <;> ring

lemma op_D : Op hP = Op hD + Op hM := by
  rw [← Op_add]; congr 1; funext r c
  unfold hP hD hM
  rcases Nat.lt_trichotomy r c with h | h | h
  · rw [if_pos h, if_neg (by omega)]; ring
  · subst h; simp
  · rw [if_neg (by omega), if_pos h]; ring

lemma op_U (m : ℕ) : Op (hU m) = Op (hA m) + Op (hZ m) + Op hL := by
  rw [← Op_add, ← Op_add]; congr 1; funext r c
  unfold hU hA hZ hL
  rcases Nat.lt_trichotomy r c with h | h | h
  · have e1 : ¬ c = r := by omega
    have e2 : ¬ c < r := by omega
    rw [if_neg (fun x => e1 x.1 : ¬ (c = r ∧ (r = 0 → c + 1 < m))), if_neg e2, add_zero, add_zero]
    simp only [h, true_and]
  · subst h; simp
  · have e1 : ¬ c = r := by omega
    have e2 : ¬ r < c := by omega
    rw [if_neg (fun x => e1 x.1 : ¬ (c = r ∧ (r = 0 → c + 1 < m))),
      if_neg (fun x => e2 x.1 : ¬ (r < c ∧ (r = 0 → c + 1 < m))), if_pos h,
      if_pos (show r = 0 → c + 1 < m by omega)]
    ring

lemma comm_MA (m : ℕ) : Op hM * Op (hA m) = Op (hA m) * Op hM := by
  apply Op_comm <;> intro r c <;> unfold hM hA <;> split_ifs <;> first | (exfalso; omega) | simp

lemma comm_PM : Op hP * Op hM = Op hM * Op hP := by
  apply Op_comm <;> intro r c <;> unfold hM hP <;> split_ifs <;> first | (exfalso; omega) | simp

lemma comm_BZ (m : ℕ) : Op hB * Op (hZ m) = Op (hZ m) * Op hB := by
  apply Op_comm
  · intro r c
    unfold hB hZ
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp
  · intro r c
    unfold hB hZ
    split_ifs with h1 h2
    · have : r = c + 1 := by omega
      subst this; push_cast; ring
    all_goals simp
  · intro r c
    unfold hB hZ
    split_ifs with h1 h2
    · have : r = c := by omega
      subst this; push_cast; ring
    all_goals simp
  · intro r c
    unfold hB hZ
    split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

noncomputable def GG (K : ℕ) : EN := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, EE p.1 * dv (-Op hM) p.2

lemma GG_form (K : ℕ) : GG K = dv (Op hB) K * EE 0 := by
  induction K with
  | zero => simp [GG, dv_zero]
  | succ K ih =>
    have hK : ((K:ℚ)+1) ≠ 0 := by positivity
    apply smul_right_injective _ hK
    show ((K:ℚ)+1) • GG (K+1) = ((K:ℚ)+1) • _
    rw [← smul_mul_assoc, dv_succ, mul_assoc, ← ih]
    exact conv_rel EE (Op hB) (Op hM) strip_rel K

lemma GG_comm {y : ℕ → ℕ → ℚ} (h : Op hB * Op y = Op y * Op hB) (K : ℕ) : GG K * Op y = Op y * GG K := by
  rw [GG_form, mul_assoc, ← Op_EE0, ← mul_assoc, dv_comm h, mul_assoc]

lemma Md_comm {y : EN} (h : Op hM * y = y * Op hM) (k : ℕ) : dv (-Op hM) k * y = y * dv (-Op hM) k :=
  dv_comm (by rw [nmE, mnE, h]) k

lemma GG_L (K : ℕ) : GG K * Op hL = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K,
    (((p.1:ℚ)+1) • EE (p.1+1)) * dv (-Op hM) p.2 := by
  have : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, (((p.1:ℚ)+1) • EE (p.1+1)) * dv (-Op hM) p.2 =
      Op hB * GG K + GG K * Op hM := by
    unfold GG
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [strip_rel, add_mul, mul_assoc (EE p.1) (dv _ _), Md_comm rfl, mul_assoc, mul_assoc]
  rw [this, op_BL, mul_add, GG_comm rfl]

lemma GG_A (m K : ℕ) : GG K * Op (hA m) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K,
    (EE p.1 * Op (hA m)) * dv (-Op hM) p.2 := by
  unfold GG
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_assoc, Md_comm (comm_MA m), mul_assoc]

noncomputable def TT (m n : ℕ) : EN := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, dv (-Op hM) p.1 * Op (hU m) ^ p.2

lemma TT_rec (m n : ℕ) : EE 0 * TT m (n+1) = GG (n+1) +
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (EE p.1 * Op (hA m)) * TT m p.2 +
    Op (hZ m) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, EE p.1 * TT m p.2 +
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((p.1:ℚ) • EE (p.1+1)) * TT m p.2 := by
  have V : ∀ N, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, EE p.1 * TT m p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal N, GG p.1 * Op (hU m) ^ p.2 := fun N =>
    assoc3 EE (dv (-Op hM)) (fun b => Op (hU m) ^ b) N
  have V1 := V (n+1)
  rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ'] at V1
  simp only [pow_zero, mul_one] at V1
  have e1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, GG p.1 * Op (hU m) ^ (p.2+1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (EE p.1 * Op (hA m)) * TT m p.2 +
      Op (hZ m) * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, EE p.1 * TT m p.2 +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (((p.1:ℚ)+1) • EE (p.1+1)) * TT m p.2 := by
    have a1 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (EE p.1 * Op (hA m)) * TT m p.2 =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (GG p.1 * Op (hA m)) * Op (hU m) ^ p.2 := by
      simp_rw [GG_A]
      exact assoc3 (fun i => EE i * Op (hA m)) (dv (-Op hM)) (fun b => Op (hU m) ^ b) n
    have a2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (((p.1:ℚ)+1) • EE (p.1+1)) * TT m p.2 =
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (GG p.1 * Op hL) * Op (hU m) ^ p.2 := by
      simp_rw [GG_L]
      exact assoc3 (fun i => ((i:ℚ)+1) • EE (i+1)) (dv (-Op hM)) (fun b => Op (hU m) ^ b) n
    rw [a1, a2, V n, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pow_succ', ← mul_assoc (Op (hZ m)), ← GG_comm (comm_BZ m)]
    have e : GG p.1 * Op (hU m) = GG p.1 * Op (hA m) + GG p.1 * Op (hZ m) + GG p.1 * Op hL := by
      rw [op_U, mul_add, mul_add]
    rw [← mul_assoc, e, add_mul, add_mul]
  rw [e1] at V1
  have e2 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (((p.1:ℚ)+1) • EE (p.1+1)) * TT m p.2 =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, ((p.1:ℚ) • EE (p.1+1)) * TT m p.2 +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, EE (p.1+1) * TT m p.2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [add_smul, one_smul, add_mul]
  rw [e2] at V1
  have V2 := eq_sub_of_add_eq V1
  rw [V2]
  abel

open Classical in
noncomputable def dl : VV := fun u => if u = 0 then 1 else 0

def NN (φ : VV) : Prop := ∀ u, IsPt u → 0 ≤ φ u

lemma NN.sum {ι : Type*} (s : Finset ι) (f : ι → EN) (φ : VV) (h : ∀ i ∈ s, NN (f i φ)) : NN ((∑ i ∈ s, f i) φ) := by
  intro u hu
  rw [LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_nonneg fun i hi => h i hi u hu

lemma dl_NN : NN dl := by
  intro u _; unfold dl; split_ifs <;> norm_num

lemma EE0_dl : EE 0 dl = dl := by
  funext u
  by_cases hu : IsPt u
  · exact (EE_zero _ u).1 hu
  · rw [(EE_zero _ u).2 hu]
    unfold dl
    rw [if_neg]
    rintro rfl
    exact hu (fun r => by simp)

lemma B_dl : Op hB dl = 0 := by
  funext u
  by_cases hu : IsPt u
  · rw [Op_eq _ _ _ hu _ subset_rfl]
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h
    · unfold dl
      split_ifs with h1
      · have e := sub_add_box u r (by omega)
        rw [h1, zero_add] at e
        have : r = 0 := by
          by_contra h2
          have h3 := hu.anti (Nat.zero_le r)
          rw [← e] at h3
          simp [Finsupp.single_apply, h2] at h3
        subst this
        simp [hB]
      · simp
    · rfl
  · rw [Op_npt _ _ _ hu]; rfl

lemma GG_dl (n : ℕ) : GG (n+1) dl = 0 := by
  rw [GG_form, Module.End.mul_apply, EE0_dl, dv, LinearMap.smul_apply, pow_succ, Module.End.mul_apply, B_dl]
  simp

lemma TT_NN (m : ℕ) : ∀ n, NN (TT m n dl) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  cases n with
  | zero => simpa [TT, dv_zero] using dl_NN
  | succ n =>
    intro u hu
    rw [← (EE_zero (TT m (n+1) dl) u).1 hu, ← Module.End.mul_apply, TT_rec]
    have hj : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal n, NN (TT m p.2 dl) := fun p hp => by
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      exact ih p.2 (by omega)
    have hAn : ∀ r c, 0 ≤ hA m r c := fun r c => by unfold hA; split_ifs <;> norm_num
    have hZn : ∀ r c, 0 ≤ hZ m r c := fun r c => by unfold hZ; split_ifs <;> norm_num
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, GG_dl, zero_add, Pi.add_apply, Pi.add_apply]
    refine add_nonneg (add_nonneg ?_ ?_) ?_
    · refine NN.sum _ _ _ (fun p hp => ?_) u hu
      intro v _
      rw [Module.End.mul_apply, Module.End.mul_apply]
      exact EE_nonneg _ _ (fun w _ => Op_nonneg _ hAn _ (hj p hp) w) v
    · rw [Module.End.mul_apply]
      refine Op_nonneg _ hZn _ ?_ u
      refine NN.sum _ _ _ (fun p hp => ?_)
      intro v _
      rw [Module.End.mul_apply]
      exact EE_nonneg _ _ (hj p hp) v
    · refine NN.sum _ _ _ (fun p hp => ?_) u hu
      intro v _
      rw [Module.End.mul_apply, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) (EE_nonneg _ _ (hj p hp) v)

lemma dvD (K : ℕ) : dv (Op hD) K = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal K, dv (Op hP) p.1 * dv (-Op hM) p.2 := by
  induction K with
  | zero => simp [dv_zero]
  | succ K ih =>
    have hK : ((K:ℚ)+1) ≠ 0 := by positivity
    apply smul_right_injective _ hK
    show ((K:ℚ)+1) • dv (Op hD) (K+1) = ((K:ℚ)+1) • _
    rw [dv_succ, ih]
    symm
    apply conv_rel (dv (Op hP)) (Op hD) (Op hM)
    intro k
    rw [dv_succ, dv_comm comm_PM, ← add_mul, ← op_D]

lemma P_NN (φ : VV) (h : NN φ) (a : ℕ) : NN (dv (Op hP) a φ) := by
  have h1 : NN ((Op hP ^ a) φ) := by
    induction a with
    | zero => simpa using h
    | succ a ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact fun u _ => Op_nonneg _ (fun r c => by
        unfold hP; split_ifs with h
        · have : (r:ℚ) < c := by exact_mod_cast h
          linarith
        · exact le_rfl) _ ih u
  intro u hu
  unfold dv
  rw [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (h1 u hu)

lemma parts_supp {n : ℕ} {u : ℕ →₀ ℕ} (hu : u ∈ Parts n) : u.support ⊆ Finset.range n := by
  obtain ⟨h1, h2⟩ := mem_Parts.1 hu
  intro i hi
  rw [Finset.mem_range, ← h2]
  exact h1.lt_degree (Finsupp.mem_support_iff.1 hi)

lemma parts_sub {n : ℕ} {u : ℕ →₀ ℕ} (hu : u ∈ Parts (n+1)) (r : ℕ) (h : u (r+1) < u r) :
    u - Finsupp.single r 1 ∈ Parts n := by
  obtain ⟨h1, h2⟩ := mem_Parts.1 hu
  refine mem_Parts.2 ⟨sub_pt h1 r h, ?_⟩
  have := congrArg Finsupp.degree (sub_add_box u r (by omega))
  simp at this; omega

lemma Un_eq (m : ℕ) (hm : 0 < m) : ∀ (n : ℕ) (u : ℕ →₀ ℕ), u ∈ Parts n →
    (Op (hU m) ^ n) dl u = if u 0 < m then (fN n u : ℚ) else 0 := by
  intro n
  induction n with
  | zero =>
    intro u hu
    have h0 : u = 0 := by
      ext r
      by_contra h
      have := (mem_Parts.1 hu).1.lt_degree h
      rw [(mem_Parts.1 hu).2] at this; omega
    subst h0
    simp [dl, fN, hm]
  | succ n ih =>
    intro u hu
    rw [pow_succ', Module.End.mul_apply, Op_eq _ _ _ (mem_Parts.1 hu).1 _ (parts_supp hu), fN]
    push_cast
    by_cases h0 : u 0 < m
    · rw [if_pos h0]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with h
      · rw [ih _ (parts_sub hu r h), sub_box_apply]
        unfold hU
        rw [if_pos (by rintro rfl; omega), if_pos (by omega), one_mul]
      · rfl
    · rw [if_neg h0]
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h
      · rw [ih _ (parts_sub hu r h), sub_box_apply]
        unfold hU
        by_cases hr : r = 0
        · subst hr
          rw [if_neg (fun h1 => by have := h1 rfl; omega), zero_mul]
        · rw [if_neg hr, if_neg (by omega : ¬ (u 0 - 0 < m)), mul_zero]
      · rfl

lemma Gc_eq (m : ℕ) (hm : 0 < m) : ∀ (j n : ℕ) (u : ℕ →₀ ℕ), u ∈ Parts n → j ≤ n →
    Gc m n j u = (dv (Op hD) j * Op (hU m) ^ (n-j)) dl u := by
  intro j
  induction j with
  | zero =>
    intro n u hu _
    rw [dv_zero, one_mul, Nat.sub_zero, Un_eq m hm n u hu, Gc]
    simp [hu]
  | succ j ih =>
    intro n u hu hj
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n-1, by omega⟩
    have hj0 : ((j:ℚ)+1) ≠ 0 := by positivity
    have e : dv (Op hD) (j+1) = (1/((j:ℚ)+1)) • (Op hD * dv (Op hD) j) := by
      rw [← dv_succ, smul_smul, one_div_mul_cancel hj0, one_smul]
    rw [Gc, e, smul_mul_assoc, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
      Module.End.mul_apply, Op_eq _ _ _ (mem_Parts.1 hu).1 _ (parts_supp hu), (by omega : n + 1 - (j+1) = n - j)]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [ih n _ (parts_sub hu r h) (by omega)]
      unfold hD
      rw [Nat.cast_sub (by omega)]
      push_cast; ring
    · rfl

/-- (4) positivity -/
lemma Gc_pos (m n : ℕ) (hm : 0 < m) (u : ℕ →₀ ℕ) (hu : u ∈ Parts n) :
    0 ≤ ∑ j ∈ Finset.range (n+1), Gc m n j u := by
  have e1 : ∑ j ∈ Finset.range (n+1), Gc m n j u =
      (∑ j ∈ Finset.range (n+1), dv (Op hD) j * Op (hU m) ^ (n-j)) dl u := by
    rw [LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    exact Gc_eq m hm j n u hu (by omega)
  have e2 : ∑ j ∈ Finset.range (n+1), dv (Op hD) j * Op (hU m) ^ (n-j) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, dv (Op hP) p.1 * TT m p.2 := by
    rw [← Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => dv (Op hD) a * Op (hU m) ^ b) n]
    simp_rw [dvD]
    exact (assoc3 (dv (Op hP)) (dv (-Op hM)) (fun b => Op (hU m) ^ b) n).symm
  rw [e1, e2]
  refine NN.sum _ _ _ (fun p _ => ?_) u (mem_Parts.1 hu).1
  rw [Module.End.mul_apply]
  exact P_NN _ (TT_NN m p.2) p.1

lemma Sch_int (q : ℕ) : ∀ l, ∃ P : MvPolynomial ℕ ℤ, MvPolynomial.map (Int.castRingHom ℚ) P = Sch q l := by
  classical
  induction q with
  | zero =>
    intro l
    unfold Sch
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩
  | succ q ih =>
    intro l
    choose P hP using ih
    refine ⟨∑ u ∈ (Finset.Iic l).filter (fun u => IsHS u l), P u * MvPolynomial.X q ^ (l.degree - u.degree), ?_⟩
    rw [Sch, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_mul, hP]; simp

lemma coeff_int (q : ℕ) (l e : ℕ →₀ ℕ) : ∃ z : ℤ, (Sch q l).coeff e = z := by
  obtain ⟨P, hP⟩ := Sch_int q l
  exact ⟨P.coeff e, by rw [← hP, MvPolynomial.coeff_map]; rfl⟩

lemma coeff_mulX (p : MvPolynomial ℕ ℚ) (q k : ℕ) (d : ℕ →₀ ℕ) :
    (p * MvPolynomial.X q ^ k).coeff d = if Finsupp.single q k ≤ d then p.coeff (d - Finsupp.single q k) else 0 := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
  simp

lemma Sch_vars (q : ℕ) : ∀ l d, (Sch q l).coeff d ≠ 0 → ∀ i, q ≤ i → d i = 0 := by
  classical
  induction q with
  | zero =>
    intro l d h i _
    unfold Sch at h
    split_ifs at h
    · rw [MvPolynomial.coeff_one] at h
      split_ifs at h with h1
      · rw [← h1]; rfl
      · exact absurd rfl h
    · simp at h
  | succ q ih =>
    intro l d h i hi
    rw [Sch, MvPolynomial.coeff_sum] at h
    obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [coeff_mulX] at hu
    split_ifs at hu with h1
    · have := ih _ _ hu i (by omega)
      simp only [Finsupp.tsub_apply, Finsupp.single_apply] at this
      rw [if_neg (by omega)] at this
      omega
    · exact absurd rfl hu

noncomputable def shS (l : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.comapDomain (· + 1) l (fun _ _ _ _ h => by simpa using h)

lemma shS_apply (l : ℕ →₀ ℕ) (i : ℕ) : shS l i = l (i+1) := rfl

lemma deg_shS (l : ℕ →₀ ℕ) : l.degree = l 0 + (shS l).degree := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ i, R ≤ i → l i = 0 := by
    refine ⟨l.support.sup id + 1, fun i hi => ?_⟩
    by_contra h
    have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
    simp only [id] at this; omega
  have h1 := deg_range l (R+1) (fun i hi => hR i (by omega))
  have h2 := deg_range (shS l) R (fun i hi => hR (i+1) (by omega))
  rw [Finset.sum_range_succ'] at h1
  simp only [shS_apply] at h2
  rw [← h2] at h1
  have : (l.degree : ℚ) = ((l 0 + (shS l).degree : ℕ) : ℚ) := by rw [h1]; push_cast; ring
  exact_mod_cast this

lemma hs_shS {l : ℕ →₀ ℕ} (h : IsPt l) : IsHS (shS l) l := fun r => ⟨h r, le_rfl⟩

lemma hs_exp {u l : ℕ →₀ ℕ} (h : IsHS u l) (M : ℕ) (hM : l 0 ≤ M) (he : l.degree - u.degree = M) :
    l 0 = M ∧ u = shS l ∨ M = 0 := by
  have h1 := deg_shS l
  have h2 : shS l ≤ u := fun i => (h i).2
  have h3 := deg_mono h2
  by_cases h0 : M = 0
  · exact Or.inr h0
  left
  refine ⟨by omega, ?_⟩
  have h4 : u = shS l + (u - shS l) := by
    ext i; have := h2 i; simp; omega
  have h5 := congrArg Finsupp.degree h4
  rw [map_add] at h5
  have h6 : (u - shS l).degree = 0 := by omega
  rw [Finsupp.degree_eq_zero_iff] at h6
  rw [h4, h6, add_zero]

open Classical in
lemma coeff_top (q : ℕ) (l : ℕ →₀ ℕ) (hl : IsPt l) (M : ℕ) (hM : l 0 ≤ M) (e : ℕ →₀ ℕ) (he : e q = 0) :
    (Sch (q+1) l).coeff (e + Finsupp.single q M) = if l 0 = M then (Sch q (shS l)).coeff e else 0 := by
  have hterm : ∀ u, IsHS u l → (Sch q u * MvPolynomial.X q ^ (l.degree - u.degree)).coeff (e + Finsupp.single q M)
      = if l.degree - u.degree = M then (Sch q u).coeff e else 0 := by
    intro u hu
    rw [coeff_mulX]
    by_cases h1 : l.degree - u.degree = M
    · rw [h1, if_pos (by intro i; simp), if_pos rfl]; simp
    · rw [if_neg h1]
      split_ifs with h2
      · have h3 := h2 q
        simp [he] at h3
        by_contra h4
        have := Sch_vars q _ _ h4 q le_rfl
        simp [he] at this
        omega
      · rfl
  have hmem : shS l ∈ (Finset.Iic l).filter (fun u => IsHS u l) := by
    rw [Finset.mem_filter, Finset.mem_Iic]; exact ⟨fun i => hl i, hs_shS hl⟩
  have hd := deg_shS l
  rw [Sch, MvPolynomial.coeff_sum,
    Finset.sum_congr rfl (fun u hu => hterm u (Finset.mem_filter.1 hu).2)]
  rw [Finset.sum_eq_single_of_mem _ hmem]
  · have : l.degree - (shS l).degree = l 0 := by omega
    rw [this]
  · intro u hu hne
    rw [if_neg]
    intro h
    have hh := (Finset.mem_filter.1 hu).2
    rcases hs_exp hh M hM h with h1 | h1
    · exact hne h1.2
    · apply hne
      have h0 : l = 0 := by
        ext i; have := hl.anti (Nat.zero_le i); simp; omega
      ext i
      have := (hh i).1
      rw [shS_apply]
      rw [h0] at this ⊢
      simpa using this

lemma integ (q : ℕ) : ∀ (A : Finset (ℕ →₀ ℕ)) (c : (ℕ →₀ ℕ) → ℚ), (∀ l ∈ A, IsPt l ∧ l q = 0) →
    (∀ e, ∃ z : ℤ, (∑ l ∈ A, c l • Sch q l).coeff e = z) → ∀ l ∈ A, ∃ z : ℤ, c l = z := by
  classical
  induction q with
  | zero =>
    intro A c hA h l hl
    have h0 : ∀ l ∈ A, l = 0 := fun l hl => by
      ext i; have := (hA l hl).1.anti (Nat.zero_le i); have := (hA l hl).2; simp; omega
    have : A = {0} := by
      ext x; rw [Finset.mem_singleton]
      exact ⟨h0 x, fun hx => by rw [hx, ← h0 l hl]; exact hl⟩
    obtain ⟨z, hz⟩ := h 0
    rw [this] at hz
    refine ⟨z, ?_⟩
    rw [h0 l hl]
    simpa [Sch] using hz
  | succ q ih =>
    intro A c hA h
    by_contra hcon
    push Not at hcon
    set B := A.filter (fun l => ¬ ∃ z : ℤ, c l = z) with hB
    have hBne : B.Nonempty := by
      obtain ⟨l, hl, h1⟩ := hcon
      exact ⟨l, Finset.mem_filter.2 ⟨hl, fun ⟨z, hz⟩ => h1 z hz⟩⟩
    obtain ⟨ls, hls, hmax⟩ := Finset.exists_max_image B (fun l => l 0) hBne
    set M := ls 0 with hMd
    have hBA : ∀ l ∈ B, l ∈ A := fun l hl => (Finset.mem_filter.1 hl).1
    have hBint : ∀ e, ∃ z : ℤ, (∑ l ∈ B, c l • Sch (q+1) l).coeff e = z := by
      intro e
      obtain ⟨z, hz⟩ := h e
      have h2 : ∃ z : ℤ, (∑ l ∈ A.filter (fun l => ∃ z : ℤ, c l = z), c l • Sch (q+1) l).coeff e = z := by
        have : ∀ l, ∃ z : ℤ, (∃ z : ℤ, c l = z) → (c l • Sch (q+1) l).coeff e = z := by
          intro l
          by_cases h3 : ∃ z : ℤ, c l = z
          · obtain ⟨a, ha⟩ := h3
            obtain ⟨b, hb⟩ := coeff_int (q+1) l e
            exact ⟨a * b, fun _ => by rw [MvPolynomial.coeff_smul, ha, hb]; push_cast; rfl⟩
          · exact ⟨0, fun h => absurd h h3⟩
        choose f hf using this
        refine ⟨∑ l ∈ A.filter (fun l => ∃ z : ℤ, c l = z), f l, ?_⟩
        rw [MvPolynomial.coeff_sum]
        push_cast
        exact Finset.sum_congr rfl fun l hl => hf l (Finset.mem_filter.1 hl).2
      obtain ⟨z2, hz2⟩ := h2
      refine ⟨z - z2, ?_⟩
      rw [← Finset.sum_filter_add_sum_filter_not A (fun l => ∃ z : ℤ, c l = z), MvPolynomial.coeff_add, hz2] at hz
      push_cast
      rw [← hz]; ring
    set B' := B.filter (fun l => l 0 = M) with hB'
    have hinj : Set.InjOn shS (B' : Set (ℕ →₀ ℕ)) := by
      intro a ha b hb hab
      have a1 := (Finset.mem_filter.1 ha).2
      have b1 := (Finset.mem_filter.1 hb).2
      ext i
      cases i with
      | zero => rw [a1, b1]
      | succ i => exact DFunLike.congr_fun hab i
    have hinv := hinj.leftInvOn_invFunOn
    have := ih (B'.image shS) (fun u => c (Function.invFunOn shS (B' : Set (ℕ →₀ ℕ)) u)) (by
      intro u hu
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hu
      have := hA l (hBA l (Finset.mem_filter.1 hl).1)
      exact ⟨(hs_shS this.1).pt, this.2⟩) (by
      intro e
      rw [Finset.sum_image hinj]
      by_cases he : e q = 0
      · obtain ⟨z, hz⟩ := hBint (e + Finsupp.single q M)
        refine ⟨z, ?_⟩
        rw [← hz, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun l hl => ?_
        rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, coeff_top q l (hA l (hBA l hl)).1 M (hmax l hl) e he]
        split_ifs with h1
        · rw [hinv (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl, h1⟩))]
        · simp
      · refine ⟨0, ?_⟩
        rw [MvPolynomial.coeff_sum]
        push_cast
        refine Finset.sum_eq_zero fun l _ => ?_
        rw [MvPolynomial.coeff_smul]
        have : (Sch q (shS l)).coeff e = 0 := by
          by_contra h1
          exact he (Sch_vars q _ _ h1 q le_rfl)
        rw [this, smul_zero]) (shS ls) (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hls, rfl⟩))
    rw [hinv (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hls, rfl⟩))] at this
    exact (Finset.mem_filter.1 hls).2 this

lemma integrality (n : ℕ) (c : (ℕ →₀ ℕ) → ℚ)
    (h : ∀ e, ∃ z : ℤ, (∑ l ∈ Parts n, c l • Sch n l).coeff e = z) :
    ∀ l ∈ Parts n, ∃ z : ℤ, c l = z := by
  refine integ n (Parts n) c (fun l hl => ?_) h
  obtain ⟨h1, h2⟩ := mem_Parts.1 hl
  refine ⟨h1, ?_⟩
  by_contra h3
  have := h1.lt_degree h3
  omega

open Classical in
noncomputable def cellsF (l : ℕ →₀ ℕ) : Finset (ℕ × ℕ) :=
  l.support.biUnion fun r => (Finset.range (l r)).image fun c => (r, c)

lemma mem_cells {l : ℕ →₀ ℕ} {p : ℕ × ℕ} : p ∈ cellsF l ↔ p.2 < l p.1 := by
  classical
  obtain ⟨r, c⟩ := p
  unfold cellsF
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Finsupp.mem_support_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨a, h, b, h2, rfl, rfl⟩; exact h2
  · intro h; exact ⟨r, by omega, c, h, rfl, rfl⟩

lemma card_cells (l : ℕ →₀ ℕ) : (cellsF l).card = l.degree := by
  classical
  unfold cellsF
  rw [Finset.card_biUnion, Finsupp.degree_apply]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h), Finset.card_range]
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y, _, h⟩ := Finset.mem_image.1 h2
    exact hab (by simpa using (congrArg Prod.fst h).symm)

def SSP (l : ℕ →₀ ℕ) (f : ℕ × ℕ →₀ ℕ) : Prop :=
  (∀ r c c', c < c' → c' < l r → f (r,c) ≤ f (r,c')) ∧
  (∀ r r' c, r < r' → c < l r' → f (r,c) < f (r',c))

open Classical in
noncomputable def Fil (q : ℕ) (l : ℕ →₀ ℕ) : Finset (ℕ × ℕ →₀ ℕ) :=
  ((cellsF l).finsupp (fun _ => Finset.range q)).filter (SSP l)

lemma mem_Fil {q : ℕ} {l : ℕ →₀ ℕ} {f : ℕ × ℕ →₀ ℕ} : f ∈ Fil q l ↔
    (∀ r c, l r ≤ c → f (r,c) = 0) ∧ (∀ r c, c < l r → f (r,c) < q) ∧ SSP l f := by
  classical
  unfold Fil
  rw [Finset.mem_filter, Finset.mem_finsupp_iff, and_assoc]
  refine and_congr ?_ (and_congr ?_ Iff.rfl)
  · constructor
    · intro h r c hc
      by_contra h0
      have := mem_cells.1 (h (Finsupp.mem_support_iff.2 h0))
      simp only at this; omega
    · rintro h ⟨r, c⟩ hp
      rw [mem_cells]
      by_contra h0
      exact (Finsupp.mem_support_iff.1 hp) (h r c (by simpa using h0))
  · constructor
    · intro h r c hc
      exact Finset.mem_range.1 (h (r,c) (mem_cells.2 hc))
    · rintro h ⟨r, c⟩ hp
      exact Finset.mem_range.2 (h r c (mem_cells.1 hp))

lemma init_seg (S : Finset ℕ) (h : ∀ a b, a < b → b ∈ S → a ∈ S) (c : ℕ) : c ∈ S ↔ c < S.card := by
  constructor
  · intro hc
    have : Finset.range (c+1) ⊆ S := fun a ha => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 ha) with h1 | h1
      · exact h a c h1 hc
      · rw [h1]; exact hc
    have := Finset.card_le_card this
    rw [Finset.card_range] at this; omega
  · intro hc
    by_contra h0
    have : S ⊆ Finset.range c := fun a ha => by
      rw [Finset.mem_range]
      by_contra h1
      rcases Nat.lt_or_ge c a with h2 | h2
      · exact h0 (h c a h2 ha)
      · exact h0 ((by omega : a = c) ▸ ha)
    have := Finset.card_le_card this
    rw [Finset.card_range] at this; omega

open Classical in
noncomputable def Uf (q : ℕ) (l : ℕ →₀ ℕ) (f : ℕ × ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset l.support (fun r => ((Finset.range (l r)).filter (fun c => f (r,c) < q)).card)
    (fun r h => by
      rw [Finsupp.mem_support_iff]
      intro h0
      apply h
      simp [h0])

lemma Uf_spec {q : ℕ} {l : ℕ →₀ ℕ} {f : ℕ × ℕ →₀ ℕ} (hf : SSP l f) (r c : ℕ) :
    c < Uf q l f r ↔ (c < l r ∧ f (r,c) < q) := by
  classical
  unfold Uf
  rw [Finsupp.onFinset_apply, ← init_seg, Finset.mem_filter, Finset.mem_range]
  intro a b hab hb
  rw [Finset.mem_filter, Finset.mem_range] at hb ⊢
  exact ⟨by omega, (hf.1 r a b hab hb.1).trans_lt hb.2⟩

open Classical in
noncomputable def extF (q : ℕ) (l u : ℕ →₀ ℕ) (g : ℕ × ℕ →₀ ℕ) : ℕ × ℕ →₀ ℕ :=
  Finsupp.onFinset (cellsF l) (fun p => if p.2 < l p.1 then (if p.2 < u p.1 then g p else q) else 0)
    (fun p h => by
      rw [mem_cells]
      by_contra h0
      simp [h0] at h)

open Classical in
noncomputable def resF (u : ℕ →₀ ℕ) (f : ℕ × ℕ →₀ ℕ) : ℕ × ℕ →₀ ℕ :=
  Finsupp.onFinset (cellsF u) (fun p => if p.2 < u p.1 then f p else 0)
    (fun p h => by
      rw [mem_cells]
      by_contra h0
      simp [h0] at h)

lemma extF_apply (q : ℕ) (l u : ℕ →₀ ℕ) (g : ℕ × ℕ →₀ ℕ) (r c : ℕ) :
    extF q l u g (r,c) = if c < l r then (if c < u r then g (r,c) else q) else 0 := by
  simp [extF]

lemma resF_apply (u : ℕ →₀ ℕ) (g : ℕ × ℕ →₀ ℕ) (r c : ℕ) :
    resF u g (r,c) = if c < u r then g (r,c) else 0 := by
  simp [resF]

lemma extF_mem {q : ℕ} {l u : ℕ →₀ ℕ} {g : ℕ × ℕ →₀ ℕ} (h : IsHS u l) (hl : IsPt l)
    (hg : g ∈ Fil q u) : extF q l u g ∈ Fil (q+1) l := by
  rw [mem_Fil] at hg ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r c hc; rw [extF_apply, if_neg (by omega)]
  · intro r c hc; rw [extF_apply, if_pos hc]
    split_ifs with h5
    · have := h2 r c h5; omega
    · omega
  · intro r c c' hc hc'
    rw [extF_apply, extF_apply, if_pos hc', if_pos (by omega)]
    by_cases h5 : c' < u r
    · rw [if_pos h5, if_pos (by omega)]; exact h3 r c c' hc h5
    · rw [if_neg h5]
      split_ifs with h6
      · exact (h2 r c h6).le
      · exact le_rfl
  · intro r r' c hr hc
    have h7 : l r' ≤ l (r+1) := hl.anti hr
    have h8 := h r
    rw [extF_apply, extF_apply, if_pos hc, if_pos (by omega), if_pos (by omega)]
    split_ifs with h6
    · exact h4 r r' c hr h6
    · exact h2 r c (by omega)

lemma Uf_ext {q : ℕ} {l u : ℕ →₀ ℕ} {g : ℕ × ℕ →₀ ℕ} (h : IsHS u l) (hl : IsPt l)
    (hg : g ∈ Fil q u) : Uf q l (extF q l u g) = u := by
  have h1 := Uf_spec (q := q) (mem_Fil.1 (extF_mem h hl hg)).2.2
  have h2 := (mem_Fil.1 hg).2.1
  ext r
  apply eq_of_forall_lt_iff
  intro c
  rw [h1, extF_apply]
  have h3 := (h r).1
  constructor
  · rintro ⟨h4, h5⟩
    rw [if_pos h4] at h5
    by_contra h6
    rw [if_neg h6] at h5; omega
  · intro h4
    refine ⟨by omega, ?_⟩
    rw [if_pos (by omega), if_pos h4]; exact h2 r c h4

lemma Uf_hs {q : ℕ} {l : ℕ →₀ ℕ} {f : ℕ × ℕ →₀ ℕ} (hf : f ∈ Fil (q+1) l) (hl : IsPt l) : IsHS (Uf q l f) l := by
  obtain ⟨h1, h2, h3⟩ := mem_Fil.1 hf
  have hs := Uf_spec (q := q) h3
  intro r
  constructor
  · by_contra h
    have := ((hs r (l r)).1 (by omega)).1
    omega
  · by_contra h
    have h5 := h3.2 r (r+1) (Uf q l f r) (by omega) (by omega)
    have h6 := h2 (r+1) (Uf q l f r) (by omega)
    have h7 : ¬ (Uf q l f r < Uf q l f r) := lt_irrefl _
    rw [hs] at h7
    apply h7
    have := hl r
    exact ⟨by omega, by omega⟩

open Classical in
lemma Fil_sum (q : ℕ) : ∀ l : ℕ →₀ ℕ, IsPt l →
    ∑ f ∈ Fil q l, ∏ p ∈ cellsF l, (MvPolynomial.X (f p) : MvPolynomial ℕ ℚ) = Sch q l := by
  induction q with
  | zero =>
    intro l hl
    unfold Sch
    split_ifs with h
    · subst h
      have : Fil 0 0 = {0} := by
        ext f
        rw [mem_Fil, Finset.mem_singleton]
        constructor
        · rintro ⟨h1, _⟩; ext ⟨r, c⟩; exact h1 r c (by simp)
        · rintro rfl; exact ⟨by simp, by simp, by simp [SSP]⟩
      rw [this]
      simp [cellsF]
    · apply Finset.sum_eq_zero
      intro f hf
      exfalso
      apply h
      ext r
      by_contra h0
      have := (mem_Fil.1 hf).2.1 r 0 (Nat.pos_of_ne_zero h0)
      omega
  | succ q ih =>
    intro l hl
    rw [Sch]
    have e : ∀ u ∈ (Finset.Iic l).filter (fun u => IsHS u l),
        Sch q u * MvPolynomial.X q ^ (l.degree - u.degree) =
        ∑ g ∈ Fil q u, (∏ p ∈ cellsF u, (MvPolynomial.X (g p) : MvPolynomial ℕ ℚ)) *
          MvPolynomial.X q ^ (l.degree - u.degree) := by
      intro u hu
      rw [← ih u (Finset.mem_filter.1 hu).2.pt, Finset.sum_mul]
    rw [Finset.sum_congr rfl e, Finset.sum_sigma']
    refine Finset.sum_bij' (fun f _ => ⟨Uf q l f, resF (Uf q l f) f⟩) (fun x _ => extF q l x.1 x.2)
      ?_ ?_ ?_ ?_ ?_
    · intro f hf
      have h0 := Uf_hs hf hl
      obtain ⟨h1, h2, h3, h4⟩ := mem_Fil.1 hf
      have hs := Uf_spec (q := q) ⟨h3, h4⟩
      rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Iic, mem_Fil]
      refine ⟨⟨fun r => (h0 r).1, h0⟩, ?_, ?_, ?_, ?_⟩
      · intro r c hc
        simp only [resF_apply]; rw [if_neg (by simpa using hc)]
      · intro r c hc
        simp only at hc
        simp only [resF_apply]; rw [if_pos hc]; exact ((hs r c).1 hc).2
      · intro r c c' hc hc'
        simp only at hc'
        simp only [resF_apply]; rw [if_pos hc', if_pos (by omega)]
        exact h3 r c c' hc ((hs r c').1 hc').1
      · intro r r' c hr hc
        simp only at hc
        have h5 : Uf q l f r' ≤ Uf q l f r := h0.pt.anti hr.le
        simp only [resF_apply]; rw [if_pos hc, if_pos (by omega)]
        exact h4 r r' c hr ((hs r' c).1 hc).1
    · rintro ⟨u, g⟩ h
      rw [Finset.mem_sigma, Finset.mem_filter] at h
      exact extF_mem h.1.2 hl h.2
    · intro f hf
      obtain ⟨h1, h2, h3⟩ := mem_Fil.1 hf
      have hs := Uf_spec (q := q) h3
      ext ⟨r, c⟩
      rw [extF_apply, resF_apply]
      split_ifs with h5 h6
      · rfl
      · have := h2 r c h5
        rw [hs] at h6
        by_contra h7
        exact h6 ⟨h5, by omega⟩
      · exact (h1 r c (by omega)).symm
    · rintro ⟨u, g⟩ h
      rw [Finset.mem_sigma, Finset.mem_filter] at h
      have e1 := Uf_ext h.1.2 hl h.2
      simp only at e1 ⊢
      rw [e1]
      congr 1
      ext ⟨r, c⟩
      rw [resF_apply, extF_apply]
      have h3 := (h.1.2 r).1
      simp only at h3
      split_ifs with h5 h6
      · rfl
      · omega
      · exact ((mem_Fil.1 h.2).1 r c (by simpa using h5)).symm
    · intro f hf
      have h0 := Uf_hs hf hl
      obtain ⟨h1, h2, h3⟩ := mem_Fil.1 hf
      have hs := Uf_spec (q := q) h3
      have hsub : cellsF (Uf q l f) ⊆ cellsF l := fun p hp => by
        rw [mem_cells] at hp ⊢; have := (h0 p.1).1; omega
      rw [← Finset.prod_sdiff hsub, mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun p hp => ?_
        obtain ⟨r, c⟩ := p
        simp only [resF_apply]; rw [if_pos (mem_cells.1 hp)]
      · rw [Finset.prod_congr rfl (g := fun _ => MvPolynomial.X q), Finset.prod_const,
          Finset.card_sdiff_of_subset hsub, card_cells, card_cells]
        rintro ⟨r, c⟩ hp
        rw [Finset.mem_sdiff, mem_cells, mem_cells, hs] at hp
        have := h2 r c hp.1
        have : f (r,c) = q := by
          by_contra h7
          exact hp.2 ⟨hp.1, by simp only; omega⟩
        rw [this]

lemma part_pt {shape : List ℕ} {n : ℕ} (hs : IsPartition n shape) {l : ℕ →₀ ℕ}
    (hl : ∀ i, l i = shape.getD i 0) : IsPt l := by
  intro r
  rw [hl, hl]
  by_cases h : r + 1 < shape.length
  · have := List.pairwise_iff_getElem.1 hs.2.2 r (r+1) (by omega) h (by omega)
    simpa [List.getD, h, (by omega : r < shape.length)] using this
  · simp [List.getD, List.getElem?_eq_none (by omega : shape.length ≤ r + 1)]

lemma schur_eq (q : ℕ) (shape : List ℕ) (n : ℕ) (hs : IsPartition n shape) (l : ℕ →₀ ℕ)
    (hl : ∀ i, l i = shape.getD i 0) : emb q (schur shape q) = Sch q l := by
  classical
  rw [← Fil_sum q l (part_pt hs hl)]
  have hlen : ∀ r c, c < l r → r < shape.length := by
    intro r c h
    by_contra h0
    rw [hl, List.getD_eq_default _ _ (by omega)] at h
    omega
  have hget : ∀ r (h : r < shape.length), shape.get ⟨r, h⟩ = l r := by
    intro r h
    rw [hl]; simp [List.getD, h]
  have hlt : ∀ x : Cell shape, x.2.val < l x.1.val := fun x => by
    have h1 := x.2.2
    have h2 : shape.get x.1 = l x.1.val := hget x.1.val x.1.2
    omega
  let mk : ∀ p : ℕ × ℕ, p.2 < l p.1 → Cell shape := fun p h =>
    ⟨⟨p.1, hlen _ _ h⟩, ⟨p.2, by rw [hget]; exact h⟩⟩
  unfold schur
  rw [map_sum]
  refine Finset.sum_bij'
    (fun f _ => Finsupp.onFinset (cellsF l) (fun p => if h : p.2 < l p.1 then (f (mk p h)).val else 0)
      (fun p h => by
        rw [mem_cells]
        by_contra h0
        simp [h0] at h))
    (fun g hg x => ⟨g (x.1.val, x.2.val), (mem_Fil.1 hg).2.1 _ _ (hlt x)⟩) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    have h := (Finset.mem_filter.1 hf).2
    rw [mem_Fil]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r c hc
      simp [Finsupp.onFinset_apply, not_lt.2 hc]
    · intro r c hc
      simp [Finsupp.onFinset_apply, hc]
    · intro r c c' hc hc'
      have hc0 : c < l r := by omega
      simp only [Finsupp.onFinset_apply, hc', hc0, dif_pos]
      exact h.1 (mk (r,c) hc0) (mk (r,c') hc') rfl hc
    · intro r r' c hr hc
      have hc0 : c < l r := lt_of_lt_of_le hc ((part_pt hs hl).anti hr.le)
      simp only [Finsupp.onFinset_apply, hc, hc0, dif_pos]
      exact h.2 (mk (r,c) hc0) (mk (r',c) hc) rfl hr
  · intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := mem_Fil.1 hg
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · rintro ⟨a, b⟩ ⟨a', b'⟩ hxy hlt'
      simp only at hxy
      subst hxy
      exact h3 a b b' hlt' (hlt ⟨a, b'⟩)
    · rintro x y hxy hlt'
      show g (x.1.val, x.2.val) < g (y.1.val, y.2.val)
      rw [hxy]
      exact h4 _ _ _ hlt' (hlt y)
  · intro f hf
    funext x
    apply Fin.ext
    have := hlt x
    simp only [Finsupp.onFinset_apply, this, dif_pos]
    rfl
  · intro g hg
    ext ⟨r, c⟩
    simp only [Finsupp.onFinset_apply]
    split_ifs with h
    · rfl
    · exact ((mem_Fil.1 hg).1 r c (by simpa using h)).symm
  · intro f hf
    rw [map_prod]
    refine Finset.prod_bij' (fun x _ => (x.1.val, x.2.val)) (fun p hp => mk p (mem_cells.1 hp)) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_cells.2 (hlt x)
    · intro p _; exact Finset.mem_univ _
    · intro x _; rfl
    · intro p _; rfl
    · intro x _
      have := hlt x
      rw [emb_X]
      simp only [Finsupp.onFinset_apply, this, dif_pos]
      rfl

lemma toShape (n : ℕ) (l : ℕ →₀ ℕ) (hl : l ∈ Parts n) :
    ∃ s : List ℕ, IsPartition n s ∧ ∀ i, l i = s.getD i 0 := by
  obtain ⟨h1, h2⟩ := mem_Parts.1 hl
  have hex : ∃ k, l k = 0 := by
    by_contra hc
    push Not at hc
    exact lt_irrefl _ (h1.lt_degree (hc l.degree))
  have h0 := Nat.find_spec hex
  have hlt : ∀ i < Nat.find hex, l i ≠ 0 := fun i hi => Nat.find_min hex hi
  set k := Nat.find hex
  have hge : ∀ i, k ≤ i → l i = 0 := fun i hi => by
    have := h1.anti hi
    omega
  refine ⟨(List.range k).map l, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← h2, Finsupp.degree_apply]
    have : ((List.range k).map l).sum = ∑ i ∈ Finset.range k, l i := by
      rw [Finset.sum_range, ← List.sum_ofFn]
      congr 1
      apply List.ext_getElem <;> simp
    rw [this]
    symm
    apply Finset.sum_subset
    · intro i hi
      rw [Finset.mem_range]
      by_contra hc
      exact (Finsupp.mem_support_iff.1 hi) (hge i (by omega))
    · intro i _ hi
      simpa using hi
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact Nat.pos_of_ne_zero (hlt i (List.mem_range.1 hi))
  · rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp fun h => h1.anti h.le
  · intro i
    by_cases hi : i < k
    · simp [List.getD, hi]
    · simp [List.getD, hi, hge i (by omega)]

lemma Q_expand (m q : ℕ) (hm : 0 < m) (Q : ℕ → ℕ → MvPolynomial ℕ ℚ)
    (h0 : ∀ n, Q n 0 = WW m q n) (h1 : ∀ j, Q 0 (j+1) = 0)
    (h2 : ∀ n j : ℕ, ((j:ℚ)+1) • Q (n+1) (j+1) = DD (Q n j)) :
    ∀ j n, Q n j = ∑ l ∈ Parts n, Gc m n j l • Sch q l := by
  classical
  intro j
  induction j with
  | zero => intro n; rw [h0, rsk m q n hm]
  | succ j ih =>
    intro n
    cases n with
    | zero => rw [h1]; simp [Gc]
    | succ n =>
      have hj : ((j:ℚ)+1) ≠ 0 := by positivity
      apply smul_right_injective _ hj
      show ((j:ℚ)+1) • Q (n+1) (j+1) = ((j:ℚ)+1) • _
      rw [h2, ih n, map_sum, Finset.smul_sum]
      have e1 : ∀ l ∈ Parts n, DD (Gc m n j l • Sch q l) = ∑ r ∈ Finset.range (n+1),
          if IsPt (l + Finsupp.single r 1) then
            ((((l r : ℕ) : ℚ) - r) * Gc m n j l) •
              Sch q (l + Finsupp.single r 1) else 0 := by
        intro l hl
        rw [Derivation.map_smul, DD_Sch q n l hl, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs
        · rw [smul_smul]
          congr 1
          ring
        · simp
      rw [Finset.sum_congr rfl e1, box_reindex n (fun l r =>
            ((((l r : ℕ) : ℚ) - r) * Gc m n j l) •
              Sch q (l + Finsupp.single r 1))]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Gc, smul_smul, ← mul_assoc, mul_one_div_cancel hj, one_mul, Finset.sum_smul]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with h
      · rw [sub_add_box u r (by omega), sub_box_apply]
        simp only [if_true]
        rw [Nat.cast_sub (by omega)]
        simp
      · simp

end Prove2MeBigDescentSchurPositivity.Proof_all_avoidance_lengths

open Prove2MeBigDescentSchurPositivity.Proof_all_avoidance_lengths

theorem Prove2MeBigDescentSchurPositivity.all_avoidance_lengths (n m : ℕ) (hm : 0 < m) :
    ∃ shapes : Finset (List ℕ), (∀ shape ∈ shapes, IsPartition n shape) ∧
      ∃ c : List ℕ → ℕ, ∀ q : ℕ,
        enumerator n m q = ∑ shape ∈ shapes, MvPolynomial.C (c shape) * schur shape q := by
  classical
  have key : ∀ q, emb q (enumerator n m q) =
      ∑ l ∈ Parts n, (∑ j ∈ Finset.range (n+1), Gc m n j l) • Sch q l := by
    intro q
    obtain ⟨Q, hQ, h0, h1, h2⟩ := runs m q hm
    rw [hQ]
    simp_rw [Q_expand m q hm Q h0 h1 h2, Finset.sum_smul]
    exact Finset.sum_comm
  have hint : ∀ l ∈ Parts n, ∃ z : ℕ, (∑ j ∈ Finset.range (n+1), Gc m n j l) = z := by
    intro l hl
    obtain ⟨z, hz⟩ := integrality n (fun l => ∑ j ∈ Finset.range (n+1), Gc m n j l) (by
      intro e
      rw [← key n]
      by_cases he : ∃ d : Fin n →₀ ℕ, d.mapDomain Fin.val = e
      · obtain ⟨d, rfl⟩ := he
        refine ⟨((enumerator n m n).coeff d : ℕ), ?_⟩
        simp [emb, MvPolynomial.coeff_rename_mapDomain _ Fin.val_injective, MvPolynomial.coeff_map]
      · refine ⟨0, ?_⟩
        simp only [emb, RingHom.comp_apply]
        have := MvPolynomial.coeff_rename_eq_zero (Fin.val : Fin n → ℕ)
          (MvPolynomial.map (Nat.castRingHom ℚ) (enumerator n m n)) e
          (fun u hu => absurd ⟨u, hu⟩ he)
        simpa using this) l hl
    have hp := Gc_pos m n hm l hl
    have hz' : (∑ j ∈ Finset.range (n+1), Gc m n j l) = z := hz
    rw [hz'] at hp
    have : 0 ≤ z := by exact_mod_cast hp
    refine ⟨z.toNat, ?_⟩
    rw [hz']
    have h3 : ((z.toNat : ℤ) : ℚ) = (z:ℚ) := by rw [Int.toNat_of_nonneg this]
    exact_mod_cast h3.symm
  choose! c hc using hint
  choose! s hs1 hs2 using toShape n
  have hinj : Set.InjOn s (Parts n) := by
    intro a ha b hb hab
    ext i
    rw [hs2 a ha, hs2 b hb, hab]
  refine ⟨(Parts n).image s, ?_, fun sh => ∑ l ∈ Parts n, if s l = sh then c l else 0, ?_⟩
  · intro shape h
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 h
    exact hs1 l hl
  · intro q
    apply emb_injective q
    rw [key, map_sum, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [map_mul, emb_C, schur_eq q (s l) n (hs1 l hl) l (hs2 l hl), hc l hl, MvPolynomial.smul_eq_C_mul]
    congr 3
    symm
    show (∑ l' ∈ Parts n, if s l' = s l then c l' else 0) = c l
    rw [Finset.sum_eq_single l]
    · simp
    · intro b hb hbl
      rw [if_neg]
      exact fun h => hbl (hinj hb hl h)
    · exact fun h => absurd hl h
