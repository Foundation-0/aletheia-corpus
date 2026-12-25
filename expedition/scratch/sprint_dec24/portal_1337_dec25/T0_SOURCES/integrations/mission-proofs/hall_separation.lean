-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosHajnalVectorColoring.Proof_hall_separation.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosHajnalVectorColoring

open Prove2MeErdosHajnalVectorColoring

open scoped BigOperators

namespace Prove2MeErdosHajnalVectorColoring.Proof_hall_separation

abbrev HV {k : ℕ} (N : Fin k → ℕ) : Type := Σ i : Fin k, Fin (N i)
abbrev HY {k : ℕ} (N : Fin k → ℕ) : Type := (j : Fin k) → Fin (N j)

def HG {k : ℕ} {N : Fin k → ℕ} (F : HV N → HY N) : SimpleGraph (HV N) :=
  SimpleGraph.fromRel (fun u v => u.1 < v.1 ∧ (⟨v.1, F u v.1⟩ : HV N) = v)

lemma HG_adj {k : ℕ} {N : Fin k → ℕ} (F : HV N → HY N) (u v : HV N) :
    (HG F).Adj u v ↔ (u.1 < v.1 ∧ (⟨v.1, F u v.1⟩ : HV N) = v) ∨
      (v.1 < u.1 ∧ (⟨u.1, F v u.1⟩ : HV N) = u) := by
  unfold HG
  rw [SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with h | h <;> exact lt_irrefl _ h.1

def HSparse {k : ℕ} {N : Fin k → ℕ} (T : Fin k → ℕ) (F : HV N → HY N) : Prop :=
  ∀ S : Finset (HV N), S.Nonempty → (∀ x ∈ S, S.card ≤ T x.1) →
    2 * ∑ y ∈ S, (Finset.univ.filter (fun j => y.1 < j ∧ (⟨j, F y j⟩ : HV N) ∈ S)).card < 3 * S.card

lemma outs_card {k : ℕ} {N : Fin k → ℕ} (F : HV N → HY N) (S : Finset (HV N)) (y : HV N) :
    (S.filter (fun x => y.1 < x.1 ∧ (⟨x.1, F y x.1⟩ : HV N) = x)).card =
      (Finset.univ.filter (fun j => y.1 < j ∧ (⟨j, F y j⟩ : HV N) ∈ S)).card := by
  symm
  apply Finset.card_bij (fun j _ => (⟨j, F y j⟩ : HV N))
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.2.2, hj.2.1, rfl⟩
  · intro a _ b _ h
    exact congrArg Sigma.fst h
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨x.1, ?_, hx.2.2⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hx.2.1, by rw [hx.2.2]; exact hx.1⟩

lemma indep3 {k : ℕ} {N : Fin k → ℕ} (T : Fin k → ℕ) (F : HV N → HY N) (hF : HSparse T F) :
    ∀ n : ℕ, ∀ S : Finset (HV N), S.card = n → (∀ x ∈ S, S.card ≤ T x.1) →
      ∃ I ⊆ S, (∀ u ∈ I, ∀ v ∈ I, ¬ (HG F).Adj u v) ∧ S.card ≤ 3 * I.card := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hSn hS
  rcases S.eq_empty_or_nonempty with h0 | h0
  · exact ⟨∅, by simp, by simp, by simp [h0]⟩
  have h1 := hF S h0 hS
  set P : HV N → HV N → Prop := fun y x => y.1 < x.1 ∧ (⟨x.1, F y x.1⟩ : HV N) = x with hP
  have h2 : ∑ y ∈ S, (Finset.univ.filter (fun j => y.1 < j ∧ (⟨j, F y j⟩ : HV N) ∈ S)).card
      = ∑ y ∈ S, (S.filter (fun x => P y x)).card :=
    Finset.sum_congr rfl (fun y _ => (outs_card F S y).symm)
  have h3 : ∑ y ∈ S, (S.filter (fun x => P y x)).card = ∑ x ∈ S, (S.filter (fun y => P y x)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow P
  have h4 : ∑ x ∈ S, ((S.filter (fun y => P x y)).card + (S.filter (fun y => P y x)).card)
      < ∑ x ∈ S, 3 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← h3, ← h2]
    omega
  obtain ⟨x, hxS, hx⟩ := Finset.exists_lt_of_sum_lt h4
  set Nb := S.filter (fun y => P x y) ∪ S.filter (fun y => P y x) with hNb
  have hNbc : Nb.card ≤ 2 := (Finset.card_union_le _ _).trans (by omega)
  set S' := S \ insert x Nb with hS'
  have hc1 : (insert x Nb).card ≤ 3 := (Finset.card_insert_le _ _).trans (by omega)
  have hc2 : S.card ≤ S'.card + 3 := by
    have := Finset.le_card_sdiff (insert x Nb) S
    rw [← hS'] at this
    omega
  have hss : S' ⊆ S := Finset.sdiff_subset
  have hlt : S'.card < S.card := by
    apply Finset.card_lt_card
    refine ⟨hss, fun h => ?_⟩
    have := h hxS
    simp [hS'] at this
  obtain ⟨I, hI, hI1, hI2⟩ := ih S'.card (by omega) S' rfl
    (fun y hy => hlt.le.trans (hS y (hss hy)))
  have key : ∀ v ∈ I, ¬ (HG F).Adj x v := by
    intro v hv hadj
    have hv' := hI hv
    rw [hS', Finset.mem_sdiff] at hv'
    apply hv'.2
    rw [HG_adj] at hadj
    apply Finset.mem_insert_of_mem
    rw [hNb, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    rcases hadj with h | h
    · exact Or.inl ⟨hv'.1, h⟩
    · exact Or.inr ⟨hv'.1, h⟩
  have hxI : x ∉ I := by
    intro h
    have := hI h
    simp [hS'] at this
  refine ⟨insert x I, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact hxS
    · exact hss (hI hy)
  · intro u hu v hv
    rcases Finset.mem_insert.1 hu with hu' | hu' <;> rcases Finset.mem_insert.1 hv with hv' | hv'
    · rw [hu', hv']; exact (HG F).loopless.irrefl _
    · rw [hu']; exact key v hv'
    · rw [hv']; exact fun h => key u hu' h.symm
    · exact hI1 u hu' v hv'
  · rw [Finset.card_insert_of_notMem hxI]
    omega

lemma hall_det {k : ℕ} {N : Fin k → ℕ} (T : Fin k → ℕ) (F : HV N → HY N) (hF : HSparse T F)
    (δ ε : ℝ) (hδ : 4 ≤ (4 + ε) * (1 - δ)) (hε : 0 < ε)
    (hT : ∀ i, ((∑ j ∈ Finset.univ.filter (fun j => i < j), N j : ℕ) : ℝ) ≤ δ * T i) (hδ0 : 0 ≤ δ) :
    HallBound (HG F) (4 + ε) := by
  classical
  intro S hS
  by_cases hbad : ∃ i, T i < S.card
  swap
  · push Not at hbad
    obtain ⟨I, h1, h2, h3⟩ := indep3 T F hF _ S rfl (fun x _ => hbad x.1)
    refine ⟨I, h1, h2, ?_⟩
    have : (S.card : ℝ) ≤ 3 * I.card := by exact_mod_cast h3
    have h0 : (0:ℝ) ≤ I.card := by positivity
    nlinarith
  obtain ⟨i, hi, hmin⟩ : ∃ i, T i < S.card ∧ ∀ j < i, S.card ≤ T j := by
    have hne : (Finset.univ.filter (fun i => T i < S.card)).Nonempty := by
      obtain ⟨i, hi⟩ := hbad
      exact ⟨i, by simp [hi]⟩
    refine ⟨Finset.min' _ hne, ?_, ?_⟩
    · have := Finset.min'_mem _ hne
      exact (Finset.mem_filter.1 this).2
    · intro j hj
      by_contra h
      push Not at h
      exact absurd (Finset.min'_le _ j (by simp [h])) (not_le.2 hj)
  set A := S.filter (fun x => x.1 < i)
  set B := S.filter (fun x => x.1 = i)
  set C := S.filter (fun x => i < x.1)
  have hcard : S.card ≤ A.card + B.card + C.card := by
    have : S ⊆ A ∪ B ∪ C := by
      intro x hx
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter, hx, true_and]
      rcases lt_trichotomy x.1 i with h | h | h <;> simp [h]
    calc S.card ≤ _ := Finset.card_le_card this
      _ ≤ _ := (Finset.card_union_le _ _).trans (by gcongr; exact Finset.card_union_le _ _)
  have hC : C.card ≤ ∑ j ∈ Finset.univ.filter (fun j => i < j), N j := by
    have : C ⊆ (Finset.univ.filter (fun j => i < j)).sigma (fun j => (Finset.univ : Finset (Fin (N j)))) := by
      intro x hx
      simp only [C, Finset.mem_filter] at hx
      simp [hx.2]
    refine (Finset.card_le_card this).trans ?_
    rw [Finset.card_sigma]
    simp
  have hC' : (C.card : ℝ) ≤ δ * S.card := by
    calc (C.card : ℝ) ≤ _ := by exact_mod_cast hC
      _ ≤ δ * T i := hT i
      _ ≤ δ * S.card := by gcongr
  have hcard' : (S.card : ℝ) ≤ A.card + B.card + C.card := by exact_mod_cast hcard
  obtain ⟨I, h1, h2, h3⟩ := indep3 T F hF _ A rfl (fun x hx => by
    simp only [A, Finset.mem_filter] at hx
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (hmin _ hx.2))
  have h3' : (A.card : ℝ) ≤ 3 * I.card := by exact_mod_cast h3
  have hB : ∀ u ∈ B, ∀ v ∈ B, ¬ (HG F).Adj u v := by
    intro u hu v hv h
    simp only [B, Finset.mem_filter] at hu hv
    rw [HG_adj, hu.2, hv.2] at h
    rcases h with h | h <;> exact lt_irrefl _ h.1
  have hfin : ∀ J : ℝ, (A.card : ℝ) ≤ 3 * J → (B.card:ℝ) ≤ J → 0 ≤ J → (S.card : ℝ) ≤ (4+ε) * J := by
    intro J h5 h6 h7
    have h8 : (S.card : ℝ) * (1 - δ) ≤ 4 * J := by nlinarith
    have h9 : 0 < 1 - δ := by
      by_contra h
      push Not at h
      nlinarith
    have : (S.card : ℝ) * (1 - δ) ≤ ((4+ε) * J) * (1-δ) := by nlinarith
    exact le_of_mul_le_mul_right this h9
  rcases le_total (B.card) (I.card) with h | h
  · exact ⟨I, h1.trans (Finset.filter_subset _ _), h2, hfin _ h3' (by exact_mod_cast h) (by positivity)⟩
  · exact ⟨B, Finset.filter_subset _ _, hB, hfin _ (h3'.trans (by gcongr)) le_rfl (by positivity)⟩

lemma rad_moments : ∀ (d : ℕ) (z : Fin d → ℝ),
    (∑ g : Fin d → Bool, (∑ i, (if g i then (1:ℝ) else -1) * z i)^2 = 2^d * ∑ i, z i^2) ∧
    (∑ g : Fin d → Bool, (∑ i, (if g i then (1:ℝ) else -1) * z i)^4 ≤ 3 * 2^d * (∑ i, z i^2)^2) := by
  intro d
  induction d with
  | zero => intro z; simp
  | succ d ih =>
    intro z
    obtain ⟨h2, h4⟩ := ih (fun i => z i.succ)
    have hs : ∀ f : (Fin (d+1) → Bool) → ℝ, ∑ g, f g =
        ∑ g : Fin d → Bool, (f (Fin.cons true g) + f (Fin.cons false g)) := by
      intro f
      rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
        ← Finset.sum_add_distrib]
      rfl
    have hc : ∑ g : Fin d → Bool, (1:ℝ) = 2^d := by simp
    set X : (Fin d → Bool) → ℝ := fun g => ∑ i : Fin d, (if g i then (1:ℝ) else -1) * z i.succ with hX
    have hXt : ∀ g : Fin d → Bool, ∑ i, (if (Fin.cons true g : Fin (d+1) → Bool) i then (1:ℝ) else -1) * z i
        = z 0 + X g := by
      intro g
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, if_true, one_mul, hX]
    have hXf : ∀ g : Fin d → Bool, ∑ i, (if (Fin.cons false g : Fin (d+1) → Bool) i then (1:ℝ) else -1) * z i
        = - z 0 + X g := by
      intro g
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, hX]
      simp
    have hz2 : ∑ i, z i^2 = z 0^2 + ∑ i : Fin d, z i.succ ^ 2 := Fin.sum_univ_succ _
    rw [hs, hs, hz2]
    simp only [hXt, hXf]
    set a := ∑ i : Fin d, z i.succ ^ 2 with ha
    have ha0 : 0 ≤ a := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    change ∑ g, X g^2 = _ at h2
    change ∑ g, X g^4 ≤ _ at h4
    constructor
    · have : ∀ g : Fin d → Bool, ((z 0 + X g)^2 + (- z 0 + X g)^2) = 2 * z 0^2 * 1 + 2 * X g^2 := by
        intro g; ring
      rw [Finset.sum_congr rfl (fun g _ => this g), Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, hc, h2]
      ring
    · have : ∀ g : Fin d → Bool, ((z 0 + X g)^4 + (- z 0 + X g)^4) =
           2 * z 0^4 * 1 + 12 * z 0^2 * X g^2 + 2 * X g^4 := by
        intro g; ring
      rw [Finset.sum_congr rfl (fun g _ => this g), Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hc, h2]
      have hp : (0:ℝ) < 2^d := by positivity
      have h5 : 0 ≤ (2:ℝ)^d * z 0^4 := by positivity
      have e : (2:ℝ)^(d+1) = 2 * 2^d := by ring
      rw [e]
      nlinarith [h4, h5]

lemma rad_inner (d : ℕ) (z w : Fin d → ℝ) :
    ∑ g : Fin d → Bool, (∑ i, (if g i then (1:ℝ) else -1) * z i) * (∑ i, (if g i then (1:ℝ) else -1) * w i)
      = 2^d * ∑ i, z i * w i := by
  have h1 := (rad_moments d (fun i => z i + w i)).1
  have h2 := (rad_moments d (fun i => z i - w i)).1
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at h1 h2
  have h3 : ∀ x y : ℝ, x * y = ((x+y)^2 - (x-y)^2)/4 := by intro x y; ring
  rw [Finset.sum_congr rfl (fun g _ => h3 _ _), ← Finset.sum_div, Finset.sum_sub_distrib, h1, h2,
    ← mul_sub, ← Finset.sum_sub_distrib, mul_div_assoc, Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

def GB {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (C : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (z : ι → Ω → ℝ) (w : κ → Ω → ℝ), (∀ i, ∑ c, z i c^2 ≤ 1) →
    (∀ j, ∑ c, w j c^2 ≤ 1) → |∑ i, ∑ j, A i j * ∑ c, z i c * w j c| ≤ C

noncomputable def clip2 (x : ℝ) : ℝ := max (-2) (min x 2)

lemma clip2_abs (x : ℝ) : |clip2 x| ≤ 2 := by
  unfold clip2
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma clip2_sq (x : ℝ) : (clip2 x)^2 ≤ x^2 := by
  unfold clip2
  rcases le_total x 2 with h | h
  · rw [min_eq_left h]
    rcases le_total (-2) x with h' | h'
    · rw [max_eq_right h']
    · rw [max_eq_left h']; nlinarith
  · rw [min_eq_right h, max_eq_right (by norm_num)]; nlinarith

lemma clip2_tail (x : ℝ) : (4 * (x - clip2 x))^2 ≤ x^4 / 4 := by
  have key : ∀ y : ℝ, 2 ≤ y → (4*(y-2))^2 ≤ y^4/4 := by
    intro y hy
    have h1 : 0 ≤ 4*(y-2) := by linarith
    have h2 : 4*(y-2) ≤ y^2/2 := by nlinarith [sq_nonneg (y-4)]
    calc (4*(y-2))^2 ≤ (y^2/2)^2 := by gcongr
      _ = _ := by ring
  unfold clip2
  rcases le_total x 2 with h | h
  · rw [min_eq_left h]
    rcases le_total (-2) x with h' | h'
    · rw [max_eq_right h']; simp; positivity
    · rw [max_eq_left h']
      have := key (-x) (by linarith)
      nlinarith
  · rw [min_eq_right h, max_eq_right (by norm_num)]; exact key x h

lemma groth_step {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (τ C : ℝ)
    (h : ∀ (a : ι → ℝ) (b : κ → ℝ), (∀ i, |a i| ≤ 1) → (∀ j, |b j| ≤ 1) →
      |∑ i, ∑ j, A i j * (a i * b j)| ≤ τ) (hC : GB A C) : GB A (4 * τ + C / 2) := by
  classical
  have main : ∀ (d : ℕ) (z : ι → Fin d → ℝ) (w : κ → Fin d → ℝ), (∀ i, ∑ c, z i c^2 ≤ 1) →
    (∀ j, ∑ c, w j c^2 ≤ 1) → |∑ i, ∑ j, A i j * ∑ c, z i c * w j c| ≤ 4 * τ + C / 2 := by
    intro d z w hz hw
    set X : ι → (Fin d → Bool) → ℝ := fun i g => ∑ c, (if g c then (1:ℝ) else -1) * z i c with hX
    set Y : κ → (Fin d → Bool) → ℝ := fun i g => ∑ c, (if g c then (1:ℝ) else -1) * w i c with hY
    set ρ : ℝ := (Real.sqrt (2^d))⁻¹ with hρ
    have hρ2 : ρ^2 * 2^d = 1 := by
      rw [hρ, inv_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have hX2 : ∀ i, ∑ g, (X i g)^2 ≤ 2^d := by
      intro i; rw [(rad_moments d (z i)).1]
      have := hz i
      have hp : (0:ℝ) < 2^d := by positivity
      nlinarith
    have hY2 : ∀ i, ∑ g, (Y i g)^2 ≤ 2^d := by
      intro i; rw [(rad_moments d (w i)).1]
      have := hw i
      have hp : (0:ℝ) < 2^d := by positivity
      nlinarith
    have gen4 : ∀ v : Fin d → ℝ, ∑ c, v c^2 ≤ 1 →
        ∑ g : Fin d → Bool, (∑ c, (if g c then (1:ℝ) else -1) * v c)^4 ≤ 4 * 2^d := by
      intro v hv
      refine (rad_moments d v).2.trans ?_
      have h0 : 0 ≤ ∑ c, v c^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      have hp : (0:ℝ) < 2^d := by positivity
      have : (∑ c, v c^2)^2 ≤ 1 := by nlinarith
      nlinarith
    have nrm : ∀ f : (Fin d → Bool) → ℝ, ∑ g, (f g)^2 ≤ 2^d → ∑ g, (ρ * f g)^2 ≤ 1 := by
      intro f hf
      simp only [mul_pow]
      rw [← Finset.mul_sum, ← hρ2]
      gcongr
    have hcX : ∀ i, ∑ g, (clip2 (X i g))^2 ≤ 2^d := fun i =>
      (Finset.sum_le_sum (fun g _ => clip2_sq _)).trans (hX2 i)
    have htX : ∀ i, ∑ g, (4 * (X i g - clip2 (X i g)))^2 ≤ 2^d := fun i => by
      refine (Finset.sum_le_sum (fun g _ => clip2_tail _)).trans ?_
      rw [← Finset.sum_div]
      have := gen4 _ (hz i)
      simp only [hX]
      linarith
    have htY : ∀ i, ∑ g, (4 * (Y i g - clip2 (Y i g)))^2 ≤ 2^d := fun i => by
      refine (Finset.sum_le_sum (fun g _ => clip2_tail _)).trans ?_
      rw [← Finset.sum_div]
      have := gen4 _ (hw i)
      simp only [hY]
      linarith
    have b1 := hC (Fin d → Bool) (fun i g => ρ * X i g) (fun j g => ρ * (4 * (Y j g - clip2 (Y j g))))
      (fun i => nrm _ (hX2 i)) (fun j => nrm _ (htY j))
    have b2 := hC (Fin d → Bool) (fun i g => ρ * (4 * (X i g - clip2 (X i g)))) (fun j g => ρ * clip2 (Y j g))
      (fun i => nrm _ (htX i)) (fun j => nrm _ ((Finset.sum_le_sum (fun g _ => clip2_sq _)).trans (hY2 j)))
    have b3 : ∀ g, |∑ i, ∑ j, A i j * (clip2 (X i g) * clip2 (Y j g))| ≤ 4 * τ := by
      intro g
      have := h (fun i => clip2 (X i g) / 2) (fun j => clip2 (Y j g) / 2)
        (fun i => by rw [abs_div, abs_two]; linarith [clip2_abs (X i g)])
        (fun j => by rw [abs_div, abs_two]; linarith [clip2_abs (Y j g)])
      have e : ∑ i, ∑ j, A i j * (clip2 (X i g) * clip2 (Y j g)) =
          4 * ∑ i, ∑ j, A i j * (clip2 (X i g) / 2 * (clip2 (Y j g) / 2)) := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      rw [e, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)]
      linarith
    have b3' : |ρ^2 * ∑ g, ∑ i, ∑ j, A i j * (clip2 (X i g) * clip2 (Y j g))| ≤ 4 * τ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ρ)]
      have : |∑ g, ∑ i, ∑ j, A i j * (clip2 (X i g) * clip2 (Y j g))| ≤ 2^d * (4*τ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun g _ => b3 g)).trans ?_)
        simp
      calc _ ≤ ρ^2 * (2^d * (4*τ)) := by gcongr
        _ = _ := by rw [← mul_assoc, hρ2, one_mul]
    have b3e : ρ^2 * ∑ g, ∑ i, ∑ j, A i j * (clip2 (X i g) * clip2 (Y j g)) =
        ∑ i, ∑ j, A i j * ∑ g, ρ^2 * (clip2 (X i g) * clip2 (Y j g)) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun g _ => by ring)
    rw [b3e] at b3'
    have dec : ∑ i, ∑ j, A i j * ∑ c, z i c * w j c =
       ∑ i, ∑ j, A i j * ∑ g, ρ^2 * (clip2 (X i g) * clip2 (Y j g)) +
       (∑ i, ∑ j, A i j * ∑ g, (ρ * X i g) * (ρ * (4 * (Y j g - clip2 (Y j g))))) / 4 +
       (∑ i, ∑ j, A i j * ∑ g, (ρ * (4 * (X i g - clip2 (X i g)))) * (ρ * clip2 (Y j g))) / 4 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have e1 : ∑ c, z i c * w j c = ρ^2 * ∑ g, X i g * Y j g := by
        rw [rad_inner d (z i) (w j), ← mul_assoc, hρ2, one_mul]
      rw [e1, mul_div_assoc, mul_div_assoc, ← mul_add, ← mul_add, Finset.sum_div, Finset.sum_div,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun g _ => by ring)
    rw [dec]
    rw [abs_le] at *
    constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3'.1, b3'.2]
  intro Ω _ z w hz hw
  let e := Fintype.equivFin Ω
  have := main (Fintype.card Ω) (fun i c => z i (e.symm c)) (fun i c => w i (e.symm c))
    (fun i => by rw [e.symm.sum_comp (fun c => z i c^2)]; exact hz i)
    (fun i => by rw [e.symm.sum_comp (fun c => w i c^2)]; exact hw i)
  simpa only [fun i j => e.symm.sum_comp (fun c => z i c * w j c)] using this

lemma groth {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (τ : ℝ)
    (h : ∀ (a : ι → ℝ) (b : κ → ℝ), (∀ i, |a i| ≤ 1) → (∀ j, |b j| ≤ 1) →
      |∑ i, ∑ j, A i j * (a i * b j)| ≤ τ) : GB A (8 * τ) := by
  set C0 := ∑ i, ∑ j, |A i j| with hC0
  have base : GB A C0 := by
    intro Ω _ z w hz hw
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    rw [abs_mul]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (z i) (w j)
    have h2 : (∑ c, z i c * w j c)^2 ≤ 1 := h1.trans
      (mul_le_one₀ (hz i) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (hw j))
    have h3 : |∑ c, z i c * w j c| ≤ 1 := by
      rw [← sq_abs] at h2
      exact (sq_le_one_iff₀ (abs_nonneg _)).1 h2
    exact mul_le_of_le_one_right (abs_nonneg _) h3
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (h (fun _ => 0) (fun _ => 0) (by simp) (by simp))
  have it : ∀ n : ℕ, GB A (8 * τ + C0 * (1/2)^n) := by
    intro n
    induction n with
    | zero =>
      intro Ω _ z w hz hw
      refine (base Ω z w hz hw).trans ?_
      simp; linarith
    | succ n ih =>
      have := groth_step A τ _ h ih
      have e : 4 * τ + (8 * τ + C0 * (1/2)^n)/2 = 8 * τ + C0 * (1/2)^(n+1) := by rw [pow_succ]; ring
      rwa [e] at this
  intro Ω _ z w hz hw
  have lim : Filter.Tendsto (fun n : ℕ => 8 * τ + C0 * (1/2:ℝ)^n) Filter.atTop (nhds (8 * τ + C0 * 0)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C0).const_add _
  rw [mul_zero, add_zero] at lim
  exact ge_of_tendsto' lim (fun n => it n Ω z w hz hw)

lemma union_exists {X Y T : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] [Fintype T]
    (φ : T → X → Y → ℝ) (h0 : ∀ t x y, 0 ≤ φ t x y)
    (h : ∑ t, ∏ x, ((∑ y, φ t x y) / Fintype.card Y) < 1) :
    ∃ F : X → Y, ∀ t, ∏ x, φ t x (F x) < 1 := by
  by_contra hcon
  push Not at hcon
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ t, ∏ x, ((∑ y, φ t x y) / Fintype.card Y) =
      (∑ F : X → Y, ∏ x, φ t x (F x)) / (Fintype.card Y : ℝ)^(Fintype.card X) := by
    intro t
    rw [Finset.prod_div_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]
    simp
  rw [Finset.sum_congr rfl (fun t _ => h1 t), ← Finset.sum_div, div_lt_one (by positivity),
    Finset.sum_comm] at h
  have h2 : ∑ F : X → Y, (1:ℝ) ≤ ∑ F : X → Y, ∑ t, ∏ x, φ t x (F x) := by
    refine Finset.sum_le_sum (fun F _ => ?_)
    obtain ⟨t, ht⟩ := hcon F
    exact ht.trans (Finset.single_le_sum (f := fun t => ∏ x, φ t x (F x))
      (fun t _ => Finset.prod_nonneg (fun x _ => h0 t x _)) (Finset.mem_univ t))
  simp at h2
  linarith

lemma mgf_bd {Y : Type} [Fintype Y] [Nonempty Y] (h : Y → ℝ) (hm : ∑ y, h y = 0)
    (hb : ∀ y, |h y| ≤ 2) (l : ℝ) (hl0 : 0 ≤ l) (hl : l ≤ 1/2) :
    (∑ y, Real.exp (l * h y)) / Fintype.card Y ≤ Real.exp (4 * l^2) := by
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hY]
  have h1 : ∀ y, Real.exp (l * h y) ≤ (1 + 4 * l^2) + l * h y := by
    intro y
    have h2 : |l * h y| ≤ 2 * l := by
      rw [abs_mul, abs_of_nonneg hl0]; nlinarith [hb y]
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := l * h y) (by linarith)
    have h4 : (l * h y)^2 ≤ (2*l)^2 := by
      rw [← sq_abs]; gcongr
    have := (abs_le.1 h3).2
    nlinarith
  calc _ ≤ ∑ y, ((1 + 4 * l^2) + l * h y) := Finset.sum_le_sum (fun y _ => h1 y)
    _ = (1 + 4*l^2) * Fintype.card Y := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm]; simp; ring
    _ ≤ _ := by
      gcongr
      linarith [Real.add_one_le_exp (4*l^2)]

lemma signs_bil {ι κ : Type} [Fintype ι] [Fintype κ] (A : ι → κ → ℝ) (τ : ℝ)
    (h : ∀ (a : ι → Bool) (b : κ → Bool),
      ∑ i, ∑ j, A i j * ((if a i then (1:ℝ) else -1) * (if b j then (1:ℝ) else -1)) ≤ τ)
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, |a i| ≤ 1) (hb : ∀ j, |b j| ≤ 1) :
      |∑ i, ∑ j, A i j * (a i * b j)| ≤ τ := by
  classical
  have sg : ∀ x : ℝ, |x| = x * (if decide (0 ≤ x) then (1:ℝ) else -1) := by
    intro x
    by_cases hx : 0 ≤ x
    · simp [hx, abs_of_nonneg hx]
    · simp [hx, abs_of_neg (not_le.1 hx)]
  set s : ι → Bool := fun i => decide (0 ≤ ∑ j, A i j * b j) with hs
  set r : κ → Bool := fun j => decide (0 ≤ ∑ i, A i j * (if s i then (1:ℝ) else -1)) with hr
  calc |∑ i, ∑ j, A i j * (a i * b j)| = |∑ i, a i * ∑ j, A i j * b j| := by
        congr 1
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ ∑ i, |∑ j, A i j * b j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (ha i)
    _ = ∑ i, (∑ j, A i j * b j) * (if s i then (1:ℝ) else -1) :=
        Finset.sum_congr rfl (fun i _ => sg _)
    _ = ∑ j, b j * ∑ i, A i j * (if s i then (1:ℝ) else -1) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    _ ≤ ∑ j, |∑ i, A i j * (if s i then (1:ℝ) else -1)| := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        refine (le_abs_self _).trans ?_
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hb j)
    _ = ∑ j, (∑ i, A i j * (if s i then (1:ℝ) else -1)) * (if r j then (1:ℝ) else -1) :=
        Finset.sum_congr rfl (fun i _ => sg _)
    _ = ∑ i, ∑ j, A i j * ((if s i then (1:ℝ) else -1) * (if r j then (1:ℝ) else -1)) := by
        simp only [Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
    _ ≤ τ := h s r

lemma err_sum {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (f : X → ι) (g : X → κ) (n p : ℝ) (K : ι → κ → ℝ) :
    ∑ y, ∑ z, ((∑ x, if f x = y ∧ g x = z then (1:ℝ) else 0) / n - p) * K y z =
      (∑ x, K (f x) (g x)) / n - p * ∑ y, ∑ z, K y z := by
  have h1 : ∀ x, K (f x) (g x) = ∑ y, ∑ z, (if f x = y ∧ g x = z then (1:ℝ) else 0) * K y z := by
    intro x
    rw [Finset.sum_eq_single (f x), Finset.sum_eq_single (g x)]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
    · intro b _ hb; simp [hb.symm]
    · simp
  have h2 : ∑ x, K (f x) (g x) = ∑ y, ∑ z, (∑ x, if f x = y ∧ g x = z then (1:ℝ) else 0) * K y z := by
    rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.sum_mul]
  rw [h2, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  ring

lemma pair_vec {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
    (f : X → ι) (g : X → κ) (n n1 n2 τ : ℝ)
    (h : ∀ (a : ι → Bool) (b : κ → Bool),
      (∑ x, (if a (f x) then (1:ℝ) else -1) * (if b (g x) then (1:ℝ) else -1)) / n -
        (∑ y, (if a y then (1:ℝ) else -1)) / n1 * ((∑ z, (if b z then (1:ℝ) else -1)) / n2) ≤ τ)
    (d : ℕ) (z : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (hz : ∀ i, ∑ c, z i c^2 ≤ 1)
    (hw : ∀ i, ∑ c, w i c^2 ≤ 1) :
    |(∑ x, ∑ c, z (f x) c * w (g x) c) / n - ∑ c, ((∑ y, z y c) / n1) * ((∑ t, w t c) / n2)| ≤ 8 * τ := by
  classical
  set A : ι → κ → ℝ := fun y t => (∑ x, if f x = y ∧ g x = t then (1:ℝ) else 0) / n - 1/(n1*n2) with hA
  have h1 := groth A τ (signs_bil A τ (fun a b => by
    rw [err_sum f g n (1/(n1*n2)) (fun y t => (if a y then (1:ℝ) else -1) * (if b t then (1:ℝ) else -1))]
    refine le_trans (le_of_eq ?_) (h a b)
    congr 1
    rw [← Finset.sum_mul_sum]
    ring)) (Fin d) z w hz hw
  rw [err_sum f g n (1/(n1*n2)) (fun y t => ∑ c, z y c * w t c)] at h1
  convert h1 using 3
  have : ∑ y, ∑ t, ∑ c, z y c * w t c = ∑ c, (∑ y, z y c) * (∑ t, w t c) := by
    simp_rw [Finset.sum_mul_sum]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [Finset.sum_comm]
  rw [this, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ => by ring)

lemma sum_tri {k : ℕ} (f : Fin k → Fin k → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j + ∑ i, f i i := by
  have h1 : ∀ i j, f i j = (if i < j then f i j else 0) + (if j < i then f i j else 0) +
      (if i = j then f i j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have h2 : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, (if i < j then f i j else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    rw [hf]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => h1 i j))]
  simp only [Finset.sum_add_distrib]
  rw [h2]
  simp only [Finset.sum_filter, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  ring

lemma vec_layer {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype X] {k : ℕ}
    (J : Finset (Fin k)) (n η γ : ℝ) (hn : n = Fintype.card X) (hn0 : 0 < n) (hη : 3 * η * k ≤ 1) (hη0 : 0 ≤ η)
    (u : X → E) (Y : X → Fin k → E) (m : Fin k → E) (mi : E) (hmi : n • mi = ∑ x, u x)
    (hu : ∀ x, ‖u x‖ ≤ 1) (hY : ∀ x j, ‖Y x j‖ ≤ 1) (hm : ∀ j, ‖m j‖ ≤ 1)
    (h1 : ∀ j ∈ J, ∀ v : E, ‖v‖ ≤ 1 → |(∑ x, inner ℝ (Y x j) v) / n - inner ℝ (m j) v| ≤ η)
    (h2 : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → |(∑ x, inner ℝ (Y x j) (Y x l)) / n - inner ℝ (m j) (m l)| ≤ η)
    (hγ : ∀ x, ∀ j ∈ J, inner ℝ (u x) (Y x j) ≤ -γ) :
    γ * J.card + ∑ j ∈ J, inner ℝ mi (m j) ≤ Real.sqrt (5 * k) := by
  classical
  have hJk : (J.card : ℝ) ≤ k := by
    have := Finset.card_le_univ J
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hc : ∑ x : X, (1:ℝ) = n := by simp [hn]
  set Z : X → Fin k → E := fun x j => Y x j - m j with hZ
  have hZZ : ∀ j ∈ J, ∀ l ∈ J, ∑ x, inner ℝ (Z x j) (Z x l) ≤ n * ((if j = l then 4 else 0) + 3 * η) := by
    intro j hj l hl
    by_cases hjl : j = l
    · subst hjl
      have : ∀ x, inner ℝ (Z x j) (Z x j) ≤ 4 * (1:ℝ) := by
        intro x
        rw [real_inner_self_eq_norm_sq]
        have : ‖Z x j‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith [hY x j, hm j])
        nlinarith [norm_nonneg (Z x j)]
      calc _ ≤ ∑ x : X, 4 * (1:ℝ) := Finset.sum_le_sum (fun x _ => this x)
        _ = n * 4 := by rw [← Finset.mul_sum, hc]; ring
        _ ≤ _ := by simp; nlinarith
    · have e : ∑ x, inner ℝ (Z x j) (Z x l) = n * (((∑ x, inner ℝ (Y x j) (Y x l)) / n - inner ℝ (m j) (m l))
          - ((∑ x, inner ℝ (Y x j) (m l)) / n - inner ℝ (m j) (m l))
          - ((∑ x, inner ℝ (Y x l) (m j)) / n - inner ℝ (m l) (m j))) := by
        have : ∀ x, inner ℝ (Z x j) (Z x l) = inner ℝ (Y x j) (Y x l) - inner ℝ (Y x j) (m l)
            - inner ℝ (Y x l) (m j) + inner ℝ (m j) (m l) * (1:ℝ) := by
          intro x
          simp only [hZ, inner_sub_left, inner_sub_right]
          rw [real_inner_comm (m j) (Y x l)]
          ring
        rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib, ← Finset.mul_sum, hc, real_inner_comm (m j) (m l)]
        field_simp
        ring
      rw [e]
      have a1 := (abs_le.1 (h2 j hj l hl hjl)).2
      have a2 := (abs_le.1 (h1 j hj (m l) (hm l))).1
      have a3 := (abs_le.1 (h1 l hl (m j) (hm j))).1
      simp only [hjl, if_false]
      gcongr
      linarith
  have hsq : ∑ x, ‖∑ j ∈ J, Z x j‖^2 ≤ n * (5 * k) := by
    have e : ∀ x, ‖∑ j ∈ J, Z x j‖^2 = ∑ j ∈ J, ∑ l ∈ J, inner ℝ (Z x j) (Z x l) := by
      intro x
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      exact Finset.sum_congr rfl (fun j _ => inner_sum _ _ _)
    rw [Finset.sum_congr rfl (fun x _ => e x), Finset.sum_comm]
    calc _ ≤ ∑ j ∈ J, ∑ l ∈ J, n * ((if j = l then 4 else 0) + 3 * η) := by
          refine Finset.sum_le_sum (fun j hj => ?_)
          rw [Finset.sum_comm]
          exact Finset.sum_le_sum (fun l hl => hZZ j hj l hl)
      _ = n * (4 * J.card + J.card * (J.card * (3 * η))) := by
          simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_ite_eq,
            nsmul_eq_mul]
          congr 2
          · rw [Finset.sum_congr rfl (fun j hj => if_pos hj)]
            simp; ring
          · ring
      _ ≤ _ := by
          gcongr
          have h0 : (0:ℝ) ≤ J.card := by positivity
          have : J.card * (3 * η) ≤ (1:ℝ) := by nlinarith
          nlinarith
  have hs1 : ∑ x, ‖∑ j ∈ J, Z x j‖ ≤ n * Real.sqrt (5 * k) := by
    have cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset X)) (f := fun x => ‖∑ j ∈ J, Z x j‖)
    rw [Finset.card_univ, ← hn] at cs
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith
  have hlow : -(n * Real.sqrt (5 * k)) ≤ ∑ x, inner ℝ (u x) (∑ j ∈ J, Z x j) := by
    have : ∀ x, -‖∑ j ∈ J, Z x j‖ ≤ inner ℝ (u x) (∑ j ∈ J, Z x j) := by
      intro x
      have := (abs_le.1 (abs_real_inner_le_norm (u x) (∑ j ∈ J, Z x j))).1
      have h3 : ‖u x‖ * ‖∑ j ∈ J, Z x j‖ ≤ ‖∑ j ∈ J, Z x j‖ := mul_le_of_le_one_left (norm_nonneg _) (hu x)
      linarith
    have := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => this x)
    rw [Finset.sum_neg_distrib] at this
    linarith
  have hsplit : ∑ x, inner ℝ (u x) (∑ j ∈ J, Z x j) = ∑ x, ∑ j ∈ J, inner ℝ (u x) (Y x j)
      - n * ∑ j ∈ J, inner ℝ mi (m j) := by
    have e1 : n * ∑ j ∈ J, inner ℝ mi (m j) = ∑ x, ∑ j ∈ J, inner ℝ (u x) (m j) := by
      rw [← inner_sum, ← real_inner_smul_left, hmi, sum_inner]
      exact Finset.sum_congr rfl (fun x _ => inner_sum _ _ _)
    rw [e1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [inner_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => inner_sub_right _ _ _)
  have hup : ∑ x, ∑ j ∈ J, inner ℝ (u x) (Y x j) ≤ - (n * (γ * J.card)) := by
    calc _ ≤ ∑ x : X, ∑ j ∈ J, (-γ) := Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun j hj => hγ x j hj))
      _ = _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hn]; ring
  have : n * (γ * J.card + ∑ j ∈ J, inner ℝ mi (m j)) ≤ n * Real.sqrt (5 * k) := by
    rw [mul_add]; linarith
  exact le_of_mul_le_mul_left this hn0

def HGood {k : ℕ} {N : Fin k → ℕ} (τ : ℝ) (F : HV N → HY N) : Prop :=
  (∀ i j, i < j → ∀ a : Fin (N j) → Bool,
    (∑ x : Fin (N i), (if a (F ⟨i,x⟩ j) then (1:ℝ) else -1)) / N i
      - (∑ y, (if a y then (1:ℝ) else -1)) / N j ≤ τ) ∧
  (∀ i j l, i < j → i < l → j ≠ l → ∀ (a : Fin (N j) → Bool) (b : Fin (N l) → Bool),
    (∑ x : Fin (N i), (if a (F ⟨i,x⟩ j) then (1:ℝ) else -1) * (if b (F ⟨i,x⟩ l) then (1:ℝ) else -1)) / N i
      - (∑ y, (if a y then (1:ℝ) else -1)) / N j * ((∑ y, (if b y then (1:ℝ) else -1)) / N l) ≤ τ)

lemma vec_main {k : ℕ} {N : Fin k → ℕ} (hk : 0 < k) (hN : ∀ i, 0 < N i) (F : HV N → HY N) (τ : ℝ) (hτ0 : 0 ≤ τ)
    (hτ : 24 * τ * k ≤ 1) (hG : HGood τ F) (t : ℝ) (hv : VectorColor (HG F) t) :
    (1 / (t - 1)) * (k - 1) ≤ 2 * Real.sqrt (5 * k) + 1 := by
  classical
  obtain ⟨d, z, hz, hadj⟩ := hv
  set γ := 1 / (t-1) with hγ
  set u : HV N → EuclideanSpace ℝ (Fin d) := fun v => WithLp.toLp 2 (z v) with hu
  have hin : ∀ a b : EuclideanSpace ℝ (Fin d), inner ℝ a b = ∑ c, a c * b c := by
    intro a b
    simp [PiLp.inner_apply, mul_comm]
  have hnorm : ∀ a : EuclideanSpace ℝ (Fin d), ∑ c, a c^2 = ‖a‖^2 := by
    intro a
    rw [← real_inner_self_eq_norm_sq, hin]
    exact Finset.sum_congr rfl (fun c _ => by ring)
  have hu1 : ∀ v, ‖u v‖ ≤ 1 := by
    intro v
    have h1 := hnorm (u v)
    have h2 : ∑ c, (u v) c^2 = 1 := hz v
    rw [h2] at h1
    nlinarith [norm_nonneg (u v)]
  set m : Fin k → EuclideanSpace ℝ (Fin d) := fun j => (1 / (N j : ℝ)) • ∑ y : Fin (N j), u ⟨j, y⟩ with hm
  have hNr : ∀ i, (0:ℝ) < N i := fun i => by exact_mod_cast hN i
  have hmc : ∀ j c, m j c = (∑ y : Fin (N j), z ⟨j, y⟩ c) / N j := by
    intro j c
    simp only [hm, PiLp.smul_apply, smul_eq_mul]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    ring
  have hm1 : ∀ j, ‖m j‖ ≤ 1 := by
    intro j
    simp only [hm, norm_smul]
    have : ‖∑ y : Fin (N j), u ⟨j, y⟩‖ ≤ N j := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun y _ => hu1 _)).trans ?_)
      simp
    rw [Real.norm_of_nonneg (by positivity), one_div, inv_mul_le_iff₀ (hNr j)]
    linarith
  have layer : ∀ i, γ * (Finset.univ.filter (fun j => i < j)).card +
      ∑ j ∈ Finset.univ.filter (fun j => i < j), inner ℝ (m i) (m j) ≤ Real.sqrt (5 * k) := by
    intro i
    refine vec_layer (X := Fin (N i)) (Finset.univ.filter (fun j => i < j)) (N i) (8 * τ) γ (by simp) (hNr i)
      (by linarith) (by linarith) (fun x => u ⟨i, x⟩) (fun x j => u ⟨j, F ⟨i,x⟩ j⟩) m (m i) ?_
      (fun x => hu1 _) (fun x j => hu1 _) hm1 ?_ ?_ ?_
    · simp only [hm]
      rw [smul_smul, mul_one_div_cancel (hNr i).ne', one_smul]
    · intro j hj v hv
      have hj' := (Finset.mem_filter.1 hj).2
      have := pair_vec (X := Fin (N i)) (κ := Unit) (fun x => F ⟨i,x⟩ j) (fun _ => ()) (N i) (N j) 1 τ
        (by
          intro a b
          have h1 := hG.1 i j hj' a
          have h2 := hG.1 i j hj' (fun y => !(a y))
          have e : ∀ q : Bool, (if (!q) = true then (1:ℝ) else -1) = - (if q = true then (1:ℝ) else -1) := by
            intro q; cases q <;> simp
          simp only [e, Finset.sum_neg_distrib] at h2
          cases hb : b ()
          · simp [hb]
            simp only [neg_div] at h2 ⊢
            linarith
          · simp [hb]
            linarith) d (fun y => z ⟨j,y⟩) (fun _ => v)
        (fun y => (hz _).le) (fun _ => by rw [hnorm]; nlinarith [norm_nonneg v])
      simp only [hin, hmc]
      simpa using this
    · intro j hj l hl hjl
      have hj' := (Finset.mem_filter.1 hj).2
      have hl' := (Finset.mem_filter.1 hl).2
      have := pair_vec (X := Fin (N i)) (fun x => F ⟨i,x⟩ j) (fun x => F ⟨i,x⟩ l) (N i) (N j) (N l) τ
        (hG.2 i j l hj' hl' hjl) d (fun y => z ⟨j,y⟩) (fun y => z ⟨l,y⟩)
        (fun y => (hz _).le) (fun y => (hz _).le)
      simp only [hin, hmc]
      exact this
    · intro x j hj
      have hj' := (Finset.mem_filter.1 hj).2
      have h1 := hadj ⟨i,x⟩ ⟨j, F ⟨i,x⟩ j⟩ (by rw [HG_adj]; exact Or.inl ⟨hj', rfl⟩)
      rw [hin]
      rw [hγ, ← neg_div]
      exact h1
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => layer i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have t1 := sum_tri (k := k) (fun _ _ => (1:ℝ)) (fun _ _ => rfl)
  have t2 := sum_tri (fun i j => inner ℝ (m i) (m j)) (fun i j => real_inner_comm _ _)
  have t3 : ∑ i, ∑ j, inner ℝ (m i) (m j) = ‖∑ i, m i‖^2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl (fun j _ => (inner_sum _ _ _).symm)
  have t4 : ∑ i, inner ℝ (m i) (m i) ≤ (k:ℝ) := by
    calc _ ≤ ∑ i : Fin k, (1:ℝ) := Finset.sum_le_sum (fun i _ => by
          rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg (m i), hm1 i])
      _ = k := by simp
  have t5 := sq_nonneg ‖∑ i, m i‖
  simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one] at t1 hs
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  set W := ∑ i : Fin k, ((Finset.univ.filter (fun j => i < j)).card : ℝ) with hW
  have hW2 : 2 * W = k * (k - 1) := by linarith
  have : k * (γ * (k-1)) ≤ k * (2 * Real.sqrt (5 * k) + 1) := by
    have : k * (γ * (k-1)) = 2 * (γ * W) := by rw [show 2 * (γ * W) = γ * (2 * W) by ring, hW2]; ring
    rw [this]
    linarith
  exact le_of_mul_le_mul_left this hk'

lemma avg_prod {k : ℕ} {N : Fin k → ℕ} (g : (j : Fin k) → Fin (N j) → ℝ) :
    (∑ y : HY N, ∏ j, g j (y j)) / Fintype.card (HY N) = ∏ j, ((∑ z, g j z) / N j) := by
  rw [Finset.prod_div_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp [HY]

lemma avg_one {k : ℕ} {N : Fin k → ℕ} (hN : ∀ i, 0 < N i) (j : Fin k) (a : Fin (N j) → ℝ) :
    (∑ y : HY N, a (y j)) / Fintype.card (HY N) = (∑ z, a z) / N j := by
  classical
  have hNr : ∀ i, (N i : ℝ) ≠ 0 := fun i => by exact_mod_cast (hN i).ne'
  have h := avg_prod (N := N) (fun i z => if h : i = j then a (h ▸ z) else 1)
  rw [Finset.prod_eq_single j (by intro b _ hb; simp [hb, hNr b]) (by simp)] at h
  have e : ∀ y : HY N, ∏ i, (if h : i = j then a (h ▸ y i) else 1) = a (y j) := by
    intro y
    rw [Finset.prod_eq_single j (by intro b _ hb; simp [hb]) (by simp)]
    simp
  simpa [e] using h

lemma avg_two {k : ℕ} {N : Fin k → ℕ} (hN : ∀ i, 0 < N i) (j l : Fin k) (hjl : j ≠ l)
    (a : Fin (N j) → ℝ) (b : Fin (N l) → ℝ) :
    (∑ y : HY N, a (y j) * b (y l)) / Fintype.card (HY N) = (∑ z, a z) / N j * ((∑ z, b z) / N l) := by
  classical
  have hNr : ∀ i, (N i : ℝ) ≠ 0 := fun i => by exact_mod_cast (hN i).ne'
  have h := avg_prod (N := N) (fun i z => if h : i = j then a (h ▸ z) else if h : i = l then b (h ▸ z) else 1)
  rw [Finset.prod_eq_mul j l hjl (by intro c _ hc; simp [hc.1, hc.2, hNr c]) (by simp) (by simp)] at h
  have e : ∀ y : HY N, ∏ i, (if h : i = j then a (h ▸ y i) else if h : i = l then b (h ▸ y i) else 1)
      = a (y j) * b (y l) := by
    intro y
    rw [Finset.prod_eq_mul j l hjl (by intro c _ hc; simp [hc.1, hc.2]) (by simp) (by simp)]
    simp [hjl.symm]
  simpa [e, hjl.symm] using h

lemma sign_test {k : ℕ} {N : Fin k → ℕ} (hN : ∀ i, 0 < N i) (i : Fin k) (τ : ℝ) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1)
    (h : HY N → ℝ) (μ : ℝ) (hμ : (∑ y, h y) / Fintype.card (HY N) = μ) (hb : ∀ y, |h y| ≤ 1) :
    ∃ φ : HV N → HY N → ℝ, (∀ x y, 0 ≤ φ x y) ∧
      (∏ x, ((∑ y, φ x y) / Fintype.card (HY N)) ≤ Real.exp (-(τ^2 * N i / 16))) ∧
      ∀ F : HV N → HY N, ∏ x, φ x (F x) < 1 → (∑ x : Fin (N i), h (F ⟨i,x⟩)) / N i - μ ≤ τ := by
  classical
  have : ∀ j, Nonempty (Fin (N j)) := fun j => ⟨⟨0, hN j⟩⟩
  have hY : (0:ℝ) < Fintype.card (HY N) := by exact_mod_cast Fintype.card_pos
  have hcY : ∀ c : ℝ, ∑ y : HY N, c = Fintype.card (HY N) * c := by
    intro c; rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hNr : (0:ℝ) < N i := by exact_mod_cast hN i
  have hμ1 : |μ| ≤ 1 := by
    rw [← hμ, abs_div, abs_of_pos hY, div_le_one hY]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun y _ => hb y)).trans ?_)
    rw [hcY, mul_one]
  have hμ2 : ∑ y, h y = Fintype.card (HY N) * μ := by
    rw [← hμ]; field_simp
  set l := τ / 8 with hl
  refine ⟨fun x y => if x.1 = i then Real.exp (l * (h y - μ)) * Real.exp (-(l * τ)) else 1, ?_, ?_, ?_⟩
  · intro x y; dsimp only; split_ifs <;> positivity
  · have h1 : ∀ x : HV N, (∑ y : HY N, (if x.1 = i then Real.exp (l * (h y - μ)) * Real.exp (-(l * τ)) else 1))
        / Fintype.card (HY N) ≤ if x.1 = i then Real.exp (-(τ^2/16)) else 1 := by
      intro x
      split_ifs with hx
      · rw [← Finset.sum_mul, mul_div_right_comm]
        have := mgf_bd (fun y => h y - μ) (by
            rw [Finset.sum_sub_distrib, hcY, hμ2, sub_self]) (fun y => by
            have := abs_sub (h y) μ
            linarith [hb y]) l (by positivity) (by rw [hl]; linarith)
        calc _ ≤ Real.exp (4 * l^2) * Real.exp (-(l*τ)) := by gcongr
          _ = _ := by rw [← Real.exp_add]; congr 1; rw [hl]; ring
      · rw [hcY, mul_one, div_self hY.ne']
    refine (Finset.prod_le_prod (fun x _ => ?_) (fun x _ => h1 x)).trans (le_of_eq ?_)
    · apply div_nonneg _ hY.le
      apply Finset.sum_nonneg
      intro y _; split_ifs <;> positivity
    · rw [Fintype.prod_sigma, Finset.prod_eq_single i (by intro b _ hb; simp [hb]) (by simp)]
      simp only [if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← Real.exp_nat_mul]; congr 1; ring
  · intro F hF
    rw [Fintype.prod_sigma, Finset.prod_eq_single i (by intro b _ hb; simp [hb]) (by simp)] at hF
    simp only [if_true] at hF
    rw [Finset.prod_congr rfl (fun x _ => (Real.exp_add _ _).symm), ← Real.exp_sum, Real.exp_lt_one_iff] at hF
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib] at hF
    simp at hF
    have hl0 : 0 < l := by
      rcases hτ0.eq_or_lt with h0 | h0
      · exfalso; rw [hl, ← h0] at hF; simp at hF
      · positivity
    rw [sub_le_iff_le_add, div_le_iff₀ hNr]
    have : l * ((∑ x : Fin (N i), h (F ⟨i,x⟩)) - N i * μ - N i * τ) < l * 0 := by linarith
    have := lt_of_mul_lt_mul_left this hl0.le
    linarith

lemma hall_test {k : ℕ} {N : Fin k → ℕ} (hN : ∀ i, 0 < N i) (S : Finset (HV N)) (hS0 : S.Nonempty)
    (i : Fin k) (hi : ∀ x ∈ S, x.1 ≤ i) (hmono : ∀ j, j ≤ i → N i ≤ N j) (hS : S.card ≤ N i) :
    ∃ φ : HV N → HY N → ℝ, (∀ x y, 0 ≤ φ x y) ∧
      (∏ x, ((∑ y, φ x y) / Fintype.card (HY N)) ≤ (2^k * ((Real.sqrt (N i / S.card))⁻¹)^3)^S.card) ∧
      ∀ F : HV N → HY N, ∏ x, φ x (F x) < 1 →
       2 * ∑ y ∈ S, (Finset.univ.filter (fun j => y.1 < j ∧ (⟨j, F y j⟩ : HV N) ∈ S)).card < 3 * S.card := by
  classical
  have : ∀ j, Nonempty (Fin (N j)) := fun j => ⟨⟨0, hN j⟩⟩
  have hY : (0:ℝ) < Fintype.card (HY N) := by exact_mod_cast Fintype.card_pos
  have hs : (0:ℝ) < S.card := by exact_mod_cast hS0.card_pos
  have hSr : (S.card:ℝ) ≤ N i := by exact_mod_cast hS
  set r := Real.sqrt (N i / S.card) with hr
  have hr2 : r^2 * S.card = N i := by
    rw [hr, Real.sq_sqrt (by positivity)]; field_simp
  have hr1 : 1 ≤ r := by
    rw [hr, Real.one_le_sqrt, one_le_div hs]; exact hSr
  have hr0 : 0 < r := by linarith
  refine ⟨fun x y => if x ∈ S then (∏ j, (if x.1 < j ∧ (⟨j, y j⟩ : HV N) ∈ S then r^2 else 1)) * (r⁻¹)^3 else 1,
    ?_, ?_, ?_⟩
  · intro x y; dsimp only
    split_ifs
    · apply mul_nonneg _ (by positivity)
      apply Finset.prod_nonneg
      intro j _; split_ifs <;> positivity
    · positivity
  · have h1 : ∀ x : HV N, (∑ y : HY N, (if x ∈ S then (∏ j, (if x.1 < j ∧ (⟨j, y j⟩ : HV N) ∈ S then r^2 else 1)) * (r⁻¹)^3 else 1))
        / Fintype.card (HY N) ≤ if x ∈ S then 2^k * (r⁻¹)^3 else 1 := by
      intro x
      by_cases hx : x ∈ S
      · simp only [hx, if_true]
        rw [← Finset.sum_mul, mul_div_right_comm,
          avg_prod (N := N) (fun j z => if x.1 < j ∧ (⟨j, z⟩ : HV N) ∈ S then r^2 else 1)]
        gcongr
        calc _ ≤ ∏ j : Fin k, (2:ℝ) := by
              refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => ?_)
              · apply div_nonneg _ (by positivity)
                apply Finset.sum_nonneg
                intro y _; split_ifs <;> positivity
              · have hNj : (0:ℝ) < N j := by exact_mod_cast hN j
                rw [div_le_iff₀ hNj]
                have e1 : ∑ z : Fin (N j), (if x.1 < j ∧ (⟨j, z⟩ : HV N) ∈ S then r^2 else 1) ≤
                    ∑ z : Fin (N j), (1 + if (⟨j, z⟩ : HV N) ∈ S then r^2 else 0) := by
                  refine Finset.sum_le_sum (fun z _ => ?_)
                  by_cases h1 : (⟨j, z⟩ : HV N) ∈ S <;> by_cases h2 : x.1 < j <;> simp [h1, h2]
                  positivity
                refine e1.trans ?_
                rw [Finset.sum_add_distrib, ← Finset.sum_filter]
                simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one]
                set Q := Finset.univ.filter (fun z : Fin (N j) => (⟨j, z⟩ : HV N) ∈ S) with hQ
                have hQS : Q.card ≤ S.card := by
                  apply Finset.card_le_card_of_injOn (fun z => (⟨j, z⟩ : HV N))
                  · intro z hz
                    exact (Finset.mem_filter.1 hz).2
                  · intro a _ b _ hab
                    simpa using hab
                have : (Q.card : ℝ) * r^2 ≤ N j := by
                  rcases Q.eq_empty_or_nonempty with h | ⟨z, hz⟩
                  · rw [h]; simp
                  · have hj : j ≤ i := hi _ (Finset.mem_filter.1 hz).2
                    have h5 : (N i : ℝ) ≤ N j := by exact_mod_cast hmono j hj
                    have h6 : (Q.card : ℝ) ≤ S.card := by exact_mod_cast hQS
                    nlinarith [sq_nonneg r]
                linarith
          _ = 2^k := by simp
      · simp only [hx, if_false]
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_one, div_self hY.ne']
    refine (Finset.prod_le_prod (fun x _ => ?_) (fun x _ => h1 x)).trans (le_of_eq ?_)
    · apply div_nonneg _ hY.le
      apply Finset.sum_nonneg
      intro y _; split_ifs
      · apply mul_nonneg _ (by positivity)
        apply Finset.prod_nonneg
        intro j _; split_ifs <;> positivity
      · positivity
    · rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  · intro F hF
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib, Finset.prod_const] at hF
    have e : ∏ x ∈ S, ∏ j, (if x.1 < j ∧ (⟨j, F x j⟩ : HV N) ∈ S then r^2 else 1) =
        r^(2 * ∑ y ∈ S, (Finset.univ.filter (fun j => y.1 < j ∧ (⟨j, F y j⟩ : HV N) ∈ S)).card) := by
      rw [pow_mul, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl (fun x _ => ?_)
      rw [← Finset.prod_filter, Finset.prod_const]
    rw [e, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_lt_one (by positivity)] at hF
    by_contra hcon
    exact absurd (pow_le_pow_right₀ hr1 (not_lt.1 hcon)) (not_le.2 hF)

lemma exists_F {k : ℕ} {N T : Fin k → ℕ} (hk : 0 < k) (hN : ∀ i, 0 < N i) (hmono : ∀ i j, j ≤ i → N i ≤ N j)
    (hTN : ∀ i, T i ≤ N i) (τ β : ℝ) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1) (hβ0 : 0 ≤ β)
    (hsg : ∀ i j l, i < j → i < l → (2:ℝ)^(N j) * 2^(N l) * Real.exp (-(τ^2 * N i / 16)) ≤ β)
    (hβ : ((k:ℝ)^2 + k^3) * β ≤ 1/2)
    (hH : ∀ i, ∀ s, 1 ≤ s → s ≤ T i → (Nat.choose (∑ i, N i) s : ℝ) *
      (2^k * ((Real.sqrt (N i / s))⁻¹)^3)^s ≤ (1/(8*k))^s) :
    ∃ F : HV N → HY N, HSparse T F ∧ HGood τ F := by
  classical
  have : ∀ j, Nonempty (Fin (N j)) := fun j => ⟨⟨0, hN j⟩⟩
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hX : Nonempty (HV N) := ⟨⟨⟨0, hk⟩, ⟨0, hN _⟩⟩⟩
  have hsa : ∀ q : Bool, |(if q = true then (1:ℝ) else -1)| ≤ 1 := by intro q; cases q <;> simp
  have zero : ∀ B : ℝ, 0 ≤ B → ∃ φ : HV N → HY N → ℝ, (∀ x y, 0 ≤ φ x y) ∧
      (∏ x, ((∑ y, φ x y) / Fintype.card (HY N)) ≤ B) := by
    intro B hB
    refine ⟨fun _ _ => 0, by simp, ?_⟩
    rw [Finset.prod_eq_zero (Finset.mem_univ hX.some) (by simp)]
    exact hB
  have T1 : ∀ t : (Σ (_ : Fin k) (j : Fin k), (Fin (N j) → Bool)), ∃ φ : HV N → HY N → ℝ, (∀ x y, 0 ≤ φ x y) ∧
      (∏ x, ((∑ y, φ x y) / Fintype.card (HY N)) ≤ β / 2^(N t.2.1)) ∧ (t.1 < t.2.1 → ∀ F : HV N → HY N, ∏ x, φ x (F x) < 1 →
        (∑ x : Fin (N t.1), (if t.2.2 (F ⟨t.1,x⟩ t.2.1) then (1:ℝ) else -1)) / N t.1
        - (∑ y, (if t.2.2 y then (1:ℝ) else -1)) / N t.2.1 ≤ τ) := by
    rintro ⟨i, j, a⟩
    by_cases hij : i < j
    · obtain ⟨φ, h1, h2, h3⟩ := sign_test hN i τ hτ0 hτ (fun y => if a (y j) then (1:ℝ) else -1) _
        (avg_one hN j (fun z => if a z then (1:ℝ) else -1)) (fun y => hsa _)
      refine ⟨φ, h1, h2.trans ?_, fun _ F hF => h3 F hF⟩
      rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ (hsg i j j hij hij)
      have : (1:ℝ) ≤ 2^(N j) := one_le_pow₀ (by norm_num)
      have h4 := Real.exp_pos (-(τ^2 * N i / 16))
      have h5 : (2:ℝ)^(N j) ≤ 2^(N j) * 2^(N j) := by nlinarith
      dsimp only
      nlinarith
    · obtain ⟨φ, h1, h2⟩ := zero (β / 2^(N j)) (by positivity)
      exact ⟨φ, h1, h2, fun h => absurd h hij⟩
  have T2 : ∀ t : (Σ (_ : Fin k) (j : Fin k) (l : Fin k), (Fin (N j) → Bool) × (Fin (N l) → Bool)),
      ∃ φ : HV N → HY N → ℝ, (∀ x y, 0 ≤ φ x y) ∧
      (∏ x, ((∑ y, φ x y) / Fintype.card (HY N)) ≤ β / (2^(N t.2.1) * 2^(N t.2.2.1))) ∧
      ((t.1 < t.2.1 ∧ t.1 < t.2.2.1 ∧ t.2.1 ≠ t.2.2.1) → ∀ F : HV N → HY N, ∏ x, φ x (F x) < 1 →
        (∑ x : Fin (N t.1), (if t.2.2.2.1 (F ⟨t.1,x⟩ t.2.1) then (1:ℝ) else -1) *
          (if t.2.2.2.2 (F ⟨t.1,x⟩ t.2.2.1) then (1:ℝ) else -1)) / N t.1
        - (∑ y, (if t.2.2.2.1 y then (1:ℝ) else -1)) / N t.2.1 *
          ((∑ y, (if t.2.2.2.2 y then (1:ℝ) else -1)) / N t.2.2.1) ≤ τ) := by
    rintro ⟨i, j, l, a, b⟩
    by_cases hij : i < j ∧ i < l ∧ j ≠ l
    · obtain ⟨φ, h1, h2, h3⟩ := sign_test hN i τ hτ0 hτ
        (fun y => (if a (y j) then (1:ℝ) else -1) * (if b (y l) then (1:ℝ) else -1)) _
        (avg_two hN j l hij.2.2 (fun z => if a z then (1:ℝ) else -1) (fun z => if b z then (1:ℝ) else -1))
        (fun y => by rw [abs_mul]; exact mul_le_one₀ (hsa _) (abs_nonneg _) (hsa _))
      refine ⟨φ, h1, h2.trans ?_, fun _ F hF => h3 F hF⟩
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (hsg i j l hij.1 hij.2.1)
      ring
    · obtain ⟨φ, h1, h2⟩ := zero (β / (2^(N j) * 2^(N l))) (by positivity)
      exact ⟨φ, h1, h2, fun h => absurd h hij⟩
  set b : Fin k → ℕ → ℝ := fun i s => if 1 ≤ s ∧ s ≤ T i then (2^k * ((Real.sqrt (N i / s))⁻¹)^3)^s else 0 with hb
  have hb0 : ∀ i s, 0 ≤ b i s := by
    intro i s; simp only [hb]; split_ifs <;> positivity
  have T3 : ∀ S : Finset (HV N), ∃ φ : HV N → HY N → ℝ, (∀ x y, 0 ≤ φ x y) ∧
      (∏ x, ((∑ y, φ x y) / Fintype.card (HY N)) ≤ ∑ i, b i S.card) ∧
      ((S.Nonempty ∧ ∀ x ∈ S, S.card ≤ T x.1) → ∀ F : HV N → HY N, ∏ x, φ x (F x) < 1 →
      2 * ∑ y ∈ S, (Finset.univ.filter (fun j => y.1 < j ∧ (⟨j, F y j⟩ : HV N) ∈ S)).card < 3 * S.card) := by
    intro S
    by_cases hS : S.Nonempty ∧ ∀ x ∈ S, S.card ≤ T x.1
    · obtain ⟨x, hxS, hx⟩ := Finset.exists_max_image S (fun x => x.1) hS.1
      obtain ⟨φ, h1, h2, h3⟩ := hall_test hN S hS.1 x.1 hx (fun j hj => hmono _ _ hj) ((hS.2 x hxS).trans (hTN _))
      refine ⟨φ, h1, h2.trans ?_, fun _ => h3⟩
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun i => b i S.card) (fun i _ => hb0 i _) (Finset.mem_univ x.1))
      simp only [hb]
      rw [if_pos ⟨hS.1.card_pos, hS.2 x hxS⟩]
    · obtain ⟨φ, h1, h2⟩ := zero (∑ i, b i S.card) (Finset.sum_nonneg (fun i _ => hb0 i _))
      exact ⟨φ, h1, h2, fun h => absurd h hS⟩
  choose φ1 p1 q1 r1 using T1
  choose φ2 p2 q2 r2 using T2
  choose φ3 p3 q3 r3 using T3
  have s1 : ∑ t : (Σ (_ : Fin k) (j : Fin k), (Fin (N j) → Bool)), β / 2^(N t.2.1) = k^2 * β := by
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_sigma]
    have : ∀ j : Fin k, ∑ _a : Fin (N j) → Bool, β / 2^(N j) = β := by
      intro j; simp; field_simp
    simp only [this]
    simp; ring
  have s2 : ∑ t : (Σ (_ : Fin k) (j : Fin k) (l : Fin k), (Fin (N j) → Bool) × (Fin (N l) → Bool)),
      β / (2^(N t.2.1) * 2^(N t.2.2.1)) = k^3 * β := by
    rw [Fintype.sum_sigma]
    simp only [Fintype.sum_sigma]
    have : ∀ j l : Fin k, ∑ _a : (Fin (N j) → Bool) × (Fin (N l) → Bool), β / (2^(N j) * 2^(N l)) = β := by
      intro j l; simp; field_simp
    simp only [this]
    simp; ring
  have s3 : ∑ S : Finset (HV N), ∑ i, b i S.card ≤ 1/4 := by
    rw [Finset.sum_comm]
    have : ∀ i, ∑ S : Finset (HV N), b i S.card ≤ 1/(4*k) := by
      intro i
      have hc : (Finset.univ : Finset (HV N)).card = ∑ i, N i := by simp
      rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card (b i), hc, Finset.sum_range_succ']
      have h0 : b i 0 = 0 := by simp [hb]
      rw [h0, smul_zero, add_zero]
      calc _ ≤ ∑ s ∈ Finset.range (∑ i, N i), (1/(8*k)) * (1/2:ℝ)^s := by
            refine Finset.sum_le_sum (fun s _ => ?_)
            have h8 : (1/(8*k) : ℝ) ≤ 1/2 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            have h9 : (1/(8*k) : ℝ)^(s+1) ≤ (1/(8*k)) * (1/2:ℝ)^s := by
              rw [pow_succ, mul_comm]; gcongr
            refine le_trans ?_ h9
            simp only [hb, nsmul_eq_mul]
            split_ifs with h
            · exact hH i (s+1) h.1 h.2
            · rw [mul_zero]; positivity
        _ ≤ (1/(8*k)) * 2 := by
            rw [← Finset.mul_sum]
            gcongr
            exact sum_geometric_two_le _
        _ = _ := by field_simp; norm_num
    refine (Finset.sum_le_sum (fun i _ => this i)).trans ?_
    simp
    field_simp
    exact le_rfl
  obtain ⟨F, hF⟩ := union_exists (Sum.elim φ1 (Sum.elim φ2 φ3))
    (by rintro (t | t | t) x y
        · exact p1 t x y
        · exact p2 t x y
        · exact p3 t x y)
    (by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      have a1 := (Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => q1 t)).trans s1.le
      have a2 := (Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => q2 t)).trans s2.le
      have a3 := (Finset.sum_le_sum (fun t (_ : t ∈ Finset.univ) => q3 t)).trans s3
      linarith)
  refine ⟨F, ?_, ?_, ?_⟩
  · intro S h1 h2
    exact r3 S ⟨h1, h2⟩ F (hF (Sum.inr (Sum.inr S)))
  · intro i j hij a
    exact r1 ⟨i, j, a⟩ hij F (hF (Sum.inl ⟨i, j, a⟩))
  · intro i j l hij hil hjl a b
    exact r2 ⟨i, j, l, a, b⟩ ⟨hij, hil, hjl⟩ F (hF (Sum.inr (Sum.inl ⟨i, j, l, a, b⟩)))

lemma transport {V : Type} [Fintype V] (G : SimpleGraph V) (a : ℝ) (hG : HallBound G a) :
    ∃ G' : SimpleGraph (Fin (Fintype.card V)), HallBound G' a ∧ ∀ t, VectorColor G' t → VectorColor G t := by
  classical
  let e := Fintype.equivFin V
  refine ⟨G.comap e.symm, ?_, ?_⟩
  · intro S hS
    obtain ⟨T, h1, h2, h3⟩ := hG (S.map e.symm.toEmbedding) (by simpa using hS)
    refine ⟨T.map e.toEmbedding, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨z, hz, hzy⟩ := Finset.mem_map.1 (h1 hy)
      rw [← hzy]; simpa using hz
    · intro u hu v hv
      obtain ⟨u', hu', rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_map.1 hv
      simpa using h2 u' hu' v' hv'
    · simpa using h3
  · rintro t ⟨d, z, h1, h2⟩
    refine ⟨d, fun v => z (e v), fun v => h1 _, fun u v huv => h2 _ _ ?_⟩
    simpa using huv

lemma choose_bd (m s : ℕ) (hs : 1 ≤ s) : (Nat.choose m s : ℝ) ≤ (3 * m / s)^s := by
  have h1 : (Nat.choose m s : ℝ) ≤ (m:ℝ)^s / (Nat.factorial s : ℝ) := Nat.choose_le_pow_div s m
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have h2 : (s:ℝ)^s / (Nat.factorial s : ℝ) ≤ Real.exp s := Real.pow_div_factorial_le_exp _ hs'.le _
  have h3 : Real.exp s ≤ 3^s := by
    rw [← mul_one (s:ℝ), Real.exp_nat_mul]
    gcongr
    linarith [Real.exp_one_lt_d9]
  have hf : (0:ℝ) < Nat.factorial s := by exact_mod_cast Nat.factorial_pos s
  have h4 : (s:ℝ)^s ≤ 3^s * Nat.factorial s := by
    rw [div_le_iff₀ hf] at h2
    nlinarith
  refine h1.trans ?_
  rw [div_pow, mul_pow, div_le_div_iff₀ hf (by positivity)]
  have : (0:ℝ) ≤ (m:ℝ)^s := by positivity
  nlinarith

lemma num_hall (k m s R a b P2 : ℕ) (hs : 1 ≤ s) (hk : 1 ≤ k) (hR : 24 * k^2 * 2^k ≤ R) (hR1 : 1 ≤ R) (hb : 1 ≤ b) (hab : 4 * b ≤ a)
    (hm : m ≤ k * R^(2*a)) (hsT : s ≤ R^(2*(a - 4*b))) (hP : P2 = R^(2*(a-b))) :
    (Nat.choose m s : ℝ) * (2^k * ((Real.sqrt ((P2:ℕ) / s))⁻¹)^3)^s ≤ (1/(8*k))^s := by
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hR' : (0:ℝ) < R := by exact_mod_cast hR1
  have hR1' : (1:ℝ) ≤ R := by exact_mod_cast hR1
  set σ := Real.sqrt s with hσ
  have hσ0 : 0 < σ := Real.sqrt_pos.2 hs'
  have hσ2 : σ^2 = s := Real.sq_sqrt hs'.le
  set P : ℝ := (R:ℝ)^(a-b) with hPd
  have hP0 : 0 < P := by positivity
  have e1 : (Real.sqrt ((P2:ℕ) / s))⁻¹ = σ / P := by
    rw [Real.sqrt_div (by positivity), hP]
    have : ((R^(2*(a-b)) : ℕ) : ℝ) = P^2 := by push_cast; rw [hPd, ← pow_mul]; congr 1; ring
    rw [this, Real.sqrt_sq hP0.le, inv_div]
  have hσT : σ ≤ (R:ℝ)^(a-4*b) := by
    rw [hσ, Real.sqrt_le_left (by positivity)]
    have : (s:ℝ) ≤ (R:ℝ)^(2*(a-4*b)) := by exact_mod_cast hsT
    rw [← pow_mul, mul_comm (a-4*b)]; exact this
  have hm' : (m:ℝ) ≤ k * (R:ℝ)^(2*a) := by exact_mod_cast hm
  rw [e1]
  calc _ ≤ (3 * m / s)^s * (2^k * (σ/P)^3)^s := by gcongr; exact choose_bd m s hs
    _ = ((3 * m / s) * (2^k * (σ/P)^3))^s := by rw [← mul_pow]
    _ ≤ _ := by
      gcongr
      rw [← hσ2]
      have e2 : 3 * (m:ℝ) / σ^2 * (2^k * (σ/P)^3) = 3 * m * 2^k * σ / P^3 := by field_simp
      rw [e2, div_le_div_iff₀ (by positivity) (by positivity)]
      have e3 : (R:ℝ)^(2*a) * (R:ℝ)^(a-4*b) * R ≤ P^3 := by
        rw [hPd, ← pow_mul, ← pow_add, ← pow_succ]
        apply pow_le_pow_right₀ hR1'
        omega
      have hR2 : 24 * (k:ℝ)^2 * 2^k ≤ R := by exact_mod_cast hR
      calc 3 * (m:ℝ) * 2^k * σ * (8 * k) ≤ 3 * (k * (R:ℝ)^(2*a)) * 2^k * (R:ℝ)^(a-4*b) * (8*k) := by gcongr
        _ = (R:ℝ)^(2*a) * (R:ℝ)^(a-4*b) * (24 * (k:ℝ)^2 * 2^k) := by ring
        _ ≤ (R:ℝ)^(2*a) * (R:ℝ)^(a-4*b) * R := by gcongr
        _ ≤ _ := by linarith

lemma num_sign (k R Ni Nj Nl : ℕ) (hk : 1 ≤ k) (hR : 73728 * k^5 ≤ R^2) (hj : Nj * R^2 ≤ Ni) (hl : Nl * R^2 ≤ Ni)
    (hi : R^2 ≤ Ni) :
    (2:ℝ)^Nj * 2^Nl * Real.exp (-((1/(24*k):ℝ)^2 * Ni / 16)) ≤ 1/(4*k^3) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h2 : ∀ q : ℕ, (2:ℝ)^q ≤ Real.exp q := by
    intro q
    rw [← mul_one (q:ℝ), Real.exp_nat_mul]
    gcongr
    linarith [Real.exp_one_gt_d9]
  have hR' : 73728 * (k:ℝ)^5 ≤ (R:ℝ)^2 := by exact_mod_cast hR
  have hj' : (Nj:ℝ) * (R:ℝ)^2 ≤ Ni := by exact_mod_cast hj
  have hl' : (Nl:ℝ) * (R:ℝ)^2 ≤ Ni := by exact_mod_cast hl
  have hi' : (R:ℝ)^2 ≤ Ni := by exact_mod_cast hi
  have hk2 : (k:ℝ)^2 ≤ (k:ℝ)^5 := pow_le_pow_right₀ hk' (by norm_num)
  have hk0 : (0:ℝ) < k := by linarith
  have a1 : (Nj:ℝ) * (73728 * k^2) ≤ Ni := le_trans (by gcongr; linarith) hj'
  have a2 : (Nl:ℝ) * (73728 * k^2) ≤ Ni := le_trans (by gcongr; linarith) hl'
  have key : (Nj:ℝ) + Nl + (-((1/(24*k):ℝ)^2 * Ni / 16)) ≤ -(4*k^3) := by
    have e : ((1/(24*k):ℝ)^2 * Ni / 16) = Ni / (9216 * k^2) := by field_simp; ring
    rw [e]
    have b1 : (Nj:ℝ) ≤ Ni / (73728 * k^2) := by rw [le_div_iff₀ (by positivity)]; exact a1
    have b2 : (Nl:ℝ) ≤ Ni / (73728 * k^2) := by rw [le_div_iff₀ (by positivity)]; exact a2
    have b3 : 4 * (k:ℝ)^3 ≤ Ni / (18432 * k^2) := by
      rw [le_div_iff₀ (by positivity)]
      calc 4 * (k:ℝ)^3 * (18432 * k^2) = 73728 * (k:ℝ)^5 := by ring
        _ ≤ _ := hR'.trans hi'
    have c1 : (Ni:ℝ) / (73728 * k^2) = Ni / k^2 / 73728 := by field_simp
    have c2 : (Ni:ℝ) / (18432 * k^2) = Ni / k^2 / 18432 := by field_simp
    have c3 : (Ni:ℝ) / (9216 * k^2) = Ni / k^2 / 9216 := by field_simp
    rw [c1] at b1 b2
    rw [c2] at b3
    rw [c3]
    have c4 : 0 ≤ (Ni:ℝ) / k^2 := by positivity
    linarith
  calc _ ≤ Real.exp Nj * Real.exp Nl * Real.exp (-((1/(24*k):ℝ)^2 * Ni / 16)) := by
        gcongr <;> exact h2 _
    _ = Real.exp ((Nj:ℝ) + Nl + (-((1/(24*k):ℝ)^2 * Ni / 16))) := by rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(4*k^3)) := by gcongr
    _ ≤ _ := by
      rw [Real.exp_neg, one_div]
      gcongr
      linarith [Real.add_one_le_exp (4*(k:ℝ)^3)]

lemma core (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K, ∃ N : Fin k → ℕ,
    Fintype.card (HV N) ≤ k * 2^(8*k*8^k) ∧ ∃ F : HV N → HY N, HallBound (HG F) (4+ε) ∧
      ∀ t, VectorColor (HG F) t → (1 / (t - 1)) * (k - 1) ≤ 2 * Real.sqrt (5 * k) + 1 := by
  refine ⟨max 6 ⌈(4+ε)/ε⌉₊, fun k hk => ?_⟩
  have hk6 : 6 ≤ k := (le_max_left _ _).trans hk
  have hkε : (4+ε)/ε ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hk)
  have hk0 : 0 < k := by omega
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk0
  have hk2 : k ≤ 2^k := Nat.lt_two_pow_self.le
  set R : ℕ := 2^(4*k) with hR
  have hR1 : 1 ≤ R := Nat.one_le_two_pow
  have h64 : 64 ≤ 2^k := (by norm_num : 64 = 2^6) ▸ Nat.pow_le_pow_right (by norm_num) hk6
  have hR4 : R = (2^k)^4 := by rw [hR, ← pow_mul]; congr 1; ring
  have hRa : 24 * k^2 * 2^k ≤ R := by
    rw [hR4]
    calc 24 * k^2 * 2^k ≤ 2^k * (2^k)^2 * 2^k := by gcongr; omega
      _ = _ := by ring
  have hRb : 73728 * k^5 ≤ R^2 := by
    rw [hR4]
    calc 73728 * k^5 ≤ (64^3) * (2^k)^5 := by gcongr; norm_num
      _ ≤ (2^k)^3 * (2^k)^5 := by gcongr
      _ = _ := by ring
  have hRc : k * k ≤ R := by
    rw [hR4]
    calc k * k ≤ 2^k * 2^k := by gcongr
      _ = (2^k)^2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hB1 : ∀ i : Fin k, 1 ≤ 8^(i:ℕ) := fun i => Nat.one_le_pow _ _ (by norm_num)
  have hBk : ∀ i : Fin k, 8 * 8^(i:ℕ) ≤ 8^k := fun i => by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) i.2
  have hBB : ∀ i j : Fin k, i < j → 8 * 8^(i:ℕ) ≤ 8^(j:ℕ) := fun i j hij => by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hij
  generalize 8^k = a at *
  set B : Fin k → ℕ := fun i => 8^(i:ℕ) with hBdef
  change ∀ i, 1 ≤ B i at hB1
  change ∀ i, 8 * B i ≤ a at hBk
  change ∀ i j, i < j → 8 * B i ≤ B j at hBB
  clear_value B
  set N : Fin k → ℕ := fun i => R^(2*(a - B i)) with hN
  set T : Fin k → ℕ := fun i => R^(2*(a - 4 * B i)) with hT
  have hN0 : ∀ i, 0 < N i := fun i => by simp only [hN]; positivity
  have hcard : ∑ i, N i ≤ k * R^(2*a) := by
    calc _ ≤ ∑ i : Fin k, R^(2*a) := Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_right hR1 (by omega))
      _ = _ := by simp
  have hτ1 : (1/(24*k):ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hNN : ∀ i j, i < j → N j * R^2 ≤ N i := by
    intro i j hij
    simp only [hN]
    rw [← pow_add]
    apply Nat.pow_le_pow_right hR1
    have := hBB i j hij; have := hBk j; have := hB1 i
    omega
  obtain ⟨F, hF1, hF2⟩ := exists_F (N := N) (T := T) hk0 hN0
    (by
      intro i j hij
      rcases hij.eq_or_lt with h | h
      · rw [h]
      · exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (hNN j i h))
    (fun i => Nat.pow_le_pow_right hR1 (by omega)) (1/(24*k)) (1/(4*k^3)) (by positivity) hτ1 (by positivity)
    (by
      intro i j l hij hil
      refine num_sign k R (N i) (N j) (N l) hk0 hRb (hNN i j hij) (hNN i l hil) ?_
      apply Nat.pow_le_pow_right hR1
      have := hB1 i; have := hBk i
      omega)
    (by
      have : (k:ℝ)^2 ≤ k^3 := pow_le_pow_right₀ hkr (by norm_num)
      have h3 : (0:ℝ) < k^3 := by positivity
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith)
    (by
      intro i s hs hsT
      exact num_hall k _ s R a (B i) (N i) hs hk0 hRa hR1 (hB1 i) (by have := hBk i; omega) hcard hsT rfl)
  refine ⟨N, ?_, F, ?_, ?_⟩
  · have : Fintype.card (HV N) = ∑ i, N i := by simp
    rw [this]
    refine hcard.trans (le_of_eq ?_)
    rw [hR, ← pow_mul]; congr 2; ring
  · have h4 : 0 < 4 + ε := by linarith
    refine hall_det T F hF1 (ε/(4+ε)) ε (le_of_eq (by field_simp; ring)) hε ?_ (by positivity)
    intro i
    have h1 : ∀ j ∈ Finset.univ.filter (fun j => i < j), N j * R ≤ T i := by
      intro j hj
      have hij := (Finset.mem_filter.1 hj).2
      simp only [hN, hT]
      rw [← pow_succ]
      apply Nat.pow_le_pow_right hR1
      have := hBB i j hij; have := hBk j; have := hB1 i
      omega
    have h2 : (∑ j ∈ Finset.univ.filter (fun j => i < j), N j) * R ≤ k * T i := by
      rw [Finset.sum_mul]
      refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
      rw [smul_eq_mul]
      gcongr
      exact (Finset.card_le_univ _).trans (by simp)
    have h3 : (∑ j ∈ Finset.univ.filter (fun j => i < j), N j) * k ≤ T i := by
      have : k * ((∑ j ∈ Finset.univ.filter (fun j => i < j), N j) * k) ≤ k * T i := by
        calc _ = (∑ j ∈ Finset.univ.filter (fun j => i < j), N j) * (k * k) := by ring
          _ ≤ (∑ j ∈ Finset.univ.filter (fun j => i < j), N j) * R := by gcongr
          _ ≤ _ := h2
      exact Nat.le_of_mul_le_mul_left this hk0
    have h3' : ((∑ j ∈ Finset.univ.filter (fun j => i < j), N j : ℕ) : ℝ) * k ≤ T i := by exact_mod_cast h3
    set s := ((∑ j ∈ Finset.univ.filter (fun j => i < j), N j : ℕ) : ℝ)
    have hs0 : 0 ≤ s := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ h4]
    have h5 : 4 + ε ≤ k * ε := by rwa [div_le_iff₀ hε] at hkε
    calc s * (4+ε) ≤ s * (k * ε) := by gcongr
      _ = ε * (s * k) := by ring
      _ ≤ _ := by gcongr
  · intro t ht
    exact vec_main hk0 hN0 F (1/(24*k)) (by positivity) (le_of_eq (by field_simp)) hF2 t ht

lemma final_num (k : ℕ) (hk : 3 ≤ k) (L t : ℝ) (hL : L < 4 * (k+1)) (ht : 1 < t)
    (htL : t < 1/36 * Real.sqrt L) (h : (1 / (t - 1)) * (k - 1) ≤ 2 * Real.sqrt (5 * k) + 1) : False := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  set σ := Real.sqrt k with hσ
  have hσ2 : σ^2 = k := Real.sq_sqrt (by linarith)
  have hσ1 : 1 ≤ σ := by rw [hσ, Real.one_le_sqrt]; linarith
  have h1 : Real.sqrt L ≤ 3 * σ := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hσ2]; linarith
  have h2 : Real.sqrt (5*k) ≤ 5/2 * σ := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, hσ2]; linarith
  have ht1 : 0 < t - 1 := by linarith
  rw [one_div, inv_mul_le_iff₀ ht1] at h
  have h3 : (t-1) * (2 * Real.sqrt (5 * k) + 1) ≤ (σ/12) * (6 * σ) := by
    gcongr <;> linarith
  nlinarith

lemma size_num (k n : ℕ) (hk : 3 ≤ k) (h1 : 1 ≤ n) (hlog : 1 < Real.log n) (h : (4 * k : ℝ) ≤ Real.log (Real.log n)) :
    k * 2^(8*k*8^k) ≤ n := by
  have hk2 : k ≤ 2^k := Nat.lt_two_pow_self.le
  have h2 : k * 2^(8*k*8^k) ≤ 2^(9*k*8^k) := by
    calc _ ≤ 2^k * 2^(8*k*8^k) := by gcongr
      _ = 2^(k + 8*k*8^k) := by rw [pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by norm_num)
        have : 1 ≤ 8^k := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
  have h3 : Real.exp (4 * k) ≤ Real.log n := by
    rwa [Real.le_log_iff_exp_le (by linarith)] at h
  have h4 : (48:ℝ)^k ≤ Real.exp (4*k) := by
    rw [mul_comm, Real.exp_nat_mul]
    gcongr
    have := Real.exp_one_gt_d9
    calc (48:ℝ) ≤ (2.7)^4 := by norm_num
      _ ≤ (Real.exp 1)^4 := by gcongr; linarith
      _ = _ := by rw [← Real.exp_nat_mul]; norm_num
  have h5 : 9 * k ≤ 6^k := by
    clear h h2 h3 h4 hk2
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih => rw [pow_succ]; omega
  have h6 : (9 * k * 8^k : ℝ) ≤ 48^k := by
    have : 9 * k * 8^k ≤ 48^k := by
      calc _ ≤ 6^k * 8^k := by gcongr
        _ = (6 * 8)^k := by rw [← mul_pow]
        _ = _ := by norm_num
    exact_mod_cast this
  have hn : (0:ℝ) < n := by exact_mod_cast h1
  have h7 : (2:ℝ)^(9*k*8^k) ≤ n := by
    calc (2:ℝ)^(9*k*8^k) ≤ (Real.exp 1)^(9*k*8^k) := by gcongr; linarith [Real.exp_one_gt_d9]
      _ = Real.exp (9*k*8^k : ℝ) := by rw [← Real.exp_nat_mul]; push_cast; rw [mul_one]
      _ ≤ Real.exp (Real.log n) := by gcongr; linarith
      _ = n := Real.exp_log hn
  exact h2.trans (by exact_mod_cast h7)

end Prove2MeErdosHajnalVectorColoring.Proof_hall_separation

open Prove2MeErdosHajnalVectorColoring.Proof_hall_separation

theorem Prove2MeErdosHajnalVectorColoring.hall_separation :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, m ≤ n ∧ ∃ G : SimpleGraph (Fin m), HallBound G (4+ε) ∧
        ∀ t : ℝ, 1 < t → t < c*Real.sqrt (Real.log (Real.log n)) → ¬ VectorColor G t := by
  refine ⟨1/36, by norm_num, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := core ε hε
  set K' := max K 3 with hK'
  refine ⟨⌈Real.exp (Real.exp (4 * K'))⌉₊, fun n hn => ?_⟩
  have hn' : Real.exp (Real.exp (4 * K')) ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn0 : (0:ℝ) < n := (Real.exp_pos _).trans_le hn'
  have h1 : Real.exp (4 * K') ≤ Real.log n := by rwa [Real.le_log_iff_exp_le hn0]
  have hlog0 : 0 < Real.log n := (Real.exp_pos _).trans_le h1
  have h2 : (4 * K' : ℝ) ≤ Real.log (Real.log n) := by rwa [Real.le_log_iff_exp_le hlog0]
  have hK3 : (3:ℝ) ≤ K' := by exact_mod_cast le_max_right K 3
  have hlog1 : 1 < Real.log n := by
    have := Real.add_one_le_exp (4 * (K':ℝ))
    linarith
  set L := Real.log (Real.log n) with hL
  set k := ⌊L/4⌋₊ with hk
  have hkK : K' ≤ k := Nat.le_floor (by linarith)
  have hk1 : (k:ℝ) ≤ L/4 := Nat.floor_le (by linarith)
  have hk2 : L/4 < k + 1 := Nat.lt_floor_add_one _
  obtain ⟨N, hcard, F, hF, hv⟩ := hK k ((le_max_left _ _).trans hkK)
  obtain ⟨G', hG1, hG2⟩ := transport (HG F) _ hF
  have hk3 : 3 ≤ k := (le_max_right _ _).trans hkK
  refine ⟨_, hcard.trans (size_num k n hk3 (by exact_mod_cast hn0) hlog1 (by linarith)), G', hG1, ?_⟩
  intro t ht1 ht2 hvc
  exact final_num k hk3 L t (by linarith) ht1 ht2 (hv t (hG2 t hvc))
