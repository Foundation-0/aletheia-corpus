-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeErdosHajnalMixedOrdinalChromatic.Proof_pure_powers.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeErdosHajnalMixedOrdinalChromatic

open Prove2MeErdosHajnalMixedOrdinalChromatic

open scoped BigOperators

namespace Prove2MeErdosHajnalMixedOrdinalChromatic.Proof_pure_powers

noncomputable def pV {τ : Ordinal.{u}} (x : τ.ToType) : Ordinal.{u} :=
  Ordinal.typein (α := τ.ToType) (· < ·) x

theorem pV_lt {τ : Ordinal.{u}} (x : τ.ToType) : pV x < τ := Ordinal.typein_lt_self x

theorem pV_lt_iff {τ : Ordinal.{u}} {x y : τ.ToType} : pV x < pV y ↔ x < y :=
  Ordinal.typein_lt_typein (α := τ.ToType) (· < ·)

theorem pV_inj {τ : Ordinal.{u}} {x y : τ.ToType} (h : pV x = pV y) : x = y :=
  Ordinal.typein_injective (α := τ.ToType) (· < ·) h

theorem pV_surj {τ : Ordinal.{u}} {o : Ordinal.{u}} (h : o < τ) : ∃ x : τ.ToType, pV x = o := by
  have h2 : o < Ordinal.type (α := τ.ToType) (· < ·) := by rwa [Ordinal.type_toType]
  exact Ordinal.typein_surj (α := τ.ToType) (· < ·) h2

theorem type_le_of {X : Type u} [LinearOrder X] [WellFoundedLT X] (f : X → Ordinal.{u})
    (hf : StrictMono f) {β : Ordinal.{u}} (h : ∀ x, f x < β) :
    Ordinal.type ((· < ·) : X → X → Prop) ≤ β := by
  choose g hg using fun x => pV_surj (h x)
  have hgm : StrictMono g := by
    intro x y hxy
    rw [← pV_lt_iff, hg, hg]
    exact hf hxy
  rw [← Ordinal.type_toType β, Ordinal.type_le_iff']
  exact ⟨(OrderEmbedding.ofStrictMono g hgm).ltEmbedding⟩

theorem exists_map_of_le {X : Type u} [LinearOrder X] [WellFoundedLT X] {β : Ordinal.{u}}
    (h : β ≤ Ordinal.type ((· < ·) : X → X → Prop)) : ∃ g : β.ToType → X, StrictMono g := by
  rw [← Ordinal.type_toType β, Ordinal.type_le_iff'] at h
  obtain ⟨g⟩ := h
  exact ⟨g, fun x y hxy => g.map_rel_iff.2 hxy⟩

theorem io_lt_of_card {τ : Ordinal.{u}} {S : Set τ.ToType} (h : Cardinal.mk S < τ.card) :
    inheritedOrder τ S < τ := by
  by_contra hc
  push Not at hc
  have := Ordinal.card_le_card hc
  unfold inheritedOrder at this
  rw [Ordinal.card_type] at this
  exact absurd h (not_lt.2 this)

theorem col_of {V : Type u} {G : SimpleGraph V} {c : Cardinal.{u}} {C : Type u}
    (hC : Cardinal.mk C ≤ c) (f : V → C) (hf : ∀ u v, G.Adj u v → f u ≠ f v) :
    Colorable G c := by
  rw [← Cardinal.mk_ord_toType c] at hC
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hC
  exact ⟨fun v => e (f v), fun u v h he => hf u v h (e.injective he)⟩

theorem no_cover {τ : Ordinal.{u}} {μ κ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ) (hκ : μ < κ)
    (hW : OrdinalWitness τ μ κ) {I : Type u} (hI : Cardinal.mk I < κ) (f : τ.ToType → I) :
    ∃ i, τ ≤ inheritedOrder τ {x | f x = i} := by
  by_contra hc
  push Not at hc
  obtain ⟨G, ⟨_, hG⟩, hS⟩ := hW
  choose g hg using fun i => hS _ (hc i)
  refine hG (Cardinal.mk (I × μ.ord.ToType)) ?_ ?_
  · rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_ord_toType]
    exact Cardinal.mul_lt_of_lt (hμ.trans hκ.le) hI hκ
  · refine col_of le_rfl (fun x => (f x, g (f x) ⟨x, rfl⟩)) ?_
    intro x y hxy he
    have h1 : f x = f y := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    simp only at h2
    have key : ∀ i (hi : f x = i) (hj : f y = i), g i ⟨x, hi⟩ ≠ g i ⟨y, hj⟩ := by
      intro i hi hj
      exact hg i ⟨x, hi⟩ ⟨y, hj⟩ hxy
    have h3 : ∀ i (hi : f x = i), g (f x) ⟨x, rfl⟩ = g i ⟨x, hi⟩ := by
      intro i hi; subst hi; rfl
    exact key (f y) h1 rfl ((h3 _ h1).symm.trans h2)

theorem cw_of_ow {τ : Ordinal.{u}} {μ κ : Cardinal.{u}} (hτ : τ.card = κ)
    (hW : OrdinalWitness τ μ κ) : CardinalWitness κ μ κ := by
  obtain ⟨G, ⟨_, hG⟩, hS⟩ := hW
  have hc : Cardinal.mk κ.ord.ToType = Cardinal.mk τ.ToType := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_toType, hτ]
  obtain ⟨e⟩ := Cardinal.eq.1 hc
  refine ⟨G.comap e, ⟨⟨id, fun u v h => h.ne⟩, ?_⟩, ?_⟩
  · intro d hd hcol
    obtain ⟨f, hf⟩ := hcol
    refine hG d hd ⟨fun x => f (e.symm x), fun u v h => hf _ _ ?_⟩
    simpa using h
  · intro S hSc
    have h1 : inheritedOrder τ (e '' S) < τ := by
      apply io_lt_of_card
      rw [Cardinal.mk_image_eq e.injective, hτ]
      exact hSc
    obtain ⟨f, hf⟩ := hS _ h1
    refine ⟨fun x => f ⟨e x.1, x.1, x.2, rfl⟩, fun u v h => hf _ _ ?_⟩
    exact h

theorem mul_add_lt' {a i e b : Ordinal.{u}} (he : e < a) (hi : i < b) : a * i + e < a * b :=
  calc a * i + e < a * i + a := by gcongr
    _ = a * (Order.succ i) := by rw [Ordinal.mul_succ]
    _ ≤ a * b := by gcongr; exact Order.succ_le_of_lt hi

theorem mr {κ : Cardinal.{u}} (α : Ordinal.{u}) : α.card ≤ κ →
    ∃ c : Ordinal.{u} → ℕ, ∃ e : Ordinal.{u} → Ordinal.{u},
      (∀ x y, x < y → y < α → c x = c y → e x < e y) ∧ ∀ x < α, e x < κ.ord ^ (c x + 1) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
  intro hα
  rcases eq_or_ne α 0 with h0 | h0
  · subst h0
    exact ⟨fun _ => 0, fun _ => 0, fun x y _ h => absurd h not_lt_bot, fun x h => absurd h not_lt_bot⟩
  have hG : ∃ G : Ordinal.{u} → Ordinal.{u}, (∀ o, G o < α) ∧ ∀ x < α, ∃ o < κ.ord, G o = x := by
    have h1 : Cardinal.mk α.ToType ≤ Cardinal.mk κ.ord.ToType := by
      rw [Cardinal.mk_ord_toType, Cardinal.mk_toType]; exact hα
    obtain ⟨j⟩ := (Cardinal.le_def _ _).1 h1
    classical
    refine ⟨fun o => if h : ∃ x : α.ToType, pV (j x) = o then pV h.choose else 0, ?_, ?_⟩
    · intro o
      dsimp only
      split_ifs with h
      · exact pV_lt _
      · exact zero_lt_iff.mpr h0
    · intro x hx
      obtain ⟨y, rfl⟩ := pV_surj hx
      refine ⟨pV (j y), pV_lt _, ?_⟩
      have h : ∃ x : α.ToType, pV (j x) = pV (j y) := ⟨y, rfl⟩
      dsimp only
      rw [dif_pos h]
      rw [j.injective (pV_inj h.choose_spec)]
  obtain ⟨G, hGα, hGs⟩ := hG
  have hIH : ∀ y, ∃ c : Ordinal.{u} → ℕ, ∃ e : Ordinal.{u} → Ordinal.{u}, y < α →
      (∀ x z, x < z → z < y → c x = c z → e x < e z) ∧ ∀ x < y, e x < κ.ord ^ (c x + 1) := by
    intro y
    by_cases hy : y < α
    · obtain ⟨c, e, h⟩ := ih y hy ((Ordinal.card_le_card hy.le).trans hα)
      exact ⟨c, e, fun _ => h⟩
    · exact ⟨fun _ => 0, fun _ => 0, fun h => absurd h hy⟩
  choose C E hCE using hIH
  let i : Ordinal.{u} → Ordinal.{u} := fun x => sInf {o | o < κ.ord ∧ x ≤ G o}
  have hi : ∀ x < α, i x < κ.ord ∧ x ≤ G (i x) := by
    intro x hx
    obtain ⟨o, ho, h⟩ := hGs x hx
    exact csInf_mem (s := {o | o < κ.ord ∧ x ≤ G o}) ⟨o, ho, h.ge⟩
  have him : ∀ x y, x < y → y < α → i x ≤ i y := by
    intro x y hxy hy
    exact csInf_le' (s := {o | o < κ.ord ∧ x ≤ G o}) ⟨(hi y hy).1, hxy.le.trans (hi y hy).2⟩
  classical
  refine ⟨fun x => if x = G (i x) then 0 else C (G (i x)) x + 1,
    fun x => if x = G (i x) then i x else κ.ord ^ (C (G (i x)) x + 1) * i x + E (G (i x)) x, ?_, ?_⟩
  · intro x y hxy hy hc
    have h1 := him x y hxy hy
    have hx := hxy.trans hy
    dsimp only at hc ⊢
    split_ifs at hc ⊢ with hx1 hy1 hy1
    · refine lt_of_le_of_ne h1 (fun h => hxy.ne ?_)
      rw [hx1, hy1, h]
    · have hc' : C (G (i x)) x = C (G (i y)) y := by omega
      rcases h1.eq_or_lt with h | h
      · rw [h] at hc' ⊢
        rw [hc']
        gcongr
        exact (hCE _ (hGα _)).1 x y hxy (lt_of_le_of_ne (hi y hy).2 hy1) hc'
      · rw [hc']
        refine lt_of_lt_of_le (mul_add_lt' ?_ h) le_self_add
        rw [← hc']
        exact (hCE _ (hGα _)).2 x (lt_of_le_of_ne (hi x hx).2 hx1)
  · intro x hx
    dsimp only
    split_ifs with hx1
    · simpa using (hi x hx).1
    · rw [pow_succ _ (C (G (i x)) x + 1)]
      exact mul_add_lt' ((hCE _ (hGα _)).2 x (lt_of_le_of_ne (hi x hx).2 hx1)) (hi x hx).1

theorem io_le_of {τ : Ordinal.{u}} {S : Set τ.ToType} (e : Ordinal.{u} → Ordinal.{u}) {β : Ordinal.{u}}
    (h1 : ∀ x ∈ S, ∀ y ∈ S, x < y → e (pV x) < e (pV y)) (h2 : ∀ x ∈ S, e (pV x) < β) :
    inheritedOrder τ S ≤ β :=
  type_le_of (fun x : S => e (pV x.1)) (fun x y h => h1 _ x.2 _ y.2 h) (fun x => h2 _ x.2)

theorem necessity {τ : Ordinal.{u}} {μ κ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ) (hκ : μ < κ)
    (hτ : τ.card = κ) (hW : OrdinalWitness τ μ κ) : ∃ d : ℕ, 1 ≤ d ∧ τ = κ.ord ^ d := by
  have hκτ : κ.ord ≤ τ := Cardinal.ord_le.2 hτ.ge
  have hκ1 : 1 < κ.ord := by
    rw [Cardinal.lt_ord, Ordinal.card_one]
    exact Cardinal.one_lt_aleph0.trans_le (hμ.trans hκ.le)
  have hκ0 : 0 < κ.ord := zero_lt_one.trans hκ1
  obtain ⟨c, e, h1, h2⟩ := mr (κ := κ) τ hτ.le
  obtain ⟨⟨n⟩, hn⟩ := no_cover hμ hκ hW (I := ULift ℕ) (by simpa using hμ.trans_lt hκ)
    (fun x => ⟨c (pV x)⟩)
  have h3 : τ ≤ κ.ord ^ (n + 1) := by
    refine hn.trans (io_le_of e ?_ ?_)
    · intro x hx y hy hxy
      have hx' : c (pV x) = n := congrArg ULift.down hx
      have hy' : c (pV y) = n := congrArg ULift.down hy
      exact h1 _ _ (pV_lt_iff.2 hxy) (pV_lt _) (hx'.trans hy'.symm)
    · intro x hx
      have hx' : c (pV x) = n := congrArg ULift.down hx
      have := h2 _ (pV_lt x)
      rwa [hx'] at this
  have hpos : ∀ m : ℕ, 0 < κ.ord ^ m := fun m => pow_pos hκ0 m
  have hex : ∃ m : ℕ, τ < κ.ord ^ m := by
    refine ⟨n + 2, h3.trans_lt ?_⟩
    rw [pow_succ _ (n+1)]
    calc κ.ord ^ (n+1) = κ.ord ^ (n+1) * 1 := (mul_one _).symm
      _ < _ := by gcongr; exact hpos _
  classical
  obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, τ < κ.ord ^ m ∧ ∀ k < m, ¬ τ < κ.ord ^ k :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => Nat.find_min hex hk⟩
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl
    · rw [pow_zero] at hm
      exact absurd (hκ1.trans_le hκτ) (not_lt.2 hm.le)
    · rw [pow_one] at hm
      exact absurd hm (not_lt.2 hκτ)
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  refine ⟨d, by omega, le_antisymm ?_ (not_lt.1 (hmin d (by omega)))⟩
  have hdiv : ∀ x, x < τ → x / κ.ord ^ d < κ.ord := fun x hx =>
    (Ordinal.lt_mul_iff_div_lt (hpos d).ne').1 (by rw [← pow_succ]; exact hx.trans hm)
  have hx2 : τ / κ.ord ^ d < κ.ord := (Ordinal.lt_mul_iff_div_lt (hpos d).ne').1 (by rw [← pow_succ]; exact hm)
  have hx3 : ∀ x : τ.ToType, pV x / κ.ord ^ d < Order.succ (τ / κ.ord ^ d) := by
    intro x
    exact Order.lt_succ_of_le ((Ordinal.mul_le_iff_le_div (hpos d).ne').1
      ((Ordinal.mul_div_le _ _).trans (pV_lt x).le))
  choose f hf using fun x => pV_surj (hx3 x)
  obtain ⟨q, hq⟩ := no_cover hμ hκ hW (I := (Order.succ (τ / κ.ord ^ d)).ToType) (by
    rw [Cardinal.mk_toType, ← Cardinal.lt_ord]
    exact (Cardinal.isSuccLimit_ord (hμ.trans hκ.le)).succ_lt hx2) f
  refine hq.trans (io_le_of (fun x => x % κ.ord ^ d) ?_ ?_)
  · intro x hx y hy hxy
    have hx' : f x = q := hx
    have hy' : f y = q := hy
    have hd : pV x / κ.ord ^ d = pV y / κ.ord ^ d := by rw [← hf, ← hf, hx', hy']
    have h := pV_lt_iff.2 hxy
    rw [← Ordinal.div_add_mod (pV x) (κ.ord ^ d), ← Ordinal.div_add_mod (pV y) (κ.ord ^ d), hd] at h
    exact lt_of_add_lt_add_left h
  · intro x _
    exact Ordinal.mod_lt _ (hpos d).ne'

theorem step_lower {V N : Type u} {κ d : Cardinal.{u}} (hReg : κ.IsRegular) (hd : d < κ)
    (H : SimpleGraph N) (G : SimpleGraph V) (row : V → N) (col : V → Ordinal.{u})
    (r : N → Ordinal.{u}) (hr : Function.Injective r) (hrκ : ∀ i, r i < κ.ord)
    (hmk : ∀ i, ∀ s < κ.ord, ∃ x, row x = i ∧ col x = s)
    (hG : ∀ x y, H.Adj (row x) (row y) → (r (row x) < r (row y) → r (row y) < col x) →
      (r (row y) < r (row x) → r (row x) < col y) → G.Adj x y)
    (hc : Colorable G d) : Colorable H d := by
  obtain ⟨f, hf⟩ := hc
  have hlim := Cardinal.isSuccLimit_ord hReg.aleph0_le
  have h1 : ∀ i, ∃ k, ∀ b < κ.ord, ∃ x, row x = i ∧ b < col x ∧ f x = k := by
    intro i
    by_contra hcon
    push Not at hcon
    choose b hb hb2 using hcon
    have hB : ⨆ k, b k < κ.ord := by
      apply Ordinal.iSup_lt_of_lt_cof _ hb
      rw [hReg.cof_ord, Cardinal.mk_ord_toType]
      exact hd
    obtain ⟨x, hx1, hx2⟩ := hmk i _ (hlim.succ_lt hB)
    refine hb2 (f x) x hx1 ?_ rfl
    rw [hx2]
    exact Order.lt_succ_of_le (Ordinal.le_iSup b (f x))
  choose k hk using h1
  have key : ∀ i j, H.Adj i j → r i < r j → k i ≠ k j := by
    intro i j hij hrij he
    obtain ⟨x, hx1, hx2, hx3⟩ := hk i (r j) (hrκ j)
    obtain ⟨y, hy1, _, hy3⟩ := hk j (r j) (hrκ j)
    refine hf x y (hG x y ?_ ?_ ?_) (by rw [hx3, hy3, he])
    · rw [hx1, hy1]; exact hij
    · intro _; rw [hy1]; exact hx2
    · intro h; rw [hx1, hy1] at h; exact absurd h hrij.not_gt
  refine ⟨k, fun i j hij => ?_⟩
  rcases lt_trichotomy (r i) (r j) with h | h | h
  · exact key i j hij h
  · exact absurd (hr h) hij.ne
  · exact (key j i hij.symm h).symm

theorem comp_small {N : Type u} {κ : Cardinal.{u}} (hReg : κ.IsRegular) (h0 : Cardinal.aleph0 < κ)
    (P : N → N → Prop) (h : ∀ i, Cardinal.mk {j | P i j} < κ) (i : N) :
    Cardinal.mk {j | Relation.ReflTransGen P i j} < κ := by
  let B : ℕ → Set N := fun n => Nat.rec {i} (fun _ T => ⋃ a, ⋃ (_ : a ∈ T), {j | P a j}) n
  have hB0 : B 0 = {i} := rfl
  have hBs : ∀ n, B (n + 1) = ⋃ a, ⋃ (_ : a ∈ B n), {j | P a j} := fun n => rfl
  have hB : ∀ n, Cardinal.mk ↥(B n) < κ := by
    intro n
    induction n with
    | zero => rw [hB0, Cardinal.mk_singleton]; exact Cardinal.one_lt_aleph0.trans h0
    | succ n ih =>
      rw [hBs, Cardinal.card_biUnion_lt_iff_forall_of_isRegular hReg ih]
      exact fun a _ => h a
  have hU : Cardinal.mk ↥(⋃ n : ULift.{u} ℕ, B n.down) < κ := by
    rw [Cardinal.card_iUnion_lt_iff_forall_of_isRegular hReg (by simpa using h0)]
    exact fun n => hB _
  refine (Cardinal.mk_le_mk_of_subset ?_).trans_lt hU
  intro j hj
  have : ∃ n, j ∈ B n := by
    induction hj with
    | refl => exact ⟨0, rfl⟩
    | tail _ hbc ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n + 1, ?_⟩
      rw [hBs]
      exact Set.mem_iUnion₂.2 ⟨_, hn, hbc⟩
  obtain ⟨n, hn⟩ := this
  exact Set.mem_iUnion.2 ⟨⟨n⟩, hn⟩

theorem total_col {N : Type u} {μ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ) (H : SimpleGraph N)
    (T : Set N) (h : Colorable (H.induce T) μ) :
    ∃ g : N → μ.ord.ToType, ∀ i ∈ T, ∀ j ∈ T, H.Adj i j → g i ≠ g j := by
  obtain ⟨f, hf⟩ := h
  have hne : Nonempty μ.ord.ToType := by
    rw [← Cardinal.mk_ne_zero_iff, Cardinal.mk_ord_toType]
    exact (Cardinal.aleph0_pos.trans_le hμ).ne'
  classical
  refine ⟨fun i => if hi : i ∈ T then f ⟨i, hi⟩ else hne.some, ?_⟩
  intro i hi j hj hij
  dsimp only
  rw [dif_pos hi, dif_pos hj]
  exact hf ⟨i, hi⟩ ⟨j, hj⟩ hij

theorem step_local {V N : Type u} {κ μ : Cardinal.{u}} (hReg : κ.IsRegular)
    (hμ : Cardinal.aleph0 ≤ μ) (hκ : μ < κ)
    (H : SimpleGraph N) (G : SimpleGraph V) (row : V → N) (col : V → Ordinal.{u})
    (r : N → Ordinal.{u}) (hr : Function.Injective r) (hrκ : ∀ i, r i < κ.ord)
    (hcol : ∀ x, col x < κ.ord)
    (hG1 : ∀ x y, G.Adj x y → H.Adj (row x) (row y))
    (hG2 : ∀ x y, G.Adj x y → r (row x) < r (row y) → r (row y) < col x)
    (hsmall : ∀ T : Set N, Cardinal.mk T < κ → Colorable (H.induce T) μ)
    (S : Set V)
    (hF : Colorable (H.induce {i | κ ≤ Cardinal.mk {x // x ∈ S ∧ row x = i}}) μ) :
    Colorable (G.induce S) μ := by
  obtain ⟨gF, hgF⟩ := total_col hμ H _ hF
  set F : Set N := {i | κ ≤ Cardinal.mk {x // x ∈ S ∧ row x = i}} with hFdef
  let P : N → N → Prop := fun i j => i ∉ F ∧ j ∉ F ∧ ∃ x ∈ S, ∃ y ∈ S, row x = i ∧ row y = j ∧ G.Adj x y
  have hPs : Std.Symm P := ⟨by
    rintro i j ⟨h1, h2, x, hx, y, hy, h3, h4, h5⟩
    exact ⟨h2, h1, y, hy, x, hx, h4, h3, h5.symm⟩⟩
  have hlim := Cardinal.isSuccLimit_ord hReg.aleph0_le
  have hP : ∀ i, Cardinal.mk {j | P i j} < κ := by
    intro i
    by_cases hi : i ∈ F
    · have : {j | P i j} = ∅ := by
        ext j; simp [P, hi]
      rw [this, Cardinal.mk_emptyCollection]
      exact hReg.pos
    · have hi' : Cardinal.mk {x // x ∈ S ∧ row x = i} < κ := not_le.1 hi
      have hB : ⨆ x : {x // x ∈ S ∧ row x = i}, col x.1 < κ.ord := by
        apply Ordinal.iSup_lt_of_lt_cof _ (fun x => hcol _)
        rwa [hReg.cof_ord]
      set B := ⨆ x : {x // x ∈ S ∧ row x = i}, col x.1
      have hM : Order.succ (max B (r i)) < κ.ord := hlim.succ_lt (max_lt hB (hrκ i))
      have hle : ∀ j : {j | P i j}, r j.1 < Order.succ (max B (r i)) := by
        rintro ⟨j, _, _, x, hx, y, hy, h3, h4, h5⟩
        apply Order.lt_succ_of_le
        rcases lt_or_ge (r i) (r j) with h | h
        · have h6 := hG2 x y h5 (by rw [h3, h4]; exact h)
          rw [h4] at h6
          exact h6.le.trans ((Ordinal.le_iSup (fun x : {x // x ∈ S ∧ row x = i} => col x.1)
            ⟨x, hx, h3⟩).trans (le_max_left _ _))
        · exact h.trans (le_max_right _ _)
      choose q hq using fun j => pV_surj (hle j)
      have hqi : Function.Injective q := by
        intro a b hab
        apply Subtype.ext
        apply hr
        rw [← hq a, ← hq b, hab]
      refine (Cardinal.mk_le_of_injective hqi).trans_lt ?_
      rw [Cardinal.mk_toType]
      exact Cardinal.lt_ord.1 hM
  have hcomp := comp_small hReg (hμ.trans_lt hκ) P hP
  have htot : ∀ T : Set N, ∃ g : N → μ.ord.ToType, Cardinal.mk T < κ →
      ∀ i ∈ T, ∀ j ∈ T, H.Adj i j → g i ≠ g j := by
    intro T
    by_cases hT : Cardinal.mk T < κ
    · obtain ⟨g, hg⟩ := total_col hμ H _ (hsmall _ hT)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨gF, fun h => absurd h hT⟩
  choose gT hgT using htot
  let comp : N → Set N := fun i => {j | Relation.ReflTransGen P i j}
  have hPsymm : ∀ i j, P i j → P j i := fun i j h => hPs.symm i j h
  have hcompeq : ∀ i j, P i j → comp i = comp j := by
    intro i j hij
    ext k
    exact ⟨fun h => Relation.ReflTransGen.head (hPsymm i j hij) h,
      fun h => Relation.ReflTransGen.head hij h⟩
  classical
  refine col_of (C := μ.ord.ToType ⊕ μ.ord.ToType) ?_
    (fun x : S => if row x.1 ∈ F then Sum.inl (gF (row x.1))
      else Sum.inr (gT (comp (row x.1)) (row x.1))) ?_
  · simp only [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.mk_ord_toType]
    exact (Cardinal.add_eq_self hμ).le
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : G.Adj x y := hxy
    have hH := hG1 x y hxy'
    dsimp only
    split_ifs with h1 h2 h2
    · intro he
      exact hgF _ h1 _ h2 hH (Sum.inl_injective he)
    · intro he; cases he
    · intro he; cases he
    · intro he
      have hPxy : P (row x) (row y) := ⟨h1, h2, x, hx, y, hy, rfl, rfl, hxy'⟩
      have he' := Sum.inr_injective he
      rw [← hcompeq _ _ hPxy] at he'
      exact hgT (comp (row x)) (hcomp _) _ Relation.ReflTransGen.refl _
        (Relation.ReflTransGen.single hPxy) hH he'

theorem step_full {V N : Type u} [LinearOrder V] [WellFoundedLT V] [LinearOrder N] [WellFoundedLT N]
    {κ : Cardinal.{u}} (row : V → N) (col : V → Ordinal.{u})
    (hcol : ∀ x, col x < κ.ord)
    (hlt : ∀ x y, x < y ↔ row x < row y ∨ row x = row y ∧ col x < col y)
    (S : Set V)
    (hS : Ordinal.type ((· < ·) : S → S → Prop) < Ordinal.type ((· < ·) : V → V → Prop)) :
    Ordinal.type ((· < ·) : {i | κ ≤ Cardinal.mk {x // x ∈ S ∧ row x = i}} →
      {i | κ ≤ Cardinal.mk {x // x ∈ S ∧ row x = i}} → Prop) <
      Ordinal.type ((· < ·) : N → N → Prop) := by
  by_contra hc
  rw [not_lt, Ordinal.type_le_iff'] at hc
  obtain ⟨g⟩ := hc
  have he : ∀ i : {i | κ ≤ Cardinal.mk {x // x ∈ S ∧ row x = i}},
      ∃ e : κ.ord.ToType → {x // x ∈ S ∧ row x = i.1}, StrictMono e := by
    intro i
    apply exists_map_of_le
    rw [Cardinal.ord_le, Ordinal.card_type]
    exact i.2
  choose e he using he
  choose c hc using fun x => pV_surj (hcol x)
  refine absurd hS (not_lt.2 ?_)
  rw [Ordinal.type_le_iff']
  let φ : V → S := fun x => ⟨(e (g (row x)) (c x)).1, (e (g (row x)) (c x)).2.1⟩
  have hφr : ∀ x, row (φ x).1 = (g (row x)).1 := fun x => (e (g (row x)) (c x)).2.2
  have hφ : StrictMono φ := by
    intro x y hxy
    rcases (hlt x y).1 hxy with h | ⟨h1, h2⟩
    · have h3 : g (row x) < g (row y) := g.map_rel_iff.2 h
      refine (hlt _ _).2 (Or.inl ?_)
      rw [hφr, hφr]
      exact h3
    · have h3 : c x < c y := by
        rw [← pV_lt_iff, hc, hc]; exact h2
      have h4 := he (g (row y)) h3
      change (e (g (row x)) (c x)).1 < (e (g (row y)) (c y)).1
      rw [h1]
      exact h4
  exact ⟨(OrderEmbedding.ofStrictMono φ hφ).ltEmbedding⟩

theorem step {η : Ordinal.{u}} {μ κ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ) (hκ : μ < κ)
    (hReg : κ.IsRegular) (hη : η.card = κ) (hW : OrdinalWitness η μ κ) :
    OrdinalWitness (κ.ord * η) μ κ := by
  obtain ⟨H, ⟨_, hH⟩, hHS⟩ := hW
  have hκ0 : κ.ord ≠ 0 := by
    intro h
    have := hReg.pos
    rw [Cardinal.ord_eq_zero] at h
    exact this.ne' h
  have hrow : ∀ x : (κ.ord * η).ToType, pV x / κ.ord < η := fun x =>
    (Ordinal.lt_mul_iff_div_lt hκ0).1 (pV_lt x)
  choose row hrow using fun x => pV_surj (hrow x)
  let col : (κ.ord * η).ToType → Ordinal.{u} := fun x => pV x % κ.ord
  have hcol : ∀ x, col x < κ.ord := fun x => Ordinal.mod_lt _ hκ0
  have hval : ∀ x, pV x = κ.ord * pV (row x) + col x := by
    intro x; rw [hrow]; exact (Ordinal.div_add_mod _ _).symm
  have hlt' : ∀ x y, row x < row y → x < y := by
    intro x y h
    rw [← pV_lt_iff, hval x, hval y]
    exact (mul_add_lt' (hcol x) (pV_lt_iff.2 h)).trans_le le_self_add
  have hlt'' : ∀ x y, row x = row y → (x < y ↔ col x < col y) := by
    intro x y h
    rw [← pV_lt_iff, hval x, hval y, h]
    exact add_lt_add_iff_left _
  have hlt : ∀ x y, x < y ↔ row x < row y ∨ row x = row y ∧ col x < col y := by
    intro x y
    rcases lt_trichotomy (row x) (row y) with h | h | h
    · exact ⟨fun _ => Or.inl h, fun _ => hlt' _ _ h⟩
    · rw [hlt'' x y h]; simp [h]
    · exact ⟨fun h2 => absurd h2 (hlt' _ _ h).not_gt,
        fun h2 => by
          rcases h2 with h2 | h2
          · exact absurd h2 h.not_gt
          · exact absurd h2.1 h.ne'⟩
  have hmk : ∀ i, ∀ s < κ.ord, ∃ x, row x = i ∧ col x = s := by
    intro i s hs
    obtain ⟨x, hx⟩ := pV_surj (mul_add_lt' hs (pV_lt i))
    refine ⟨x, pV_inj ?_, ?_⟩
    · rw [hrow, hx, Ordinal.mul_add_div _ hκ0, Ordinal.div_eq_zero_of_lt hs, add_zero]
    · change pV x % κ.ord = s
      rw [hx, Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hs]
  have hcard : Cardinal.mk η.ToType = Cardinal.mk κ.ord.ToType := by
    rw [Cardinal.mk_ord_toType, Cardinal.mk_toType, hη]
  obtain ⟨re⟩ := Cardinal.eq.1 hcard
  let r : η.ToType → Ordinal.{u} := fun i => pV (re i)
  have hr : Function.Injective r := fun a b h => re.injective (pV_inj h)
  have hrκ : ∀ i, r i < κ.ord := fun i => pV_lt _
  let G : SimpleGraph (κ.ord * η).ToType :=
    { Adj := fun x y => H.Adj (row x) (row y) ∧ (r (row x) < r (row y) → r (row y) < col x) ∧
        (r (row y) < r (row x) → r (row x) < col y)
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => h.1.ne rfl⟩ }
  refine ⟨G, ⟨?_, ?_⟩, ?_⟩
  · refine col_of ?_ id (fun u v h => h.ne)
    rw [Cardinal.mk_toType, Ordinal.card_mul, hη, Cardinal.card_ord,
      Cardinal.mul_eq_self (hμ.trans hκ.le)]
  · intro d hd hc
    exact hH d hd (step_lower hReg hd H G row col r hr hrκ hmk
      (fun x y h1 h2 h3 => ⟨h1, h2, h3⟩) hc)
  · intro S hS
    refine step_local hReg hμ hκ H G row col r hr hrκ hcol (fun x y h => h.1) (fun x y h => h.2.1)
      ?_ S ?_
    · intro T hT
      exact hHS T (io_lt_of_card (by rwa [hη]))
    · apply hHS
      have h := step_full (κ := κ) row col hcol hlt S
        (by rw [Ordinal.type_toType]; exact hS)
      rw [Ordinal.type_toType] at h
      exact h

theorem base {μ κ : Cardinal.{u}} (hW : CardinalWitness κ μ κ) : OrdinalWitness κ.ord μ κ := by
  obtain ⟨G, hG, hS⟩ := hW
  refine ⟨G, hG, fun S h => hS S ?_⟩
  have := Cardinal.lt_ord.1 h
  unfold inheritedOrder at this
  rwa [Ordinal.card_type] at this

theorem sufficiency {μ κ : Cardinal.{u}} (hμ : Cardinal.aleph0 ≤ μ) (hκ : μ < κ)
    (hReg : κ.IsRegular) (hW : CardinalWitness κ μ κ) (d : ℕ) :
    (κ.ord ^ (d + 1)).card = κ ∧ OrdinalWitness (κ.ord ^ (d + 1)) μ κ := by
  induction d with
  | zero => simpa using base hW
  | succ d ih =>
    rw [pow_succ']
    refine ⟨?_, step hμ hκ hReg ih.1 ih.2⟩
    rw [Ordinal.card_mul, ih.1, Cardinal.card_ord]
    exact Cardinal.mul_eq_self (hμ.trans hκ.le)

end Prove2MeErdosHajnalMixedOrdinalChromatic.Proof_pure_powers

open Prove2MeErdosHajnalMixedOrdinalChromatic.Proof_pure_powers

theorem Prove2MeErdosHajnalMixedOrdinalChromatic.pure_powers (μ κ : Cardinal) (hμ : Cardinal.aleph0 ≤ μ) (hκ : μ < κ)
    (hReg : κ.IsRegular) (τ : Ordinal) (hτ : τ.card=κ) :
    OrdinalWitness τ μ κ ↔ CardinalWitness κ μ κ ∧
      ∃ d : ℕ, 1 ≤ d ∧ τ=(κ.ord)^d := by
  constructor
  · intro hW
    exact ⟨cw_of_ow hτ hW, necessity hμ hκ hτ hW⟩
  · rintro ⟨hW, d, hd, rfl⟩
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    exact (sufficiency hμ hκ hReg hW k).2
