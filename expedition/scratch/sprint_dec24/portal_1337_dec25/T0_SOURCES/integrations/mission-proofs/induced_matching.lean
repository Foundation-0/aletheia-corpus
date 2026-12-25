-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeSoukupInducedMatchingShortOrders.Proof_induced_matching.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeSoukupInducedMatchingShortOrders

open Prove2MeSoukupInducedMatchingShortOrders

open scoped BigOperators

namespace Prove2MeSoukupInducedMatchingShortOrders.Proof_induced_matching

theorem im_pigeon {α β : Type*} [Countable β] (g : α → β) (T : Set α) (hT : ¬ T.Countable) :
    ∃ k, ¬ {x | x ∈ T ∧ g x = k}.Countable := by
  by_contra hcon
  push Not at hcon
  apply hT
  refine (Set.countable_iUnion hcon).mono ?_
  intro x hx
  exact Set.mem_iUnion.2 ⟨g x, hx, rfl⟩

theorem im_compl_compl {V : Type*} (G : SimpleGraph V) : Compl (Compl G) = G := by
  ext x y
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact h2 ⟨h1, h3⟩
  · intro h
    exact ⟨G.ne_of_adj h, fun h' => h'.2 h⟩

theorem im_noclique {V : Type*} (F : SimpleGraph V) (hF : ¬ NatColor (Compl F))
    (c : V → V → ℕ)
    (hc : ∀ a a' b b', F.Adj a a' → b ≠ b' → ¬ F.Adj b b' → c a b ≠ c a' b')
    (T : Set V) (hT : ¬ T.Countable) : ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ F.Adj x y := by
  by_contra hcon
  push Not at hcon
  apply hF
  choose n hn using fun v => im_pigeon (fun x => c x v) T hT
  refine ⟨n, ?_⟩
  rintro u v ⟨huv, hnad⟩ hEq
  have h1 : ({x | x ∈ T ∧ c x u = n u}).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    exact hn u (by rw [h]; exact Set.countable_empty)
  obtain ⟨x, hxT, hx⟩ := h1
  have h2 : ∃ y, y ∈ {x | x ∈ T ∧ c x v = n v} ∧ y ≠ x := by
    by_contra h
    push Not at h
    exact hn v ((Set.countable_singleton x).mono (fun y hy => h y hy))
  obtain ⟨y, ⟨hyT, hy⟩, hyx⟩ := h2
  exact hc x y u v (hcon x hxT y hyT (Ne.symm hyx)) huv hnad (by rw [hx, hy, hEq])

/-- an uncountable set without uncountable cliques has a vertex with uncountably many
nonneighbours -/
theorem im_step {W : Type*} (H : SimpleGraph W)
    (h2 : ∀ T : Set W, ¬ T.Countable → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ H.Adj x y)
    (S : Set W) (hS : ¬ S.Countable) :
    ∃ v ∈ S, ¬ {x | x ∈ S ∧ x ≠ v ∧ ¬ H.Adj v x}.Countable := by
  by_contra hcon
  push Not at hcon
  obtain ⟨M, hM⟩ := zorn_subset {M : Set W | M ⊆ S ∧ ∀ x ∈ M, ∀ y ∈ M, x ≠ y → H.Adj x y} (by
    intro C hC hchain
    refine ⟨⋃₀ C, ⟨Set.sUnion_subset fun s hs => (hC hs).1, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro x ⟨s, hs, hxs⟩ y ⟨t, ht, hyt⟩ hxy
    rcases hchain.total hs ht with hst | hst
    · exact (hC ht).2 x (hst hxs) y hyt hxy
    · exact (hC hs).2 x hxs y (hst hyt) hxy)
  have hMc : M.Countable := by
    by_contra h
    obtain ⟨x, hx, y, hy, hxy, hn⟩ := h2 M h
    exact hn (hM.prop.2 x hx y hy hxy)
  have hU : (M ∪ ⋃ v ∈ M, {x | x ∈ S ∧ x ≠ v ∧ ¬ H.Adj v x}).Countable :=
    hMc.union (hMc.biUnion fun v hv => hcon v (hM.prop.1 hv))
  have : ∃ z ∈ S, z ∉ (M ∪ ⋃ v ∈ M, {x | x ∈ S ∧ x ≠ v ∧ ¬ H.Adj v x}) := by
    by_contra h
    push Not at h
    exact hS (hU.mono h)
  obtain ⟨z, hzS, hz⟩ := this
  rw [Set.mem_union, not_or] at hz
  obtain ⟨hzM, hz⟩ := hz
  have hadj : ∀ v ∈ M, H.Adj v z := by
    intro v hv
    by_contra h
    exact hz (Set.mem_biUnion hv ⟨hzS, fun e => hzM (e ▸ hv), h⟩)
  have hins : insert z M ∈ {M : Set W | M ⊆ S ∧ ∀ x ∈ M, ∀ y ∈ M, x ≠ y → H.Adj x y} := by
    refine ⟨Set.insert_subset hzS hM.prop.1, ?_⟩
    rintro x (rfl | hx) y (rfl | hy) hxy
    · exact absurd rfl hxy
    · exact (hadj y hy).symm
    · exact hadj x hx
    · exact hM.prop.2 x hx y hy hxy
  exact hzM (hM.le_of_ge hins (Set.subset_insert z M) (Set.mem_insert z M))

theorem im_indep {W : Type*} (H : SimpleGraph W)
    (h2 : ∀ T : Set W, ¬ T.Countable → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ H.Adj x y)
    (S : Set W) (hS : ¬ S.Countable) :
    ∃ v : ℕ → W, (∀ n, v n ∈ S) ∧ ∀ m n, m ≠ n → v m ≠ v n ∧ ¬ H.Adj (v m) (v n) := by
  choose p hp hq using im_step H h2
  let nxt : {S : Set W // ¬ S.Countable} → {S : Set W // ¬ S.Countable} :=
    fun A => ⟨_, hq A.1 A.2⟩
  let s : ℕ → {S : Set W // ¬ S.Countable} := fun n => nxt^[n] ⟨S, hS⟩
  have hs : ∀ n, s (n+1) = nxt (s n) := fun n => Function.iterate_succ_apply' nxt n _
  have hanti : Antitone fun n => (s n).1 := by
    apply antitone_nat_of_succ_le
    intro n x hx
    rw [hs] at hx
    exact hx.1
  have hlt : ∀ m n, m < n → p (s n).1 (s n).2 ≠ p (s m).1 (s m).2 ∧
      ¬ H.Adj (p (s m).1 (s m).2) (p (s n).1 (s n).2) := by
    intro m n hmn
    have h1 : p (s n).1 (s n).2 ∈ (s (m+1)).1 := hanti (Nat.succ_le_of_lt hmn) (hp _ _)
    rw [hs] at h1
    exact h1.2
  refine ⟨fun n => p (s n).1 (s n).2, fun n => hanti (Nat.zero_le n) (hp _ _), ?_⟩
  intro m n hmn
  rcases lt_or_gt_of_ne hmn with h | h
  · exact ⟨(hlt m n h).1.symm, (hlt m n h).2⟩
  · exact ⟨(hlt n m h).1, fun h' => (hlt n m h).2 h'.symm⟩

theorem im_core {W : Type*} (H : SimpleGraph W) (hW : ¬ (Set.univ : Set W).Countable)
    (c : W → W → ℕ)
    (hc : ∀ a a' b b', H.Adj a a' → b ≠ b' → ¬ H.Adj b b' → c a b ≠ c a' b')
    (h1 : ∀ T : Set W, ¬ T.Countable → ∃ x ∈ T, ∃ y ∈ T, H.Adj x y)
    (h2 : ∀ T : Set W, ¬ T.Countable → ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ¬ H.Adj x y)
    (col : H.edgeSet → ℕ) : MonochromaticInducedMatching H col := by
  choose L hL using fun i : W => im_pigeon (fun x => (c x i, c i x)) Set.univ hW
  -- a colour that survives removal of any countable set
  have hk : ∀ i, ∃ k, ∀ S : Set W, S.Countable → ∃ x y, x ∉ S ∧ y ∉ S ∧
      (c x i, c i x) = L i ∧ (c y i, c i y) = L i ∧
      ∃ h : H.Adj x y, col ⟨s(x, y), h⟩ = k := by
    intro i
    by_contra hcon
    push Not at hcon
    choose S hS hbad using hcon
    have hU : (⋃ k, S k).Countable := Set.countable_iUnion hS
    have hD : ¬ ({x | x ∈ Set.univ ∧ (c x i, c i x) = L i} \ ⋃ k, S k).Countable := by
      intro h
      exact hL i ((h.union hU).mono (by
        intro x hx
        by_cases hxU : x ∈ ⋃ k, S k
        · exact Or.inr hxU
        · exact Or.inl ⟨hx, hxU⟩))
    obtain ⟨x, hx, y, hy, hxy⟩ := h1 _ hD
    exact hbad (col ⟨s(x, y), hxy⟩) x y (fun h => hx.2 (Set.mem_iUnion.2 ⟨_, h⟩))
      (fun h => hy.2 (Set.mem_iUnion.2 ⟨_, h⟩)) hx.1.2 hy.1.2 hxy rfl
  choose K hK using hk
  obtain ⟨⟨l, k⟩, hJ⟩ := im_pigeon (fun i => (L i, K i)) Set.univ hW
  obtain ⟨v, hv, hind⟩ := im_indep H h2 _ hJ
  have hvL : ∀ n, L (v n) = l := fun n => congrArg Prod.fst (hv n).2
  have hvK : ∀ n, K (v n) = k := fun n => congrArg Prod.snd (hv n).2
  have key : ∀ m n x y, m ≠ n → x ≠ y → (c x (v m), c (v m) x) = l →
      (c y (v n), c (v n) y) = l → ¬ H.Adj x y := by
    intro m n x y hmn hxy hx hy hadj
    have := hx.trans hy.symm
    exact hc x y (v m) (v n) hadj (hind m n hmn).1 (hind m n hmn).2 (congrArg Prod.fst this)
  obtain ⟨g, hgP, hgr⟩ := exists_seq_of_forall_finset_exists
    (fun q : ℕ × W × W => (c q.2.1 (v q.1), c (v q.1) q.2.1) = l ∧
      (c q.2.2 (v q.1), c (v q.1) q.2.2) = l ∧
      ∃ h : H.Adj q.2.1 q.2.2, col ⟨s(q.2.1, q.2.2), h⟩ = k)
    (fun q r => q.1 < r.1 ∧ q.2.1 ≠ r.2.1 ∧ q.2.1 ≠ r.2.2 ∧ q.2.2 ≠ r.2.1 ∧ q.2.2 ≠ r.2.2)
    (by
      classical
      intro s _
      let n := s.sup (fun q => q.1) + 1
      let S : Set W := ↑(s.image (fun q => q.2.1) ∪ s.image (fun q => q.2.2))
      have hSc : S.Countable := Finset.countable_toSet _
      obtain ⟨x, y, hx, hy, hx', hy', hadj, hcol⟩ := hK (v n) S hSc
      refine ⟨(n, x, y), ⟨hx'.trans (hvL n), hy'.trans (hvL n), hadj, hcol.trans (hvK n)⟩, ?_⟩
      intro q hq
      have ha : q.2.1 ∈ S := by
        simp only [S, Finset.coe_union, Finset.coe_image]
        exact Or.inl ⟨q, hq, rfl⟩
      have hb : q.2.2 ∈ S := by
        simp only [S, Finset.coe_union, Finset.coe_image]
        exact Or.inr ⟨q, hq, rfl⟩
      refine ⟨Nat.lt_succ_of_le (Finset.le_sup (f := fun q : ℕ × W × W => q.1) hq), ?_, ?_, ?_, ?_⟩
      · exact fun e => hx (Set.mem_of_eq_of_mem (Eq.symm e) ha)
      · exact fun e => hy (Set.mem_of_eq_of_mem (Eq.symm e) ha)
      · exact fun e => hx (Set.mem_of_eq_of_mem (Eq.symm e) hb)
      · exact fun e => hy (Set.mem_of_eq_of_mem (Eq.symm e) hb))
  let f : ℕ × Bool → W := fun p => if p.2 then (g p.1).2.2 else (g p.1).2.1
  have hfl : ∀ p : ℕ × Bool, (c (f p) (v (g p.1).1), c (v (g p.1).1) (f p)) = l := by
    rintro ⟨n, b⟩
    cases b
    · exact (hgP n).1
    · exact (hgP n).2.1
  have hflt : ∀ p q : ℕ × Bool, p.1 < q.1 → f p ≠ f q := by
    rintro ⟨m, a⟩ ⟨n, b⟩ hmn
    have := (hgr m n hmn).2
    cases a <;> cases b
    · exact this.1
    · exact this.2.1
    · exact this.2.2.1
    · exact this.2.2.2
  have hfne : ∀ p q : ℕ × Bool, p.1 ≠ q.1 → f p ≠ f q := by
    intro p q h
    rcases lt_or_gt_of_ne h with h | h
    · exact hflt p q h
    · exact (hflt q p h).symm
  have hgne : ∀ m n, m ≠ n → (g m).1 ≠ (g n).1 := by
    intro m n h
    rcases lt_or_gt_of_ne h with h | h
    · exact (hgr m n h).1.ne
    · exact (hgr n m h).1.ne'
  have hedge : ∀ n, H.Adj (f (n, false)) (f (n, true)) := fun n => (hgP n).2.2.1
  have hfinj : Function.Injective f := by
    rintro ⟨m, a⟩ ⟨n, b⟩ he
    by_cases hmn : m = n
    · subst hmn
      cases a <;> cases b
      · rfl
      · exact absurd he (hedge m).ne
      · exact absurd he.symm (hedge m).ne
      · rfl
    · exact absurd he (hfne _ _ hmn)
  refine ⟨k, ⟨f, hfinj⟩, ?_, ?_⟩
  · rintro ⟨m, a⟩ ⟨n, b⟩
    change H.Adj (f (m, a)) (f (n, b)) ↔ m = n ∧ a ≠ b
    constructor
    · intro hadj
      have hmn : m = n := by
        by_contra hmn
        exact key _ _ _ _ (hgne m n hmn) (hfne (m, a) (n, b) hmn) (hfl (m, a)) (hfl (n, b)) hadj
      refine ⟨hmn, ?_⟩
      rintro rfl
      subst hmn
      exact hadj.ne rfl
    · rintro ⟨rfl, hab⟩
      cases a <;> cases b
      · exact absurd rfl hab
      · exact hedge m
      · exact (hedge m).symm
      · exact absurd rfl hab
  · intro i
    obtain ⟨h, hcol⟩ := (hgP i).2.2
    exact ⟨⟨s((g i).2.1, (g i).2.2), h⟩, rfl, hcol⟩

theorem im_main {V : Type*} (F : SimpleGraph V) (hF : ¬ NatColor F) (hF' : ¬ NatColor (Compl F))
    (c : V → V → ℕ)
    (hc : ∀ a a' b b', F.Adj a a' → b ≠ b' → ¬ F.Adj b b' → c a b ≠ c a' b')
    (Y : Set V) (hY : ¬ Y.Countable) (col : (F.induce Y).edgeSet → ℕ) :
    MonochromaticInducedMatching (F.induce Y) col := by
  have himg : ∀ T : Set Y, ¬ T.Countable → ¬ (Subtype.val '' T).Countable := by
    intro T hT h
    exact hT (Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn h)
  refine im_core (F.induce Y) ?_ (fun a b => c a b) ?_ ?_ ?_ col
  · intro h
    apply hY
    have := h.image (Subtype.val : Y → V)
    simpa using this
  · intro a a' b b' h1 h2 h3
    exact hc a a' b b' h1 (fun e => h2 (Subtype.ext e)) h3
  · intro T hT
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, hn⟩ :=
      im_noclique (Compl F) (by rwa [im_compl_compl]) (fun a b => c b a) (by
        intro a a' b b' h1 h2 h3
        have h4 : F.Adj b b' := by
          by_contra h
          exact h3 ⟨h2, h⟩
        exact hc b b' a a' h4 h1.1 h1.2) _ (himg T hT)
    refine ⟨x, hx, y, hy, ?_⟩
    by_contra h
    exact hn ⟨hxy, h⟩
  · intro T hT
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy, hn⟩ := im_noclique F hF' c hc _ (himg T hT)
    exact ⟨x, hx, y, hy, fun e => hxy (congrArg _ e), hn⟩

end Prove2MeSoukupInducedMatchingShortOrders.Proof_induced_matching

open Prove2MeSoukupInducedMatchingShortOrders.Proof_induced_matching

theorem Prove2MeSoukupInducedMatchingShortOrders.induced_matching {V : Type*} (G : SimpleGraph V) (hV : Cardinal.mk V=Cardinal.aleph 1)
    (h : Witness G) (b : Bool) (Y : Set V) (hY : Cardinal.aleph0 < Cardinal.mk Y) :
    let H := (factor G b).induce Y
    ∀ c : H.edgeSet → ℕ, MonochromaticInducedMatching H c := by
  intro H col
  have hY' : ¬ Y.Countable := by
    intro h
    exact absurd (Cardinal.le_aleph0_iff_set_countable.2 h) (not_le.2 hY)
  obtain ⟨h1, h2, p, hp⟩ := h
  have hp' : ∀ a a' b b', G.Adj a a' → b ≠ b' → ¬ G.Adj b b' → p (a, b) ≠ p (a', b') := by
    intro a a' b b' h1 h2 h3
    exact hp (a, b) (a', b') ⟨fun e => h2 (congrArg Prod.snd e), h1, h2, h3⟩
  cases b
  · exact im_main G h1 h2 (fun a b => p (a, b)) hp' Y hY' col
  · refine im_main (Compl G) h2 (by rwa [im_compl_compl]) (fun a b => p (b, a)) ?_ Y hY' col
    intro a a' b b' h1 h2 h3
    have h4 : G.Adj b b' := by
      by_contra h
      exact h3 ⟨h2, h⟩
    exact hp' b b' a a' h4 h1.1 h1.2
