-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeMobileGeneralPositionComplexity.Proof_mobile_cover_complexity.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeMobileGeneralPositionComplexity

open Prove2MeMobileGeneralPositionComplexity

open scoped BigOperators

namespace Prove2MeMobileGeneralPositionComplexity.Proof_mobile_cover_complexity

abbrev XR (m q : ℕ) := Fin m → Fin m → Fin q → Fin q → Prop
abbrev XT (m q : ℕ) := Fin m → Fin q → Prop
theorem walk_zero_iff {n : ℕ} (E : Fin n → Fin n → Prop) (u v : Fin n) :
    Walk E u v 0 ↔ u = v := by
  constructor
  · rintro ⟨p, h0, h1, -⟩
    rw [← h0, ← h1]; rfl
  · rintro rfl
    exact ⟨fun _ => u, rfl, rfl, fun i => i.elim0⟩
theorem walk_one_iff {n : ℕ} (E : Fin n → Fin n → Prop) (u v : Fin n) :
    Walk E u v 1 ↔ E u v := by
  constructor
  · rintro ⟨p, h0, h1, h⟩
    have := h 0
    simpa [h0, ← h1] using this
  · intro h
    refine ⟨fun i => if i = 0 then u else v, by simp, by simp, ?_⟩
    intro i
    fin_cases i
    simpa using h
theorem walk_snoc {n : ℕ} (E : Fin n → Fin n → Prop) (u v w : Fin n) (d : ℕ)
    (h : Walk E u v d) (hvw : E v w) : Walk E u w (d+1) := by
  obtain ⟨p, h0, h1, hp⟩ := h
  refine ⟨Fin.snoc p w, ?_, ?_, ?_⟩
  · have : (0 : Fin (d+1+1)) = (0 : Fin (d+1)).castSucc := rfl
    rw [this, Fin.snoc_castSucc]; exact h0
  · simp
  · intro i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
      exact hp j
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, h1]
      exact hvw
theorem gp_of_clique {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (h : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) : GeneralPosition G.Adj S := by
  intro u hu v hv w hw huv huw hvw ⟨a, b, ha, hb, hd⟩
  have h1 := hd 1 ((walk_one_iff _ _ _).2 (h u hu w hw huw))
  rcases Nat.eq_zero_or_pos a with rfl | hapos
  · exact huv ((walk_zero_iff _ _ _).1 ha)
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · exact hvw ((walk_zero_iff _ _ _).1 hb)
  omega
theorem clique_of_gp_universal {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (x : Fin n) (hx : x ∈ S) (hux : ∀ y, x ≠ y → G.Adj x y) (hS : GeneralPosition G.Adj S) :
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v := by
  intro u hu w hw huw
  by_contra hadj
  have hxu : x ≠ u := by rintro rfl; exact hadj (hux w huw)
  have hxw : x ≠ w := by rintro rfl; exact hadj ((hux u (Ne.symm huw)).symm)
  apply hS u hu x hx w hw (Ne.symm hxu) huw hxw
  refine ⟨1, 1, (walk_one_iff _ _ _).2 (hux u hxu).symm, (walk_one_iff _ _ _).2 (hux w hxw), ?_⟩
  intro d hd
  rcases d with _ | _ | d
  · exact absurd ((walk_zero_iff _ _ _).1 hd) huw
  · exact absurd ((walk_one_iff _ _ _).1 hd) hadj
  · omega
theorem run_zero (M : Machine) (w : List Bool) :
    run M w 0 = some (Turing.TM0.init (w.map (symbol M.extra)), 0) := rfl
theorem run_succ (M : Machine) (w : List Bool) (t : ℕ) :
    run M w (t+1) = next M (run M w t) := by
  unfold run
  rw [Function.iterate_succ_apply']
def applyStmt {Γ : Type} [Inhabited Γ] (a : Turing.TM0.Stmt Γ) (T : Turing.Tape Γ) :
    Turing.Tape Γ :=
  match a with
  | .move d => T.move d
  | .write s => T.write s
theorem next_some (M : Machine) (q : Fin (M.states+1)) (T : Turing.Tape (Alphabet M.extra))
    (h : ℤ) (q' : Fin (M.states+1)) (a)
    (hδ : M.δ q T.head = some (q', a)) :
    next M (some (⟨q, T⟩, h)) = some (⟨q', applyStmt a T⟩, headAfter a h) := by
  cases a <;> simp [next, hδ, Turing.TM0.step, applyStmt]
theorem next_none (M : Machine) (q : Fin (M.states+1)) (T : Turing.Tape (Alphabet M.extra))
    (h : ℤ) (hδ : M.δ q T.head = none) :
    next M (some (⟨q, T⟩, h)) = none := by
  simp [next, hδ]
theorem next_none' (M : Machine) : next M none = none := rfl
def bankGraph {b : ℕ} (B : SimpleGraph (Fin b)) (L : ℕ) : SimpleGraph (Fin (b+L)) where
  Adj x y := x ≠ y ∧ (b ≤ x.val ∨ b ≤ y.val ∨
    ∃ hx : x.val < b, ∃ hy : y.val < b, B.Adj ⟨x, hx⟩ ⟨y, hy⟩)
  symm := by
    constructor
    rintro x y ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | ⟨hx, hy, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨hy, hx, h.symm⟩)
  loopless := ⟨fun x h => h.1 rfl⟩
theorem bankGraph_universal {b : ℕ} (B : SimpleGraph (Fin b)) (L : ℕ) (x : Fin (b+L))
    (hx : b ≤ x.val) : ∀ y, x ≠ y → (bankGraph B L).Adj x y :=
  fun _ h => ⟨h, Or.inl hx⟩
theorem bankGraph_majority {b : ℕ} (B : SimpleGraph (Fin b)) (L : ℕ) (hL : b < L) :
    UniversalMajority (bankGraph B L) := by
  unfold UniversalMajority
  have hsub : (Finset.univ.filter (fun x : Fin (b+L) => b ≤ x.val) : Set (Fin (b+L))) ⊆
      {u | ∀ v : Fin (b+L), u ≠ v → (bankGraph B L).Adj u v} := by
    intro x hx
    simp at hx
    exact bankGraph_universal B L x hx
  have hcard : (Finset.univ.filter (fun x : Fin (b+L) => b ≤ x.val)).card = L := by
    have : (Finset.univ.filter (fun x : Fin (b+L) => b ≤ x.val)) =
        (Finset.univ : Finset (Fin L)).image (Fin.natAdd b) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hx
        exact ⟨⟨x.val - b, by omega⟩, Fin.ext (by simp; omega)⟩
      · rintro ⟨i, rfl⟩
        simp
    rw [this, Finset.card_image_of_injective _ (Fin.natAdd_injective _ _)]; simp
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hcard] at this
  omega
theorem bankGraph_diam {b : ℕ} (B : SimpleGraph (Fin b)) (L : ℕ) (hL : 0 < L)
    (x y : Fin b) (hxy : x ≠ y) (hna : ¬ B.Adj x y) : DiameterTwo (bankGraph B L) := by
  refine ⟨⟨Fin.castAdd L x, Fin.castAdd L y, ?_, ?_⟩, ?_⟩
  · intro h; apply hxy; simpa [Fin.ext_iff] using h
  · rintro ⟨-, h | h | ⟨hx, hy, h⟩⟩
    · simp at h; omega
    · simp at h; omega
    · exact hna (by simpa using h)
  · intro u v
    by_cases huv : u = v
    · exact Or.inl huv
    by_cases hadj : (bankGraph B L).Adj u v
    · exact Or.inr (Or.inl hadj)
    right; right
    have hu : u.val < b := by
      by_contra h; exact hadj ⟨huv, Or.inl (by omega)⟩
    have hv : v.val < b := by
      by_contra h; exact hadj ⟨huv, Or.inr (Or.inl (by omega))⟩
    refine ⟨⟨b, by omega⟩, ⟨?_, Or.inr (Or.inl le_rfl)⟩, ⟨?_, Or.inl le_rfl⟩⟩
    · intro h; rw [Fin.ext_iff] at h; simp at h; omega
    · intro h; rw [Fin.ext_iff] at h; simp at h; omega
theorem bank_mem_of_card {b L : ℕ} (S : Finset (Fin (b+L))) (h : b < S.card) :
    ∃ x ∈ S, b ≤ x.val := by
  by_contra hc
  push Not at hc
  have hsub : S ⊆ (Finset.univ : Finset (Fin b)).image (Fin.castAdd L) := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨x.val, hc x hx⟩, Fin.ext (by simp)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Fin.castAdd_injective _ _)] at this
  simp at this
  omega
theorem bank_gp_iff_clique {b : ℕ} (B : SimpleGraph (Fin b)) (L : ℕ) (S : Finset (Fin (b+L)))
    (h : b < S.card) :
    GeneralPosition (bankGraph B L).Adj S ↔ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (bankGraph B L).Adj u v := by
  constructor
  · intro hS
    obtain ⟨x, hx, hxb⟩ := bank_mem_of_card S h
    exact clique_of_gp_universal _ S x hx (bankGraph_universal B L x hxb) hS
  · exact gp_of_clique _ S
abbrev SlotV (m q : ℕ) := (Fin m × Fin (q+1)) ⊕ (Fin 4 ⊕ Fin 2)
def slotRel {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) :
    SlotV m q → SlotV m q → Prop
  | .inl (v, c), .inl (v', c') => v ≠ v' ∧
      ∀ a b, c = Fin.castSucc a → c' = Fin.castSucc b → X v v' a b ∧ X v' v b a
  | .inr (.inr _), .inl _ => True
  | .inr (.inl md), .inr (.inr lk) =>
      (md = 0 ∧ lk = 0) ∨ (md = 1 ∧ lk = 0) ∨ md = 2 ∨ (md = 3 ∧ lk = 1)
  | .inr (.inl md), .inl (v, c) =>
      (md = 0 ∧ c = (s v).castSucc) ∨ (md = 1 ∧ c ≠ Fin.last q) ∨
      (md = 2 ∧ ((∃ a, c = Fin.castSucc a ∧ t v a) ∨ c = Fin.last q)) ∨ md = 3
  | _, _ => False
def slotGraph {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) :
    SimpleGraph (SlotV m q) :=
  SimpleGraph.fromRel (slotRel X s t)
def slotOf {m q : ℕ} : SlotV m q → Fin (m+2)
  | .inl (v, _) => v.castSucc.castSucc
  | .inr (.inl _) => Fin.last m |>.castSucc
  | .inr (.inr _) => Fin.last (m+1)
theorem slotGraph_same_slot {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (x y : SlotV m q) (h : slotOf x = slotOf y) : ¬ (slotGraph X s t).Adj x y := by
  rintro ⟨hne, hr⟩
  rcases x with ⟨v, c⟩ | md | lk <;> rcases y with ⟨v', c'⟩ | md' | lk'
  · have hv : v = v' := by simpa [slotOf, Fin.ext_iff] using h
    subst hv
    rcases hr with ⟨h1, -⟩ | ⟨h1, -⟩ <;> exact h1 rfl
  · simp [slotOf, Fin.ext_iff] at h; omega
  · simp [slotOf, Fin.ext_iff] at h; omega
  · simp [slotOf, Fin.ext_iff] at h; omega
  · rcases hr with h1 | h1 <;> exact h1
  · simp [slotOf, Fin.ext_iff] at h
  · simp [slotOf, Fin.ext_iff] at h; omega
  · simp [slotOf, Fin.ext_iff] at h
  · rcases hr with h1 | h1 <;> exact h1
theorem slotGraph_clique_card {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (S : Finset (SlotV m q)) (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (slotGraph X s t).Adj u v) :
    S.card ≤ m + 2 := by
  have : Set.InjOn slotOf (S : Set (SlotV m q)) := by
    intro x hx y hy hxy
    by_contra hne
    exact slotGraph_same_slot X s t x y hxy (hS x hx y hy hne)
  have := Finset.card_le_card_of_injOn slotOf (fun x _ => Finset.mem_univ (slotOf x)) this
  simpa using this
def ProperCol {m q : ℕ} (X : XR m q) (c : Fin m → Fin q) : Prop :=
  ∀ u v, u ≠ v → X u v (c u) (c v)
def RecolStep {m q : ℕ} (X : XR m q) (c c' : Fin m → Fin q) : Prop :=
  ProperCol X c ∧ ProperCol X c' ∧ ∃ v, ∀ u, u ≠ v → c u = c' u
structure SlotCfg (m q : ℕ) where
  md : Fin 4
  lk : Fin 2
  d : Fin m → Fin (q+1)
def modeLockOK (md : Fin 4) (lk : Fin 2) : Prop :=
  (md = 0 ∧ lk = 0) ∨ (md = 1 ∧ lk = 0) ∨ md = 2 ∨ (md = 3 ∧ lk = 1)
def modeDataOK (md : Fin 4) (c : Fin (q+1)) (sv : Fin q) (tv : Fin q → Prop) : Prop :=
  (md = 0 ∧ c = sv.castSucc) ∨ (md = 1 ∧ c ≠ Fin.last q) ∨
      (md = 2 ∧ ((∃ a, c = Fin.castSucc a ∧ tv a) ∨ c = Fin.last q)) ∨ md = 3
def SlotCfg.Valid {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) (C : SlotCfg m q) :
    Prop :=
  modeLockOK C.md C.lk ∧ (∀ v, modeDataOK C.md (C.d v) (s v) (t v)) ∧
  ∀ v v', v ≠ v' → ∀ a b, C.d v = Fin.castSucc a → C.d v' = Fin.castSucc b → X v v' a b
def SlotCfg.Jump {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) (C C' : SlotCfg m q) :
    Prop :=
  C.Valid X s t ∧ C'.Valid X s t ∧
  ((C.lk = C'.lk ∧ C.d = C'.d) ∨ (C.md = C'.md ∧ C.d = C'.d) ∨
   (C.md = C'.md ∧ C.lk = C'.lk ∧ ∃ v, ∀ u, u ≠ v → C.d u = C'.d u))
def SlotCfg.Covers {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) (C0 : SlotCfg m q) :
    Prop :=
  C0.Valid X s t ∧
  (∀ md, ∃ C, Relation.ReflTransGen (SlotCfg.Jump X s t) C0 C ∧ C.md = md) ∧
  (∀ lk, ∃ C, Relation.ReflTransGen (SlotCfg.Jump X s t) C0 C ∧ C.lk = lk) ∧
  (∀ v c, ∃ C, Relation.ReflTransGen (SlotCfg.Jump X s t) C0 C ∧ C.d v = c)
theorem valid_sim {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) (c : Fin m → Fin q)
    (hc : ProperCol X c) : SlotCfg.Valid X s t ⟨1, 0, fun v => (c v).castSucc⟩ := by
  refine ⟨by simp [modeLockOK], fun v => ?_, fun v v' hv a b h1 h2 => ?_⟩
  · right; left
    exact ⟨rfl, Fin.castSucc_ne_last _⟩
  · have e1 := Fin.castSucc_injective _ h1
    have e2 := Fin.castSucc_injective _ h2
    rw [← e1, ← e2]; exact hc v v' hv
theorem sim_path {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (a b : Fin m → Fin q) (h : Relation.ReflTransGen (RecolStep X) a b) :
    Relation.ReflTransGen (SlotCfg.Jump X s t) ⟨1, 0, fun v => (a v).castSucc⟩
      ⟨1, 0, fun v => (b v).castSucc⟩ := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨h1, h2, v, hv⟩ := hst
    refine Relation.ReflTransGen.tail ih ⟨valid_sim X s t _ h1, valid_sim X s t _ h2, ?_⟩
    right; right
    exact ⟨rfl, rfl, v, fun u hu => by simp [hv u hu]⟩
def bridgeD {m q : ℕ} (e : Fin m → Fin q) (k : ℕ) : Fin m → Fin (q+1) :=
  fun v => if v.val < k then Fin.last q else (e v).castSucc
theorem valid_bridge {m q : ℕ} (X : XR m q) (s : Fin m → Fin q)
    (t : XT m q) (e : Fin m → Fin q)
    (ht : ProperCol X e) (hF : ∀ v, t v (e v)) (k : ℕ) :
    SlotCfg.Valid X s t ⟨2, 0, bridgeD e k⟩ := by
  refine ⟨by simp [modeLockOK], fun v => ?_, fun v v' hv a b h1 h2 => ?_⟩
  · right; right; left
    refine ⟨rfl, ?_⟩
    dsimp only [bridgeD]; split_ifs
    · right; rfl
    · left; exact ⟨_, rfl, hF v⟩
  · dsimp only [bridgeD] at h1 h2
    split_ifs at h1 h2
    · exact absurd h1.symm (Fin.castSucc_ne_last _)
    · exact absurd h1.symm (Fin.castSucc_ne_last _)
    · exact absurd h2.symm (Fin.castSucc_ne_last _)
    · have e1 := Fin.castSucc_injective _ h1
      have e2 := Fin.castSucc_injective _ h2
      rw [← e1, ← e2]; exact ht v v' hv
theorem bridge_path {m q : ℕ} (X : XR m q) (s : Fin m → Fin q)
    (t : XT m q) (e : Fin m → Fin q)
    (ht : ProperCol X e) (hF : ∀ v, t v (e v)) (k : ℕ) :
    Relation.ReflTransGen (SlotCfg.Jump X s t) ⟨2, 0, bridgeD e 0⟩ ⟨2, 0, bridgeD e k⟩ := by
  induction k with
  | zero => exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine Relation.ReflTransGen.tail ih
      ⟨valid_bridge X s t e ht hF _, valid_bridge X s t e ht hF _, ?_⟩
    by_cases hk : k < m
    · right; right
      refine ⟨rfl, rfl, ⟨k, hk⟩, fun u hu => ?_⟩
      have : u.val ≠ k := fun h => hu (Fin.ext h)
      dsimp only [bridgeD]
      split_ifs with h1 h2 <;> first | rfl | omega
    · right; left
      refine ⟨rfl, ?_⟩
      funext u
      have := u.isLt
      dsimp only [bridgeD]
      split_ifs with h1 h2 <;> first | rfl | omega
theorem valid_sweep {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) (v : Fin m)
    (c : Fin (q+1)) : SlotCfg.Valid X s t ⟨3, 1, Function.update (fun _ => Fin.last q) v c⟩ := by
  refine ⟨by simp [modeLockOK], fun u => by simp [modeDataOK], fun u u' huu a b h1 h2 => ?_⟩
  exfalso
  by_cases hu : u = v
  · subst hu
    simp only [Function.update_of_ne (Ne.symm huu)] at h2
    exact Fin.castSucc_ne_last _ h2.symm
  · simp only [Function.update_of_ne hu] at h1
    exact Fin.castSucc_ne_last _ h1.symm
theorem reach_to_covers {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (hs : ProperCol X s) (e : Fin m → Fin q)
    (h : Relation.ReflTransGen (RecolStep X) s e) (hF : ∀ v, t v (e v)) :
    SlotCfg.Covers X s t ⟨0, 0, fun v => (s v).castSucc⟩ := by
  have ht : ProperCol X e := by
    rcases Relation.ReflTransGen.cases_tail h with h | ⟨b, -, h⟩
    · rw [h]; exact hs
    · exact h.2.1
  have hall : bridgeD e m = fun _ => Fin.last q := by
    funext v; simp [bridgeD, v.isLt]
  have v0 : SlotCfg.Valid X s t ⟨0, 0, fun v => (s v).castSucc⟩ := by
    refine ⟨by simp [modeLockOK], fun v => by simp [modeDataOK], fun v v' hv a b h1 h2 => ?_⟩
    have e1 := Fin.castSucc_injective _ h1
    have e2 := Fin.castSucc_injective _ h2
    rw [← e1, ← e2]; exact hs v v' hv
  have vb := valid_bridge X s t e ht hF m
  rw [hall] at vb
  have v21 : SlotCfg.Valid X s t ⟨2, 1, fun _ => Fin.last q⟩ :=
    ⟨by simp [modeLockOK], vb.2.1, vb.2.2⟩
  have v31 : SlotCfg.Valid X s t ⟨3, 1, fun _ => Fin.last q⟩ :=
    ⟨by simp [modeLockOK], fun u => by simp [modeDataOK], fun _ _ _ a b h1 _ => absurd h1.symm (Fin.castSucc_ne_last _)⟩
  have p1 : Relation.ReflTransGen (SlotCfg.Jump X s t) ⟨0, 0, fun v => (s v).castSucc⟩
      ⟨1, 0, fun v => (s v).castSucc⟩ :=
    Relation.ReflTransGen.single ⟨v0, valid_sim X s t s hs, Or.inl ⟨rfl, rfl⟩⟩
  have p2 := p1.trans (sim_path X s t s e h)
  have hb0 : bridgeD e 0 = fun v => (e v).castSucc := by funext v; simp [bridgeD]
  have p3 : Relation.ReflTransGen (SlotCfg.Jump X s t) ⟨0, 0, fun v => (s v).castSucc⟩
      ⟨2, 0, bridgeD e 0⟩ := by
    refine p2.tail ⟨valid_sim X s t e ht, valid_bridge X s t e ht hF 0, Or.inl ⟨rfl, ?_⟩⟩
    rw [hb0]
  have p4 := p3.trans (bridge_path X s t e ht hF m)
  rw [hall] at p4
  have p5 : Relation.ReflTransGen (SlotCfg.Jump X s t) ⟨0, 0, fun v => (s v).castSucc⟩
      ⟨3, 1, fun _ => Fin.last q⟩ :=
    (p4.tail ⟨vb, v21, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩).tail ⟨v21, v31, Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨v0, fun md => ?_, fun lk => ?_, fun v c => ?_⟩
  · fin_cases md
    · exact ⟨_, Relation.ReflTransGen.refl, rfl⟩
    · exact ⟨_, p2, rfl⟩
    · exact ⟨_, p3, rfl⟩
    · exact ⟨_, p5, rfl⟩
  · fin_cases lk
    · exact ⟨_, Relation.ReflTransGen.refl, rfl⟩
    · exact ⟨_, p5, rfl⟩
  · refine ⟨_, p5.tail ⟨v31, valid_sweep X s t v c, Or.inr (Or.inr ⟨rfl, rfl, v, ?_⟩)⟩, by simp⟩
    intro u hu; simp [Function.update, hu]
theorem jump_symm {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C C' : SlotCfg m q}
    (h : SlotCfg.Jump X s t C C') : SlotCfg.Jump X s t C' C := by
  obtain ⟨h1, h2, h3 | h3 | ⟨a, b, v, hv⟩⟩ := h
  · exact ⟨h2, h1, Or.inl ⟨h3.1.symm, h3.2.symm⟩⟩
  · exact ⟨h2, h1, Or.inr (Or.inl ⟨h3.1.symm, h3.2.symm⟩)⟩
  · exact ⟨h2, h1, Or.inr (Or.inr ⟨a.symm, b.symm, v, fun u hu => (hv u hu).symm⟩)⟩
def ReachAcc {m q : ℕ} (X : XR m q) (s : Fin m → Fin q)
    (t : XT m q) : Prop :=
  ∃ c, Relation.ReflTransGen (RecolStep X) s c ∧ ∀ v, t v (c v)
def ClaimInv {m q : ℕ} (X : XR m q) (s : Fin m → Fin q)
    (t : XT m q) (C : SlotCfg m q) : Prop :=
  ReachAcc X s t ∨ ((C.md = 0 ∨ C.md = 1) ∧ ∃ c : Fin m → Fin q, C.d = (fun v => (c v).castSucc) ∧
      Relation.ReflTransGen (RecolStep X) s c)
theorem valid_low_lk {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (h : C.Valid X s t) (hmd : C.md = 0 ∨ C.md = 1) : C.lk = 0 := by
  obtain ⟨hml, -, -⟩ := h
  unfold modeLockOK at hml
  rcases hmd with hmd | hmd <;> rw [hmd] at hml <;> simp at hml <;> exact hml
theorem valid_low_ne4 {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (h : C.Valid X s t) (hmd : C.md = 0 ∨ C.md = 1) (v : Fin m) : C.d v ≠ Fin.last q := by
  obtain ⟨-, hd, -⟩ := h
  have := hd v
  unfold modeDataOK at this
  rcases hmd with hmd | hmd <;> rw [hmd] at this <;> simp at this
  · rw [this]; exact Fin.castSucc_ne_last _
  · exact this
theorem valid_low_proper {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (h : C.Valid X s t) (hmd : C.md = 0 ∨ C.md = 1) (c : Fin m → Fin q)
    (hc : C.d = fun v => (c v).castSucc) : ProperCol X c := by
  intro u v huv
  exact h.2.2 u v huv _ _ (by rw [hc]) (by rw [hc])
theorem low_repr {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (h : C.Valid X s t) (hmd : C.md = 0 ∨ C.md = 1) :
    ∃ c : Fin m → Fin q, C.d = fun v => (c v).castSucc := by
  refine ⟨fun v => (C.d v).castPred (valid_low_ne4 h hmd v), ?_⟩
  funext v; simp
theorem low_or_high (x : Fin 4) : (x = 0 ∨ x = 1) ∨ (x = 2 ∨ x = 3) := by
  fin_cases x <;> simp
theorem valid_3_lk {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (h : C.Valid X s t) (hmd : C.md = 3) : C.lk = 1 := by
  obtain ⟨hml, -, -⟩ := h
  unfold modeLockOK at hml
  rw [hmd] at hml; simpa using hml
theorem valid_2_d {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (h : C.Valid X s t) (hmd : C.md = 2) (v : Fin m) : (∃ a, C.d v = Fin.castSucc a ∧ t v a) ∨ C.d v = Fin.last q := by
  have := h.2.1 v
  unfold modeDataOK at this
  rw [hmd] at this; simpa using this
theorem low_not_high {x : Fin 4} (h1 : x = 0 ∨ x = 1) (h2 : x = 2 ∨ x = 3) : False := by
  rcases h1 with e | e <;> rcases h2 with f | f <;> rw [e] at f <;> exact absurd f (by decide)
theorem inv_step {m q : ℕ} {X : XR m q} {s : Fin m → Fin q}
    {t : XT m q} {C C' : SlotCfg m q}
    (hJ : SlotCfg.Jump X s t C C') (hP : ClaimInv X s t C) : ClaimInv X s t C' := by
  obtain ⟨hv, hv', hcase⟩ := hJ
  rcases hP with hP | ⟨hl, c, hc, hr⟩
  · exact Or.inl hP
  rcases low_or_high C'.md with hl' | hh'
  · right
    obtain ⟨c', hc'⟩ := low_repr hv' hl'
    refine ⟨hl', c', hc', ?_⟩
    by_cases hd : C.d = C'.d
    · have : c = c' := by
        funext v
        have := congrFun hd v
        rw [hc, hc'] at this
        exact Fin.castSucc_injective _ this
      rw [← this]; exact hr
    · rcases hcase with h3 | h3 | ⟨-, -, v, hvv⟩
      · exact absurd h3.2 hd
      · exact absurd h3.2 hd
      refine hr.tail ⟨valid_low_proper hv hl c hc, valid_low_proper hv' hl' c' hc', v, ?_⟩
      intro u hu
      have := hvv u hu
      rw [hc, hc'] at this
      exact Fin.castSucc_injective _ this
  · left
    have hne : C.md ≠ C'.md := by
      rcases hl with e | e <;> rcases hh' with f | f <;> rw [e, f] <;> decide
    rcases hcase with ⟨hlk, hd⟩ | h3 | h3
    · rcases hh' with e | e
      · refine ⟨c, hr, fun v => ?_⟩
        rcases valid_2_d hv' e v with ⟨a, h1, h2⟩ | h1
        · rw [← hd, hc] at h1; rw [Fin.castSucc_injective _ h1]; exact h2
        · exact absurd (hd ▸ h1) (valid_low_ne4 hv hl v)
      · exact absurd (hlk.trans (valid_3_lk hv' e)) (by rw [valid_low_lk hv hl]; decide)
    · exact absurd h3.1 hne
    · exact absurd h3.1 hne
theorem valid_of_rtg {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C0 C : SlotCfg m q}
    (h : Relation.ReflTransGen (SlotCfg.Jump X s t) C0 C) (h0 : C0.Valid X s t) :
    C.Valid X s t := by
  induction h with
  | refl => exact h0
  | tail _ hj _ => exact hj.2.1
theorem inv_of_rtg {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C0 C : SlotCfg m q}
    (h : Relation.ReflTransGen (SlotCfg.Jump X s t) C0 C) (h0 : ClaimInv X s t C0) :
    ClaimInv X s t C := by
  induction h with
  | refl => exact h0
  | tail _ hj ih => exact inv_step hj ih
theorem rtg_rev {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C0 C : SlotCfg m q}
    (h : Relation.ReflTransGen (SlotCfg.Jump X s t) C0 C) :
    Relation.ReflTransGen (SlotCfg.Jump X s t) C C0 := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hj ih => exact Relation.ReflTransGen.head (jump_symm hj) ih
theorem slot_claim {m q : ℕ} (X : XR m q) (s : Fin m → Fin q)
    (t : XT m q) (hs : ProperCol X s) :
    (∃ C0, SlotCfg.Covers X s t C0) ↔ ReachAcc X s t := by
  constructor
  · rintro ⟨C0, hv0, hmd, -, -⟩
    obtain ⟨Cs, hs0, hsmd⟩ := hmd 0
    obtain ⟨Cw, hw0, hwmd⟩ := hmd 3
    have path := (rtg_rev hs0).trans hw0
    have hvs := valid_of_rtg hs0 hv0
    have hPs : ClaimInv X s t Cs := by
      refine Or.inr ⟨Or.inl hsmd, s, ?_, Relation.ReflTransGen.refl⟩
      funext v
      have := hvs.2.1 v
      unfold modeDataOK at this
      rw [hsmd] at this; simpa using this
    rcases inv_of_rtg path hPs with h | h
    · exact h
    · exact (low_not_high h.1 (Or.inr hwmd)).elim
  · rintro ⟨e, h, hF⟩
    exact ⟨_, reach_to_covers X s t hs e h hF⟩
def cfgSet {m q : ℕ} (C : SlotCfg m q) : Finset (SlotV m q) :=
  insert (.inr (.inl C.md)) (insert (.inr (.inr C.lk))
    (Finset.univ.image (fun v => (.inl (v, C.d v) : SlotV m q))))
theorem cfgSet_card {m q : ℕ} (C : SlotCfg m q) : (cfgSet C).card = m + 2 := by
  unfold cfgSet
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_image_of_injective]
  · simp
  · intro u v h; simp at h; exact h.1
  · simp
  · simp
theorem cfgSet_clique {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (h : C.Valid X s t) :
    ∀ x ∈ cfgSet C, ∀ y ∈ cfgSet C, x ≠ y → (slotGraph X s t).Adj x y := by
  obtain ⟨hml, hmd, hdd⟩ := h
  intro x hx y hy hxy
  refine ⟨hxy, ?_⟩
  simp only [cfgSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
  rcases hx with rfl | rfl | ⟨v, rfl⟩ <;> rcases hy with rfl | rfl | ⟨v', rfl⟩
  · exact absurd rfl hxy
  · left; exact hml
  · left; exact hmd v'
  · right; exact hml
  · exact absurd rfl hxy
  · left; trivial
  · right; exact hmd v
  · right; trivial
  · have hvv : v ≠ v' := by rintro rfl; exact hxy rfl
    left; exact ⟨hvv, fun a b h1 h2 => ⟨hdd v v' hvv a b h1 h2, hdd v' v hvv.symm b a h2 h1⟩⟩
theorem clique_slot_surj {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q}
    (S : Finset (SlotV m q)) (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (slotGraph X s t).Adj u v)
    (hc : S.card = m + 2) : ∀ i : Fin (m+2), ∃ x ∈ S, slotOf x = i := by
  have hinj : Set.InjOn slotOf (S : Set (SlotV m q)) := by
    intro x hx y hy hxy
    by_contra hne
    exact slotGraph_same_slot X s t x y hxy (hS x hx y hy hne)
  have himg : S.image slotOf = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hc]; simp
  intro i
  have : i ∈ S.image slotOf := by rw [himg]; exact Finset.mem_univ i
  simpa using this
theorem full_clique_cfg {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q}
    (S : Finset (SlotV m q)) (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (slotGraph X s t).Adj u v)
    (hc : S.card = m + 2) : ∃ C : SlotCfg m q, C.Valid X s t ∧ S = cfgSet C := by
  have hsurj := clique_slot_surj S hS hc
  obtain ⟨xm, hxm, hsm⟩ := hsurj (Fin.last m).castSucc
  obtain ⟨xl, hxl, hsl⟩ := hsurj (Fin.last (m+1))
  have hd : ∀ v : Fin m, ∃ c : Fin (q+1), (.inl (v, c) : SlotV m q) ∈ S := by
    intro v
    obtain ⟨x, hx, hsx⟩ := hsurj v.castSucc.castSucc
    rcases x with ⟨v', c⟩ | md | lk
    · have : v' = v := by simpa [slotOf, Fin.ext_iff] using hsx
      subst this; exact ⟨c, hx⟩
    · simp [slotOf, Fin.ext_iff] at hsx; omega
    · simp [slotOf, Fin.ext_iff] at hsx; omega
  choose d hdS using hd
  rcases xm with ⟨v', c⟩ | md | lk
  · simp [slotOf, Fin.ext_iff] at hsm; omega
  · rcases xl with ⟨v'', c'⟩ | md' | lk
    · simp [slotOf, Fin.ext_iff] at hsl; omega
    · simp [slotOf, Fin.ext_iff] at hsl
    · refine ⟨⟨md, lk, d⟩, ⟨?_, fun v => ?_, fun v v' hvv a b h1 h2 => ?_⟩, ?_⟩
      · rcases (hS _ hxm _ hxl (by simp)).2 with h | h
        · exact h
        · exact h.elim
      · rcases (hS _ hxm _ (hdS v) (by simp)).2 with h | h
        · exact h
        · exact h.elim
      · rcases (hS _ (hdS v) _ (hdS v') (by simp [hvv])).2 with h | h
        · exact (h.2 a b h1 h2).1
        · exact (h.2 b a h2 h1).2
      · have hsub : cfgSet ⟨md, lk, d⟩ ⊆ S := by
          intro x hx
          simp only [cfgSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and] at hx
          rcases hx with rfl | rfl | ⟨v, rfl⟩
          · exact hxm
          · exact hxl
          · exact hdS v
        exact (Finset.eq_of_subset_of_card_le hsub (by rw [hc, cfgSet_card])).symm
  · simp [slotOf, Fin.ext_iff] at hsm
@[simp] theorem mem_cfgSet_mode {m q : ℕ} (C : SlotCfg m q) (md : Fin 4) :
    (.inr (.inl md) : SlotV m q) ∈ cfgSet C ↔ md = C.md := by
  simp [cfgSet]
@[simp] theorem mem_cfgSet_lock {m q : ℕ} (C : SlotCfg m q) (lk : Fin 2) :
    (.inr (.inr lk) : SlotV m q) ∈ cfgSet C ↔ lk = C.lk := by
  simp [cfgSet]
@[simp] theorem mem_cfgSet_data {m q : ℕ} (C : SlotCfg m q) (v : Fin m) (c : Fin (q+1)) :
    (.inl (v, c) : SlotV m q) ∈ cfgSet C ↔ c = C.d v := by
  simp [cfgSet, eq_comm]
theorem cfgSet_inj {m q : ℕ} {C C' : SlotCfg m q} (h : cfgSet C = cfgSet C') : C = C' := by
  obtain ⟨md, lk, d⟩ := C
  obtain ⟨md', lk', d'⟩ := C'
  have h1 : md = md' := by
    have : (.inr (.inl md) : SlotV m q) ∈ cfgSet ⟨md', lk', d'⟩ := by rw [← h]; simp
    simpa using this
  have h2 : lk = lk' := by
    have : (.inr (.inr lk) : SlotV m q) ∈ cfgSet ⟨md', lk', d'⟩ := by rw [← h]; simp
    simpa using this
  have h3 : d = d' := by
    funext v
    have : (.inl (v, d v) : SlotV m q) ∈ cfgSet ⟨md', lk', d'⟩ := by rw [← h]; simp
    simpa using this
  subst h1 h2 h3; rfl
theorem tokenjump_to_jump {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q}
    {C C' : SlotCfg m q} (hv : C.Valid X s t) (hv' : C'.Valid X s t) (x y : SlotV m q)
    (h : cfgSet C' = insert y ((cfgSet C).erase x)) : SlotCfg.Jump X s t C C' := by
  have keep : ∀ z, z ∈ cfgSet C → z ≠ x → z ∈ cfgSet C' := by
    intro z hz hzx
    rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hzx, hz⟩)
  refine ⟨hv, hv', ?_⟩
  rcases x with ⟨v0, c0⟩ | md0 | lk0
  · right; right
    refine ⟨?_, ?_, v0, fun u hu => ?_⟩
    · have := keep (.inr (.inl C.md)) (by simp) (by simp)
      simpa using this
    · have := keep (.inr (.inr C.lk)) (by simp) (by simp)
      simpa using this
    · have := keep (.inl (u, C.d u)) (by simp) (by simp [hu])
      simpa using this
  · left
    refine ⟨?_, ?_⟩
    · have := keep (.inr (.inr C.lk)) (by simp) (by simp)
      simpa using this
    · funext u
      have := keep (.inl (u, C.d u)) (by simp) (by simp)
      simpa using this
  · right; left
    refine ⟨?_, ?_⟩
    · have := keep (.inr (.inl C.md)) (by simp) (by simp)
      simpa using this
    · funext u
      have := keep (.inl (u, C.d u)) (by simp) (by simp)
      simpa using this
theorem jump_to_tokenjump {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q}
    {C C' : SlotCfg m q} (hJ : SlotCfg.Jump X s t C C') (hne : C ≠ C') :
    ∃ x ∈ cfgSet C, ∃ y, y ∉ cfgSet C ∧ cfgSet C' = insert y ((cfgSet C).erase x) := by
  obtain ⟨md, lk, d⟩ := C
  obtain ⟨md', lk', d'⟩ := C'
  obtain ⟨-, -, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, v, hv⟩⟩ := hJ
  · simp only at h1 h2; subst h1 h2
    have hmd : md ≠ md' := by intro e; subst e; exact hne rfl
    refine ⟨.inr (.inl md), by simp, .inr (.inl md'), by simp [Ne.symm hmd], ?_⟩
    ext z
    rcases z with ⟨u, c⟩ | a | b <;> simp
  · simp only at h1 h2; subst h1 h2
    have hlk : lk ≠ lk' := by intro e; subst e; exact hne rfl
    refine ⟨.inr (.inr lk), by simp, .inr (.inr lk'), by simp [Ne.symm hlk], ?_⟩
    ext z
    rcases z with ⟨u, c⟩ | a | b <;> simp
  · simp only at h1 h2 hv; subst h1 h2
    have hdv : d v ≠ d' v := by
      intro e; apply hne
      have : d = d' := by
        funext u; by_cases hu : u = v
        · subst hu; exact e
        · exact hv u hu
      rw [this]
    refine ⟨.inl (v, d v), by simp, .inl (v, d' v), by simp [Ne.symm hdv], ?_⟩
    ext z
    rcases z with ⟨u, c⟩ | a | b
    · simp only [mem_cfgSet_data, Finset.mem_insert, Finset.mem_erase, ne_eq, Sum.inl.injEq,
        Prod.mk.injEq]
      by_cases hu : u = v
      · subst hu
        constructor
        · rintro rfl; simp
        · rintro (⟨-, h⟩ | ⟨h, h'⟩)
          · exact h
          · exact absurd ⟨rfl, h'⟩ h
      · rw [← hv u hu]
        constructor
        · intro h; right; exact ⟨fun h' => hu h'.1, h⟩
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h hu
          · exact h
    · simp
    · simp
def slotEquiv (m q : ℕ) : SlotV m q ≃ Fin (m*(q+1) + (4+2)) :=
  (Equiv.sumCongr finProdFinEquiv finSumFinEquiv).trans finSumFinEquiv
def baseGraph {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) :
    SimpleGraph (Fin (m*(q+1) + (4+2))) :=
  (slotGraph X s t).comap (slotEquiv m q).symm
theorem baseGraph_adj {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) (a b) :
    (baseGraph X s t).Adj a b ↔
      (slotGraph X s t).Adj ((slotEquiv m q).symm a) ((slotEquiv m q).symm b) :=
  Iff.rfl
theorem baseGraph_nonadj {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) (hm : 0 < m) (hq : 0 < q) :
    ∃ x y, x ≠ y ∧ ¬ (baseGraph X s t).Adj x y := by
  refine ⟨slotEquiv m q (.inl (⟨0, hm⟩, 0)), slotEquiv m q (.inl (⟨0, hm⟩, Fin.last q)), ?_, ?_⟩
  · intro h; have := (slotEquiv m q).injective h; simp [Fin.ext_iff] at this; omega
  · rw [baseGraph_adj]; simp only [Equiv.symm_apply_apply]
    exact slotGraph_same_slot X s t _ _ rfl
def hostGraph {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) :
    SimpleGraph (Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1))) :=
  bankGraph (baseGraph X s t) (m*(q+1) + (4+2) + 1)
theorem hostGraph_majority {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) :
    UniversalMajority (hostGraph X s t) :=
  bankGraph_majority _ _ (by omega)
theorem hostGraph_diam {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) (hm : 0 < m) (hq : 0 < q) :
    DiameterTwo (hostGraph X s t) := by
  obtain ⟨x, y, hxy, hna⟩ := baseGraph_nonadj X s t hm hq
  exact bankGraph_diam _ _ (by omega) x y hxy hna
theorem bank_clique_base_card {b : ℕ} (B : SimpleGraph (Fin b)) (L k : ℕ)
    (hB : ∀ T : Finset (Fin b), (∀ u ∈ T, ∀ v ∈ T, u ≠ v → B.Adj u v) → T.card ≤ k)
    (S : Finset (Fin (b+L))) (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (bankGraph B L).Adj u v) :
    (S.filter (fun x => x.val < b)).card ≤ k := by
  let T : Finset (Fin b) := Finset.univ.filter (fun y => Fin.castAdd L y ∈ S)
  have hT : S.filter (fun x => x.val < b) = T.image (Fin.castAdd L) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, T]
    constructor
    · rintro ⟨hx, hb⟩
      have heq : Fin.castAdd L ⟨x.val, hb⟩ = x := Fin.ext (by simp)
      refine ⟨⟨x.val, hb⟩, ?_, heq⟩
      rw [heq]; exact hx
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, by simp⟩
  rw [hT, Finset.card_image_of_injective _ (Fin.castAdd_injective _ _)]
  apply hB
  intro u hu v hv huv
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, T] at hu hv
  have hne : Fin.castAdd L u ≠ Fin.castAdd L v := fun h => huv (Fin.castAdd_injective _ _ h)
  obtain ⟨-, h | h | ⟨hx', hy', h⟩⟩ := hS _ hu _ hv hne
  · simp at h; omega
  · simp at h; omega
  · simpa using h
theorem baseGraph_clique_card {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (T : Finset (Fin (m*(q+1) + (4+2))))
    (hT : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (baseGraph X s t).Adj u v) : T.card ≤ m + 2 := by
  have h := slotGraph_clique_card X s t (T.map (slotEquiv m q).symm.toEmbedding) (by
    simp only [Finset.mem_map, Equiv.coe_toEmbedding]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact hT x hx y hy (by rintro rfl; exact hne rfl))
  simpa using h
theorem bank_part_card {b L : ℕ} (S : Finset (Fin (b+L))) :
    (S.filter (fun x => ¬ x.val < b)).card ≤ L := by
  have hsub : S.filter (fun x => ¬ x.val < b) ⊆
      (Finset.univ : Finset (Fin L)).image (Fin.natAdd b) := by
    intro x hx
    simp only [Finset.mem_filter] at hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨⟨x.val - b, by omega⟩, Fin.ext (by simp; omega)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Fin.natAdd_injective _ _)] at this
  simpa using this
theorem host_card_split {b L : ℕ} (S : Finset (Fin (b+L))) :
    S.card = (S.filter (fun x => x.val < b)).card + (S.filter (fun x => ¬ x.val < b)).card :=
  (Finset.card_filter_add_card_filter_not _).symm
theorem host_gp_card {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (S : Finset (Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1))))
    (hc : m*(q+1) + (4+2) < S.card) (hS : GeneralPosition (hostGraph X s t).Adj S) :
    (∀ u ∈ S, ∀ v ∈ S, u ≠ v → (hostGraph X s t).Adj u v) ∧
    (S.filter (fun x => x.val < m*(q+1) + (4+2))).card ≤ m + 2 ∧
    S.card ≤ (m*(q+1) + (4+2) + 1) + (m + 2) := by
  have hcl := (bank_gp_iff_clique _ _ S hc).1 hS
  have hb := bank_clique_base_card (baseGraph X s t) _ (m+2) (baseGraph_clique_card X s t) S hcl
  refine ⟨hcl, hb, ?_⟩
  have := host_card_split (b := m*(q+1) + (4+2)) S
  have := bank_part_card (b := m*(q+1) + (4+2)) (L := m*(q+1) + (4+2) + 1) S
  omega
theorem card_move {α : Type*} [DecidableEq α] (S : Finset α) (u v : α) (hu : u ∈ S)
    (hv : v ∉ S) : (insert v (S.erase u)).card = S.card := by
  rw [Finset.card_insert_of_notMem (fun h => hv (Finset.mem_of_mem_erase h)),
    Finset.card_erase_of_mem hu]
  have := Finset.card_pos.2 ⟨u, hu⟩
  omega
theorem schedule_card {n t : ℕ} (G : SimpleGraph (Fin n)) (S : Fin (t+1) → Finset (Fin n))
    (hmove : ∀ i : Fin t, ∃ u v : Fin n, u ∈ S i.castSucc ∧ v ∉ S i.castSucc ∧ G.Adj u v ∧
      S i.succ = insert v ((S i.castSucc).erase u)) :
    ∀ i, (S i).card = (S 0).card := by
  have key : ∀ k (hk : k < t + 1), (S ⟨k, hk⟩).card = (S 0).card := by
    intro k
    induction k with
    | zero => intro hk; rfl
    | succ k ih =>
      intro hk
      obtain ⟨u, v, hu, hv, -, heq⟩ := hmove ⟨k, by omega⟩
      have h1 : (⟨k, by omega⟩ : Fin t).succ = ⟨k+1, hk⟩ := rfl
      have h2 : (⟨k, by omega⟩ : Fin t).castSucc = ⟨k, by omega⟩ := rfl
      rw [h1] at heq
      rw [h2] at heq hu hv
      rw [heq, card_move _ _ _ hu hv, ih]
  intro i
  exact key i.val i.isLt
theorem host_adj_base {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (x y : Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)))
    (hx : x.val < m*(q+1) + (4+2)) (hy : y.val < m*(q+1) + (4+2)) :
    (hostGraph X s t).Adj x y ↔
      (slotGraph X s t).Adj ((slotEquiv m q).symm ⟨x.val, hx⟩)
        ((slotEquiv m q).symm ⟨y.val, hy⟩) := by
  constructor
  · rintro ⟨-, h | h | ⟨hx', hy', h⟩⟩
    · omega
    · omega
    · exact h
  · intro h
    refine ⟨?_, Or.inr (Or.inr ⟨hx, hy, h⟩)⟩
    rintro rfl
    exact h.ne rfl
theorem clique_insert_universal {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) (z : Fin n) (hz : ∀ y, z ≠ y → G.Adj z y) :
    ∀ u ∈ insert z S, ∀ v ∈ insert z S, u ≠ v → G.Adj u v := by
  intro u hu v hv huv
  rw [Finset.mem_insert] at hu hv
  rcases hu with rfl | hu <;> rcases hv with rfl | hv
  · exact absurd rfl huv
  · exact hz v huv
  · exact (hz u (Ne.symm huv)).symm
  · exact hS u hu v hv huv
theorem clique_subset {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Finset (Fin n)) (hTS : T ⊆ S)
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) : ∀ u ∈ T, ∀ v ∈ T, u ≠ v → G.Adj u v :=
  fun u hu v hv huv => hS u (hTS hu) v (hTS hv) huv
theorem rtg_natpath {α : Type*} (r : α → α → Prop) {a b : α} (h : Relation.ReflTransGen r a b) :
    ∃ t, ∃ p : ℕ → α, p 0 = a ∧ p t = b ∧ ∀ i < t, r (p i) (p (i+1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun i hi => by omega⟩
  | @tail b c _ hbc ih =>
    obtain ⟨t, p, h0, h1, h2⟩ := ih
    refine ⟨t+1, fun i => if i ≤ t then p i else c, by simp [h0], by simp, fun i hi => ?_⟩
    by_cases h : i < t
    · have h3 : i ≤ t := by omega
      have h4 : i + 1 ≤ t := by omega
      simp only [h3, h4, if_true]; exact h2 i h
    · have : i = t := by omega
      subst this
      simp [h1, hbc]
theorem natpath_append {α : Type*} (r : α → α → Prop) (t t' : ℕ) (p p' : ℕ → α)
    (h : ∀ i < t, r (p i) (p (i+1))) (h' : ∀ i < t', r (p' i) (p' (i+1))) (he : p t = p' 0) :
    ∃ q : ℕ → α, (∀ i ≤ t, q i = p i) ∧ (∀ i ≤ t', q (t+i) = p' i) ∧
      ∀ i < t + t', r (q i) (q (i+1)) := by
  have hq2 : ∀ i, (if t + i ≤ t then p (t+i) else p' (t+i-t)) = p' i := by
    intro i
    by_cases hi : i = 0
    · subst hi; simp [he]
    · rw [if_neg (by omega)]; congr 1; omega
  refine ⟨fun i => if i ≤ t then p i else p' (i-t), fun i hi => by simp [hi],
    fun i _ => hq2 i, fun i hi => ?_⟩
  by_cases h1 : i < t
  · have h3 : i ≤ t := by omega
    have h4 : i + 1 ≤ t := by omega
    simp only [h3, h4, if_true]; exact h i h1
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h1)
    have := h' j (by omega)
    rw [← hq2 j, ← hq2 (j+1)] at this
    exact this
theorem single_path {α V : Type*} [Fintype V] (r : α → α → Prop) (hsym : ∀ x y, r x y → r y x)
    (P : V → α → Prop) (a : α) (h : ∀ v, ∃ b, Relation.ReflTransGen r a b ∧ P v b) :
    ∃ t : ℕ, ∃ p : Fin (t+1) → α, p 0 = a ∧ (∀ i : Fin t, r (p i.castSucc) (p i.succ)) ∧
      ∀ v, ∃ i, P v (p i) := by
  classical
  have rev : ∀ {x y}, Relation.ReflTransGen r x y → Relation.ReflTransGen r y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hj ih => exact Relation.ReflTransGen.head (hsym _ _ hj) ih
  have key : ∀ s : Finset V, ∃ t : ℕ, ∃ p : ℕ → α, p 0 = a ∧ (∀ i < t, r (p i) (p (i+1))) ∧
      Relation.ReflTransGen r a (p t) ∧ ∀ v ∈ s, ∃ i ≤ t, P v (p i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ => a, rfl, fun i hi => by omega, .refl, by simp⟩
    | insert v s _ ih =>
      obtain ⟨t, p, h0, h1, h2, h3⟩ := ih
      obtain ⟨b, hb, hPb⟩ := h v
      obtain ⟨t', p', h0', h1', h2'⟩ := rtg_natpath r ((rev h2).trans hb)
      obtain ⟨q, q1, q2, q3⟩ := natpath_append r t t' p p' h1 h2' h0'.symm
      refine ⟨t+t', q, by rw [q1 0 (by omega), h0], q3, by rw [q2 t' le_rfl, h1']; exact hb, ?_⟩
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨t+t', le_rfl, by rw [q2 t' le_rfl, h1']; exact hPb⟩
      · obtain ⟨i, hi, hP⟩ := h3 w hw
        exact ⟨i, by omega, by rw [q1 i hi]; exact hP⟩
  obtain ⟨t, p, h0, h1, -, h3⟩ := key Finset.univ
  refine ⟨t, fun i => p i.val, h0, fun i => h1 i.val i.isLt, fun v => ?_⟩
  obtain ⟨i, hi, hP⟩ := h3 v (Finset.mem_univ v)
  exact ⟨⟨i, by omega⟩, hP⟩
def MoveRel {n : ℕ} (G : SimpleGraph (Fin n)) (S S' : Finset (Fin n)) : Prop :=
  GeneralPosition G.Adj S ∧ GeneralPosition G.Adj S' ∧
  ∃ u v, u ∈ S ∧ v ∉ S ∧ G.Adj u v ∧ S' = insert v (S.erase u)
theorem moveRel_symm {n : ℕ} (G : SimpleGraph (Fin n)) (S S' : Finset (Fin n))
    (h : MoveRel G S S') : MoveRel G S' S := by
  obtain ⟨h1, h2, u, v, hu, hv, ha, rfl⟩ := h
  refine ⟨h2, h1, v, u, by simp, ?_, ha.symm, ?_⟩
  · simp [ha.ne]
  · rw [Finset.erase_insert (by simp [hv]), Finset.insert_erase hu]
theorem coversFrom_of_reach {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n))
    (hA : GeneralPosition G.Adj A)
    (h : ∀ v, ∃ S, Relation.ReflTransGen (MoveRel G) A S ∧ v ∈ S) : CoversFrom G A := by
  obtain ⟨t, p, h0, h1, h2⟩ := single_path (MoveRel G) (moveRel_symm G) (fun v S => v ∈ S) A h
  refine ⟨t, p, h0, fun i => ?_, fun i => (h1 i).2.2, h2⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [h0]; exact hA
  · exact (h1 j).2.1
def LabRel {n k : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin k ↪ Fin n) : Prop :=
  GeneralPosition G.Adj (Finset.univ.image p) ∧ GeneralPosition G.Adj (Finset.univ.image q) ∧
  ∃ r, G.Adj (p r) (q r) ∧ ∀ s, s ≠ r → p s = q s
theorem labRel_symm {n k : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin k ↪ Fin n)
    (h : LabRel G p q) : LabRel G q p := by
  obtain ⟨h1, h2, r, ha, hs⟩ := h
  exact ⟨h2, h1, r, ha.symm, fun s hr => (hs s hr).symm⟩
theorem coversCompletely_of_reach {n k : ℕ} (G : SimpleGraph (Fin n)) (p0 : Fin k ↪ Fin n)
    (hA : GeneralPosition G.Adj (Finset.univ.image p0))
    (h : ∀ r v, ∃ p, Relation.ReflTransGen (LabRel G) p0 p ∧ p r = v) : CoversCompletely G k := by
  obtain ⟨t, p, h0, h1, h2⟩ := single_path (LabRel G) (labRel_symm G)
    (fun (rv : Fin k × Fin n) q => q rv.1 = rv.2) p0 (fun rv => h rv.1 rv.2)
  refine ⟨t, p, fun i => ?_, fun i => (h1 i).2.2, fun r v => h2 (r, v)⟩
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [h0]; exact hA
  · exact (h1 j).2.1
theorem move_emb {n k : ℕ} (p : Fin k ↪ Fin n) (r : Fin k) (v : Fin n) (hv : ∀ s, p s ≠ v) :
    ∃ q : Fin k ↪ Fin n, q r = v ∧ ∀ s, s ≠ r → q s = p s := by
  refine ⟨⟨fun s => if s = r then v else p s, ?_⟩, if_pos rfl, fun s hs => if_neg hs⟩
  intro x y hxy
  dsimp only at hxy
  split_ifs at hxy with h1 h2 h2
  · rw [h1, h2]
  · exact absurd hxy.symm (hv y)
  · exact absurd hxy (hv x)
  · exact p.injective hxy
theorem lift_move {n k : ℕ} (G : SimpleGraph (Fin n)) (p : Fin k ↪ Fin n) (S' : Finset (Fin n))
    (h : MoveRel G (Finset.univ.image p) S') :
    ∃ q, LabRel G p q ∧ Finset.univ.image q = S' := by
  obtain ⟨h1, h2, u, v, hu, hv, ha, rfl⟩ := h
  obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hu
  have hv' : ∀ s, p s ≠ v := fun s hs => hv (Finset.mem_image.2 ⟨s, Finset.mem_univ _, hs⟩)
  obtain ⟨q, q1, q2⟩ := move_emb p r v hv'
  have hq : Finset.univ.image q = insert v ((Finset.univ.image p).erase (p r)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨s, rfl⟩
      by_cases hs : s = r
      · left; rw [hs, q1]
      · right
        rw [q2 s hs]; exact ⟨fun e => hs (p.injective e), s, rfl⟩
    · rintro (rfl | ⟨hx, s, rfl⟩)
      · exact ⟨r, q1⟩
      · have hs : s ≠ r := by rintro rfl; exact hx rfl
        exact ⟨s, q2 s hs⟩
  exact ⟨q, ⟨h1, by rw [hq]; exact h2, r, by rw [q1]; exact ha, fun s hs => (q2 s hs).symm⟩, hq⟩
theorem lift_reach {n k : ℕ} (G : SimpleGraph (Fin n)) (p : Fin k ↪ Fin n) (S' : Finset (Fin n))
    (h : Relation.ReflTransGen (MoveRel G) (Finset.univ.image p) S') :
    ∃ q, Relation.ReflTransGen (LabRel G) p q ∧ Finset.univ.image q = S' := by
  induction h with
  | refl => exact ⟨p, .refl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨q, hq, rfl⟩ := ih
    obtain ⟨q', hq', h2⟩ := lift_move G q _ hs
    exact ⟨q', hq.tail hq', h2⟩
theorem swap_reach {n k : ℕ} (G : SimpleGraph (Fin n)) (p : Fin k ↪ Fin n) (h : Fin n)
    (hh : ∀ s, p s ≠ h)
    (hW : ∀ u ∈ insert h (Finset.univ.image p), ∀ v ∈ insert h (Finset.univ.image p),
      u ≠ v → G.Adj u v) (r r' : Fin k) :
    Relation.ReflTransGen (LabRel G) p ((Equiv.swap r r').toEmbedding.trans p) := by
  by_cases hrr : r = r'
  · subst hrr
    have : (Equiv.swap r r).toEmbedding.trans p = p := by ext; simp
    rw [this]
  have hp : ∀ s, p s ∈ insert h (Finset.univ.image p) := fun s => by simp
  have hhW : h ∈ insert h (Finset.univ.image p) := by simp
  have gp : ∀ q : Fin k ↪ Fin n, (∀ s, q s ∈ insert h (Finset.univ.image p)) →
      GeneralPosition G.Adj (Finset.univ.image q) := by
    intro q hq
    apply gp_of_clique
    refine clique_subset G _ _ ?_ hW
    intro x hx
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
    exact hq s
  have hpne : p r ≠ p r' := fun e => hrr (p.injective e)
  obtain ⟨q1, a1, b1⟩ := move_emb p r h hh
  have m1 : ∀ s, q1 s ∈ insert h (Finset.univ.image p) := by
    intro s
    by_cases hs : s = r
    · rw [hs, a1]; exact hhW
    · rw [b1 s hs]; exact hp s
  obtain ⟨q2, a2, b2⟩ := move_emb q1 r' (p r) (by
    intro s
    by_cases hs : s = r
    · rw [hs, a1]; exact (hh r).symm
    · rw [b1 s hs]; exact fun e => hs (p.injective e))
  have m2 : ∀ s, q2 s ∈ insert h (Finset.univ.image p) := by
    intro s
    by_cases hs : s = r'
    · rw [hs, a2]; exact hp r
    · rw [b2 s hs]; exact m1 s
  have e1 : LabRel G p q1 :=
    ⟨gp p hp, gp q1 m1, r, by rw [a1]; exact hW _ (hp r) _ hhW (hh r), fun s hs => (b1 s hs).symm⟩
  have e2 : LabRel G q1 q2 := by
    refine ⟨gp q1 m1, gp q2 m2, r', ?_, fun s hs => (b2 s hs).symm⟩
    rw [a2, b1 r' (Ne.symm hrr)]; exact hW _ (hp r') _ (hp r) hpne.symm
  have e3 : LabRel G q2 ((Equiv.swap r r').toEmbedding.trans p) := by
    refine ⟨gp q2 m2, gp _ (fun s => hp _), r, ?_, fun s hs => ?_⟩
    · have : ((Equiv.swap r r').toEmbedding.trans p) r = p r' := by simp
      rw [this, b2 r hrr, a1]; exact hW _ hhW _ (hp r') (hh r').symm
    · by_cases hs' : s = r'
      · rw [hs', a2]; simp
      · rw [b2 s hs', b1 s hs]; simp [Equiv.swap_apply_of_ne_of_ne hs hs']
  exact ((Relation.ReflTransGen.single e1).tail e2).tail e3
theorem lab_trans_perm {n k : ℕ} (G : SimpleGraph (Fin n)) (σ : Equiv.Perm (Fin k))
    {p q : Fin k ↪ Fin n} (h : Relation.ReflTransGen (LabRel G) p q) :
    Relation.ReflTransGen (LabRel G) (σ.toEmbedding.trans p) (σ.toEmbedding.trans q) := by
  have im : ∀ p : Fin k ↪ Fin n, Finset.univ.image (σ.toEmbedding.trans p) = Finset.univ.image p := by
    intro p; ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨s, hs⟩ => ⟨σ s, hs⟩, fun ⟨s, hs⟩ => ⟨σ.symm s, by simpa using hs⟩⟩
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    obtain ⟨h1, h2, r, ha, hr⟩ := hs
    refine ih.tail ⟨by rw [im]; exact h1, by rw [im]; exact h2, σ.symm r, by simpa using ha, ?_⟩
    intro s hs
    exact hr (σ s) (fun e => hs (by rw [← e]; simp))
theorem lab_covers {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (h : Fin n)
    (hA : h ∉ A) (hW : ∀ u ∈ insert h A, ∀ v ∈ insert h A, u ≠ v → G.Adj u v)
    (hc : ∀ v, ∃ S, Relation.ReflTransGen (MoveRel G) A S ∧ v ∈ S) :
    CoversCompletely G A.card := by
  obtain ⟨p0, him⟩ : ∃ p0 : Fin A.card ↪ Fin n, Finset.univ.image p0 = A := by
    refine ⟨(A.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _), ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨s, rfl⟩; exact (A.equivFin.symm s).2
    · intro hx; exact ⟨A.equivFin ⟨x, hx⟩, by simp⟩
  have hh : ∀ s, p0 s ≠ h := by
    intro s e; apply hA; rw [← e]; exact (Finset.ext_iff.1 him _).1 (by simp)
  refine coversCompletely_of_reach G p0 ?_ ?_
  · rw [him]; exact gp_of_clique _ _ (clique_subset G _ _ (Finset.subset_insert _ _) hW)
  · intro r v
    obtain ⟨S, hS, hv⟩ := hc v
    have hS' : Relation.ReflTransGen (MoveRel G) (Finset.univ.image p0) S := by rw [him]; exact hS
    obtain ⟨q, hq, rfl⟩ := lift_reach G p0 S hS'
    obtain ⟨r', -, rfl⟩ := Finset.mem_image.1 hv
    refine ⟨(Equiv.swap r r').toEmbedding.trans q, ?_, by simp⟩
    exact (swap_reach G p0 h hh (by rw [him]; exact hW) r r').trans (lab_trans_perm G _ hq)
def hemb {m q : ℕ} (x : SlotV m q) : Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)) :=
  Fin.castAdd _ (slotEquiv m q x)
theorem hemb_inj {m q : ℕ} : Function.Injective (hemb (m := m) (q := q)) :=
  (Fin.castAdd_injective _ _).comp (slotEquiv m q).injective
theorem hemb_lt {m q : ℕ} (x : SlotV m q) : (hemb x).val < m*(q+1) + (4+2) := by
  simp [hemb]
theorem hemb_surj {m q : ℕ} (x : Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1))) (hx : x.val < m*(q+1) + (4+2)) :
    ∃ y : SlotV m q, hemb y = x :=
  ⟨(slotEquiv m q).symm ⟨x.val, hx⟩, by ext; simp [hemb]⟩
theorem hemb_adj {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q) (x y : SlotV m q) :
    (hostGraph X s t).Adj (hemb x) (hemb y) ↔ (slotGraph X s t).Adj x y := by
  rw [host_adj_base X s t _ _ (hemb_lt x) (hemb_lt y)]
  have h : ∀ z : SlotV m q, (slotEquiv m q).symm ⟨(hemb z).val, hemb_lt z⟩ = z := by
    intro z; rw [Equiv.symm_apply_eq]; ext; simp [hemb]
  rw [h, h]
theorem host_univ {m q : ℕ} (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (x : Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1))) (hx : ¬ x.val < m*(q+1) + (4+2)) :
    ∀ y, x ≠ y → (hostGraph X s t).Adj x y :=
  bankGraph_universal _ _ x (by omega)
def pull {m q : ℕ} (S : Finset (Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)))) : Finset (SlotV m q) :=
  Finset.univ.filter (fun x => hemb x ∈ S)
theorem mem_pull {m q : ℕ} (S : Finset (Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)))) (x : SlotV m q) :
    x ∈ pull S ↔ hemb x ∈ S := by simp [pull]
theorem pull_card {m q : ℕ} (S : Finset (Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)))) :
    S.card ≤ (pull S).card + (m*(q+1) + (4+2) + 1) := by
  have h1 : S.filter (fun x => x.val < m*(q+1)+(4+2)) = (pull S).image hemb := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_image, mem_pull]
    constructor
    · rintro ⟨hx, hb⟩
      obtain ⟨y, rfl⟩ := hemb_surj x hb
      exact ⟨y, hx, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨hy, hemb_lt y⟩
  have h2 := host_card_split (b := m*(q+1) + (4+2)) S
  have h3 := bank_part_card (b := m*(q+1) + (4+2)) (L := m*(q+1) + (4+2) + 1) S
  rw [h1, Finset.card_image_of_injective _ hemb_inj] at h2
  omega
theorem pull_clique {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q}
    {S : Finset (Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)))}
    (hS : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → (hostGraph X s t).Adj u v) :
    ∀ u ∈ pull S, ∀ v ∈ pull S, u ≠ v → (slotGraph X s t).Adj u v := by
  intro u hu v hv huv
  rw [mem_pull] at hu hv
  exact (hemb_adj X s t u v).1 (hS _ hu _ hv (fun e => huv (hemb_inj e)))
theorem step_cfg {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q}
    {S S' : Finset (Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)))}
    (hc : m*(q+1) + (4+2) + 1 + (m+2) ≤ S.card + 1)
    (h : MoveRel (hostGraph X s t) S S') :
    ∃ C : SlotCfg m q, C.Valid X s t ∧ pull S ⊆ cfgSet C ∧ pull S' ⊆ cfgSet C := by
  obtain ⟨h1, h2, u, v, hu, hv, ha, rfl⟩ := h
  have c1 := (host_gp_card X s t S (by omega) h1).1
  have c2 := (host_gp_card X s t _ (by rw [card_move _ _ _ hu hv]; omega) h2).1
  have hW : ∀ a ∈ insert v S, ∀ b ∈ insert v S, a ≠ b → (hostGraph X s t).Adj a b := by
    have key : ∀ b ∈ S, (hostGraph X s t).Adj v b := by
      intro b hb
      by_cases hbu : b = u
      · subst hbu; exact ha.symm
      · exact c2 v (by simp) b (by simp [hb, hbu]) (by rintro rfl; exact hv hb)
    intro a ha' b hb hab
    rcases Finset.mem_insert.1 ha' with rfl | ha2 <;> rcases Finset.mem_insert.1 hb with rfl | hb2
    · exact absurd rfl hab
    · exact key b hb2
    · exact (key a ha2).symm
    · exact c1 a ha2 b hb2 hab
  have hp := pull_clique hW
  have hle := slotGraph_clique_card X s t _ hp
  have hge := pull_card (insert v S)
  rw [Finset.card_insert_of_notMem hv] at hge
  obtain ⟨C, hC, he⟩ := full_clique_cfg _ hp (by omega)
  refine ⟨C, hC, ?_, ?_⟩
  · rw [← he]; intro x hx; rw [mem_pull] at hx ⊢; exact Finset.mem_insert_of_mem hx
  · rw [← he]; intro x hx; rw [mem_pull] at hx ⊢
    rcases Finset.mem_insert.1 hx with hx | hx
    · rw [hx]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hx)
theorem common_jump {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q}
    {C C' : SlotCfg m q} (hv : C.Valid X s t) (hv' : C'.Valid X s t) (T : Finset (SlotV m q))
    (hT : T ⊆ cfgSet C) (hT' : T ⊆ cfgSet C') (hc : m + 1 ≤ T.card) :
    SlotCfg.Jump X s t C C' := by
  by_cases hsub : cfgSet C ⊆ cfgSet C'
  · have := cfgSet_inj (Finset.eq_of_subset_of_card_le hsub (by rw [cfgSet_card, cfgSet_card]))
    subst this
    exact ⟨hv, hv', Or.inl ⟨rfl, rfl⟩⟩
  · obtain ⟨x, hx, hxn⟩ := Finset.not_subset.1 hsub
    have hsub' : ¬ cfgSet C' ⊆ cfgSet C := by
      intro h; apply hsub
      rw [Finset.eq_of_subset_of_card_le h (by rw [cfgSet_card, cfgSet_card])]
    obtain ⟨y, hy, hyn⟩ := Finset.not_subset.1 hsub'
    have e1 : T = (cfgSet C).erase x := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        exact Finset.mem_erase.2 ⟨by rintro rfl; exact hxn (hT' hz), hT hz⟩
      · rw [Finset.card_erase_of_mem hx, cfgSet_card]; omega
    have e2 : T = (cfgSet C').erase y := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        exact Finset.mem_erase.2 ⟨by rintro rfl; exact hyn (hT hz), hT' hz⟩
      · rw [Finset.card_erase_of_mem hy, cfgSet_card]; omega
    refine tokenjump_to_jump hv hv' x y ?_
    rw [← e1, e2, Finset.insert_erase hy]
theorem covers_of_schedule {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} (hm : 0 < m) (hq : 0 < q)
    {A : Finset (Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)))}
    (hc : m*(q+1) + (4+2) + 1 + (m+2) ≤ A.card + 1)
    (h : CoversFrom (hostGraph X s t) A) : ∃ C0, SlotCfg.Covers X s t C0 := by
  obtain ⟨T, S, h0, hgp, hmv, hcov⟩ := h
  have hcard : ∀ i, (S i).card = A.card := by
    intro i; rw [schedule_card _ S hmv i, h0]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exfalso
    obtain ⟨x, y, hxy, hna⟩ := (hostGraph_diam X s t hm hq).1
    obtain ⟨i, hi⟩ := hcov x
    obtain ⟨j, hj⟩ := hcov y
    have hij : i = j := Fin.ext (by omega)
    subst hij
    exact hna ((host_gp_card X s t (S i) (by rw [hcard]; omega) (hgp i)).1 x hi y hj hxy)
  have hstep : ∀ i : Fin T, ∃ C : SlotCfg m q, C.Valid X s t ∧ pull (S i.castSucc) ⊆ cfgSet C ∧
      pull (S i.succ) ⊆ cfgSet C := fun i =>
    step_cfg (by rw [hcard]; exact hc) ⟨hgp _, hgp _, hmv i⟩
  choose D hD1 hD2 hD3 using hstep
  have hpath : ∀ k (hk : k < T), Relation.ReflTransGen (SlotCfg.Jump X s t) (D ⟨0, hT⟩) (D ⟨k, hk⟩) := by
    intro k
    induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hk
      refine (ih (by omega)).tail (common_jump (hD1 _) (hD1 _) (pull (S ⟨k+1, by omega⟩))
        (hD3 ⟨k, by omega⟩) (hD2 ⟨k+1, hk⟩) ?_)
      have := pull_card (S ⟨k+1, by omega⟩)
      rw [hcard] at this
      omega
  have hall : ∀ x : SlotV m q, ∃ C, Relation.ReflTransGen (SlotCfg.Jump X s t) (D ⟨0, hT⟩) C ∧
      x ∈ cfgSet C := by
    intro x
    obtain ⟨i, hi⟩ := hcov (hemb x)
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · exact ⟨D j, hpath j.val j.isLt, hD2 j ((mem_pull _ _).2 hi)⟩
    · refine ⟨D ⟨T-1, by omega⟩, hpath _ _, hD3 ⟨T-1, by omega⟩ ((mem_pull _ _).2 ?_)⟩
      have : (⟨T-1, by omega⟩ : Fin T).succ = Fin.last T := by ext; simp; omega
      rw [this]; exact hi
  refine ⟨D ⟨0, hT⟩, hD1 _, fun md => ?_, fun lk => ?_, fun v c => ?_⟩
  · obtain ⟨C, hC, hx⟩ := hall (.inr (.inl md))
    exact ⟨C, hC, ((mem_cfgSet_mode C md).1 hx).symm⟩
  · obtain ⟨C, hC, hx⟩ := hall (.inr (.inr lk))
    exact ⟨C, hC, ((mem_cfgSet_lock C lk).1 hx).symm⟩
  · obtain ⟨C, hC, hx⟩ := hall (.inl (v, c))
    exact ⟨C, hC, ((mem_cfgSet_data C v c).1 hx).symm⟩
theorem from_of_completely {n k : ℕ} (G : SimpleGraph (Fin n)) (hk : 0 < k)
    (h : CoversCompletely G k) : ∃ A : Finset (Fin n), A.card = k ∧ CoversFrom G A := by
  obtain ⟨t, p, h1, h2, h3⟩ := h
  refine ⟨Finset.univ.image (p 0), ?_, t, fun i => Finset.univ.image (p i), rfl, h1, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (p 0).injective]; simp
  · intro i
    obtain ⟨r, ha, hs⟩ := h2 i
    have hv : ∀ s, p i.castSucc s ≠ p i.succ r := by
      intro s e
      by_cases hsr : s = r
      · rw [hsr] at e; exact ha.ne e
      · rw [hs s hsr] at e; exact hsr ((p i.succ).injective e)
    refine ⟨p i.castSucc r, p i.succ r, by simp, by simpa using hv, ha, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨s, rfl⟩
      by_cases hsr : s = r
      · left; rw [hsr]
      · right; rw [← hs s hsr]; exact ⟨fun e => hsr ((p i.castSucc).injective e), s, rfl⟩
    · rintro (rfl | ⟨hx, s, rfl⟩)
      · exact ⟨r, rfl⟩
      · have hsr : s ≠ r := by rintro rfl; exact hx rfl
        exact ⟨s, (hs s hsr).symm⟩
  · intro v
    obtain ⟨i, hi⟩ := h3 ⟨0, hk⟩ v
    exact ⟨i, Finset.mem_image.2 ⟨_, Finset.mem_univ _, hi⟩⟩
def hhole (m q : ℕ) : Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)) := ⟨m*(q+1)+(4+2), by omega⟩
def occ {m q : ℕ} (C : SlotCfg m q) : Finset (Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1))) :=
  (cfgSet C).image hemb ∪ Finset.univ.filter (fun x => m*(q+1) + (4+2) < x.val)
theorem hemb_mem_occ {m q : ℕ} (C : SlotCfg m q) (x : SlotV m q) : hemb x ∈ occ C ↔ x ∈ cfgSet C := by
  have := hemb_lt x
  simp only [occ, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨y, hy, e⟩ | h)
    · rw [← hemb_inj e]; exact hy
    · omega
  · intro h; exact Or.inl ⟨x, h, rfl⟩
theorem bank_mem_occ {m q : ℕ} (C : SlotCfg m q) (x : Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)))
    (hx : ¬ x.val < m*(q+1) + (4+2)) : x ∈ occ C ↔ x ≠ hhole m q := by
  simp only [occ, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    hhole, ne_eq, Fin.ext_iff]
  constructor
  · rintro (⟨y, hy, e⟩ | h)
    · have := hemb_lt y; omega
    · omega
  · intro h; right; omega
theorem hole_not_occ {m q : ℕ} (C : SlotCfg m q) : hhole m q ∉ occ C := by
  rw [bank_mem_occ C _ (by simp [hhole])]; simp
theorem occ_clique {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (hC : C.Valid X s t) : ∀ u ∈ insert (hhole m q) (occ C), ∀ v ∈ insert (hhole m q) (occ C),
      u ≠ v → (hostGraph X s t).Adj u v := by
  apply clique_insert_universal _ _ _ _ (host_univ X s t _ (by simp [hhole]))
  intro u hu v hv huv
  by_cases h1 : u.val < m*(q+1) + (4+2)
  · by_cases h2 : v.val < m*(q+1) + (4+2)
    · obtain ⟨x, rfl⟩ := hemb_surj u h1
      obtain ⟨y, rfl⟩ := hemb_surj v h2
      rw [hemb_mem_occ] at hu hv
      exact (hemb_adj X s t x y).2 (cfgSet_clique hC x hu y hv (by rintro rfl; exact huv rfl))
    · exact (host_univ X s t v h2 u huv.symm).symm
  · exact host_univ X s t u h1 v huv
theorem occ_card {m q : ℕ} (C : SlotCfg m q) : (occ C).card = m*(q+1) + (4+2) + (m+2) := by
  have h1 := pull_card (insert (hhole m q) (occ C))
  have h2 : pull (insert (hhole m q) (occ C)) = cfgSet C := by
    ext x
    rw [mem_pull, Finset.mem_insert, hemb_mem_occ]
    constructor
    · rintro (h | h)
      · have := hemb_lt x; rw [h] at this; simp [hhole] at this
      · exact h
    · exact Or.inr
  have h4 : (cfgSet C).card + (m*(q+1)+(4+2)) ≤ (occ C).card := by
    unfold occ
    rw [Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hemb_inj]
    · refine Nat.add_le_add_left ?_ _
      have h5 : (Finset.univ : Finset (Fin (m*(q+1)+(4+2)))).image
          (fun i => (⟨m*(q+1)+(4+2)+1+i.val, by omega⟩ : Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1)))) ⊆
          Finset.univ.filter (fun x => m*(q+1) + (4+2) < x.val) := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have h6 := Finset.card_le_card h5
      rw [Finset.card_image_of_injective _ (by
        intro i j hij; simp only [Fin.mk.injEq] at hij; ext; omega)] at h6
      simpa using h6
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
      have := hemb_lt y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx'
      omega
  rw [h2, Finset.card_insert_of_notMem (hole_not_occ C), cfgSet_card] at h1
  rw [cfgSet_card] at h4
  omega
theorem gp_sub_occ {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (hC : C.Valid X s t) (S) (hS : S ⊆ insert (hhole m q) (occ C)) :
    GeneralPosition (hostGraph X s t).Adj S :=
  gp_of_clique _ _ (clique_subset _ _ _ hS (occ_clique hC))
theorem occ_to_hole {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (hC : C.Valid X s t) (u) (hu : u ∈ occ C) :
    MoveRel (hostGraph X s t) (occ C) (insert (hhole m q) ((occ C).erase u)) := by
  refine ⟨gp_sub_occ hC _ (Finset.subset_insert _ _),
    gp_sub_occ hC _ (Finset.insert_subset_insert _ (Finset.erase_subset _ _)), u, hhole m q, hu,
    hole_not_occ C, ?_, rfl⟩
  exact occ_clique hC _ (Finset.mem_insert_of_mem hu) _ (Finset.mem_insert_self _ _)
    (by rintro rfl; exact hole_not_occ C hu)
theorem jump_moves {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C C' : SlotCfg m q}
    (hJ : SlotCfg.Jump X s t C C') :
    Relation.ReflTransGen (MoveRel (hostGraph X s t)) (occ C) (occ C') := by
  by_cases hne : C = C'
  · rw [hne]
  obtain ⟨x, hx, y, hy, he⟩ := jump_to_tokenjump hJ hne
  have h1 := occ_to_hole hJ.1 (hemb x) ((hemb_mem_occ C x).2 hx)
  have hh : ∀ z : SlotV m q, hemb z ≠ hhole m q := by
    intro z e; have := hemb_lt z; rw [e] at this; simp [hhole] at this
  have e2 : occ C' = insert (hemb y)
      ((insert (hhole m q) ((occ C).erase (hemb x))).erase (hhole m q)) := by
    rw [Finset.erase_insert (by simp [hole_not_occ])]
    ext z
    by_cases hz : z.val < m*(q+1)+(4+2)
    · obtain ⟨w, rfl⟩ := hemb_surj z hz
      rw [hemb_mem_occ, he]
      simp only [Finset.mem_insert, Finset.mem_erase, hemb_mem_occ, hemb_inj.eq_iff, ne_eq]
    · have hzx : ∀ w : SlotV m q, z ≠ hemb w := by
        rintro w rfl; exact hz (hemb_lt w)
      rw [bank_mem_occ _ _ hz, Finset.mem_insert, Finset.mem_erase, bank_mem_occ _ _ hz]
      simp [hzx]
  refine (Relation.ReflTransGen.single h1).tail ⟨h1.2.1,
    gp_sub_occ hJ.2.1 _ (Finset.subset_insert _ _), hhole m q, hemb y, by simp, ?_,
    host_univ X s t _ (by simp [hhole]) _ (hh y).symm, e2⟩
  simp only [Finset.mem_insert, Finset.mem_erase, hemb_mem_occ, not_or, not_and]
  exact ⟨hh y, fun _ => hy⟩
theorem rtg_moves {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C C' : SlotCfg m q}
    (h : Relation.ReflTransGen (SlotCfg.Jump X s t) C C') :
    Relation.ReflTransGen (MoveRel (hostGraph X s t)) (occ C) (occ C') := by
  induction h with
  | refl => exact .refl
  | tail _ hj ih => exact ih.trans (jump_moves hj)
theorem occ_reach_all {m q : ℕ} {X : XR m q} {s : Fin m → Fin q} {t : XT m q} {C : SlotCfg m q}
    (h : SlotCfg.Covers X s t C) :
    ∀ v, ∃ S, Relation.ReflTransGen (MoveRel (hostGraph X s t)) (occ C) S ∧ v ∈ S := by
  obtain ⟨hv, h1, h2, h3⟩ := h
  intro v
  by_cases hb : v.val < m*(q+1)+(4+2)
  · obtain ⟨x, rfl⟩ := hemb_surj v hb
    have : ∃ C', Relation.ReflTransGen (SlotCfg.Jump X s t) C C' ∧ x ∈ cfgSet C' := by
      rcases x with ⟨v, c⟩ | md | lk
      · obtain ⟨C', h, e⟩ := h3 v c; exact ⟨C', h, by simp [e]⟩
      · obtain ⟨C', h, e⟩ := h1 md; exact ⟨C', h, by simp [e]⟩
      · obtain ⟨C', h, e⟩ := h2 lk; exact ⟨C', h, by simp [e]⟩
    obtain ⟨C', hC', hx⟩ := this
    exact ⟨occ C', rtg_moves hC', (hemb_mem_occ C' x).2 hx⟩
  · by_cases hh : v = hhole m q
    · subst hh
      exact ⟨_, .single (occ_to_hole hv (hemb (.inr (.inl C.md))) ((hemb_mem_occ C _).2 (by simp))),
        by simp⟩
    · exact ⟨occ C, .refl, (bank_mem_occ C v hb).2 hh⟩
def startCfg {m q : ℕ} (s : Fin m → Fin q) : SlotCfg m q := ⟨0, 0, fun v => (s v).castSucc⟩
def hR (m q : ℕ) : ℕ := m*(q+1) + (4+2) + (m+2)
theorem host_start_iff {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (hs : ProperCol X s) :
    CoversFrom (hostGraph X s t) (occ (startCfg s)) ↔ ReachAcc X s t := by
  constructor
  · intro h
    exact (slot_claim X s t hs).1 (covers_of_schedule hm hq (by rw [occ_card]; omega) h)
  · rintro ⟨e, h, hF⟩
    have hc := reach_to_covers X s t hs e h hF
    exact coversFrom_of_reach _ _ (gp_sub_occ hc.1 _ (Finset.subset_insert _ _)) (occ_reach_all hc)
theorem host_threshold_iff {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (hs : ProperCol X s) :
    (∃ S, hR m q ≤ S.card ∧ CoversFrom (hostGraph X s t) S) ↔
      ReachAcc X s t := by
  constructor
  · rintro ⟨S, hc, h⟩
    unfold hR at hc
    exact (slot_claim X s t hs).1 (covers_of_schedule hm hq (by omega) h)
  · intro h
    exact ⟨_, by rw [occ_card, hR], (host_start_iff hm hq X s t hs).2 h⟩
theorem host_labelled_iff {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (X : XR m q) (s : Fin m → Fin q) (t : XT m q)
    (hs : ProperCol X s) :
    (∃ k, hR m q ≤ k ∧ CoversCompletely (hostGraph X s t) k) ↔
      ReachAcc X s t := by
  constructor
  · rintro ⟨k, hk, h⟩
    unfold hR at hk
    obtain ⟨A, hA, h'⟩ := from_of_completely _ (by omega) h
    exact (slot_claim X s t hs).1 (covers_of_schedule hm hq (by omega) h')
  · rintro ⟨e, h, hF⟩
    have hc := reach_to_covers X s t hs e h hF
    exact ⟨_, by rw [occ_card, hR], lab_covers _ _ (hhole m q) (hole_not_occ (startCfg s))
      (occ_clique hc.1) (occ_reach_all hc)⟩
abbrev ACfg (M : Machine) := Fin (M.states+1) × ℤ × (ℤ → Alphabet M.extra)
def aact {Γ : Type} (a : Turing.TM0.Stmt Γ) (i : ℤ) (f : ℤ → Γ) : ℤ × (ℤ → Γ) :=
  match a with
  | .move .left => (i-1, f)
  | .move .right => (i+1, f)
  | .write b => (i, Function.update f i b)
def astep (M : Machine) (y : ACfg M) : Option (ACfg M) :=
  match M.δ y.1 (y.2.2 y.2.1) with
  | none => none
  | some (q', a) => some (q', aact a y.2.1 y.2.2)
def absC {M : Machine} (c : Configuration M) : ACfg M :=
  (c.1.q, c.2, fun z => c.1.Tape.nth (z - c.2))
theorem absC_head {M : Machine} (c : Configuration M) :
    (absC c).2.2 (absC c).2.1 = c.1.Tape.head := by
  simp [absC, Turing.Tape.nth_zero]
theorem absC_next {M : Machine} (c : Configuration M) :
    (next M (some c)).map absC = astep M (absC c) := by
  obtain ⟨⟨q, T⟩, h⟩ := c
  have hh := absC_head (M := M) (⟨q, T⟩, h)
  unfold astep
  rw [hh]
  show _ = match M.δ q T.head with
    | none => none
    | some (q', a) => some (q', aact a h (fun z => T.nth (z - h)))
  rcases hδ : M.δ q T.head with _ | ⟨q', a⟩
  · rw [next_none M q T h hδ]; rfl
  · rw [next_some M q T h q' a hδ]
    rcases a with (_ | _) | b
    · simp only [Option.map_some, absC, applyStmt, headAfter, aact, Option.some.injEq,
        Prod.mk.injEq, true_and]
      funext z; rw [Turing.Tape.move_left_nth]; congr 1; ring
    · simp only [Option.map_some, absC, applyStmt, headAfter, aact, Option.some.injEq,
        Prod.mk.injEq, true_and]
      funext z; rw [Turing.Tape.move_right_nth]; congr 1; ring
    · simp only [Option.map_some, absC, applyStmt, headAfter, aact, Option.some.injEq,
        Prod.mk.injEq, true_and]
      funext z; rw [Turing.Tape.write_nth]
      by_cases hz : z = h
      · subst hz; simp
      · rw [if_neg (by omega), Function.update_of_ne hz]
def ProperG {V D : Type*} (R : V → V → D → D → Prop) (c : V → D) : Prop :=
  ∀ u v, u ≠ v → R u v (c u) (c v)
def StepG {V D : Type*} (R : V → V → D → D → Prop) (c c' : V → D) : Prop :=
  ProperG R c ∧ ProperG R c' ∧ ∃ v, ∀ u, u ≠ v → c u = c' u
theorem reachG_transport {V D : Type*} {m q : ℕ} (ve : V ≃ Fin m) (de : D ≃ Fin q)
    (R : V → V → D → D → Prop) (s : V → D) (F : V → D → Prop) :
    ReachAcc (fun v v' a b => R (ve.symm v) (ve.symm v') (de.symm a) (de.symm b))
      (fun v => de (s (ve.symm v))) (fun v a => F (ve.symm v) (de.symm a)) ↔
    ∃ c, Relation.ReflTransGen (StepG R) s c ∧ ∀ v, F v (c v) := by
  constructor
  · rintro ⟨c, hc, hF⟩
    refine ⟨fun v => de.symm (c (ve v)), ?_, fun v => by simpa using hF (ve v)⟩
    have := Relation.ReflTransGen.lift (p := StepG R)
      (fun (c : Fin m → Fin q) (v : V) => de.symm (c (ve v))) (fun a b hab => ?_) _ _ hc
    · simpa [Function.onFun] using this
    · obtain ⟨h1, h2, v, hv⟩ := hab
      refine ⟨fun u v huv => ?_, fun u v huv => ?_, ve.symm v, fun u hu => ?_⟩
      · simpa using h1 (ve u) (ve v) (fun e => huv (ve.injective e))
      · simpa using h2 (ve u) (ve v) (fun e => huv (ve.injective e))
      · show de.symm (a (ve u)) = de.symm (b (ve u))
        rw [hv (ve u) (fun e => hu (by rw [← e]; simp))]
  · rintro ⟨c, hc, hF⟩
    refine ⟨fun v => de (c (ve.symm v)), ?_, fun v => by simpa using hF (ve.symm v)⟩
    refine Relation.ReflTransGen.lift
      (fun (c : V → D) (v : Fin m) => de (c (ve.symm v))) (fun a b hab => ?_) _ _ hc
    obtain ⟨h1, h2, v, hv⟩ := hab
    refine ⟨fun u v huv => ?_, fun u v huv => ?_, ve v, fun u hu => ?_⟩
    · simpa using h1 (ve.symm u) (ve.symm v) (fun e => huv (ve.symm.injective e))
    · simpa using h2 (ve.symm u) (ve.symm v) (fun e => huv (ve.symm.injective e))
    · show de (a (ve.symm u)) = de (b (ve.symm u))
      rw [hv (ve.symm u) (fun e => hu (by rw [← e]; simp))]
abbrev Ctl (M : Machine) (N : ℕ) := Fin (M.states+1) × Fin N × Alphabet M.extra
abbrev CV (N : ℕ) := (Unit ⊕ Unit) ⊕ (Fin N ⊕ Fin N)
abbrev CD (M : Machine) (N : ℕ) := Ctl M N ⊕ (Alphabet M.extra × Alphabet M.extra)
def Tgt (M : Machine) {N : ℕ} (x e : Ctl M N) : Prop :=
  match M.δ e.1 e.2.2 with
  | none => False
  | some (q', .move .left) => x.1 = q' ∧ x.2.1.val + 1 = e.2.1.val
  | some (q', .move .right) => x.1 = q' ∧ x.2.1.val = e.2.1.val + 1
  | some (q', .write b) => x.1 = q' ∧ x.2.1 = e.2.1 ∧ x.2.2 = b
def IsWrite (M : Machine) {N : ℕ} (e : Ctl M N) (d : Alphabet M.extra) : Prop :=
  ∃ q', M.δ e.1 e.2.2 = some (q', .write d)
def CR (M : Machine) (N : ℕ) : CV N → CV N → CD M N → CD M N → Prop
  | .inl (.inl _), .inl (.inr _), .inl x, .inl e => x = e ∨ Tgt M x e
  | .inl (.inl _), .inl (.inr _), _, _ => False
  | .inl (.inl _), .inr (.inr j), .inl x, .inr p => x.2.1 = j → p.1 = p.2 → x.2.2 = p.1
  | .inl (.inl _), .inr (.inr _), _, _ => False
  | .inl (.inr _), .inr (.inr j), .inl e, .inr p =>
      p.1 ≠ p.2 → e.2.1 = j ∧ e.2.2 = p.1 ∧ IsWrite M e p.2
  | .inr (.inl j), .inr (.inr j'), .inr a, .inr p =>
      j = j' → a.1 = a.2 ∧ (a.1 = p.1 ∨ a.1 = p.2)
  | .inr (.inl _), .inr (.inr _), _, _ => False
  | _, _, _, _ => True
def mkC {M : Machine} {N : ℕ} (x e : Ctl M N) (T : Fin N → Alphabet M.extra)
    (U : Fin N → Alphabet M.extra × Alphabet M.extra) : CV N → CD M N
  | .inl (.inl _) => .inl x
  | .inl (.inr _) => .inl e
  | .inr (.inl j) => .inr (T j, T j)
  | .inr (.inr j) => .inr (U j)
def OkC (M : Machine) {N : ℕ} (x e : Ctl M N) (T : Fin N → Alphabet M.extra)
    (U : Fin N → Alphabet M.extra × Alphabet M.extra) : Prop :=
  (x = e ∨ Tgt M x e) ∧ ((U x.2.1).1 = (U x.2.1).2 → x.2.2 = (U x.2.1).1) ∧
  (∀ j, (U j).1 ≠ (U j).2 → e.2.1 = j ∧ e.2.2 = (U j).1 ∧ IsWrite M e (U j).2) ∧
  ∀ j, T j = (U j).1 ∨ T j = (U j).2
theorem proper_mkC {M : Machine} {N : ℕ} (x e : Ctl M N) (T U) :
    ProperG (CR M N) (mkC x e T U) ↔ OkC M x e T U := by
  constructor
  · intro h
    refine ⟨h (.inl (.inl ())) (.inl (.inr ())) (by simp), ?_, fun j => ?_, fun j => ?_⟩
    · exact h (.inl (.inl ())) (.inr (.inr x.2.1)) (by simp) rfl
    · exact h (.inl (.inr ())) (.inr (.inr j)) (by simp)
    · exact (h (.inr (.inl j)) (.inr (.inr j)) (by simp) rfl).2
  · rintro ⟨h1, h2, h3, h4⟩ u v huv
    rcases u with (u | u) | (j | j) <;> rcases v with (v | v) | (j' | j') <;>
      simp only [CR, mkC]
    · exact h1
    · rintro rfl; exact h2
    · exact h3 j'
    · rintro rfl; exact ⟨trivial, h4 j⟩
theorem proper_repr {M : Machine} {N : ℕ} (hN : 0 < N) (c : CV N → CD M N)
    (h : ProperG (CR M N) c) : ∃ x e T U, c = mkC x e T U := by
  have h1 := h (.inl (.inl ())) (.inl (.inr ())) (by simp)
  have hU : ∀ j, ∃ p, c (.inr (.inr j)) = .inr p := by
    intro j
    have h2 := h (.inl (.inl ())) (.inr (.inr j)) (by simp)
    rcases e1 : c (.inl (.inl ())) with x | x <;> rcases e2 : c (.inr (.inr j)) with p | p <;>
      rw [e1, e2] at h2 <;> simp only [CR] at h2
    exact ⟨p, rfl⟩
  have hT : ∀ j, ∃ a, c (.inr (.inl j)) = .inr (a, a) := by
    intro j
    have h2 := h (.inr (.inl j)) (.inr (.inr j)) (by simp)
    obtain ⟨p, hp⟩ := hU j
    rcases e1 : c (.inr (.inl j)) with x | ⟨a, b⟩ <;> rw [e1, hp] at h2 <;> simp only [CR] at h2
    have := (h2 trivial).1
    exact ⟨a, by rw [this]⟩
  choose U hU using hU
  choose T hT using hT
  rcases e1 : c (.inl (.inl ())) with x | x <;> rcases e2 : c (.inl (.inr ())) with e | e <;>
      rw [e1, e2] at h1 <;> simp only [CR] at h1
  refine ⟨x, e, T, U, ?_⟩
  funext v
  rcases v with (v | v) | (j | j)
  · exact e1
  · exact e2
  · exact hT j
  · exact hU j
def ext {Γ : Type} [Inhabited Γ] {N : ℕ} (P : ℕ) (f : Fin N → Γ) : ℤ → Γ := fun z =>
  if h : 0 ≤ z + P ∧ (z + P).toNat < N then f ⟨(z+P).toNat, h.2⟩ else default
def cpos {N : ℕ} (P : ℕ) (i : Fin N) : ℤ := (i.val : ℤ) - P
theorem ext_cpos {Γ : Type} [Inhabited Γ] {N : ℕ} (P : ℕ) (f : Fin N → Γ) (i : Fin N) :
    ext P f (cpos P i) = f i := by
  have : 0 ≤ cpos P i + P ∧ (cpos P i + P).toNat < N := by
    unfold cpos; constructor <;> have := i.isLt <;> omega
  unfold ext
  rw [dif_pos this]; congr 1; ext; simp [cpos]
theorem ext_update {Γ : Type} [Inhabited Γ] {N : ℕ} (P : ℕ) (f : Fin N → Γ) (i : Fin N) (b : Γ) :
    ext P (Function.update f i b) = Function.update (ext P f) (cpos P i) b := by
  funext z
  by_cases hz : z = cpos P i
  · subst hz; rw [ext_cpos]; simp
  · rw [Function.update_of_ne hz]
    unfold ext
    split_ifs with h
    · rw [Function.update_of_ne]
      intro e; apply hz
      have := congrArg Fin.val e; simp only at this
      unfold cpos; omega
    · rfl
def decC {M : Machine} {N : ℕ} (P : ℕ) (x : Ctl M N)
    (U : Fin N → Alphabet M.extra × Alphabet M.extra) : ACfg M :=
  (x.1, cpos P x.2.1, ext P (Function.update (fun j => (U j).1) x.2.1 x.2.2))
theorem dec_tgt {M : Machine} {N : ℕ} (P : ℕ) {x e : Ctl M N} {T T' U}
    (h1 : OkC M e e T U) (h2 : OkC M x e T' U) (ht : Tgt M x e) :
    astep M (decC P e U) = some (decC P x U) := by
  obtain ⟨q1, i1, a1⟩ := e
  obtain ⟨q, i, a⟩ := x
  have hread : ext P (Function.update (fun j => (U j).1) i1 a1) (cpos P i1) = a1 := by
    rw [ext_cpos]; simp
  unfold astep decC
  simp only [hread]
  unfold Tgt at ht
  simp only at ht
  have diag : (∀ d, ¬ IsWrite M ((q1, i1, a1) : Ctl M N) d) → ∀ j, (U j).1 = (U j).2 := by
    intro hw j
    by_contra hne
    exact hw _ (h1.2.2.1 j hne).2.2
  rcases hδ : M.δ q1 a1 with _ | ⟨q', (_ | _) | b⟩ <;> rw [hδ] at ht <;> simp only at ht
  · obtain ⟨rfl, hi⟩ := ht
    have hd := diag (by rintro d ⟨q', h⟩; simp [hδ] at h)
    have e1 : a1 = (U i1).1 := h1.2.1 (hd i1)
    have e2 : a = (U i).1 := h2.2.1 (hd i)
    subst e1 e2
    simp only [aact, Function.update_eq_self_iff.2, Option.some.injEq, Prod.mk.injEq, true_and]
    refine ⟨by unfold cpos; omega, by simp⟩
  · obtain ⟨rfl, hi⟩ := ht
    have hd := diag (by rintro d ⟨q', h⟩; simp [hδ] at h)
    have e1 : a1 = (U i1).1 := h1.2.1 (hd i1)
    have e2 : a = (U i).1 := h2.2.1 (hd i)
    subst e1 e2
    simp only [aact, Option.some.injEq, Prod.mk.injEq, true_and]
    refine ⟨by unfold cpos; omega, by simp⟩
  · obtain ⟨rfl, rfl, rfl⟩ := ht
    simp only [aact, Option.some.injEq, Prod.mk.injEq, true_and]
    rw [← ext_update, Function.update_idem]
theorem tgt_unique {M : Machine} {N : ℕ} {x x' e : Ctl M N} {T T' U}
    (h1 : OkC M x e T U) (h2 : OkC M x' e T' U) (ht : Tgt M x e) (ht' : Tgt M x' e) : x = x' := by
  obtain ⟨q1, i1, a1⟩ := e
  obtain ⟨q, i, a⟩ := x
  obtain ⟨q', i', a'⟩ := x'
  unfold Tgt at ht ht'
  simp only at ht ht'
  have diag : (∀ d, ¬ IsWrite M ((q1, i1, a1) : Ctl M N) d) → ∀ j, (U j).1 = (U j).2 := by
    intro hw j
    by_contra hne
    exact hw _ (h1.2.2.1 j hne).2.2
  rcases hδ : M.δ q1 a1 with _ | ⟨q', (_ | _) | b⟩ <;> rw [hδ] at ht ht' <;> simp only at ht ht'
  · have hd := diag (by rintro d ⟨q', h⟩; simp [hδ] at h)
    obtain ⟨rfl, hi⟩ := ht
    obtain ⟨rfl, hi'⟩ := ht'
    have : i = i' := Fin.ext (by omega)
    subst this
    have e1 : a = (U i).1 := h1.2.1 (hd i)
    have e2 : a' = (U i).1 := h2.2.1 (hd i)
    rw [e1, e2]
  · have hd := diag (by rintro d ⟨q', h⟩; simp [hδ] at h)
    obtain ⟨rfl, hi⟩ := ht
    obtain ⟨rfl, hi'⟩ := ht'
    have : i = i' := Fin.ext (by omega)
    subst this
    have e1 : a = (U i).1 := h1.2.1 (hd i)
    have e2 : a' = (U i).1 := h2.2.1 (hd i)
    rw [e1, e2]
  · obtain ⟨rfl, rfl, rfl⟩ := ht
    obtain ⟨rfl, rfl, rfl⟩ := ht'
    rfl
theorem dec_step {M : Machine} {N : ℕ} (P : ℕ) {x e x' e' : Ctl M N} {T T' U U'}
    (h : StepG (CR M N) (mkC x e T U) (mkC x' e' T' U')) :
    decC P x U = decC P x' U' ∨ astep M (decC P x U) = some (decC P x' U') ∨
      astep M (decC P x' U') = some (decC P x U) := by
  obtain ⟨h1, h2, v, hv⟩ := h
  rw [proper_mkC] at h1 h2
  have hx : v ≠ .inl (.inl ()) → x = x' := fun hne => by
    simpa [mkC] using hv (.inl (.inl ())) hne.symm
  have he : v ≠ .inl (.inr ()) → e = e' := fun hne => by
    simpa [mkC] using hv (.inl (.inr ())) hne.symm
  have hT : ∀ j, v ≠ .inr (.inl j) → T j = T' j := fun j hne => by
    simpa [mkC] using hv (.inr (.inl j)) hne.symm
  have hU : ∀ j, v ≠ .inr (.inr j) → U j = U' j := fun j hne => by
    simpa [mkC] using hv (.inr (.inr j)) hne.symm
  rcases v with (v | v) | (j | j)
  ·
    have e1 := he (by simp)
    have e2 : U = U' := funext fun j => hU j (by simp)
    subst e1 e2
    rcases h1.1 with rfl | t1 <;> rcases h2.1 with r2 | t2
    · left; rw [r2]
    · right; left; exact dec_tgt P h1 h2 t2
    · subst r2; right; right; exact dec_tgt P h2 h1 t1
    · left; rw [tgt_unique h1 h2 t1 t2]
  · left
    have e2 : U = U' := funext fun j => hU j (by simp)
    rw [hx (by simp), e2]
  · left
    have e2 : U = U' := funext fun j => hU j (by simp)
    rw [hx (by simp), e2]
  · left
    have e1 := hx (by simp)
    have e2 := he (by simp)
    have e3 : T = T' := funext fun j => hT j (by simp)
    subst e1 e2 e3
    unfold decC
    have : Function.update (fun j => (U j).1) x.2.1 x.2.2 =
        Function.update (fun j => (U' j).1) x.2.1 x.2.2 := by
      funext k
      by_cases hk : k = x.2.1
      · subst hk; simp
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
        by_cases hkj : k = j
        · subst hkj
          have nd : ∀ (W : Fin N → Alphabet M.extra × Alphabet M.extra), OkC M x e T W →
              (W k).1 = (W k).2 := by
            intro W hW
            by_contra hne
            obtain ⟨a1, a2, q', a3⟩ := hW.2.2.1 k hne
            rcases hW.1 with rfl | ht
            · exact hk a1.symm
            · unfold Tgt at ht; rw [a3] at ht; simp only at ht
              exact hk (by rw [ht.2.1, a1])
          have n1 := nd U h1
          have n2 := nd U' h2
          have m1 := h1.2.2.2 k
          have m2 := h2.2.2.2 k
          rw [← n1, or_self] at m1
          rw [← n2, or_self] at m2
          rw [← m1, ← m2]
        · rw [hU k (by simp [Ne.symm hkj])]
    rw [this]
theorem stepK1 {M : Machine} {N : ℕ} {x x' e : Ctl M N} {T U} (h : OkC M x e T U)
    (h' : OkC M x' e T U) : StepG (CR M N) (mkC x e T U) (mkC x' e T U) := by
  refine ⟨(proper_mkC _ _ _ _).2 h, (proper_mkC _ _ _ _).2 h', .inl (.inl ()), fun u hu => ?_⟩
  rcases u with (⟨⟩ | ⟨⟩) | (j | j)
  · exact absurd rfl hu
  all_goals rfl
theorem stepK2 {M : Machine} {N : ℕ} {x e e' : Ctl M N} {T U} (h : OkC M x e T U)
    (h' : OkC M x e' T U) : StepG (CR M N) (mkC x e T U) (mkC x e' T U) := by
  refine ⟨(proper_mkC _ _ _ _).2 h, (proper_mkC _ _ _ _).2 h', .inl (.inr ()), fun u hu => ?_⟩
  rcases u with (⟨⟩ | ⟨⟩) | (j | j)
  · rfl
  · exact absurd rfl hu
  all_goals rfl
theorem stepT {M : Machine} {N : ℕ} {x e : Ctl M N} {T T' U} (i : Fin N) (h : OkC M x e T U)
    (h' : OkC M x e T' U) (hT : ∀ j, j ≠ i → T j = T' j) :
    StepG (CR M N) (mkC x e T U) (mkC x e T' U) := by
  refine ⟨(proper_mkC _ _ _ _).2 h, (proper_mkC _ _ _ _).2 h', .inr (.inl i), fun u hu => ?_⟩
  rcases u with (⟨⟩ | ⟨⟩) | (j | j)
  · rfl
  · rfl
  · have : j ≠ i := by rintro rfl; exact hu rfl
    simp only [mkC, hT j this]
  · rfl
theorem stepU {M : Machine} {N : ℕ} {x e : Ctl M N} {T U U'} (i : Fin N) (h : OkC M x e T U)
    (h' : OkC M x e T U') (hT : ∀ j, j ≠ i → U j = U' j) :
    StepG (CR M N) (mkC x e T U) (mkC x e T U') := by
  refine ⟨(proper_mkC _ _ _ _).2 h, (proper_mkC _ _ _ _).2 h', .inr (.inr i), fun u hu => ?_⟩
  rcases u with (⟨⟩ | ⟨⟩) | (j | j)
  · rfl
  · rfl
  · rfl
  · have : j ≠ i := by rintro rfl; exact hu rfl
    simp only [mkC, hT j this]
def canC {M : Machine} {N : ℕ} (x e : Ctl M N) (f : Fin N → Alphabet M.extra) : CV N → CD M N :=
  mkC x e f (fun j => (f j, f j))
theorem ok_can {M : Machine} {N : ℕ} {x e : Ctl M N} {f : Fin N → Alphabet M.extra}
    (h1 : x = e ∨ Tgt M x e) (h2 : x.2.2 = f x.2.1) : OkC M x e f (fun j => (f j, f j)) :=
  ⟨h1, fun _ => h2, fun _ h => absurd rfl h, fun _ => Or.inl rfl⟩
def yOf {M : Machine} {N : ℕ} (P : ℕ) (x : Ctl M N) (f : Fin N → Alphabet M.extra) : ACfg M :=
  (x.1, cpos P x.2.1, ext P f)
theorem can_sim {M : Machine} {N : ℕ} (P : ℕ) {x e : Ctl M N} {f : Fin N → Alphabet M.extra}
    (h1 : x = e ∨ Tgt M x e) (h2 : x.2.2 = f x.2.1) (y' : ACfg M)
    (hs : astep M (yOf P x f) = some y') (hr : 0 ≤ y'.2.1 + P ∧ y'.2.1 + P < N) :
    ∃ x' e' f', Relation.ReflTransGen (StepG (CR M N)) (canC x e f) (canC x' e' f') ∧
      (x' = e' ∨ Tgt M x' e') ∧ x'.2.2 = f' x'.2.1 ∧ yOf P x' f' = y' := by
  obtain ⟨q, i, a⟩ := x
  simp only at h2
  subst h2
  have s1 : StepG (CR M N) (canC (q, i, f i) e f) (canC (q, i, f i) (q, i, f i) f) :=
    stepK2 (ok_can h1 rfl) (ok_can (Or.inl rfl) rfl)
  unfold astep yOf at hs
  simp only [ext_cpos] at hs
  rcases hδ : M.δ q (f i) with _ | ⟨q', a⟩ <;> rw [hδ] at hs <;>
    simp only [reduceCtorEq, Option.some.injEq] at hs
  subst hs
  rcases a with (_ | _) | b
  · simp only [aact] at hr
    have hlt : ((cpos P i - 1 + P).toNat) < N := by omega
    have ht : Tgt M ((q', ⟨_, hlt⟩, f ⟨_, hlt⟩) : Ctl M N) (q, i, f i) := by
      unfold Tgt; simp only [hδ, true_and]
      unfold cpos at hr ⊢; omega
    refine ⟨(q', ⟨_, hlt⟩, f ⟨_, hlt⟩), (q, i, f i), f, ?_, Or.inr ht, rfl, ?_⟩
    · exact (Relation.ReflTransGen.single s1).tail
        (stepK1 (ok_can (Or.inl rfl) rfl) (ok_can (Or.inr ht) rfl))
    · simp only [yOf, aact, Prod.mk.injEq, true_and, and_true]
      unfold cpos at hr ⊢; simp only; omega
  · simp only [aact] at hr
    have hlt : ((cpos P i + 1 + P).toNat) < N := by omega
    have ht : Tgt M ((q', ⟨_, hlt⟩, f ⟨_, hlt⟩) : Ctl M N) (q, i, f i) := by
      unfold Tgt; simp only [hδ, true_and]
      unfold cpos at hr ⊢; omega
    refine ⟨(q', ⟨_, hlt⟩, f ⟨_, hlt⟩), (q, i, f i), f, ?_, Or.inr ht, rfl, ?_⟩
    · exact (Relation.ReflTransGen.single s1).tail
        (stepK1 (ok_can (Or.inl rfl) rfl) (ok_can (Or.inr ht) rfl))
    · simp only [yOf, aact, Prod.mk.injEq, true_and, and_true]
      unfold cpos at hr ⊢; simp only; omega
  · have ht : Tgt M ((q', i, b) : Ctl M N) (q, i, f i) := by
      unfold Tgt; simp [hδ]
    obtain ⟨f', hf'⟩ : ∃ f', f' = Function.update f i b := ⟨_, rfl⟩
    have fi : f' i = b := by rw [hf']; simp
    have fj : ∀ j, j ≠ i → f' j = f j := fun j hj => by rw [hf', Function.update_of_ne hj]
    obtain ⟨U, hU⟩ : ∃ U : Fin N → Alphabet M.extra × Alphabet M.extra,
        U = fun j => (f j, f' j) := ⟨_, rfl⟩
    have okU : ∀ (x : Ctl M N) T, (x = (q, i, f i) ∨ Tgt M x (q, i, f i)) → x.2.1 = i →
        (x.2.2 = f i ∨ x.2.2 = b) → (∀ j, T j = f j ∨ T j = f' j) → OkC M x (q, i, f i) T U := by
      intro x T g1 g2 g3 g4
      refine ⟨g1, ?_, ?_, ?_⟩
      · rw [hU]; simp only [g2, fi]
        intro h; rcases g3 with g | g <;> rw [g]; exact h.symm
      · intro j hj
        rw [hU] at hj ⊢; simp only at hj ⊢
        have : j = i := by by_contra hne; exact hj (fj j hne).symm
        subst this
        exact ⟨rfl, rfl, q', by rw [fi]; exact hδ⟩
      · intro j; rw [hU]; exact g4 j
    have o1 := okU (q, i, f i) f (Or.inl rfl) rfl (Or.inl rfl) (fun _ => Or.inl rfl)
    have o2 := okU (q, i, f i) f' (Or.inl rfl) rfl (Or.inl rfl) (fun _ => Or.inr rfl)
    have o3 := okU (q', i, b) f' (Or.inr ht) rfl (Or.inr rfl) (fun _ => Or.inr rfl)
    have o4 : OkC M (q', i, b) (q, i, f i) f' (fun j => (f' j, f' j)) :=
      ok_can (Or.inr ht) fi.symm
    refine ⟨(q', i, b), (q, i, f i), f', ?_, Or.inr ht, fi.symm, ?_⟩
    · refine ((((Relation.ReflTransGen.single s1).tail
        (stepU i (ok_can (Or.inl rfl) rfl) o1 ?_)).tail (stepT i o1 o2 ?_)).tail
        (stepK1 o2 o3)).tail (stepU i o3 o4 ?_)
      · intro j hj; rw [hU]; simp only [fj j hj]
      · intro j hj; exact (fj j hj).symm
      · intro j hj; rw [hU]; simp only [fj j hj]
    · simp only [yOf, aact, hf', ext_update]
def inTape (extra : ℕ) (w : List Bool) (z : ℕ) : Alphabet extra := (w[z]?).map Sum.inl
theorem abs_init (M : Machine) (w : List Bool) :
    absC (M := M) (Turing.TM0.init (w.map (symbol M.extra)), 0) =
      (0, 0, fun z => if 0 ≤ z then inTape M.extra w z.toNat else none) := by
  simp only [absC, Turing.TM0.init, sub_zero, Prod.mk.injEq, true_and]
  refine ⟨rfl, ?_⟩
  funext z
  rcases z with z | z
  · have h1 : (Turing.Tape.mk₁ (w.map (symbol M.extra))).nth (Int.ofNat z) =
        (w.map (symbol M.extra)).getI z := by
      show (Turing.Tape.mk₁ (w.map (symbol M.extra))).nth ((z : ℕ) : ℤ) = _
      rw [Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk'_nth_nat, Turing.ListBlank.nth_mk]
    rw [h1, if_pos (by simp)]
    simp only [inTape, Int.ofNat_eq_natCast, Int.toNat_natCast]
    rw [List.getI_eq_getElem?_getD, List.getElem?_map]
    rcases w[z]? with _ | b <;> rfl
  · rw [if_neg (by simp)]
    show (Turing.ListBlank.mk ([] : List (Alphabet M.extra))).nth z = none
    rw [Turing.ListBlank.nth_mk]; simp [List.getI]; rfl
def accF (M : Machine) (N : ℕ) : CV N → CD M N → Prop
  | .inl (.inl _), .inl x => M.δ x.1 x.2.2 = none ∧ M.accept x.1 = true
  | .inl (.inl _), .inr _ => False
  | _, _ => True
def tape0 (M : Machine) (P : ℕ) (w : List Bool) (j : Fin (2*P+1)) : Alphabet M.extra :=
  if P ≤ j.val then inTape M.extra w (j.val - P) else none
def ctl0 (M : Machine) (P : ℕ) (w : List Bool) : Ctl M (2*P+1) :=
  (0, ⟨P, by omega⟩, inTape M.extra w 0)
def start0 (M : Machine) (P : ℕ) (w : List Bool) : CV (2*P+1) → CD M (2*P+1) :=
  canC (ctl0 M P w) (ctl0 M P w) (tape0 M P w)
theorem yOf_start (M : Machine) (P : ℕ) (w : List Bool) (hP : w.length ≤ P) :
    yOf P (ctl0 M P w) (tape0 M P w) =
      absC (M := M) (Turing.TM0.init (w.map (symbol M.extra)), 0) := by
  rw [abs_init]
  simp only [yOf, ctl0, Prod.mk.injEq, true_and]
  refine ⟨by simp [cpos], ?_⟩
  funext z
  unfold ext
  split_ifs with h1 h2 h2
  · unfold tape0; rw [if_pos (by simp only; omega)]; congr 1; simp only; omega
  · unfold tape0; rw [if_neg (by simp only; omega)]
  · unfold inTape; rw [List.getElem?_eq_none (by omega)]; rfl
  · rfl
theorem start0_ok (M : Machine) (P : ℕ) (w : List Bool) :
    (ctl0 M P w).2.2 = tape0 M P w (ctl0 M P w).2.1 := by
  simp [ctl0, tape0]
theorem start0_proper (M : Machine) (P : ℕ) (w : List Bool) :
    ProperG (CR M (2*P+1)) (start0 M P w) :=
  (proper_mkC _ _ _ _).2 (ok_can (Or.inl rfl) (start0_ok M P w))
def Fwd (M : Machine) : ACfg M → ACfg M → Prop :=
  Relation.ReflTransGen (fun y y' => astep M y = some y')
theorem fwd_step {M : Machine} {y y' h : ACfg M} (hh : astep M h = none)
    (hs : astep M y = some y') (hy : Fwd M y h) : Fwd M y' h := by
  rcases Relation.ReflTransGen.cases_head hy with rfl | ⟨z, hz, hzh⟩
  · rw [hh] at hs; exact absurd hs (by simp)
  · rw [hs] at hz; rw [Option.some_injective _ hz]; exact hzh
theorem halted_astep {M : Machine} {c : Configuration M} :
    astep M (absC c) = none ↔ M.δ c.1.q c.1.Tape.head = none := by
  unfold astep
  rw [absC_head]
  show (match M.δ c.1.q c.1.Tape.head with
    | none => none
    | some (q', a) => some (q', aact a (absC c).2.1 (absC c).2.2)) = none ↔ _
  rcases M.δ c.1.q c.1.Tape.head with _ | ⟨q', a⟩ <;> simp
theorem csp_main (M : Machine) (w : List Bool) (P t : ℕ) (c : Configuration M)
    (hP : w.length ≤ P) (hH : Halted M w t c)
    (hsp : ∀ s ≤ t, ∀ c', run M w s = some c' → c'.2.natAbs ≤ P) :
    (∃ c', Relation.ReflTransGen (StepG (CR M (2*P+1))) (start0 M P w) c' ∧
      ∀ v, accF M (2*P+1) v (c' v)) ↔ M.accept c.1.q = true := by
  have fwd : ∀ s ≤ t, ∀ cs, run M w s = some cs → ∃ x e f,
      Relation.ReflTransGen (StepG (CR M (2*P+1))) (start0 M P w) (canC x e f) ∧
      (x = e ∨ Tgt M x e) ∧ x.2.2 = f x.2.1 ∧ yOf P x f = absC cs ∧
      Fwd M (yOf P (ctl0 M P w) (tape0 M P w)) (absC cs) := by
    intro s
    induction s with
    | zero =>
      intro _ cs hcs
      rw [run_zero] at hcs
      have := Option.some_injective _ hcs
      subst this
      refine ⟨_, _, _, .refl, Or.inl rfl, start0_ok M P w, yOf_start M P w hP, ?_⟩
      rw [yOf_start M P w hP]; exact .refl
    | succ s ih =>
      intro hs cs hcs
      rw [run_succ] at hcs
      rcases hr : run M w s with _ | c1
      · rw [hr] at hcs; exact absurd hcs (by simp [next_none'])
      obtain ⟨x, e, f, h1, h2, h3, h4, h5⟩ := ih (by omega) c1 hr
      rw [hr] at hcs
      have h6 := absC_next c1
      rw [hcs] at h6
      have h7 := hsp (s+1) hs cs (by rw [run_succ, hr, hcs])
      obtain ⟨x', e', f', g1, g2, g3, g4⟩ := can_sim P h2 h3 (absC cs) (by rw [h4]; exact h6.symm)
        (by simp only [absC]; push_cast; omega)
      exact ⟨x', e', f', h1.trans g1, g2, g3, g4, h5.tail h6.symm⟩
  obtain ⟨x, e, f, h1, h2, h3, h4, h5⟩ := fwd t le_rfl c hH.1
  have hh := halted_astep.2 hH.2
  constructor
  · rintro ⟨c', hc', hF⟩
    have inv : ∃ x e T U, c' = mkC x e T U ∧ Fwd M (decC P x U) (absC c) := by
      clear hF
      induction hc' with
      | refl =>
        refine ⟨_, _, _, _, rfl, ?_⟩
        have : decC P (ctl0 M P w) (fun j => (tape0 M P w j, tape0 M P w j)) =
            yOf P (ctl0 M P w) (tape0 M P w) := by
          unfold decC yOf
          simp only [start0_ok]
          rw [Function.update_eq_self]
        rw [this]; exact h5
      | tail _ hs ih =>
        obtain ⟨x, e, T, U, rfl, hf⟩ := ih
        obtain ⟨x', e', T', U', rfl⟩ := proper_repr (by omega) _ hs.2.1
        refine ⟨_, _, _, _, rfl, ?_⟩
        rcases dec_step P hs with h | h | h
        · rw [← h]; exact hf
        · exact fwd_step hh h hf
        · exact Relation.ReflTransGen.head h hf
    obtain ⟨x, e, T, U, rfl, hf⟩ := inv
    have h6 : M.δ x.1 x.2.2 = none ∧ M.accept x.1 = true := hF (.inl (.inl ()))
    have h7 : astep M (decC P x U) = none := by
      unfold astep decC
      simp only [ext_cpos, Function.update_self, h6.1]
    rcases Relation.ReflTransGen.cases_head hf with h | ⟨z, hz, -⟩
    · have : x.1 = c.1.q := congrArg Prod.fst h
      rw [← this]; exact h6.2
    · rw [h7] at hz; exact absurd hz (by simp)
  · intro ha
    refine ⟨_, h1, ?_⟩
    have e1 : x.1 = c.1.q := congrArg Prod.fst h4
    have e2 : x.2.2 = c.1.Tape.head := by
      have := absC_head c
      rw [← h4] at this
      simp only [yOf, ext_cpos] at this
      rw [h3, this]
    rintro ((⟨⟩ | ⟨⟩) | (j | j))
    · exact ⟨by rw [e1, e2]; exact hH.2, by rw [e1]; exact ha⟩
    all_goals trivial
abbrev Bun (K : ℕ) := Fin (K+1) → Option Bool
abbrev EK (K : ℕ) : ℕ := Fintype.card (Option (Bun K))
abbrev G (K : ℕ) := Alphabet (EK K)
noncomputable def mark (K : ℕ) : G K := some (.inr (Fintype.equivFin (Option (Bun K)) none))
open Classical in
noncomputable def encB {K : ℕ} (c : Bun K) : G K :=
  if c = (fun _ => none) then none else some (.inr (Fintype.equivFin (Option (Bun K)) (some c)))
noncomputable def decB {K : ℕ} : G K → Option (Bun K)
  | none => some (fun _ => none)
  | some (.inl b) => some (Function.update (fun _ => none) 0 (some b))
  | some (.inr e) => (Fintype.equivFin (Option (Bun K))).symm e
@[simp] theorem decB_mark (K : ℕ) : decB (mark K) = none := by simp [decB, mark]
@[simp] theorem decB_encB {K : ℕ} (c : Bun K) : decB (encB c) = some c := by
  unfold encB
  split_ifs with h
  · rw [h]; rfl
  · simp [decB]
theorem encB_none {K : ℕ} (c : Bun K) (h : decB (encB c) = some (fun _ => none)) :
    encB c = none := by
  rw [decB_encB] at h
  unfold encB; rw [if_pos (Option.some_injective _ h)]
structure Frag (K : ℕ) (X : Type) where
  Lam : Type
  ft : Fintype Lam
  entry : Lam
  tr : Lam → G K → (Lam ⊕ X) × Turing.TM0.Stmt (G K)
inductive Ex {K : ℕ} {X : Type} (A : Frag K X) (B : ℕ) :
    A.Lam → ℤ → (ℤ → G K) → ℕ → X → ℤ → (ℤ → G K) → Prop
  | exit (q i f x a) (h : A.tr q (f i) = (.inr x, a)) (hi : i.natAbs ≤ B) :
      Ex A B q i f 1 x (aact a i f).1 (aact a i f).2
  | step (q i f q' a n x i' f') (h : A.tr q (f i) = (.inl q', a)) (hi : i.natAbs ≤ B)
      (hr : Ex A B q' (aact a i f).1 (aact a i f).2 n x i' f') : Ex A B q i f (n+1) x i' f'
def Enc {K : ℕ} (S : Fin (K+1) → List Bool) (f : ℤ → G K) : Prop :=
  f (-1) = mark K ∧ (∀ j : ℕ, decB (f j) = some (fun k => (S k).reverse[j]?)) ∧
    ∀ j : ℕ, decB (f j) = some (fun _ => none) → f j = none
def Runs {K : ℕ} {X : Type} (A : Frag K X) (B : ℕ) (S : Fin (K+1) → List Bool) (n : ℕ) (x : X)
    (S' : Fin (K+1) → List Bool) : Prop :=
  ∀ f, Enc S f → ∃ f', Enc S' f' ∧ Ex A B A.entry (-1) f n x (-1) f'
noncomputable def pureF {K : ℕ} {X : Type} (x : X) : Frag K X where
  Lam := Unit
  ft := inferInstance
  entry := ()
  tr := fun _ _ => (.inr x, .write (mark K))
theorem runs_pure {K : ℕ} {X : Type} (x : X) (B : ℕ) (hB : 1 ≤ B) (S : Fin (K+1) → List Bool) :
    Runs (pureF x) B S 1 x S := by
  intro f hf
  refine ⟨f, hf, ?_⟩
  have := Ex.exit (A := pureF (K := K) x) (B := B) () (-1) f x (.write (mark K)) rfl (by simpa using hB)
  simp only [aact] at this
  rwa [← hf.1, Function.update_eq_self] at this
def bindF {K : ℕ} {X Y : Type} [Fintype X] (A : Frag K X) (C : X → Frag K Y) : Frag K Y where
  Lam := A.Lam ⊕ (Σ x, (C x).Lam)
  ft := by
    haveI := A.ft
    haveI := fun x => (C x).ft
    infer_instance
  entry := .inl A.entry
  tr := fun q g => match q with
    | .inl q => match A.tr q g with
      | (.inl q', a) => (.inl (.inl q'), a)
      | (.inr x, a) => (.inl (.inr ⟨x, (C x).entry⟩), a)
    | .inr ⟨x, q⟩ => match (C x).tr q g with
      | (.inl q', a) => (.inl (.inr ⟨x, q'⟩), a)
      | (.inr y, a) => (.inr y, a)
theorem ex_bind_right {K : ℕ} {X Y : Type} [Fintype X] (A : Frag K X) (C : X → Frag K Y) (B : ℕ)
    (x : X) {q i f n y i' f'} (h : Ex (C x) B q i f n y i' f') :
    Ex (bindF A C) B (.inr ⟨x, q⟩) i f n y i' f' := by
  induction h with
  | exit q i f y a h hi => exact Ex.exit _ _ _ _ _ (by simp only [bindF, h]) hi
  | step q i f q' a n y i' f' h hi _ ih =>
    exact Ex.step (A := bindF A C) _ _ _ (Sum.inr ⟨x, q'⟩ : A.Lam ⊕ (Σ x, (C x).Lam)) a _ _ _ _
      (by simp only [bindF, h]) hi ih
theorem ex_bind {K : ℕ} {X Y : Type} [Fintype X] (A : Frag K X) (C : X → Frag K Y) (B : ℕ)
    {q i f n x i' f' m y i'' f''} (h : Ex A B q i f n x i' f')
    (h2 : Ex (C x) B (C x).entry i' f' m y i'' f'') :
    Ex (bindF A C) B (.inl q) i f (n+m) y i'' f'' := by
  induction h with
  | exit q i f x a h hi =>
    rw [Nat.add_comm]
    exact Ex.step (A := bindF A C) _ _ _ (Sum.inr ⟨x, (C x).entry⟩ : A.Lam ⊕ (Σ x, (C x).Lam)) a _ _ _ _ (by simp only [bindF, h]) hi
      (ex_bind_right A C B x h2)
  | step q i f q' a n x i' f' h hi _ ih =>
    have := Ex.step (A := bindF A C) (B := B) (.inl q) i f (.inl q') a _ _ _ _
      (by simp only [bindF, h]) hi (ih h2)
    rwa [Nat.add_right_comm] at this
theorem runs_bind {K : ℕ} {X Y : Type} [Fintype X] {A : Frag K X} {C : X → Frag K Y} {B : ℕ}
    {S S' S'' n x m y} (h : Runs A B S n x S') (h2 : Runs (C x) B S' m y S'') :
    Runs (bindF A C) B S (n+m) y S'' := by
  intro f hf
  obtain ⟨f', hf', e1⟩ := h f hf
  obtain ⟨f'', hf'', e2⟩ := h2 f' hf'
  exact ⟨f'', hf'', ex_bind A C B e1 e2⟩
def loopF {K : ℕ} {Y : Type} (A : Frag K (Unit ⊕ Y)) : Frag K Y where
  Lam := A.Lam
  ft := A.ft
  entry := A.entry
  tr := fun q g => match A.tr q g with
    | (.inl q', a) => (.inl q', a)
    | (.inr (.inl _), a) => (.inl A.entry, a)
    | (.inr (.inr y), a) => (.inr y, a)
theorem ex_loop_out {K : ℕ} {Y : Type} (A : Frag K (Unit ⊕ Y)) (B : ℕ)
    {q i f n z i' f'} (h : Ex A B q i f n z i' f') : ∀ y, z = .inr y →
    Ex (loopF A) B q i f n y i' f' := by
  induction h with
  | exit q i f z a h hi =>
    rintro y rfl
    exact Ex.exit (A := loopF A) _ _ _ _ _ (by simp only [loopF, h]) hi
  | step q i f q' a n z i' f' h hi _ ih =>
    intro y hy
    exact Ex.step (A := loopF A) _ _ _ q' a _ _ _ _ (by simp only [loopF, h]) hi (ih y hy)
theorem ex_loop_again {K : ℕ} {Y : Type} (A : Frag K (Unit ⊕ Y)) (B : ℕ)
    {q i f n z i' f' m y i'' f''} (h : Ex A B q i f n z i' f') : z = .inl () →
    Ex (loopF A) B A.entry i' f' m y i'' f'' → Ex (loopF A) B q i f (n+m) y i'' f'' := by
  induction h with
  | exit q i f z a h hi =>
    rintro rfl h2
    rw [Nat.add_comm]
    exact Ex.step (A := loopF A) _ _ _ A.entry a _ _ _ _ (by simp only [loopF, h]) hi h2
  | step q i f q' a n z i' f' h hi _ ih =>
    intro hz h2
    have := Ex.step (A := loopF A) (B := B) q i f q' a _ _ _ _ (by simp only [loopF, h]) hi (ih hz h2)
    rwa [Nat.add_right_comm] at this
theorem runs_loop_out {K : ℕ} {Y : Type} {A : Frag K (Unit ⊕ Y)} {B : ℕ} {S S' n y}
    (h : Runs A B S n (.inr y) S') : Runs (loopF A) B S n y S' := by
  intro f hf
  obtain ⟨f', hf', e1⟩ := h f hf
  exact ⟨f', hf', ex_loop_out A B e1 y rfl⟩
theorem runs_loop_again {K : ℕ} {Y : Type} {A : Frag K (Unit ⊕ Y)} {B : ℕ} {S S' S'' n m y}
    (h : Runs A B S n (.inl ()) S') (h2 : Runs (loopF A) B S' m y S'') :
    Runs (loopF A) B S (n+m) y S'' := by
  intro f hf
  obtain ⟨f', hf', e1⟩ := h f hf
  obtain ⟨f'', hf'', e2⟩ := h2 f' hf'
  exact ⟨f'', hf'', ex_loop_again A B e1 rfl e2⟩
noncomputable def pushF {K : ℕ} (k : Fin (K+1)) (b : Bool) : Frag K Unit where
  Lam := Fin 3
  ft := inferInstance
  entry := 0
  tr := fun q g =>
    if q = 0 then (.inl 1, .move .right)
    else if q = 1 then
      match decB g with
      | none => (.inl 1, .move .right)
      | some c => if c k = none then (.inl 2, .write (encB (Function.update c k (some b))))
          else (.inl 1, .move .right)
    else
      match decB g with
      | none => (.inr (), .write (mark K))
      | some _ => (.inl 2, .move .left)
noncomputable def popF {K : ℕ} (k : Fin (K+1)) : Frag K (Option Bool) where
  Lam := Fin 3 ⊕ Bool
  ft := inferInstance
  entry := .inl 0
  tr := fun q g => match q with
    | .inl q =>
      if q = 0 then (.inl (.inl 1), .move .right)
      else if q = 1 then
        match decB g with
        | none => (.inl (.inl 1), .move .right)
        | some c => if c k = none then (.inl (.inl 2), .move .left)
            else (.inl (.inl 1), .move .right)
      else
        match decB g with
        | none => (.inr none, .write (mark K))
        | some c => (.inl (.inr ((c k).getD false)), .write (encB (Function.update c k none)))
    | .inr b =>
      match decB g with
      | none => (.inr (some b), .write (mark K))
      | some _ => (.inl (.inr b), .move .left)
theorem scan_right {K : ℕ} {X : Type} (A : Frag K X) (B : ℕ) (q : A.Lam) (f : ℤ → G K) (L : ℕ)
    (hq : ∀ j : ℕ, j < L → A.tr q (f j) = (.inl q, .move .right)) (hB : L ≤ B)
    {n x i' f'} (h : Ex A B q L f n x i' f') : ∀ d j : ℕ, j + d = L →
      Ex A B q j f (d + n) x i' f' := by
  intro d
  induction d with
  | zero => intro j hj; have : j = L := by omega
            subst this; simpa using h
  | succ d ih =>
    intro j hj
    have := Ex.step (A := A) (B := B) q j f q (.move .right) (d+n) x i' f' (hq j (by omega)) (by omega)
      (by have := ih (j+1) (by omega); simpa [aact] using this)
    rwa [Nat.add_right_comm] at this
theorem scan_left {K : ℕ} {X : Type} (A : Frag K X) (B : ℕ) (q : A.Lam) (f : ℤ → G K) (x : X)
    (hf : ∀ j : ℕ, A.tr q (f j) = (.inl q, .move .left)) (hm : f (-1) = mark K)
    (hx : A.tr q (mark K) = (.inr x, .write (mark K))) (hB1 : 1 ≤ B) :
    ∀ j : ℕ, j ≤ B + 1 → Ex A B q ((j:ℤ)-1) f (j+1) x (-1) f := by
  intro j
  induction j with
  | zero =>
    intro _
    have := Ex.exit (A := A) (B := B) q (-1) f x (.write (mark K)) (by rw [hm, hx]) (by simpa using hB1)
    simp only [aact] at this
    rw [← hm, Function.update_eq_self] at this
    simpa using this
  | succ j ih =>
    intro hj
    refine Ex.step (A := A) (B := B) q _ f q (.move .left) (j+1) x (-1) f ?_ (by push_cast; omega) ?_
    · have : ((j+1 : ℕ):ℤ) - 1 = (j:ℤ) := by push_cast; ring
      rw [this]; exact hf j
    · have : ((j+1 : ℕ):ℤ) - 1 - 1 = (j:ℤ) - 1 := by push_cast; ring
      simp only [aact, this]; exact ih (by omega)
theorem runs_push {K : ℕ} (k : Fin (K+1)) (b : Bool) (B : ℕ) (S : Fin (K+1) → List Bool)
    (hB : (S k).length + 1 ≤ B) :
    Runs (pushF k b) B S (2*(S k).length + 4) () (Function.update S k (b :: S k)) := by
  intro f hf
  obtain ⟨hm, hd, hz⟩ := hf
  set L := (S k).length with hL
  let f' := Function.update f (L:ℤ) (encB (Function.update (fun k' => (S k').reverse[L]?) k (some b)))
  have hf' : Enc (Function.update S k (b :: S k)) f' := by
    refine ⟨by simp only [f']; rw [Function.update_of_ne (by omega)]; exact hm, fun j => ?_, fun j hj' => ?_⟩
    rotate_left
    · by_cases hj : j = L
      · subst hj; simp only [f', Function.update_self] at hj' ⊢; exact encB_none _ hj'
      · simp only [f'] at hj' ⊢
        rw [Function.update_of_ne (by exact_mod_cast hj)] at hj' ⊢; exact hz j hj'
    by_cases hj : j = L
    · subst hj
      simp only [f', Function.update_self, decB_encB, Option.some.injEq]
      funext k'
      by_cases hk : k' = k
      · subst hk; simp [hL]
      · simp [Function.update_of_ne hk]
    · simp only [f']
      rw [Function.update_of_ne (by exact_mod_cast hj), hd j]
      congr 1; funext k'
      by_cases hk : k' = k
      · subst hk
        simp only [Function.update_self, List.reverse_cons]
        rcases Nat.lt_or_ge j L with h | h
        · rw [List.getElem?_append_left (by simp; omega)]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      · rw [Function.update_of_ne hk]
  refine ⟨f', hf', ?_⟩
  have e3 := scan_left (pushF k b) B (2 : Fin 3) f' () (fun j => by simp [pushF, hf'.2.1 j]) hf'.1
    (by simp [pushF]) (by omega) (L+1) (by omega)
  have e2 : Ex (pushF k b) B (1 : Fin 3) L f (L+1+1+1) () (-1) f' := by
    refine Ex.step (A := pushF k b) (1 : Fin 3) _ f (2 : Fin 3)
      (.write (encB (Function.update (fun k' => (S k').reverse[L]?) k (some b)))) _ _ _ _ ?_ (by omega) ?_
    · have hn : (S k).reverse[L]? = none := by simp [hL]
      simp only [pushF, hd L, hn]; simp
    · have : ((L+1:ℕ):ℤ) - 1 = L := by push_cast; ring
      rw [this] at e3; exact e3
  have e1 := scan_right (pushF k b) B (1 : Fin 3) f L (fun j hj => by
    have : (S k).reverse[j]? ≠ none := by simp; omega
    simp only [pushF, hd j, this]; simp) (by omega) e2 L 0 (by omega)
  have e0 := Ex.step (A := pushF k b) (B := B) (0 : Fin 3) (-1) f (1 : Fin 3) (.move .right) _ _ _ _
    (by simp [pushF]) (by simp; omega) (by simpa [aact] using e1)
  have hn : L + (L+1+1+1) + 1 = 2*L+4 := by ring
  rw [hn] at e0; exact e0
theorem runs_pop_nil {K : ℕ} (k : Fin (K+1)) (B : ℕ) (S : Fin (K+1) → List Bool)
    (hB : 1 ≤ B) (hS : S k = []) : Runs (popF k) B S 3 none S := by
  intro f hf
  refine ⟨f, hf, ?_⟩
  obtain ⟨hm, hd, hz⟩ := hf
  have h0 := hd 0
  have e2 := Ex.exit (A := popF k) (B := B) (.inl 2) (-1) f none (.write (mark K))
    (by simp [popF, hm]) (by simpa using hB)
  simp only [aact] at e2
  rw [← hm, Function.update_eq_self] at e2
  have e1 := Ex.step (A := popF k) (B := B) (.inl 1) 0 f (.inl 2) (.move .left) _ _ _ _
    (by have h0' : decB (f 0) = _ := h0
        simp [popF, h0', hS]) (by simp) (by simpa [aact] using e2)
  exact Ex.step (A := popF k) (B := B) (.inl 0) (-1) f (.inl 1) (.move .right) _ _ _ _
    (by simp [popF]) (by simpa using hB) (by simpa [aact] using e1)
theorem runs_pop_cons {K : ℕ} (k : Fin (K+1)) (B : ℕ) (S : Fin (K+1) → List Bool) (b : Bool)
    (l : List Bool) (hS : S k = b :: l) (hB : (S k).length + 1 ≤ B) :
    Runs (popF k) B S (2*l.length + 6) (some b) (Function.update S k l) := by
  intro f hf
  obtain ⟨hm, hd, hz⟩ := hf
  rw [hS] at hB; simp only [List.length_cons] at hB
  set L := l.length with hL
  let f' := Function.update f (L:ℤ) (encB (Function.update (fun k' => (S k').reverse[L]?) k none))
  have hf' : Enc (Function.update S k l) f' := by
    refine ⟨by simp only [f']; rw [Function.update_of_ne (by omega)]; exact hm, fun j => ?_, fun j hj' => ?_⟩
    rotate_left
    · by_cases hj : j = L
      · subst hj; simp only [f', Function.update_self] at hj' ⊢; exact encB_none _ hj'
      · simp only [f'] at hj' ⊢
        rw [Function.update_of_ne (by exact_mod_cast hj)] at hj' ⊢; exact hz j hj'
    by_cases hj : j = L
    · subst hj
      simp only [f', Function.update_self, decB_encB, Option.some.injEq]
      funext k'
      by_cases hk : k' = k
      · subst hk; simp [hL]
      · simp [Function.update_of_ne hk]
    · simp only [f']
      rw [Function.update_of_ne (by exact_mod_cast hj), hd j]
      congr 1; funext k'
      by_cases hk : k' = k
      · subst hk
        simp only [Function.update_self, hS, List.reverse_cons]
        rcases Nat.lt_or_ge j L with h | h
        · rw [List.getElem?_append_left (by simp; omega)]
        · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]
      · rw [Function.update_of_ne hk]
  refine ⟨f', hf', ?_⟩
  have e4 := scan_left (popF k) B (.inr b) f' (some b) (fun j => by simp [popF, hf'.2.1 j]) hf'.1
    (by simp [popF]) (by omega) (L+1) (by omega)
  have e3 : Ex (popF k) B (.inl 2) L f (L+1+1+1) (some b) (-1) f' := by
    refine Ex.step (A := popF k) (.inl 2) _ f (.inr b)
      (.write (encB (Function.update (fun k' => (S k').reverse[L]?) k none))) _ _ _ _ ?_ (by omega) ?_
    · have hn : (S k).reverse[L]? = some b := by simp [hS, hL]
      simp only [popF, hd L, hn]; simp
    · have : ((L+1:ℕ):ℤ) - 1 = L := by push_cast; ring
      rw [this] at e4; exact e4
  have e2 : Ex (popF k) B (.inl 1) ((L+1:ℕ):ℤ) f (L+1+1+1+1) (some b) (-1) f' := by
    refine Ex.step (A := popF k) (.inl 1) _ f (.inl 2) (.move .left) _ _ _ _ ?_ (by omega) ?_
    · simp only [popF, hd (L+1)]; simp [hS, hL]
    · have : ((L+1:ℕ):ℤ) - 1 = L := by push_cast; ring
      simp only [aact, this]; exact e3
  have e1 := scan_right (popF k) B (.inl 1) f (L+1) (fun j hj => by
    have : (S k).reverse[j]? ≠ none := by simp [hS]; omega
    simp only [popF, hd j, this]; simp) (by omega) e2 (L+1) 0 (by omega)
  have e0 := Ex.step (A := popF k) (B := B) (.inl 0) (-1) f (.inl 1) (.move .right) _ _ _ _
    (by simp [popF]) (by simp; omega) (by simpa [aact] using e1)
  have hn : L + 1 + (L+1+1+1+1) + 1 = 2*L+6 := by ring
  rw [hn] at e0; exact e0
inductive AEx (M : Machine) (B : ℕ) : ACfg M → ℕ → ACfg M → Prop
  | refl (y) (h : y.2.1.natAbs ≤ B) : AEx M B y 0 y
  | step (y y' n z) (h : y.2.1.natAbs ≤ B) (hs : astep M y = some y') (hr : AEx M B y' n z) :
      AEx M B y (n+1) z
theorem run_of_aex {M : Machine} {B : ℕ} {w : List Bool} {y n z} (h : AEx M B y n z) :
    ∀ s c, run M w s = some c → absC c = y → ∃ c', run M w (s+n) = some c' ∧ absC c' = z ∧
      ∀ s', s ≤ s' → s' ≤ s+n → ∀ c'', run M w s' = some c'' → c''.2.natAbs ≤ B := by
  induction h with
  | refl y h =>
    intro s c hc hy
    refine ⟨c, hc, hy, fun s' h1 h2 c'' hc'' => ?_⟩
    have : s' = s := by omega
    subst this
    rw [hc] at hc''; rw [← Option.some_injective _ hc'']
    rw [← hy] at h; exact h
  | step y y' n z h hs _ ih =>
    intro s c hc hy
    have h1 := absC_next c
    rw [hy, hs, ← hc, ← run_succ] at h1
    rcases hr : run M w (s+1) with _ | c1
    · rw [hr] at h1; simp at h1
    rw [hr] at h1
    obtain ⟨c', g1, g2, g3⟩ := ih (s+1) c1 hr (Option.some_injective _ h1)
    refine ⟨c', by rw [← g1]; congr 1; ring, g2, fun s' h2 h3 c'' hc'' => ?_⟩
    rcases Nat.eq_or_lt_of_le h2 with rfl | h4
    · rw [hc] at hc''; rw [← Option.some_injective _ hc'']
      rw [← hy] at h; exact h
    · exact g3 s' h4 (by omega) c'' hc''
abbrev WSt {K : ℕ} {X : Type} (A : Frag K X) := Fin 2 ⊕ (A.Lam ⊕ X)
theorem wst_equiv {K : ℕ} {X : Type} [Fintype X] (A : Frag K X) :
    ∃ n, ∃ e : WSt A ≃ Fin (n+1), e (.inl 0) = 0 := by
  haveI := A.ft
  have hc : 0 < Fintype.card (WSt A) := Fintype.card_pos_iff.2 ⟨.inl 0⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  let e0 : WSt A ≃ Fin (n+1) := (Fintype.equivFin _).trans (finCongr hn)
  exact ⟨n, e0.trans (Equiv.swap (e0 (.inl 0)) 0), by simp⟩
noncomputable def wδ {K : ℕ} {X : Type} (A : Frag K X) (q : WSt A) (g : G K) :
    Option (WSt A × Turing.TM0.Stmt (G K)) :=
  match q with
  | .inl i => if i = 0 then some (.inl 1, .move .left) else some (.inr (.inl A.entry), .write (mark K))
  | .inr (.inl q) => some (.inr (A.tr q g).1, (A.tr q g).2)
  | .inr (.inr _) => none
def wacc {K : ℕ} {X : Type} (A : Frag K X) (acc : X → Bool) : WSt A → Bool
  | .inr (.inr x) => acc x
  | _ => false
noncomputable def wrapM {K : ℕ} {X : Type} [Fintype X] (A : Frag K X) (acc : X → Bool) : Machine where
  extra := EK K
  states := (wst_equiv A).choose
  δ := fun q g => (wδ A ((wst_equiv A).choose_spec.choose.symm q) g).map
    (fun p => ((wst_equiv A).choose_spec.choose p.1, p.2))
  accept := fun q => wacc A acc ((wst_equiv A).choose_spec.choose.symm q)
noncomputable def wE {K : ℕ} {X : Type} [Fintype X] (A : Frag K X) (acc : X → Bool) :
    WSt A ≃ Fin ((wrapM A acc).states+1) := (wst_equiv A).choose_spec.choose
theorem wrap_step {K : ℕ} {X : Type} [Fintype X] (A : Frag K X) (acc : X → Bool) (q : WSt A)
    (i : ℤ) (f : ℤ → G K) (q' a) (h : wδ A q (f i) = some (q', a)) :
    astep (wrapM A acc) (wE A acc q, i, f) = some (wE A acc q', aact a i f) := by
  have : (wrapM A acc).δ (wE A acc q) (f i) = some (wE A acc q', a) := by
    show (wδ A ((wst_equiv A).choose_spec.choose.symm ((wst_equiv A).choose_spec.choose q)) (f i)).map _ = _
    rw [Equiv.symm_apply_apply, h]; rfl
  unfold astep
  simp only [this]
  rfl
theorem wrap_ex {K : ℕ} {X : Type} [Fintype X] (A : Frag K X) (acc : X → Bool) {B : ℕ}
    {q i f n x i' f'} (h : Ex A B q i f n x i' f') (hi' : i'.natAbs ≤ B) :
    AEx (wrapM A acc) B (wE A acc (.inr (.inl q)), i, f) n (wE A acc (.inr (.inr x)), i', f') := by
  induction h with
  | exit q i f x a h hi =>
    exact AEx.step _ _ _ _ hi (wrap_step A acc _ i f (.inr (.inr x)) a (by simp only [wδ, h]))
      (AEx.refl _ hi')
  | step q i f q' a n x i' f' h hi _ ih =>
    exact AEx.step _ _ _ _ hi (wrap_step A acc _ i f (.inr (.inl q')) a (by simp only [wδ, h]))
      (ih hi')
def S0 {K : ℕ} (w : List Bool) : Fin (K+1) → List Bool := Function.update (fun _ => []) 0 w.reverse
noncomputable def f0 (K : ℕ) (w : List Bool) : ℤ → G K :=
  Function.update (fun z => if 0 ≤ z then inTape (EK K) w z.toNat else none) (-1) (mark K)
theorem enc_init {K : ℕ} (w : List Bool) : Enc (K := K) (S0 w) (f0 K w) := by
  have hv : ∀ j : ℕ, f0 K w j = inTape (EK K) w j := by
    intro j; unfold f0; rw [Function.update_of_ne (by omega)]; simp
  refine ⟨by simp [f0], fun j => ?_, fun j => ?_⟩
  · rw [hv]
    have : (fun k => ((S0 (K := K) w) k).reverse[j]?) = Function.update (fun _ => none) 0 w[j]? := by
      funext k
      by_cases hk : k = 0
      · subst hk; simp [S0]
      · simp [S0, Function.update_of_ne hk]
    rw [this]
    unfold inTape
    rcases w[j]? with _ | b
    · show some _ = some _
      congr 1; funext k; by_cases hk : k = 0
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    · rfl
  · rw [hv]; unfold inTape
    rcases w[j]? with _ | b
    · intro _; rfl
    · intro h
      have h2 := congrFun (Option.some_injective _ h) 0
      simp at h2
theorem wrap_run {K : ℕ} {X : Type} [Fintype X] (A : Frag K X) (acc : X → Bool) {B : ℕ}
    (hB : 1 ≤ B) (w : List Bool) {n x i' f'} (h : Ex A B A.entry (-1) (f0 K w) n x i' f')
    (hi' : i'.natAbs ≤ B) :
    ∃ c, Halted (wrapM A acc) w (2+n) c ∧ absC c = (wE A acc (.inr (.inr x)), i', f') ∧
      ∀ s ≤ 2+n, ∀ c', run (wrapM A acc) w s = some c' → c'.2.natAbs ≤ B := by
  have e0 : wE A acc (.inl 0) = 0 := (wst_equiv A).choose_spec.choose_spec
  have h0 := abs_init (wrapM A acc) w
  have a1 := wrap_step A acc (.inl 0) 0 (fun z => if 0 ≤ z then inTape (EK K) w z.toNat else none)
    (.inl 1) (.move .left) rfl
  have a2 := wrap_step A acc (.inl 1) (-1) (fun z => if 0 ≤ z then inTape (EK K) w z.toNat else none)
    (.inr (.inl A.entry)) (.write (mark K)) rfl
  rw [e0] at a1
  have a3 := AEx.step (B := B) _ _ _ _ (by simp) a1
    (AEx.step _ _ _ _ (by simpa [aact] using hB) a2 (wrap_ex A acc h hi'))
  obtain ⟨c, g1, g2, g3⟩ := run_of_aex (w := w) a3 0 _ (run_zero _ _) h0
  have hn : 0 + (n + 1 + 1) = 2 + n := by ring
  rw [hn] at g1 g3
  refine ⟨c, ⟨g1, ?_⟩, g2, fun s hs => g3 s (by omega) hs⟩
  rw [← halted_astep, g2]
  unfold astep
  have : (wrapM A acc).δ (wE A acc (.inr (.inr x))) (f' i') = none := by
    show (wδ A ((wst_equiv A).choose_spec.choose.symm ((wst_equiv A).choose_spec.choose _)) (f' i')).map _ = _
    rw [Equiv.symm_apply_apply]; rfl
  simp only [this]
theorem poly_pos {C d n : ℕ} (hC : 1 ≤ C) : 1 ≤ polynomial C d n :=
  Nat.mul_pos hC (Nat.pow_pos (by omega))
theorem dec_wrap {K : ℕ} (L : Set (List Bool)) (A : Frag K Bool) (C d : ℕ) (hC : 1 ≤ C)
    (h : ∀ w, ∃ n b S', Runs A (polynomial C d w.length) (S0 w) n b S' ∧ (b = true ↔ w ∈ L)) :
    InPSPACE L := by
  refine ⟨wrapM A id, C, d, fun w => ?_⟩
  obtain ⟨n, b, S', hr, hb⟩ := h w
  obtain ⟨f', -, he⟩ := hr _ (enc_init w)
  have hp := poly_pos (d := d) (n := w.length) hC
  obtain ⟨c, h1, h2, h3⟩ := wrap_run A id hp w he (by simpa using hp)
  refine ⟨2+n, c, h1, ?_, h3⟩
  have hq : c.1.q = wE A id (.inr (.inr b)) := congrArg Prod.fst h2
  rw [hq, ← hb]
  show wacc A id ((wst_equiv A).choose_spec.choose.symm ((wst_equiv A).choose_spec.choose _)) = true ↔ _
  rw [Equiv.symm_apply_apply]; rfl
open Classical in
noncomputable def outF {K : ℕ} : Frag K Unit where
  Lam := Fin 4
  ft := inferInstance
  entry := 0
  tr := fun q g =>
    if q = 0 then (.inl 1, .move .right)
    else if q = 1 then
      if decB g = some (fun _ => none) then (.inl 2, .write none)
      else (.inl 3, .write (((decB g).getD (fun _ => none) 0).map Sum.inl))
    else if q = 3 then (.inl 1, .move .right)
    else if g = mark K then (.inr (), .move .right) else (.inl 2, .move .left)
theorem out_left {K : ℕ} (B : ℕ) (f : ℤ → G K) (hm : f (-1) = mark K) :
    ∀ j : ℕ, (∀ i < j, f (i:ℕ) ≠ mark K) → j ≤ B + 1 → 1 ≤ B →
    Ex outF B (2 : Fin 4) ((j:ℤ)-1) f (j+1) () 0 f := by
  intro j
  induction j with
  | zero =>
    intro _ _ hB
    have := Ex.exit (A := outF (K := K)) (B := B) (2 : Fin 4) (-1) f () (.move .right)
      (by simp [outF, hm]) (by simpa using hB)
    simpa [aact] using this
  | succ j ih =>
    intro h hj hB
    have e1 : ((j+1 : ℕ):ℤ) - 1 = (j:ℤ) := by push_cast; ring
    rw [e1]
    exact Ex.step (A := outF (K := K)) (B := B) (2 : Fin 4) _ f (2 : Fin 4) (.move .left) (j+1) () 0 f
      (by simp [outF, h j (by omega)]) (by omega)
      (ih (fun i hi => h i (by omega)) (by omega) hB)
theorem out_right {K : ℕ} (B : ℕ) (S : Fin (K+1) → List Bool) (Lm : ℕ)
    (hL : ∀ k, (S k).length ≤ Lm) (hB : Lm + 1 ≤ B) :
    ∀ d j : ℕ, j + d = Lm → ∀ f : ℤ → G K, f (-1) = mark K →
      (∀ i : ℕ, i < j → f i = ((S 0).reverse[i]?).map Sum.inl) →
      (∀ i : ℕ, j ≤ i → decB (f i) = some (fun k => (S k).reverse[i]?) ∧
        (decB (f i) = some (fun _ => none) → f i = none)) →
      ∃ f' n, n ≤ 2*d + Lm + 3 ∧ (∀ i : ℕ, f' i = ((S 0).reverse[i]?).map Sum.inl) ∧
        Ex outF B (1 : Fin 4) j f n () 0 f' := by
  have hnm : ∀ o : Option Bool, (o.map Sum.inl : G K) ≠ mark K := by
    intro o h; rcases o with _ | b <;> simp [mark] at h
  have fin : ∀ (j : ℕ) (f : ℤ → G K), j ≤ Lm → f (-1) = mark K →
      (∀ i : ℕ, i < j → f i = ((S 0).reverse[i]?).map Sum.inl) →
      (∀ i : ℕ, j ≤ i → decB (f i) = some (fun k => (S k).reverse[i]?) ∧
        (decB (f i) = some (fun _ => none) → f i = none)) →
      decB (f j) = some (fun _ => none) →
      ∃ f' n, n ≤ Lm + 3 ∧ (∀ i : ℕ, f' i = ((S 0).reverse[i]?).map Sum.inl) ∧
        Ex outF B (1 : Fin 4) j f n () 0 f' := by
    intro j f hj hm h1 h2 h3
    have hall : ∀ i : ℕ, f i = ((S 0).reverse[i]?).map Sum.inl := by
      intro i
      rcases Nat.lt_or_ge i j with h | h
      · exact h1 i h
      · have hk : ∀ k, (S k).reverse[i]? = none := by
          intro k
          have := congrFun (Option.some_injective _ ((h2 j le_rfl).1.symm.trans h3)) k
          simp only [List.getElem?_eq_none_iff] at this ⊢; omega
        rw [(h2 i h).2 (by rw [(h2 i h).1]; congr 1; funext k; exact hk k), hk 0]; rfl
    refine ⟨f, (j+1+1)+1, by omega, hall, ?_⟩
    have e := out_left B f hm (j+1) (fun i _ => by rw [hall]; exact hnm _) (by omega) (by omega)
    have e1 : ((j+1 : ℕ):ℤ) - 1 = (j:ℤ) := by push_cast; ring
    rw [e1] at e
    refine Ex.step (A := outF (K := K)) (B := B) (1 : Fin 4) _ f (2 : Fin 4) (.write none) _ () 0 f
      (by simp [outF, h3]) (by omega) ?_
    simp only [aact]
    rw [← (h2 j le_rfl).2 h3, Function.update_eq_self]; exact e
  intro d
  induction d with
  | zero =>
    intro j hj f hm h1 h2
    obtain ⟨f', n, hn, r⟩ := fin j f (by omega) hm h1 h2 (by
      rw [(h2 j le_rfl).1]; congr 1; funext k
      rw [List.getElem?_eq_none]; simp; have := hL k; omega)
    exact ⟨f', n, by omega, r⟩
  | succ d ih =>
    intro j hj f hm h1 h2
    by_cases h3 : decB (f j) = some (fun _ => none)
    · obtain ⟨f', n, hn, r⟩ := fin j f (by omega) hm h1 h2 h3
      exact ⟨f', n, by omega, r⟩
    · obtain ⟨f1, hf1⟩ : ∃ f1, f1 = Function.update f (j:ℤ) (((S 0).reverse[j]?).map Sum.inl) := ⟨_, rfl⟩
      have g1 : ∀ i : ℕ, i ≠ j → f1 i = f i := fun i hi => by
        rw [hf1, Function.update_of_ne (by exact_mod_cast hi)]
      obtain ⟨f', n, hn, hf', he⟩ := ih (j+1) (by omega) f1
        (by rw [hf1, Function.update_of_ne (by omega)]; exact hm)
        (fun i hi => by
          by_cases hij : i = j
          · subst hij; rw [hf1]; simp
          · rw [g1 i hij]; exact h1 i (by omega))
        (fun i hi => by rw [g1 i (by omega)]; exact h2 i (by omega))
      refine ⟨f', n+1+1, by omega, hf', ?_⟩
      refine Ex.step (A := outF (K := K)) (B := B) (1 : Fin 4) _ f (3 : Fin 4)
        (.write (((S 0).reverse[j]?).map Sum.inl)) _ () 0 f' ?_ (by omega) ?_
      · have h4 : (decB (f j)).getD (fun _ => none) 0 = (S 0).reverse[j]? := by
          rw [(h2 j le_rfl).1]; rfl
        simp only [outF, h3, h4]; simp
      · simp only [aact]; rw [← hf1]
        exact Ex.step (A := outF (K := K)) (B := B) (3 : Fin 4) _ f1 (1 : Fin 4) (.move .right) _ () 0 f'
          (by simp [outF]) (by omega) (by simpa [aact] using he)
theorem fun_wrap {K : ℕ} (g : List Bool → List Bool) (A : Frag K Unit) (C d : ℕ) (hC : 1 ≤ C)
    (h : ∀ w, ∃ n S', n ≤ polynomial C d w.length ∧ (∀ k, (S' k).length ≤ polynomial C d w.length) ∧
      (∃ B, Runs A B (S0 w) n () S') ∧ (S' 0).reverse = g w) : TimeComputed g := by
  refine ⟨wrapM (bindF A (fun _ => outF)) (fun _ => true), 10*C, d, fun w => ?_⟩
  obtain ⟨n, S', hn, hl, ⟨B, hr⟩, hg⟩ := h w
  have hp := poly_pos (d := d) (n := w.length) hC
  set Q := polynomial C d w.length with hQ
  have mono : ∀ {X : Type} (A : Frag K X) {B B' : ℕ} (hBB : B ≤ B') {q i f n x i' f'},
      Ex A B q i f n x i' f' → Ex A B' q i f n x i' f' := by
    intro X A B B' hBB q i f n x i' f' h
    induction h with
    | exit q i f x a h hi => exact Ex.exit _ _ _ _ _ h (by omega)
    | step q i f q' a n x i' f' h hi _ ih => exact Ex.step _ _ _ _ _ _ _ _ _ h (by omega) ih
  obtain ⟨f1, hf1, he⟩ := hr _ (enc_init w)
  obtain ⟨f', n', hn', hf', he'⟩ := out_right (max B (Q+1)) S' Q hl (by omega) Q 0 (by omega) f1 hf1.1
    (fun i hi => by omega) (fun i _ => ⟨hf1.2.1 i, hf1.2.2 i⟩)
  have he2 : Ex outF (max B (Q+1)) (outF (K := K)).entry (-1) f1 (n'+1) () 0 f' :=
    Ex.step (A := outF (K := K)) (0 : Fin 4) (-1) f1 (1 : Fin 4) (.move .right) _ () 0 f'
      (by simp [outF]) (by simp) (by simpa [aact] using he')
  have he3 := ex_bind A (fun _ => outF) _ (mono A (le_max_left B (Q+1)) he) he2
  obtain ⟨c, h1, h2, -⟩ := wrap_run (bindF A (fun _ => outF)) (fun _ => true)
    (by omega) w he3 (by simp)
  have hQ10 : polynomial (10*C) d w.length = 10 * Q := by rw [hQ]; unfold polynomial; ring
  refine ⟨_, ?_, c, h1, ?_⟩
  · rw [hQ10]; omega
  · intro i
    have hc : c.2 = 0 := congrArg (fun y => y.2.1) h2
    have hf : (absC c).2.2 i = f' i := by rw [h2]
    rw [Turing.Tape.right₀_nth]
    simp only [absC, hc, sub_zero] at hf
    rw [hf, hf' i, hg]; rcases (g w)[i]? with _ | b <;> rfl
theorem unary_inj {n n' : ℕ} {l l' : List Bool} (h : unary n ++ l = unary n' ++ l') :
    n = n' ∧ l = l' := by
  induction n generalizing n' with
  | zero =>
    rcases n' with _ | n'
    · simpa [unary] using h
    · simp [unary, List.replicate_succ] at h
  | succ n ih =>
    rcases n' with _ | n'
    · simp [unary, List.replicate_succ] at h
    · have : unary n ++ l = unary n' ++ l' := by
        simpa [unary, List.replicate_succ] using h
      obtain ⟨h1, h2⟩ := ih this
      exact ⟨by rw [h1], h2⟩
theorem graphCode_inj {n n' : ℕ} {G : SimpleGraph (Fin n)} {G' : SimpleGraph (Fin n')}
    {l l' : List Bool} (h : graphCode G ++ l = graphCode G' ++ l') :
    ∃ e : n = n', e ▸ G = G' ∧ l = l' := by
  classical
  unfold graphCode at h
  rw [List.append_assoc, List.append_assoc] at h
  obtain ⟨rfl, h2⟩ := unary_inj h
  obtain ⟨h3, h4⟩ := List.append_inj h2 (by simp [List.length_flatten, List.map_ofFn, Function.comp_def])
  refine ⟨rfl, ?_, h4⟩
  have h5 := List.eq_iff_flatten_eq.2 ⟨h3, by simp [List.map_ofFn, Function.comp_def]⟩
  have h6 := List.ofFn_injective h5
  ext u v
  have h7 := congrFun (List.ofFn_injective (congrFun h6 u)) v
  simpa using h7
abbrev gN (M : Machine) : ℕ := Fintype.card (Alphabet M.extra)
abbrev cA (M : Machine) : ℕ := (M.states+1) * gN M
abbrev cB (M : Machine) : ℕ := gN M * gN M
abbrev rm (P : ℕ) : ℕ := (1+1) + ((2*P+1) + (2*P+1))
abbrev rq (M : Machine) (P : ℕ) : ℕ := (2*P+1) * cA M + cB M
def veq (P : ℕ) : CV (2*P+1) ≃ Fin (rm P) :=
  (Equiv.sumCongr ((Equiv.sumCongr finOneEquiv.symm finOneEquiv.symm).trans finSumFinEquiv)
    finSumFinEquiv).trans finSumFinEquiv
noncomputable def gammaE (M : Machine) : Alphabet M.extra ≃ Fin (gN M) := Fintype.equivFin _
noncomputable def ctlE (M : Machine) (P : ℕ) : Ctl M (2*P+1) ≃ Fin ((2*P+1) * cA M) :=
  ((⟨fun x => (x.2.1, (x.1, gammaE M x.2.2)), fun y => (y.2.1, y.1, (gammaE M).symm y.2.2),
    fun x => by simp, fun y => by simp⟩ :
      Ctl M (2*P+1) ≃ Fin (2*P+1) × (Fin (M.states+1) × Fin (gN M))).trans
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)).trans finProdFinEquiv
noncomputable def deq (M : Machine) (P : ℕ) : CD M (2*P+1) ≃ Fin (rq M P) :=
  (Equiv.sumCongr (ctlE M P)
    ((Equiv.prodCongr (gammaE M) (gammaE M)).trans finProdFinEquiv)).trans finSumFinEquiv
noncomputable def rX (M : Machine) (P : ℕ) : Fin (rm P) → Fin (rm P) → Fin (rq M P) →
    Fin (rq M P) → Prop := fun v v' a b =>
  CR M (2*P+1) ((veq P).symm v) ((veq P).symm v') ((deq M P).symm a) ((deq M P).symm b)
noncomputable def rS (M : Machine) (P : ℕ) (w : List Bool) : Fin (rm P) → Fin (rq M P) :=
  fun v => deq M P (start0 M P w ((veq P).symm v))
noncomputable def rT (M : Machine) (P : ℕ) : Fin (rm P) → Fin (rq M P) → Prop := fun v a =>
  accF M (2*P+1) ((veq P).symm v) ((deq M P).symm a)
theorem rq_pos (M : Machine) (P : ℕ) : 0 < rq M P := by
  have : 0 < gN M := Fintype.card_pos
  have : 0 < cB M := Nat.mul_pos this this
  unfold rq; omega
theorem rS_proper (M : Machine) (P : ℕ) (w : List Bool) : ProperCol (rX M P) (rS M P w) := by
  intro u v huv
  unfold rX rS
  simp only [Equiv.symm_apply_apply]
  exact start0_proper M P w _ _ (fun e => huv ((veq P).symm.injective e))
def winP (C d n : ℕ) : ℕ := polynomial C d n + n
noncomputable def rG (M : Machine) (C d : ℕ) (w : List Bool) :=
  hostGraph (rX M (winP C d w.length)) (rS M (winP C d w.length) w) (rT M (winP C d w.length))
noncomputable def rR (M : Machine) (C d : ℕ) (w : List Bool) : ℕ :=
  hR (rm (winP C d w.length)) (rq M (winP C d w.length))
theorem reach_iff (L : Set (List Bool)) (M : Machine) (C d : ℕ)
    (hM : ∀ w : List Bool, ∃ t : ℕ, ∃ c,
      Halted M w t c ∧ (M.accept c.1.q=true ↔ w ∈ L) ∧
      ∀ s : ℕ, s ≤ t → ∀ c' : Configuration M, run M w s=some c' →
        c'.2.natAbs ≤ polynomial C d w.length) (w : List Bool) :
    ReachAcc (rX M (winP C d w.length)) (rS M (winP C d w.length) w) (rT M (winP C d w.length)) ↔
      w ∈ L := by
  obtain ⟨t, c, hH, hacc, hsp⟩ := hM w
  rw [← hacc, ← csp_main M w (winP C d w.length) t c (by unfold winP; omega) hH
    (fun s hs c' hc' => by have := hsp s hs c' hc'; unfold winP; omega)]
  exact reachG_transport (veq _) (deq M _) (CR M _) (start0 M _ w) (accF M _)
def PrintThreshold : Prop := ∀ (M : Machine) (C d : ℕ),
  TimeComputed (fun w => graphCode (rG M C d w) ++ unary (rR M C d w))
def PrintStart : Prop := ∀ (M : Machine) (C d : ℕ),
  TimeComputed (fun w => graphCode (rG M C d w) ++
    List.ofFn (fun v => decide (v ∈ occ (startCfg (rS M (winP C d w.length) w)))))
theorem threshold_hard_of (hp : PrintThreshold) :
    ∀ K : Set (List Bool), InPSPACE K → Reduces K thresholdLanguage := by
  rintro L ⟨M, C, d, hM⟩
  refine ⟨_, hp M C d, fun w => ?_⟩
  rw [← reach_iff L M C d hM w, ← host_threshold_iff (by unfold rm; omega) (rq_pos M _) _ _ _
    (rS_proper M _ w)]
  constructor
  · intro h
    exact ⟨_, _, rG M C d w, rfl, hostGraph_diam _ _ _ (by unfold rm; omega) (rq_pos M _),
      hostGraph_majority _ _ _, h⟩
  · rintro ⟨n, k, G, he, -, -, h⟩
    obtain ⟨rfl, hG, hk⟩ := graphCode_inj he
    simp only at hG
    subst hG
    have : rR M C d w = k := (unary_inj (l := []) (l' := []) (by simpa using hk)).1
    rw [← this] at h
    exact h
theorem labelled_hard_of (hp : PrintThreshold) :
    ∀ K : Set (List Bool), InPSPACE K → Reduces K labelledLanguage := by
  rintro L ⟨M, C, d, hM⟩
  refine ⟨_, hp M C d, fun w => ?_⟩
  rw [← reach_iff L M C d hM w, ← host_labelled_iff (by unfold rm; omega) (rq_pos M _) _ _ _
    (rS_proper M _ w)]
  constructor
  · intro h
    exact ⟨_, _, rG M C d w, rfl, hostGraph_diam _ _ _ (by unfold rm; omega) (rq_pos M _),
      hostGraph_majority _ _ _, h⟩
  · rintro ⟨n, k, G, he, -, -, h⟩
    obtain ⟨rfl, hG, hk⟩ := graphCode_inj he
    simp only at hG
    subst hG
    have : rR M C d w = k := (unary_inj (l := []) (l' := []) (by simpa using hk)).1
    rw [← this] at h
    exact h
theorem start_hard_of (hp : PrintStart) :
    ∀ K : Set (List Bool), InPSPACE K → Reduces K startLanguage := by
  rintro L ⟨M, C, d, hM⟩
  refine ⟨_, hp M C d, fun w => ?_⟩
  rw [← reach_iff L M C d hM w, ← host_start_iff (by unfold rm; omega) (rq_pos M _) _ _ _
    (rS_proper M _ w)]
  constructor
  · intro h
    exact ⟨_, rG M C d w, _, rfl, hostGraph_diam _ _ _ (by unfold rm; omega) (rq_pos M _),
      hostGraph_majority _ _ _, h⟩
  · rintro ⟨n, G, S, he, -, -, h⟩
    obtain ⟨rfl, hG, hk⟩ := graphCode_inj he
    simp only at hG
    subst hG
    have h2 := List.ofFn_injective hk
    have : S = occ (startCfg (rS M (winP C d w.length) w)) := by
      ext v; have := congrFun h2 v; simpa using this.symm
    rw [this] at h
    exact h
abbrev St := ℕ → List Bool
def Rn {K : ℕ} {X : Type} (A : Frag K X) (T : ℕ) (S : St) (x : X) (S' : St) : Prop :=
  ∃ n ≤ T, Runs A T (fun k : Fin (K+1) => S k.val) n x (fun k => S' k.val)
theorem ex_mono {K : ℕ} {X : Type} (A : Frag K X) {B B' : ℕ} (hBB : B ≤ B') {q i f n x i' f'}
    (h : Ex A B q i f n x i' f') : Ex A B' q i f n x i' f' := by
  induction h with
  | exit q i f x a h hi => exact Ex.exit _ _ _ _ _ h (by omega)
  | step q i f q' a n x i' f' h hi _ ih => exact Ex.step _ _ _ _ _ _ _ _ _ h (by omega) ih
theorem runs_mono {K : ℕ} {X : Type} {A : Frag K X} {B B' : ℕ} (hBB : B ≤ B') {S n x S'}
    (h : Runs A B S n x S') : Runs A B' S n x S' := fun f hf => by
  obtain ⟨f', h1, h2⟩ := h f hf
  exact ⟨f', h1, ex_mono A hBB h2⟩
theorem Rn.mono {K : ℕ} {X : Type} {A : Frag K X} {T T' : ℕ} {S x S'} (h : Rn A T S x S')
    (hT : T ≤ T') : Rn A T' S x S' := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, by omega, runs_mono hT h⟩
theorem rn_pure {K : ℕ} {X : Type} (x : X) (S : St) : Rn (pureF (K := K) x) 1 S x S :=
  ⟨1, le_rfl, runs_pure x 1 le_rfl _⟩
theorem rn_bind {K : ℕ} {X Y : Type} [Fintype X] {A : Frag K X} {C : X → Frag K Y} {T T' : ℕ}
    {S S' S'' x y} (h : Rn A T S x S') (h2 : Rn (C x) T' S' y S'') :
    Rn (bindF A C) (T+T') S y S'' := by
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨m, hm, h2⟩ := h2
  exact ⟨n+m, by omega, runs_bind (runs_mono (by omega) h) (runs_mono (by omega) h2)⟩
noncomputable def pushN {K : ℕ} (r : ℕ) (b : Bool) : Frag K Unit := pushF (Fin.ofNat (K+1) r) b
noncomputable def popN {K : ℕ} (r : ℕ) : Frag K (Option Bool) := popF (Fin.ofNat (K+1) r)
theorem up_fin {K r : ℕ} (hr : r ≤ K) (S : St) (l : List Bool) :
    (fun k : Fin (K+1) => Function.update S r l k.val) =
      Function.update (fun k : Fin (K+1) => S k.val) (Fin.ofNat (K+1) r) l := by
  have hv : (Fin.ofNat (K+1) r).val = r := by simp [Fin.ofNat]; omega
  funext k
  by_cases h : k = Fin.ofNat (K+1) r
  · subst h; rw [Function.update_self, hv, Function.update_self]
  · rw [Function.update_of_ne h, Function.update_of_ne]
    intro e; apply h; ext; rw [hv, e]
theorem rn_push {K : ℕ} {r : ℕ} (hr : r ≤ K) (b : Bool) (S : St) :
    Rn (pushN (K := K) r b) (2*(S r).length+6) S () (Function.update S r (b :: S r)) := by
  have hv : (Fin.ofNat (K+1) r).val = r := by simp [Fin.ofNat]; omega
  have := runs_push (K := K) (Fin.ofNat (K+1) r) b (2*(S r).length+6) (fun k => S k.val)
    (by simp only [hv]; omega)
  simp only [hv] at this
  exact ⟨2*(S r).length+4, by omega, by rw [up_fin hr]; exact this⟩
theorem rn_pop_nil {K : ℕ} {r : ℕ} (hr : r ≤ K) (S : St) (h : S r = []) :
    Rn (popN (K := K) r) 6 S none S := by
  have hv : (Fin.ofNat (K+1) r).val = r := by simp [Fin.ofNat]; omega
  exact ⟨3, by omega, runs_pop_nil (K := K) (Fin.ofNat (K+1) r) 6 (fun k => S k.val) (by omega)
    (by simp only [hv]; exact h)⟩
theorem rn_pop_cons {K : ℕ} {r : ℕ} (hr : r ≤ K) (S : St) {b l} (h : S r = b :: l) :
    Rn (popN (K := K) r) (2*(S r).length+6) S (some b) (Function.update S r l) := by
  have hv : (Fin.ofNat (K+1) r).val = r := by simp [Fin.ofNat]; omega
  have := runs_pop_cons (K := K) (Fin.ofNat (K+1) r) (2*(S r).length+6) (fun k => S k.val) b l
    (by simp only [hv]; exact h) (by simp only [hv]; omega)
  refine ⟨_, ?_, by rw [up_fin hr]; exact this⟩
  rw [h]; simp <;> omega
noncomputable def forB {K : ℕ} (c : ℕ) (body : Bool → Frag K Unit) : Frag K (Unit ⊕ Unit) :=
  bindF (popN c) (fun o => match o with
    | none => pureF (.inr ())
    | some v => bindF (body v) (fun _ => pureF (.inl ())))
noncomputable def forL {K : ℕ} (c : ℕ) (body : Bool → Frag K Unit) : Frag K Unit :=
  loopF (forB c body)
theorem rn_for {K : ℕ} {c : ℕ} (hc : c ≤ K) (body : Bool → Frag K Unit) (Tb L : ℕ) :
    ∀ (l : List Bool) (I : ℕ → St), l.length ≤ L → (∀ i ≤ l.length, I i c = l.drop i) →
    (∀ i (hi : i < l.length), Rn (body l[i]) Tb (Function.update (I i) c (l.drop (i+1))) () (I (i+1))) →
    Rn (forL (K := K) c body) ((l.length+1)*(Tb+2*L+10)) (I 0) () (I l.length) := by
  intro l
  induction l with
  | nil =>
    intro I hL h1 _
    have h : Rn (forB (K := K) c body) (6+1) (I 0) (.inr ()) (I 0) :=
      rn_bind (rn_pop_nil hc _ (by simpa using h1 0 (by simp))) (rn_pure _ _)
    obtain ⟨n, hn, h⟩ := h
    exact ⟨n, by simp <;> omega, runs_loop_out (runs_mono (by simp <;> omega) h)⟩
  | cons v l ih =>
    intro I hL h1 h2
    have g0 : I 0 c = v :: l := by simpa using h1 0 (by simp)
    have h : Rn (forB (K := K) c body) ((2*(I 0 c).length+6)+(Tb+1)) (I 0) (.inl ()) (I 1) :=
      rn_bind (rn_pop_cons hc _ g0) (rn_bind (h2 0 (by simp)) (rn_pure _ _))
    have g := ih (fun i => I (i+1)) (by simp at hL; omega)
      (fun i hi => by simpa using h1 (i+1) (by simpa using hi))
      (fun i hi => h2 (i+1) (by simpa using hi))
    obtain ⟨n, hn, h⟩ := h
    obtain ⟨m, hm, g⟩ := g
    rw [g0] at hn h
    have e : ((v::l).length+1)*(Tb+2*L+10) = (l.length+1)*(Tb+2*L+10) + (Tb+2*L+10) := by
      simp only [List.length_cons]; ring
    refine ⟨n+m, by rw [e]; omega, ?_⟩
    rw [e]
    exact runs_loop_again (runs_mono (by omega) h) (runs_mono (by omega) g)
theorem Rn.to {K : ℕ} {X : Type} {A : Frag K X} {T : ℕ} {S x S' S''} (h : Rn A T S x S')
    (hS : S' = S'') : Rn A T S x S'' := hS ▸ h
theorem Rn.frm {K : ℕ} {X : Type} {A : Frag K X} {T : ℕ} {S x S' S0} (h : Rn A T S x S')
    (hS : S = S0) : Rn A T S0 x S' := hS ▸ h
theorem take_rev (l : List Bool) (i : ℕ) (hi : i < l.length) :
    (l.take (i+1)).reverse = l[i] :: (l.take i).reverse := by
  rw [List.take_succ_eq_append_getElem hi, List.reverse_append]; rfl
noncomputable def moveF {K : ℕ} (a b : ℕ) : Frag K Unit := forL a (fun v => pushN b v)
theorem rn_move {K a b : ℕ} (ha : a ≤ K) (hb : b ≤ K) (hab : a ≠ b) (S : St) (La Lb : ℕ)
    (h1 : (S a).length ≤ La) (h2 : (S b).length ≤ Lb) :
    Rn (moveF (K := K) a b) ((La+1)*(2*Lb+4*La+16)) S ()
      (Function.update (Function.update S a []) b ((S a).reverse ++ S b)) := by
  have := rn_for (K := K) ha (fun v => pushN b v) (2*(Lb+La)+6) La (S a)
    (fun i => Function.update (Function.update S a ((S a).drop i)) b (((S a).take i).reverse ++ S b))
    h1 (fun i _ => by simp [Function.update_of_ne hab]) (fun i hi => ?_)
  · refine (((this.mono ?_).to ?_).frm ?_)
    · refine Nat.mul_le_mul (by omega) (by omega)
    · simp
    · simp
  · refine ((rn_push (K := K) hb (S a)[i] _).mono ?_).to ?_
    · rw [Function.update_of_ne hab.symm, Function.update_self]
      simp; omega
    · funext j
      by_cases hj : j = b
      · subst hj
        simp only [Function.update_self, Function.update_of_ne hab.symm]
        rw [take_rev _ i hi]; rfl
      · by_cases hj2 : j = a
        · subst hj2; simp [Function.update_of_ne hj]
        · simp [Function.update_of_ne hj, Function.update_of_ne hj2]
noncomputable def dupF {K : ℕ} (a r t : ℕ) : Frag K Unit :=
  bindF (forL a (fun v => bindF (pushN t v) (fun _ => pushN r true))) (fun _ => moveF t a)
theorem rn_dup {K a r t : ℕ} (ha : a ≤ K) (hr : r ≤ K) (ht : t ≤ K) (har : a ≠ r) (hat : a ≠ t)
    (hrt : r ≠ t) (S : St) (L : ℕ) (h1 : (S a).length ≤ L) (h2 : S r = []) (h3 : S t = []) :
    Rn (dupF (K := K) a r t) ((L+1)*(10*L+38)) S ()
      (Function.update S r (List.replicate (S a).length true)) := by
  have := rn_for (K := K) ha (fun v => bindF (pushN t v) (fun _ => pushN r true)) (4*L+12) L (S a)
    (fun i => Function.update (Function.update (Function.update S a ((S a).drop i)) t
      ((S a).take i).reverse) r (List.replicate i true))
    h1 (fun i _ => by simp [Function.update_of_ne har, Function.update_of_ne hat]) (fun i hi => ?_)
  · have g := rn_bind this (C := fun _ => moveF t a) (rn_move ht ha hat.symm _ L 0
      (by simp [Function.update_of_ne hrt.symm]; omega)
      (by simp [Function.update_of_ne har, Function.update_of_ne hat]))
    refine (((g.mono ?_).to ?_).frm ?_)
    · have : ((S a).length+1)*(4*L+12+2*L+10) ≤ (L+1)*(4*L+12+2*L+10) :=
        Nat.mul_le_mul (by omega) le_rfl
      nlinarith
    · funext j
      by_cases hj : j = a
      · subst hj
        simp [Function.update_of_ne har, Function.update_of_ne hat, Function.update_of_ne hrt.symm]
      · by_cases hj2 : j = t
        · subst hj2; simp [Function.update_of_ne hj, Function.update_of_ne hrt.symm, h3]
        · by_cases hj3 : j = r
          · subst hj3; simp [Function.update_of_ne hj, Function.update_of_ne hj2]
          · simp [Function.update_of_ne hj, Function.update_of_ne hj2, Function.update_of_ne hj3]
    · funext j
      by_cases hj3 : j = r
      · subst hj3; simp [h2]
      · by_cases hj2 : j = t
        · subst hj2; simp [Function.update_of_ne hj3, h3]
        · simp [Function.update_of_ne hj2, Function.update_of_ne hj3]
  · have g := rn_bind (rn_push (K := K) ht (S a)[i] (Function.update (Function.update
        (Function.update (Function.update S a ((S a).drop i)) t
      ((S a).take i).reverse) r (List.replicate i true)) a ((S a).drop (i+1))))
      (C := fun _ => pushN r true) (rn_push (K := K) hr true _)
    refine ((g.mono ?_).to ?_)
    · simp [Function.update_of_ne har.symm, Function.update_of_ne hat.symm,
        Function.update_of_ne hrt, Function.update_of_ne hrt.symm]; omega
    · funext j
      by_cases hj3 : j = r
      · subst hj3
        simp [Function.update_of_ne har.symm, Function.update_of_ne hrt, List.replicate_succ]
      · by_cases hj2 : j = t
        · subst hj2
          simp only [Function.update_self, Function.update_of_ne hj3, Function.update_of_ne hat.symm]
          rw [take_rev _ i hi]
        · by_cases hj : j = a
          · subst hj; simp [Function.update_of_ne hj2, Function.update_of_ne hj3]
          · simp [Function.update_of_ne hj, Function.update_of_ne hj2, Function.update_of_ne hj3]
inductive NE where
  | var (i : ℕ)
  | zero
  | succ (e : NE)
  | add (a b : NE)
  | sub (a b : NE)
  | sum (a b : NE)
  | bit (e : NE)
  | len
def bitv : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2
def ev (w : List Bool) : NE → List ℕ → ℕ
  | .var i, env => env.getD i 0
  | .zero, _ => 0
  | .succ e, env => ev w e env + 1
  | .add a b, env => ev w a env + ev w b env
  | .sub a b, env => ev w a env - ev w b env
  | .sum a b, env => ∑ i ∈ Finset.range (ev w a env), ev w b (i :: env)
  | .bit e, env => bitv w[ev w e env]?
  | .len, _ => w.length
def rc : NE → ℕ
  | .var _ => 2
  | .zero => 1
  | .succ e => rc e + 1
  | .add a b => rc a + rc b + 2
  | .sub a b => rc a + rc b + 2
  | .sum a b => rc a + rc b + 4
  | .bit e => rc e + 3
  | .len => 2
def vb : NE → ℕ → ℕ
  | .var _, M => M
  | .zero, _ => 0
  | .succ e, M => vb e M + 1
  | .add a b, M => vb a M + vb b M
  | .sub a _, M => vb a M
  | .sum a b, M => vb a M * vb b (M + vb a M)
  | .bit _, _ => 2
  | .len, M => M
def tb : NE → ℕ → ℕ
  | .var _, M => (M+1)*(10*M+38)
  | .zero, _ => 1
  | .succ e, M => tb e M + (2*vb e M + 6)
  | .add a b, M => tb a M + (tb b M + (vb b M+1)*(2*vb a M+4*vb b M+16))
  | .sub a b, M => tb a M + (tb b M + (vb b M+1)*(2*vb a M+7+2*vb b M+10))
  | .sum a b, M => tb a M + ((vb a M+1)*((tb b (M+vb a M) +
      ((vb b (M+vb a M)+1)*(2*(vb a M*vb b (M+vb a M))+4*vb b (M+vb a M)+16) + (2*vb a M+6)))
      +2*vb a M+10) + (vb a M+1)*(1+2*vb a M+10))
  | .bit e, M => tb e M + ((vb e M+1)*((4*M+12)+2*vb e M+10) + ((2*M+6) + ((2*M+20) +
      (M+1)*(2*M+4*M+16))))
  | .len, M => (M+1)*(10*M+38)
noncomputable def comp {K : ℕ} : NE → List ℕ → ℕ → Frag K Unit
  | .var i, ρ, r => if i < ρ.length then dupF (ρ.getD i 0) r (r+1) else pureF ()
  | .zero, _, _ => pureF ()
  | .succ e, ρ, r => bindF (comp e ρ r) (fun _ => pushN r true)
  | .add a b, ρ, r => bindF (comp a ρ r) (fun _ => bindF (comp b ρ (r+1)) (fun _ => moveF (r+1) r))
  | .sub a b, ρ, r => bindF (comp a ρ r) (fun _ => bindF (comp b ρ (r+1))
      (fun _ => forL (r+1) (fun _ => bindF (popN r) (fun _ => pureF ()))))
  | .sum a b, ρ, r => bindF (comp a ρ (r+1)) (fun _ => bindF
      (forL (r+1) (fun _ => bindF (comp b ((r+2) :: ρ) (r+3))
        (fun _ => bindF (moveF (r+3) r) (fun _ => pushN (r+2) true))))
      (fun _ => forL (r+2) (fun _ => pureF ())))
  | .bit e, ρ, r => bindF (comp e ρ r) (fun _ => bindF
      (forL r (fun _ => bindF (popN 1) (fun o => match o with
        | none => pureF ()
        | some v => pushN (r+1) v)))
      (fun _ => bindF (popN 1) (fun o => bindF (match o with
        | none => pureF ()
        | some v => bindF (pushN 1 v) (fun _ => bindF (pushN r true)
            (fun _ => if v then pushN r true else pureF ())))
        (fun _ => moveF (r+1) 1))))
  | .len, _, r => dupF 1 r (r+1)
abbrev rep (n : ℕ) : List Bool := List.replicate n true
structure Good (w : List Bool) (ρ env : List ℕ) (r : ℕ) (S : St) (M : ℕ) : Prop where
  hl : ρ.length = env.length
  hv : ∀ i < ρ.length, ρ.getD i 0 < r ∧ S (ρ.getD i 0) = rep (env.getD i 0) ∧ env.getD i 0 ≤ M
  h1 : 1 < r
  hw : S 1 = w
  hM : w.length ≤ M
  h0 : ∀ j ≥ r, S j = []
theorem Good.up {w ρ env r S M} (h : Good w ρ env r S M) {r' : ℕ} {S' : St} (hr : r ≤ r')
    (hS : ∀ j < r, S' j = S j) (h0 : ∀ j ≥ r', S' j = []) {M' : ℕ} (hM : M ≤ M') :
    Good w ρ env r' S' M' := by
  refine ⟨h.hl, fun i hi => ?_, by have := h.h1; omega, by rw [hS 1 h.h1]; exact h.hw,
    by have := h.hM; omega, h0⟩
  obtain ⟨a, b, c⟩ := h.hv i hi
  exact ⟨by omega, by rw [hS _ a]; exact b, by omega⟩
theorem Good.cons {w ρ env r S M} (h : Good w ρ env r S M) {p i : ℕ} (hp : p < r)
    (hS : S p = rep i) (hi : i ≤ M) : Good w (p :: ρ) (i :: env) r S M := by
  refine ⟨by simp [h.hl], fun j hj => ?_, h.h1, h.hw, h.hM, h.h0⟩
  rcases j with _ | j
  · exact ⟨by simpa using hp, by simpa using hS, by simpa using hi⟩
  · simpa using h.hv j (by simpa using hj)
theorem comp_ok {K : ℕ} (w : List Bool) : ∀ (e : NE) (ρ env : List ℕ) (r : ℕ) (S : St) (M : ℕ),
    Good w ρ env r S M → r + rc e ≤ K → ev w e env ≤ vb e M ∧
      Rn (comp (K := K) e ρ r) (tb e M) S () (Function.update S r (rep (ev w e env))) := by
  intro e
  induction e with
  | var i =>
    intro ρ env r S M h hK
    simp only [rc] at hK
    have hr := h.h0 r le_rfl
    have hr1 := h.h0 (r+1) (by omega)
    by_cases hi : i < ρ.length
    · obtain ⟨a, b, c⟩ := h.hv i hi
      refine ⟨c, ?_⟩
      simp only [comp, if_pos hi]
      refine (rn_dup (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) S M
        (by rw [b]; simpa using c) hr hr1).to ?_
      rw [b]; simp [ev]
    · have : env.getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [← h.hl]; omega)]; rfl
      refine ⟨by show env.getD i 0 ≤ _; rw [this]; exact Nat.zero_le _, ?_⟩
      simp only [comp, if_neg hi, ev, this]
      refine ((rn_pure () S).mono (by simp only [tb]; nlinarith)).to ?_
      funext j; by_cases hj : j = r
      · subst hj; simp [hr]
      · simp [Function.update_of_ne hj]
  | zero =>
    intro ρ env r S M h hK
    refine ⟨le_rfl, (rn_pure () S).to ?_⟩
    funext j; by_cases hj : j = r
    · subst hj; simp [h.h0 j le_rfl, ev]
    · simp [Function.update_of_ne hj]
  | succ e ih =>
    intro ρ env r S M h hK
    simp only [rc] at hK
    obtain ⟨v1, g1⟩ := ih ρ env r S M h (by omega)
    refine ⟨by simp only [ev, vb]; omega, ?_⟩
    refine ((rn_bind g1 (rn_push (K := K) (r := r) (by omega) true _)).mono ?_).to ?_
    · simp only [tb, Function.update_self, List.length_replicate]; omega
    · simp [ev, List.replicate_succ]
  | add a b iha ihb =>
    intro ρ env r S M h hK
    simp only [rc] at hK
    obtain ⟨v1, g1⟩ := iha ρ env r S M h (by omega)
    obtain ⟨v2, g2⟩ := ihb ρ env (r+1) (Function.update S r (rep (ev w a env))) M
      (h.up (by omega) (fun j hj => Function.update_of_ne (by omega) _ _)
        (fun j hj => by rw [Function.update_of_ne (by omega)]; exact h.h0 j (by omega)) le_rfl) (by omega)
    refine ⟨by simp only [ev, vb]; omega, ?_⟩
    refine (rn_bind g1 (rn_bind g2 (rn_move (by omega) (by omega) (by omega) _ (vb b M) (vb a M)
      (by simpa using v2) (by simpa using v1)))).to ?_
    funext j
    by_cases hj : j = r
    · subst hj; simp [ev, Nat.add_comm]
    · by_cases hj2 : j = r+1
      · subst hj2; simp [h.h0 (r+1) (by omega)]
      · simp [Function.update_of_ne hj, Function.update_of_ne hj2]
  | sub a b iha ihb =>
    intro ρ env r S M h hK
    simp only [rc] at hK
    obtain ⟨v1, g1⟩ := iha ρ env r S M h (by omega)
    obtain ⟨v2, g2⟩ := ihb ρ env (r+1) (Function.update S r (rep (ev w a env))) M
      (h.up (by omega) (fun j hj => Function.update_of_ne (by omega) _ _)
        (fun j hj => by rw [Function.update_of_ne (by omega)]; exact h.h0 j (by omega)) le_rfl) (by omega)
    refine ⟨by simp only [ev, vb]; omega, ?_⟩
    set x := ev w a env
    set y := ev w b env
    have hb : ∀ i (hi : i < (rep y).length), Rn (bindF (popN (K := K) r) (fun _ => pureF ())) (2*vb a M+7)
        (Function.update (Function.update (Function.update S r (rep (x-i))) (r+1) (rep (y-i))) (r+1)
          ((rep y).drop (i+1))) ()
        (Function.update (Function.update S r (rep (x-(i+1)))) (r+1) (rep (y-(i+1)))) := by
      intro i hi
      have hs : (Function.update (Function.update (Function.update S r (rep (x-i))) (r+1) (rep (y-i)))
          (r+1) ((rep y).drop (i+1))) r = rep (x-i) := by simp
      generalize hQ : (Function.update (Function.update (Function.update S r (rep (x-i))) (r+1)
        (rep (y-i))) (r+1) ((rep y).drop (i+1))) = Q at hs ⊢
      have hx : x - i = 0 ∨ ∃ z, x - i = z + 1 := by
        rcases Nat.eq_zero_or_pos (x-i) with h | h
        · exact Or.inl h
        · exact Or.inr ⟨x-i-1, by omega⟩
      rcases hx with hx | ⟨z, hx⟩
      · have p0 := rn_pop_nil (K := K) (r := r) (by omega) Q (by rw [hs, hx]; rfl)
        have p1 := rn_bind (C := fun _ => pureF ()) p0 (rn_pure () Q)
        refine (p1.mono (by omega)).to ?_
        have : x - (i+1) = 0 := by omega
        rw [this, ← hQ, hx]; simp
      · have p0 := rn_pop_cons (K := K) (r := r) (b := true) (l := rep z) (by omega) Q
          (by rw [hs, hx]; simp [List.replicate_succ])
        have p1 := rn_bind (C := fun _ => pureF ()) p0 (rn_pure () _)
        refine (p1.mono ?_).to ?_
        · rw [hs]; simp; omega
        · have : x - (i+1) = z := by omega
          rw [this, ← hQ]
          funext j
          by_cases hj : j = r
          · subst hj; simp
          · by_cases hj2 : j = r+1
            · subst hj2; simp
            · simp [Function.update_of_ne hj, Function.update_of_ne hj2]
    have g3 := rn_for (K := K) (c := r+1) (by omega) (fun _ => bindF (popN r) (fun _ => pureF ()))
      (2*vb a M+7) (vb b M) (rep y)
      (fun i => Function.update (Function.update S r (rep (x-i))) (r+1) (rep (y-i)))
      (by simpa using v2) (fun i _ => by simp) hb
    refine ((rn_bind g1 (rn_bind g2 ((g3.mono ?_).frm ?_))).mono le_rfl).to ?_
    · exact Nat.mul_le_mul (by simpa using v2) le_rfl
    · simp
    · funext j
      by_cases hj : j = r
      · subst hj; simp [ev, x, y]
      · by_cases hj2 : j = r+1
        · subst hj2; simp [h.h0 (r+1) (by omega)]
        · simp [Function.update_of_ne hj, Function.update_of_ne hj2]
  | sum a b iha ihb =>
    intro ρ env r S M h hK
    simp only [rc] at hK
    obtain ⟨v1, g1⟩ := iha ρ env (r+1) S M (h.up (by omega) (fun _ _ => rfl)
      (fun j hj => h.h0 j (by omega)) le_rfl) (by omega)
    set n := ev w a env with hn
    set V := vb a M
    set W := vb b (M+V) with hW
    obtain ⟨I, hI⟩ : ∃ I : ℕ → St, I = fun i => Function.update (Function.update (Function.update S r
      (rep (∑ k ∈ Finset.range i, ev w b (k :: env)))) (r+2) (rep i)) (r+1) (rep (n-i)) := ⟨_, rfl⟩
    have body : ∀ i < n, ev w b (i :: env) ≤ W ∧ Rn (comp (K := K) b ((r+2)::ρ) (r+3)) (tb b (M+V))
        (Function.update (I i) (r+1) ((rep n).drop (i+1))) ()
        (Function.update (Function.update (I i) (r+1) ((rep n).drop (i+1))) (r+3)
          (rep (ev w b (i::env)))) := by
      intro i hi
      refine ihb _ _ _ _ _ (Good.cons (h.up (by omega) (fun j hj => ?_) (fun j hj => ?_) (by omega))
        (by omega) ?_ (by omega)) (by omega)
      · rw [hI]
        simp [Function.update_of_ne (show j ≠ r+1 by omega), Function.update_of_ne (show j ≠ r+2 by omega),
          Function.update_of_ne (show j ≠ r by omega)]
      · rw [hI]
        simp [Function.update_of_ne (show j ≠ r+1 by omega), Function.update_of_ne (show j ≠ r+2 by omega),
          Function.update_of_ne (show j ≠ r by omega), h.h0 j (by omega)]
      · rw [hI]; simp
    have hsum : ∀ i ≤ n, ∑ k ∈ Finset.range i, ev w b (k :: env) ≤ V * W := by
      intro i hi
      calc _ ≤ ∑ k ∈ Finset.range i, W := Finset.sum_le_sum (fun k hk =>
              (body k (by have := Finset.mem_range.1 hk; omega)).1)
        _ = i * W := by simp
        _ ≤ V * W := Nat.mul_le_mul (by omega) le_rfl
    refine ⟨hsum n le_rfl, ?_⟩
    have g2 := rn_for (K := K) (c := r+1) (by omega) (fun _ => bindF (comp b ((r+2) :: ρ) (r+3))
        (fun _ => bindF (moveF (r+3) r) (fun _ => pushN (r+2) true)))
      (tb b (M+V) + ((W+1)*(2*(V*W)+4*W+16) + (2*V+6))) V (rep n) I (by simpa using v1)
      (fun i _ => by rw [hI]; simp) (fun i hi => ?_)
    · have g3 := rn_for (K := K) (c := r+2) (by omega) (fun _ => pureF ()) 1 V (rep n)
        (fun i => Function.update (I n) (r+2) (rep (n-i))) (by simpa using v1)
        (fun i _ => by simp) (fun i hi => (rn_pure () _).to (by simp))
      simp only [List.length_replicate] at g2 g3
      refine (rn_bind g1 (rn_bind ((g2.mono (Nat.mul_le_mul (by omega) le_rfl)).frm ?_)
        ((g3.mono (Nat.mul_le_mul (by omega) le_rfl)).frm ?_))).to ?_
      · rw [hI]
        funext j
        by_cases hj2 : j = r+1
        · subst hj2; simp
        · by_cases hj : j = r
          · subst hj; simp [h.h0 j le_rfl]
          · by_cases hj3 : j = r+2
            · subst hj3; simp [h.h0 (r+2) (by omega)]
            · simp [Function.update_of_ne hj, Function.update_of_ne hj2, Function.update_of_ne hj3]
      · rw [hI]
        funext j
        by_cases hj3 : j = r+2
        · subst hj3; simp
        · simp [Function.update_of_ne hj3]
      · rw [hI]
        funext j
        by_cases hj2 : j = r+1
        · subst hj2; simp [h.h0 (r+1) (by omega)]
        · by_cases hj : j = r
          · subst hj; simp [ev, hn]
          · by_cases hj3 : j = r+2
            · subst hj3; simp [h.h0 (r+2) (by omega)]
            · simp [Function.update_of_ne hj, Function.update_of_ne hj2, Function.update_of_ne hj3]
    · simp only [List.length_replicate] at hi
      obtain ⟨b1, b2⟩ := body i hi
      have hs := hsum i (by omega)
      refine ((rn_bind b2 (rn_bind (rn_move (by omega) (by omega) (by omega) _ W (V*W)
        (by simpa using b1) ?_) (rn_push (r := r+2) (by omega) true _))).mono ?_).to ?_
      · rw [hI]; simpa using hs
      · refine Nat.add_le_add_left (Nat.add_le_add_left ?_ _) _
        rw [hI]; simp; omega
      · rw [hI]
        funext j
        by_cases hj2 : j = r+1
        · subst hj2; simp
        · by_cases hj : j = r
          · subst hj; simp [Finset.sum_range_succ, Nat.add_comm]
          · by_cases hj3 : j = r+2
            · subst hj3; simp [List.replicate_succ]
            · by_cases hj4 : j = r+3
              · subst hj4; simp [h.h0 (r+3) (by omega)]
              · simp [Function.update_of_ne hj, Function.update_of_ne hj2, Function.update_of_ne hj3,
                  Function.update_of_ne hj4]
  | bit e ih =>
    intro ρ env r S M h hK
    simp only [rc] at hK
    obtain ⟨v1, g1⟩ := ih ρ env r S M h (by omega)
    have hr1 := h.h1
    have hw := h.hw
    have hM := h.hM
    have z0 := h.h0 r le_rfl
    have z1 := h.h0 (r+1) (by omega)
    have n1 : (1:ℕ) ≠ r := by omega
    have n2 : r ≠ 0 := by omega
    refine ⟨by simp only [ev, vb]; rcases w[ev w e env]? with _ | _ | _ <;> simp [bitv], ?_⟩
    set k := ev w e env with hk
    set V := vb e M
    obtain ⟨I, hI⟩ : ∃ I : ℕ → St, I = fun i => Function.update (Function.update (Function.update S 1
      (w.drop i)) (r+1) (w.take i).reverse) r (rep (k-i)) := ⟨_, rfl⟩
    have g2 := rn_for (K := K) (c := r) (by omega) (fun _ => bindF (popN 1) (fun o => match o with
        | none => pureF ()
        | some v => pushN (r+1) v)) (4*M+12) V (rep k) I (by simpa using v1)
      (fun i _ => by rw [hI]; simp) (fun i hi => ?_)
    · simp only [List.length_replicate] at g2
      have I1 : I k 1 = w.drop k := by rw [hI]; simp [n1, n2]
      have key : ∃ S', Rn (bindF (popN (K := K) 1) (fun o => bindF (match o with
          | none => pureF ()
          | some v => bindF (pushN 1 v) (fun _ => bindF (pushN r true)
              (fun _ => if v then pushN r true else pureF ())))
          (fun _ => moveF (r+1) 1))) ((2*M+6) + ((2*M+20) + (M+1)*(2*M+4*M+16))) (I k) () S' ∧
          S' = Function.update S r (rep (bitv w[k]?)) := by
        have mv : ∀ m, Rn (moveF (K := K) (r+1) 1) ((M+1)*(2*M+4*M+16))
            (Function.update (I k) r (rep m)) () (Function.update S r (rep m)) := by
          intro m
          refine (rn_move (by omega) (by omega) (by omega) _ M M ?_ ?_).to ?_
          · rw [hI]; simp; omega
          · rw [hI]; simp [n1, n2]; omega
          · rw [hI]
            funext j
            by_cases hj : j = r
            · subst hj; simp [n2, n1.symm]
            · by_cases hj2 : j = r+1
              · subst hj2; simp [n2, z1]
              · by_cases hj3 : j = 1
                · subst hj3; simp [n1, n2, hw]
                · simp [Function.update_of_ne hj, Function.update_of_ne hj2, Function.update_of_ne hj3]
        have Ir : I k r = [] := by rw [hI]; simp
        rcases hd : w.drop k with _ | ⟨v, l⟩
        · have hb : w[k]? = none := by
            rw [List.getElem?_eq_none]; simpa using hd
          refine ⟨_, (rn_bind (rn_pop_nil (by omega) _ (by rw [I1, hd])) (rn_bind (rn_pure () _)
            ((mv 0).frm ?_))).mono (by omega), by rw [hb]; rfl⟩
          funext j
          by_cases hj : j = r
          · subst hj; simp [Ir]
          · simp [Function.update_of_ne hj]
        · have hb : w[k]? = some v := by
            have := congrArg (fun l => l[0]?) hd
            simpa using this
          have hlen : (I k 1).length ≤ M := by rw [I1]; simp; omega
          have hlen2 : l.length ≤ M := by rw [I1, hd] at hlen; simp at hlen; omega
          have p1 := rn_push (K := K) (r := 1) (by omega) v (Function.update (I k) 1 l)
          have p1' := p1.to (S'' := I k) (by
            funext j; by_cases hj : j = 1
            · subst hj; simp [I1, hd]
            · simp [Function.update_of_ne hj])
          have p2 := (rn_push (K := K) (r := r) (by omega) true (I k)).to
            (S'' := Function.update (I k) r (rep 1)) (by rw [Ir]; rfl)
          rcases v with _ | _
          · have q := rn_bind (C := fun _ => bindF (pushN r true)
                (fun _ => if false = true then pushN r true else pureF ())) p1'
              (rn_bind (C := fun _ => if false = true then pushN r true else pureF ()) p2
                (by simpa using rn_pure () _))
            refine ⟨_, (rn_bind (rn_pop_cons (by omega) _ (by rw [I1, hd])) (rn_bind
              q (mv 1))).mono ?_, by rw [hb]; rfl⟩
            simp [Ir]; omega
          · have p3 := (rn_push (K := K) (r := r) (by omega) true
              (Function.update (I k) r (rep 1))).to
              (S'' := Function.update (I k) r (rep 2)) (by simp [List.replicate_succ])
            have q := rn_bind (C := fun _ => bindF (pushN r true)
                (fun _ => if true = true then pushN r true else pureF ())) p1'
              (rn_bind (C := fun _ => if true = true then pushN r true else pureF ()) p2
                (by simpa using p3))
            refine ⟨_, (rn_bind (rn_pop_cons (by omega) _ (by rw [I1, hd])) (rn_bind
              q (mv 2))).mono ?_, by rw [hb]; rfl⟩
            simp [Ir]; omega
      obtain ⟨S', k1, k2⟩ := key
      refine (rn_bind g1 (rn_bind ((g2.mono (Nat.mul_le_mul (by omega) le_rfl)).frm ?_) k1)).to ?_
      · rw [hI]
        funext j
        by_cases hj : j = r
        · subst hj; simp
        · by_cases hj2 : j = r+1
          · subst hj2; simp [z1]
          · by_cases hj3 : j = 1
            · subst hj3; simp [n1, n2, hw]
            · simp [Function.update_of_ne hj, Function.update_of_ne hj2, Function.update_of_ne hj3]
      · rw [k2]; simp [ev, hk]
    · simp only [List.length_replicate] at hi
      rcases hd : w.drop i with _ | ⟨v, l⟩
      · have hle : w.length ≤ i := by simpa using hd
        refine ((rn_bind (rn_pop_nil (by omega) _ (by rw [hI]; simp [n1, n2]; exact hle))
          (rn_pure () _)).mono (by omega)).to ?_
        rw [hI]
        funext j
        by_cases hj : j = r
        · subst hj; simp
        · by_cases hj2 : j = r+1
          · subst hj2; simp [List.take_of_length_le hle, List.take_of_length_le (show w.length ≤ i+1 by omega)]
          · by_cases hj3 : j = 1
            · subst hj3; simp [n1, n2, List.drop_eq_nil_of_le hle, List.drop_eq_nil_of_le (show w.length ≤ i+1 by omega)]
            · simp [Function.update_of_ne hj, Function.update_of_ne hj2, Function.update_of_ne hj3]
      · have hlt : i < w.length := by
          by_contra hc; rw [List.drop_eq_nil_of_le (by omega)] at hd; simp at hd
        have hd2 := List.drop_eq_getElem_cons hlt
        rw [hd] at hd2
        obtain ⟨e1, e2⟩ := List.cons.inj hd2
        refine ((rn_bind (rn_pop_cons (b := v) (l := l) (by omega) _ (by rw [hI]; simp [n1, n2]; exact hd))
          (rn_push (K := K) (r := r+1) (by omega) v _)).mono ?_).to ?_
        · rw [hI]; simp [n1, n2]; omega
        · rw [hI]
          funext j
          by_cases hj2 : j = r+1
          · subst hj2; simp [n2]; rw [take_rev _ i hlt, e1]
          · by_cases hj : j = r
            · subst hj; simp [n1.symm]
            · by_cases hj3 : j = 1
              · subst hj3; simp [n1, n2, e2]
              · simp [Function.update_of_ne hj, Function.update_of_ne hj2, Function.update_of_ne hj3]
  | len =>
    intro ρ env r S M h hK
    simp only [rc] at hK
    have := h.h1
    refine ⟨h.hM, (rn_dup (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) S M
      (by rw [h.hw]; exact h.hM) (h.h0 r le_rfl) (h.h0 (r+1) (by omega))).to ?_⟩
    rw [h.hw]; rfl
def Pb (f : ℕ → ℕ) : Prop := ∃ C d, ∀ n, f n ≤ C*(n+1)^d
theorem Pb.const (c : ℕ) : Pb (fun _ => c) := ⟨c, 0, fun n => by simp⟩
theorem Pb.id : Pb (fun n => n) := ⟨1, 1, fun n => by simp⟩
theorem Pb.add {f g : ℕ → ℕ} (hf : Pb f) (hg : Pb g) : Pb (fun n => f n + g n) := by
  obtain ⟨C, d, h⟩ := hf
  obtain ⟨C', d', h'⟩ := hg
  refine ⟨C+C', d+d', fun n => ?_⟩
  have h1 : (n+1)^d ≤ (n+1)^(d+d') := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n+1)^d' ≤ (n+1)^(d+d') := Nat.pow_le_pow_right (by omega) (by omega)
  calc f n + g n ≤ C*(n+1)^d + C'*(n+1)^d' := Nat.add_le_add (h n) (h' n)
    _ ≤ C*(n+1)^(d+d') + C'*(n+1)^(d+d') :=
        Nat.add_le_add (Nat.mul_le_mul le_rfl h1) (Nat.mul_le_mul le_rfl h2)
    _ = _ := by ring
theorem Pb.mul {f g : ℕ → ℕ} (hf : Pb f) (hg : Pb g) : Pb (fun n => f n * g n) := by
  obtain ⟨C, d, h⟩ := hf
  obtain ⟨C', d', h'⟩ := hg
  refine ⟨C*C', d+d', fun n => ?_⟩
  calc f n * g n ≤ (C*(n+1)^d) * (C'*(n+1)^d') := Nat.mul_le_mul (h n) (h' n)
    _ = _ := by ring
theorem Pb.comp {f g : ℕ → ℕ} (hf : Pb f) (hg : Pb g) : Pb (fun n => f (g n)) := by
  obtain ⟨C, d, h⟩ := hf
  obtain ⟨C', d', h'⟩ := hg
  refine ⟨C*(C'+1)^d, d'*d, fun n => ?_⟩
  have h1 : 1 ≤ (n+1)^d' := Nat.pow_pos (by omega)
  have h2 : g n + 1 ≤ (C'+1)*(n+1)^d' := by have := h' n; nlinarith
  calc f (g n) ≤ C*(g n+1)^d := h _
    _ ≤ C*((C'+1)*(n+1)^d')^d := Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left h2 d)
    _ = _ := by rw [mul_pow, ← pow_mul]; ring
theorem pb_vb (e : NE) : Pb (vb e) := by
  induction e with
  | var i => exact Pb.id
  | zero => exact Pb.const 0
  | succ e ih => exact ih.add (Pb.const 1)
  | add a b iha ihb => exact iha.add ihb
  | sub a b iha ihb => exact iha
  | sum a b iha ihb => exact iha.mul (ihb.comp (Pb.id.add iha))
  | bit e ih => exact Pb.const 2
  | len => exact Pb.id
theorem pb_tb (e : NE) : Pb (tb e) := by
  have c := Pb.const
  have i := Pb.id
  induction e with
  | var _ => exact (i.add (c 1)).mul (((c 10).mul i).add (c 38))
  | zero => exact c 1
  | succ e ih => exact ih.add (((c 2).mul (pb_vb e)).add (c 6))
  | add a b iha ihb =>
    exact iha.add (ihb.add (((pb_vb b).add (c 1)).mul
      ((((c 2).mul (pb_vb a)).add ((c 4).mul (pb_vb b))).add (c 16))))
  | sub a b iha ihb =>
    exact iha.add (ihb.add (((pb_vb b).add (c 1)).mul
      (((((c 2).mul (pb_vb a)).add (c 7)).add ((c 2).mul (pb_vb b))).add (c 10))))
  | sum a b iha ihb =>
    have V := pb_vb a
    have W := (pb_vb b).comp (i.add V)
    have B := ihb.comp (i.add V)
    exact iha.add (((V.add (c 1)).mul (((B.add (((W.add (c 1)).mul
      ((((c 2).mul (V.mul W)).add ((c 4).mul W)).add (c 16))).add (((c 2).mul V).add (c 6)))).add
      ((c 2).mul V)).add (c 10))).add ((V.add (c 1)).mul (((c 1).add ((c 2).mul V)).add (c 10))))
  | bit e ih =>
    have V := pb_vb e
    exact ih.add (((V.add (c 1)).mul ((((((c 4).mul i).add (c 12)).add ((c 2).mul V)).add (c 10)))).add
      ((((c 2).mul i).add (c 6)).add ((((c 2).mul i).add (c 20)).add
      ((i.add (c 1)).mul ((((c 2).mul i).add ((c 4).mul i)).add (c 16))))))
  | len => exact (i.add (c 1)).mul (((c 10).mul i).add (c 38))
noncomputable def prog {K : ℕ} (L E : NE) : Frag K Unit :=
  bindF (moveF 0 1) (fun _ => bindF (comp L [] 2) (fun _ => forL 2 (fun _ =>
    bindF (comp E [3] 4) (fun _ => bindF (popN 4) (fun o => bindF (forL 4 (fun _ => pureF ()))
      (fun _ => bindF (pushN 0 o.isSome) (fun _ => pushN 3 true)))))))
theorem print_time (L E : NE) :
    TimeComputed (fun w => (List.range (ev w L [])).map (fun i => decide (0 < ev w E [i]))) := by
  obtain ⟨V, hV⟩ : ∃ V, V = vb L := ⟨_, rfl⟩
  let Tb : ℕ → ℕ := fun n => tb E (n+V n) + ((2*vb E (n+V n)+6) + ((vb E (n+V n)+1)*(1+2*vb E (n+V n)+10)
    + ((2*V n+6) + (2*V n+6))))
  let T : ℕ → ℕ := fun n => (n+1)*(2*0+4*n+16) + (tb L n + (V n+1)*(Tb n+2*V n+10)) + (n + V n)
  have hT : Pb T := by
    have c := Pb.const
    have i := Pb.id
    have v : Pb V := by rw [hV]; exact pb_vb L
    have e := (pb_vb E).comp (i.add v)
    have t : Pb Tb := ((pb_tb E).comp (i.add v)).add ((((c 2).mul e).add (c 6)).add
      (((e.add (c 1)).mul (((c 1).add ((c 2).mul e)).add (c 10))).add
      ((((c 2).mul v).add (c 6)).add (((c 2).mul v).add (c 6)))))
    exact (((i.add (c 1)).mul (((c (2*0)).add ((c 4).mul i)).add (c 16))).add ((pb_tb L).add
      ((v.add (c 1)).mul ((t.add ((c 2).mul v)).add (c 10))))).add (i.add v)
  obtain ⟨C, d, hC⟩ := hT
  let K := rc L + rc E + 10
  refine fun_wrap (K := K) _ (prog L E) (C+1) d (by omega) (fun w => ?_)
  have hTw : T w.length ≤ polynomial (C+1) d w.length :=
    (hC _).trans (Nat.mul_le_mul (by omega) le_rfl)
  set m := ev w L [] with hm
  let g : ℕ → Bool := fun i => decide (0 < ev w E [i])
  obtain ⟨S1, hS1⟩ : ∃ S1 : St, S1 = Function.update (fun _ => []) 1 w := ⟨_, rfl⟩
  have a0 : Rn (moveF (K := K) 0 1) ((w.length+1)*(2*0+4*w.length+16))
      (Function.update (fun _ => []) 0 w.reverse) () S1 := by
    refine (rn_move (by omega) (by simp only [K]; omega) (by omega) _ w.length 0 (by simp) (by simp)).to ?_
    rw [hS1]; funext j
    by_cases h1 : j = 1
    · subst h1; simp
    · by_cases h0 : j = 0
      · subst h0; simp
      · simp [Function.update_of_ne h1, Function.update_of_ne h0]
  have hG : Good w [] [] 2 S1 w.length :=
    ⟨rfl, fun i hi => by simp at hi, by omega, by rw [hS1]; simp, le_rfl,
      fun j hj => by rw [hS1]; simp [Function.update_of_ne (show j ≠ 1 by omega)]⟩
  obtain ⟨v1, a1⟩ := comp_ok (K := K) w L [] [] 2 S1 w.length hG (by simp only [K]; omega)
  rw [← hm, ← hV] at v1
  rw [← hm] at a1
  obtain ⟨I, hI⟩ : ∃ I : ℕ → St, I = fun i => Function.update (Function.update (Function.update S1 0
    (((List.range i).map g).reverse)) 3 (rep i)) 2 (rep (m-i)) := ⟨_, rfl⟩
  have a2 := rn_for (K := K) (c := 2) (by simp only [K]; omega) (fun _ =>
    bindF (comp E [3] 4) (fun _ => bindF (popN 4) (fun o => bindF (forL 4 (fun _ => pureF ()))
      (fun _ => bindF (pushN 0 o.isSome) (fun _ => pushN 3 true))))) (Tb w.length) (V w.length)
      (rep m) I (by simpa using v1) (fun i _ => by rw [hI]; simp) (fun i hi => ?_)
  · simp only [List.length_replicate] at a2
    have a3 := rn_bind (C := fun _ => bindF (comp L [] 2) (fun _ => forL 2 (fun _ =>
      bindF (comp E [3] 4) (fun _ => bindF (popN 4) (fun o => bindF (forL 4 (fun _ => pureF ()))
      (fun _ => bindF (pushN 0 o.isSome) (fun _ => pushN 3 true))))))) a0
      (rn_bind a1 ((a2.mono (Nat.mul_le_mul (Nat.add_le_add_right v1 1) le_rfl)).frm (by
        rw [hI]; funext j
        by_cases h2 : j = 2
        · subst h2; simp
        · by_cases h3 : j = 3
          · subst h3; simp [hS1]
          · by_cases h0 : j = 0
            · subst h0; simp [hS1]
            · simp [Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h0])))
    obtain ⟨n, hn, hr⟩ := a3
    have hs0 : (S0 (K := K) w) = fun k => Function.update (fun _ => []) 0 w.reverse k.val := by
      have := up_fin (K := K) (r := 0) (by omega) (fun _ => []) w.reverse
      rw [this]; rfl
    rw [← hs0] at hr
    refine ⟨n, fun k => I m k.val, le_trans hn (le_trans (Nat.le_add_right _ _) hTw), fun k => ?_,
      ⟨_, hr⟩, ?_⟩
    · refine le_trans ?_ hTw
      have : (I m k.val).length ≤ w.length + V w.length := by
        rw [hI]; simp only [hS1]
        by_cases h2 : k.val = 2
        · rw [h2]; simp
        · by_cases h3 : k.val = 3
          · rw [h3]; simp; omega
          · by_cases h0 : k.val = 0
            · rw [h0]; simp; omega
            · by_cases h1 : k.val = 1
              · rw [h1]; simp
              · simp [Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h0,
                  Function.update_of_ne h1]
      exact le_trans this (Nat.le_add_left _ _)
    · rw [hI]; simp [g]
  · simp only [List.length_replicate] at hi
    have v2 : m ≤ V w.length := v1
    generalize hQ : Function.update (I i) 2 ((rep m).drop (i+1)) = Q
    have q3 : Q 3 = rep i := by rw [← hQ, hI]; simp
    have q0 : Q 0 = ((List.range i).map g).reverse := by rw [← hQ, hI]; simp
    have q1 : Q 1 = w := by rw [← hQ, hI]; simp [hS1]
    have q4 : ∀ j ≥ 4, Q j = [] := by
      intro j hj
      rw [← hQ, hI]
      simp [hS1, Function.update_of_ne (show j ≠ 2 by omega), Function.update_of_ne (show j ≠ 3 by omega),
        Function.update_of_ne (show j ≠ 0 by omega), Function.update_of_ne (show j ≠ 1 by omega)]
    have hG2 : Good w [3] [i] 4 Q (w.length+V w.length) :=
      ⟨rfl, fun j hj => by
        have : j = 0 := by simpa using hj
        subst this; exact ⟨by simp, by simpa using q3, by simp; omega⟩, by omega, q1, by omega, q4⟩
    obtain ⟨u1, b1⟩ := comp_ok (K := K) w E [3] [i] 4 Q _ hG2 (by simp only [K]; omega)
    set x := ev w E [i] with hx
    set M := vb E (w.length+V w.length)
    have b2 : Rn (popN (K := K) 4) (2*M+6) (Function.update Q 4 (rep x)) (if 0 < x then some true else none)
        (Function.update Q 4 (rep (x-1))) := by
      rcases hx0 : x with _ | z
      · exact (rn_pop_nil (by simp only [K]; omega) _ (by simp)).mono (by omega)
      · refine ((rn_pop_cons (b := true) (l := rep z) (by simp only [K]; omega) _
          (by simp [List.replicate_succ])).mono (by simp; omega)).to (by simp)
    have b3 := rn_for (K := K) (c := 4) (by simp only [K]; omega) (fun _ => pureF ()) 1 M (rep (x-1))
        (fun i => Function.update Q 4 (rep (x-1-i))) (by simp; omega)
        (fun i _ => by simp) (fun i hi => (rn_pure () _).to (by simp))
    simp only [List.length_replicate, Nat.sub_self, Nat.sub_zero] at b3
    have b4 := rn_push (K := K) (r := 0) (by omega) (if 0 < x then some true else none : Option Bool).isSome
      (Function.update Q 4 (rep 0))
    have b5 := rn_push (K := K) (r := 3) (by simp only [K]; omega) true (Function.update (Function.update Q 4 (rep 0)) 0
      ((if 0 < x then some true else none : Option Bool).isSome :: Function.update Q 4 (rep 0) 0))
    refine ((rn_bind b1 (rn_bind b2 (rn_bind b3 (rn_bind b4 b5)))).mono ?_).to ?_
    · refine Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add
        (Nat.mul_le_mul (by omega) le_rfl) (Nat.add_le_add ?_ ?_)) _) _
      · simp [q0]; omega
      · simp [q3]; omega
    · have hg : (if 0 < x then some true else none : Option Bool).isSome = g i := by
        simp only [g, ← hx]; by_cases h : 0 < x <;> simp [h]
      rw [hg]
      funext j
      by_cases h3 : j = 3
      · subst h3; rw [hI]; simp [q3, List.replicate_succ]
      · by_cases h0 : j = 0
        · subst h0; rw [hI]; simp [q0, List.range_succ]
        · by_cases h4 : j = 4
          · subst h4; rw [hI]; simp [hS1]
          · rw [← hQ, hI]
            by_cases h2 : j = 2
            · subst h2; simp
            · simp [Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h0,
                Function.update_of_ne h4]
def lift : ℕ → NE → NE
  | c, .var i => .var (if i < c then i else i+1)
  | _, .zero => .zero
  | c, .succ e => .succ (lift c e)
  | c, .add a b => .add (lift c a) (lift c b)
  | c, .sub a b => .sub (lift c a) (lift c b)
  | c, .sum a b => .sum (lift c a) (lift (c+1) b)
  | c, .bit e => .bit (lift c e)
  | _, .len => .len
theorem ev_lift (w : List Bool) (e : NE) : ∀ c env, ev w (lift c e) env = ev w e (env.eraseIdx c) := by
  induction e with
  | var i =>
    intro c env
    simp only [lift, ev, List.getD_eq_getElem?_getD, List.getElem?_eraseIdx]
    split_ifs <;> rfl
  | zero => intro c env; rfl
  | succ e ih => intro c env; simp only [lift, ev, ih]
  | add a b iha ihb => intro c env; simp only [lift, ev, iha, ihb]
  | sub a b iha ihb => intro c env; simp only [lift, ev, iha, ihb]
  | sum a b iha ihb =>
    intro c env; simp only [lift, ev, iha, ihb, List.eraseIdx_cons_succ]
  | bit e ih => intro c env; simp only [lift, ev, ih]
  | len => intro c env; rfl
abbrev LN : Type := List Bool → List ℕ → ℕ
def RepN (g : LN) : Prop := ∃ e, ∀ w env, ev w e env = g w env
def RepP (p : List Bool → List ℕ → Prop) : Prop := ∃ e, ∀ w env, 0 < ev w e env ↔ p w env
theorem RepN.const (c : ℕ) : RepN (fun _ _ => c) := by
  induction c with
  | zero => exact ⟨.zero, fun _ _ => rfl⟩
  | succ c ih => obtain ⟨e, h⟩ := ih; exact ⟨.succ e, fun w env => by simp [ev, h]⟩
theorem RepN.len : RepN (fun w _ => w.length) := ⟨.len, fun _ _ => rfl⟩
theorem RepN.v0 : RepN (fun _ env => env.getD 0 0) := ⟨.var 0, fun _ _ => rfl⟩
theorem RepN.bit {f} (h : RepN f) : RepN (fun w env => bitv w[f w env]?) := by
  obtain ⟨e, h⟩ := h; exact ⟨.bit e, fun w env => by simp [ev, h]⟩
theorem RepN.add {f g} (hf : RepN f) (hg : RepN g) : RepN (fun w env => f w env + g w env) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg; exact ⟨.add a b, fun w env => by simp [ev, ha, hb]⟩
theorem RepN.sub {f g} (hf : RepN f) (hg : RepN g) : RepN (fun w env => f w env - g w env) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg; exact ⟨.sub a b, fun w env => by simp [ev, ha, hb]⟩
theorem RepN.mul {f g} (hf : RepN f) (hg : RepN g) : RepN (fun w env => f w env * g w env) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  exact ⟨.sum a (lift 0 b), fun w env => by simp [ev, ha, ev_lift, hb]⟩
theorem RepN.pow {f} (hf : RepN f) (d : ℕ) : RepN (fun w env => f w env ^ d) := by
  induction d with
  | zero => simpa using RepN.const 1
  | succ d ih => simpa [pow_succ] using ih.mul hf
theorem div_sum (a b : ℕ) (hb : 0 < b) :
    ∑ i ∈ Finset.range a, (1 - ((i+1)*b - a)) = a / b := by
  have h : ∀ i, 1 - ((i+1)*b - a) = if i < a / b then 1 else 0 := by
    intro i
    have := Nat.le_div_iff_mul_le hb (x := i+1) (y := a)
    split_ifs with h
    · have := this.1 h; omega
    · have : ¬ (i+1)*b ≤ a := fun h' => h (this.2 h'); omega
  simp only [h]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have : (Finset.range a).filter (fun i => i < a / b) = Finset.range (a / b) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨lt_of_lt_of_le h (Nat.div_le_self a b), h⟩⟩
  rw [this, Finset.card_range]
theorem RepN.div {f g} (hf : RepN f) (hg : RepN g) (h0 : ∀ w env, 0 < g w env) :
    RepN (fun w env => f w env / g w env) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hg
  refine ⟨.sum a (.sub (.succ .zero) (.sub (.sum (.succ (.var 0)) (lift 0 (lift 0 b))) (lift 0 a))), fun w env => ?_⟩
  beta_reduce
  rw [← div_sum _ _ (h0 w env)]
  simp only [ev, ha, ev_lift, hb, List.eraseIdx_cons_zero, Finset.sum_const, Finset.card_range,
    smul_eq_mul, List.getD_cons_zero, Nat.zero_add]
theorem RepN.mod {f g} (hf : RepN f) (hg : RepN g) (h0 : ∀ w env, 0 < g w env) :
    RepN (fun w env => f w env % g w env) := by
  have := hf.sub (hg.mul (hf.div hg h0))
  simpa only [Nat.mod_eq_sub] using this
theorem RepP.lt {f g} (hf : RepN f) (hg : RepN g) : RepP (fun w env => f w env < g w env) := by
  obtain ⟨e, h⟩ := hg.sub hf; exact ⟨e, fun w env => by beta_reduce; rw [h]; beta_reduce; omega⟩
theorem RepP.le {f g} (hf : RepN f) (hg : RepN g) : RepP (fun w env => f w env ≤ g w env) := by
  obtain ⟨e, h⟩ := (RepN.const 1).sub (hf.sub hg); exact ⟨e, fun w env => by beta_reduce; rw [h]; beta_reduce; omega⟩
theorem RepP.and {p q} (hp : RepP p) (hq : RepP q) : RepP (fun w env => p w env ∧ q w env) := by
  obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
  obtain ⟨e, h⟩ := RepN.mul (f := fun w env => ev w a env) (g := fun w env => ev w b env)
    ⟨a, fun _ _ => rfl⟩ ⟨b, fun _ _ => rfl⟩
  exact ⟨e, fun w env => by
    rw [h]; beta_reduce; rw [← ha, ← hb]; simp only [Nat.pos_iff_ne_zero, mul_ne_zero_iff]⟩
theorem RepP.or {p q} (hp : RepP p) (hq : RepP q) : RepP (fun w env => p w env ∨ q w env) := by
  obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
  exact ⟨.add a b, fun w env => by beta_reduce; rw [← ha, ← hb]; simp only [ev]; omega⟩
theorem RepP.not {p} (hp : RepP p) : RepP (fun w env => ¬ p w env) := by
  obtain ⟨a, ha⟩ := hp
  exact ⟨.sub (.succ .zero) a, fun w env => by beta_reduce; rw [← ha]; simp only [ev]; omega⟩
theorem RepP.imp {p q} (hp : RepP p) (hq : RepP q) : RepP (fun w env => p w env → q w env) := by
  obtain ⟨e, h⟩ := hp.not.or hq
  exact ⟨e, fun w env => by rw [h]; exact imp_iff_not_or.symm⟩
theorem RepP.eq {f g} (hf : RepN f) (hg : RepN g) : RepP (fun w env => f w env = g w env) := by
  obtain ⟨e, h⟩ := (RepP.le hf hg).and (RepP.le hg hf)
  exact ⟨e, fun w env => by beta_reduce; rw [h]; beta_reduce; omega⟩
theorem RepP.const (p : Prop) : RepP (fun _ _ => p) := by
  by_cases h : p
  · exact ⟨.succ .zero, fun _ _ => by simp [ev, h]⟩
  · exact ⟨.zero, fun _ _ => by simp [ev, h]⟩
theorem RepP.exfin {p : ℕ → List Bool → List ℕ → Prop} (c : ℕ) (h : ∀ u, RepP (p u)) :
    RepP (fun w env => ∃ u < c, p u w env) := by
  induction c with
  | zero => simpa using RepP.const False
  | succ c ih =>
    obtain ⟨e, he⟩ := ih.or (h c)
    refine ⟨e, fun w env => ?_⟩
    rw [he]
    constructor
    · rintro (⟨u, hu, h⟩ | h)
      · exact ⟨u, by omega, h⟩
      · exact ⟨c, by omega, h⟩
    · rintro ⟨u, hu, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h' | rfl
      · exact Or.inl ⟨u, h', h⟩
      · exact Or.inr h
theorem RepP.tab2 {f g} (hf : RepN f) (hg : RepN g) (c d : ℕ) (p : ℕ → ℕ → Prop) :
    RepP (fun w env => f w env < c ∧ g w env < d ∧ p (f w env) (g w env)) := by
  obtain ⟨e, he⟩ := RepP.exfin c (fun u => RepP.exfin d (fun v =>
    ((RepP.eq hf (RepN.const u)).and (RepP.eq hg (RepN.const v))).and (RepP.const (p u v))))
  refine ⟨e, fun w env => ?_⟩
  rw [he]
  constructor
  · rintro ⟨u, hu, v, hv, ⟨rfl, rfl⟩, h⟩; exact ⟨hu, hv, h⟩
  · rintro ⟨hu, hv, h⟩; exact ⟨_, hu, _, hv, ⟨rfl, rfl⟩, h⟩
theorem RepN.ite {p f g} [∀ w env, Decidable (p w env)] (hp : RepP p) (hf : RepN f) (hg : RepN g) :
    RepN (fun w env => if p w env then f w env else g w env) := by
  obtain ⟨a, ha⟩ := hp
  have h1 : RepN (fun w env => 1 - (1 - ev w a env)) :=
    (RepN.const 1).sub ((RepN.const 1).sub ⟨a, fun _ _ => rfl⟩)
  obtain ⟨e, he⟩ := (h1.mul hf).add (((RepN.const 1).sub h1).mul hg)
  refine ⟨e, fun w env => ?_⟩
  rw [he]
  beta_reduce
  split_ifs with h
  · have : 1 - (1 - ev w a env) = 1 := by have := (ha w env).2 h; omega
    rw [this]; simp
  · have : 1 - (1 - ev w a env) = 0 := by have := mt (ha w env).1 h; omega
    rw [this]; simp
theorem timeComputed_of_rep {L : List Bool → ℕ} {p : List Bool → ℕ → Prop}
    (hL : RepN (fun w _ => L w)) (hp : RepP (fun w env => p w (env.getD 0 0))) :
    TimeComputed (fun w => by classical exact (List.range (L w)).map (fun i => decide (p w i))) := by
  obtain ⟨a, ha⟩ := hL
  obtain ⟨b, hb⟩ := hp
  have := print_time a b
  convert this using 2 with w
  rw [ha]
  apply List.map_congr_left
  intro i _
  have := hb w [i]
  simp only [List.getD_cons_zero] at this
  simp [this]
def bitN (n : ℕ) (A : ℕ → ℕ → Prop) (T : ℕ → Prop) (i : ℕ) : Prop :=
  i < n ∨ (n+1 ≤ i ∧ i < n+1+n*n ∧ A ((i-(n+1))/n) ((i-(n+1))%n)) ∨
    (n+1+n*n ≤ i ∧ T (i-(n+1+n*n)))
open Classical in
theorem layout (n l : ℕ) (G : SimpleGraph (Fin n)) (A : ℕ → ℕ → Prop)
    (hA : ∀ u v : Fin n, G.Adj u v ↔ A u.val v.val) (T : ℕ → Prop) :
    graphCode G ++ (List.range l).map (fun i => decide (T i)) =
      (List.range (n+1+n*n+l)).map (fun i => decide (bitN n A T i)) := by
  have h1 : unary n = (List.range (n+1)).map (fun i => decide (bitN n A T i)) := by
    rw [List.range_succ, List.map_append]
    unfold unary
    congr 1
    · apply List.ext_getElem (by simp)
      intro i h1 h2
      have : i < n := by simpa using h1
      simp [bitN, this]
    · simp [bitN]
      intro h; omega
  have h2 : (List.ofFn (fun u : Fin n => List.ofFn (fun v : Fin n => decide (G.Adj u v)))).flatten =
      (List.range (n*n)).map (fun i => decide (bitN n A T (n+1+i))) := by
    have := (List.ofFn_mul (m := n) (n := n) (fun k : Fin (n*n) => decide (A (k.val/n) (k.val%n)))).symm
    have e : (fun u : Fin n => List.ofFn (fun v : Fin n => decide (G.Adj u v))) =
        (fun i : Fin n => List.ofFn fun j : Fin n => decide (A ((i.val*n+j.val)/n) ((i.val*n+j.val)%n))) := by
      funext u; congr 1; funext v
      have hn : 0 < n := by have := u.isLt; omega
      have e1 : (u.val*n+v.val)/n = u.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt v.isLt]; rfl
      have e2 : (u.val*n+v.val)%n = v.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
      rw [e1, e2]; simp [hA u v]
    rw [e]
    refine Eq.trans this ?_
    apply List.ext_getElem (by simp)
    intro i h1 h2
    have hi : i < n*n := by simpa using h1
    have : ¬ (n+1+i < n) := by omega
    have h3 : ¬ (n+1+n*n ≤ n+1+i) := by omega
    simp [bitN, this, h3, hi]
  have h3 : (List.range l).map (fun i => decide (T i)) =
      (List.range l).map (fun i => decide (bitN n A T (n+1+n*n+i))) := by
    apply List.map_congr_left; intro i _
    have a1 : ¬ (n+1+n*n+i < n) := by omega
    have a2 : ¬ (n+1+n*n+i < n+1+n*n) := by omega
    simp [bitN, a1, a2]
  unfold graphCode
  rw [List.range_add, List.range_add, List.map_append, List.map_append, List.map_map, List.map_map, ← h1]
  congr 1
  congr 1
noncomputable def kc (M : Machine) (x : Fin (M.states+1) × Alphabet M.extra) : ℕ :=
  (finProdFinEquiv (x.1, gammaE M x.2)).val
noncomputable def pc (M : Machine) (x : Alphabet M.extra × Alphabet M.extra) : ℕ :=
  (finProdFinEquiv (gammaE M x.1, gammaE M x.2)).val
theorem kc_lt (M : Machine) (x) : kc M x < cA M := Fin.isLt _
theorem pc_lt (M : Machine) (x) : pc M x < cB M := Fin.isLt _
theorem kc_inj (M : Machine) {x y} (h : kc M x = kc M y) : x = y := by
  have := finProdFinEquiv.injective (Fin.ext h)
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
  exact Prod.ext this.1 this.2
theorem pc_inj (M : Machine) {x y} (h : pc M x = pc M y) : x = y := by
  have := finProdFinEquiv.injective (Fin.ext h)
  simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at this
  exact Prod.ext this.1 this.2
theorem code_ctl (M : Machine) (P : ℕ) (x : Ctl M (2*P+1)) :
    (deq M P (.inl x)).val = kc M (x.1, x.2.2) + cA M * x.2.1.val := by
  obtain ⟨q, i, a⟩ := x
  simp [deq, ctlE, kc]
theorem code_pair (M : Machine) (P : ℕ) (p : Alphabet M.extra × Alphabet M.extra) :
    (deq M P (.inr p)).val = (2*P+1)*cA M + pc M p := by
  simp [deq, pc]
theorem ctl_facts (M : Machine) (P : ℕ) (x : Ctl M (2*P+1)) :
    (deq M P (.inl x)).val < (2*P+1)*cA M ∧ (deq M P (.inl x)).val % cA M = kc M (x.1, x.2.2) ∧
      (deq M P (.inl x)).val / cA M = x.2.1.val := by
  have h := kc_lt M (x.1, x.2.2)
  have h0 : 0 < cA M := by omega
  refine ⟨?_, ?_, ?_⟩
  · have := (ctlE M P x).isLt
    simpa [deq] using this
  · rw [code_ctl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · rw [code_ctl, Nat.add_mul_div_left _ _ h0, Nat.div_eq_of_lt h, Nat.zero_add]
theorem cv_vals (P : ℕ) : (veq P (.inl (.inl ()))).val = 0 ∧ (veq P (.inl (.inr ()))).val = 1 ∧
    (∀ j, (veq P (.inr (.inl j))).val = 2 + j.val) ∧
    (∀ j, (veq P (.inr (.inr j))).val = 2 + (2*P+1) + j.val) := by
  refine ⟨by simp [veq]; rfl, by simp [veq]; rfl, fun j => by simp [veq], fun j => by simp [veq]; omega⟩
def tL (M : Machine) (a b : ℕ) : Prop := ∃ x e, a = kc M x ∧ b = kc M e ∧ M.δ e.1 e.2 = some (x.1, .move .left)
def tR (M : Machine) (a b : ℕ) : Prop := ∃ x e, a = kc M x ∧ b = kc M e ∧ M.δ e.1 e.2 = some (x.1, .move .right)
def tW (M : Machine) (a b : ℕ) : Prop := ∃ x e, a = kc M x ∧ b = kc M e ∧ M.δ e.1 e.2 = some (x.1, .write x.2)
def t1 (M : Machine) (a b : ℕ) : Prop := ∃ x p, a = kc M x ∧ b = pc M p ∧ (p.1 = p.2 → x.2 = p.1)
def t2 (M : Machine) (a b : ℕ) : Prop := ∃ x p, a = kc M x ∧ b = pc M p ∧
  (p.1 = p.2 ∨ (x.2 = p.1 ∧ ∃ q', M.δ x.1 x.2 = some (q', .write p.2)))
def tD (M : Machine) (b : ℕ) : Prop := ∃ p, b = pc M p ∧ p.1 = p.2
def t3 (M : Machine) (a b : ℕ) : Prop := ∃ x p, a = pc M x ∧ b = pc M p ∧
  x.1 = x.2 ∧ (x.1 = p.1 ∨ x.1 = p.2)
def crN (M : Machine) (P u v a b : ℕ) : Prop :=
  (u = 0 ∧ v = 1 → a < (2*P+1)*cA M ∧ b < (2*P+1)*cA M ∧ (a = b ∨
    ((a % cA M < cA M ∧ b % cA M < cA M ∧ tL M (a % cA M) (b % cA M)) ∧ a / cA M + 1 = b / cA M) ∨
    ((a % cA M < cA M ∧ b % cA M < cA M ∧ tR M (a % cA M) (b % cA M)) ∧ a / cA M = b / cA M + 1) ∨
    ((a % cA M < cA M ∧ b % cA M < cA M ∧ tW M (a % cA M) (b % cA M)) ∧ a / cA M = b / cA M))) ∧
  (u = 0 ∧ 2+(2*P+1) ≤ v → a < (2*P+1)*cA M ∧ (2*P+1)*cA M ≤ b ∧ (a / cA M = v - (2+(2*P+1)) →
    (a % cA M < cA M ∧ b - (2*P+1)*cA M < cB M ∧ t1 M (a % cA M) (b - (2*P+1)*cA M)))) ∧
  ((u = 1 ∧ 2+(2*P+1) ≤ v) ∧ (a < (2*P+1)*cA M ∧ (2*P+1)*cA M ≤ b) →
    (b - (2*P+1)*cA M < cB M ∧ b - (2*P+1)*cA M < cB M ∧ tD M (b - (2*P+1)*cA M)) ∨
    (a / cA M = v - (2+(2*P+1)) ∧
      (a % cA M < cA M ∧ b - (2*P+1)*cA M < cB M ∧ t2 M (a % cA M) (b - (2*P+1)*cA M)))) ∧
  ((2 ≤ u ∧ u < 2+(2*P+1)) ∧ 2+(2*P+1) ≤ v → (2*P+1)*cA M ≤ a ∧ (2*P+1)*cA M ≤ b ∧
    (u - 2 = v - (2+(2*P+1)) →
      (a - (2*P+1)*cA M < cB M ∧ b - (2*P+1)*cA M < cB M ∧ t3 M (a - (2*P+1)*cA M) (b - (2*P+1)*cA M))))
theorem crN_iff (M : Machine) (P : ℕ) (u v : CV (2*P+1)) (a b : CD M (2*P+1)) :
    crN M P (veq P u).val (veq P v).val (deq M P a).val (deq M P b).val ↔ CR M (2*P+1) u v a b := by
  obtain ⟨c0, c1, c2, c3⟩ := cv_vals P
  have ap : ∀ p, ¬ (deq M P (.inr p)).val < (2*P+1)*cA M ∧
      (deq M P (.inr p)).val - (2*P+1)*cA M = pc M p := fun p => by
    rw [code_pair]; omega
  have triv : ∀ {A : Prop}, A → (A ↔ True) := fun h => iff_of_true h trivial
  rcases u with (⟨⟩ | ⟨⟩) | (j | j) <;> rcases v with (⟨⟩ | ⟨⟩) | (j' | j') <;>
    simp only [c0, c1, c2, c3]
  case inl.inl.inl.inr =>
    rcases a with x | p
    · rcases b with e | p
      · obtain ⟨x1, x2, x3⟩ := ctl_facts M P x
        obtain ⟨e1, e2, e3⟩ := ctl_facts M P e
        have hx := kc_lt M (x.1, x.2.2)
        have he := kc_lt M (e.1, e.2.2)
        have heq : (deq M P (.inl x)).val = (deq M P (.inl e)).val ↔ x = e := by
          constructor
          · intro h; have := (deq M P).injective (Fin.ext h); exact Sum.inl.inj this
          · rintro rfl; rfl
        simp only [crN, x2, x3, e2, e3, x1, e1, hx, he, heq, CR]
        constructor
        · rintro ⟨h, -⟩
          rcases (h ⟨trivial, trivial⟩).2.2 with h | ⟨⟨-, -, y, z, h1, h2, h3⟩, h4⟩ | ⟨⟨-, -, y, z, h1, h2, h3⟩, h4⟩ |
            ⟨⟨-, -, y, z, h1, h2, h3⟩, h4⟩
          · exact Or.inl h
          all_goals
            right
            rw [← kc_inj M h1, ← kc_inj M h2] at h3
            unfold Tgt
            simp only at h3
            rw [h3]
          · exact ⟨rfl, h4⟩
          · exact ⟨rfl, h4⟩
          · exact ⟨rfl, Fin.ext h4, rfl⟩
        · intro h
          refine ⟨fun _ => ⟨trivial, trivial, ?_⟩, fun h => absurd h.2 (by omega), fun h => absurd h.1.1 (by omega),
            fun h => absurd h.1.1 (by omega)⟩
          rcases h with h | h
          · exact Or.inl h
          · right
            unfold Tgt at h
            rcases hδ : M.δ e.1 e.2.2 with _ | ⟨q', (_ | _) | b⟩ <;> rw [hδ] at h <;> simp only at h
            · exact Or.inl ⟨⟨trivial, trivial, _, _, rfl, rfl, by rw [h.1]; exact hδ⟩, h.2⟩
            · exact Or.inr (Or.inl ⟨⟨trivial, trivial, _, _, rfl, rfl, by rw [h.1]; exact hδ⟩, h.2⟩)
            · exact Or.inr (Or.inr ⟨⟨trivial, trivial, _, _, rfl, rfl, by rw [h.1, h.2.2]; exact hδ⟩,
                congrArg Fin.val h.2.1⟩)
      · exact iff_of_false (fun h => (ap p).1 (h.1 ⟨rfl, rfl⟩).2.1) (fun h => h)
    · exact iff_of_false (fun h => (ap p).1 (h.1 ⟨rfl, rfl⟩).1) (fun h => by rcases b <;> exact h)
  case inl.inl.inr.inr =>
    have hj : 2+(2*P+1)+j'.val - (2+(2*P+1)) = j'.val := by omega
    rcases a with x | p
    · rcases b with e | p
      · exact iff_of_false (fun h => absurd (h.2.1 ⟨rfl, by omega⟩).2.1 (by have := (ctl_facts M P e).1; omega))
          (fun h => h)
      · obtain ⟨x1, x2, x3⟩ := ctl_facts M P x
        obtain ⟨p1, p2⟩ := ap p
        simp only [crN, x2, x3, p2, hj, CR]
        constructor
        · rintro ⟨-, h, -⟩ h1 h2
          obtain ⟨-, -, y, z, g1, g2, g3⟩ := (h ⟨trivial, by omega⟩).2.2 (congrArg Fin.val h1)
          rw [← kc_inj M g1, ← pc_inj M g2] at g3; exact g3 h2
        · intro h
          refine ⟨fun h => absurd h.2 (by omega), fun _ => ⟨x1, by omega, fun h1 => ⟨kc_lt _ _, pc_lt _ _,
            _, _, rfl, rfl, h (Fin.ext h1)⟩⟩, fun h => absurd h.1.1 (by omega), fun h => absurd h.1.1 (by omega)⟩
    · exact iff_of_false (fun h => (ap p).1 (h.2.1 ⟨rfl, by omega⟩).1) (fun h => by rcases b <;> exact h)
  case inl.inr.inr.inr =>
    have hj : 2+(2*P+1)+j'.val - (2+(2*P+1)) = j'.val := by omega
    have nt : ¬ ((deq M P a).val < (2*P+1)*cA M ∧ (2*P+1)*cA M ≤ (deq M P b).val) →
        crN M P 1 (2+(2*P+1)+j'.val) (deq M P a).val (deq M P b).val := fun h =>
      ⟨fun h => absurd h.1 (by omega), fun h => absurd h.1 (by omega), fun h' => absurd h'.2 h,
        fun h => absurd h.1.1 (by omega)⟩
    rcases a with x | p
    · rcases b with e | p
      · exact iff_of_true (nt (fun h => by have := (ctl_facts M P e).1; omega)) trivial
      · obtain ⟨x1, x2, x3⟩ := ctl_facts M P x
        obtain ⟨p1, p2⟩ := ap p
        simp only [crN, x2, x3, p2, hj, CR]
        constructor
        · rintro ⟨-, -, h, -⟩ hne
          rcases h ⟨⟨trivial, by omega⟩, x1, by omega⟩ with ⟨-, -, z, g1, g2⟩ | ⟨h1, -, -, y, z, g1, g2, g3⟩
          · rw [← pc_inj M g1] at g2; exact absurd g2 hne
          · rw [← kc_inj M g1, ← pc_inj M g2] at g3
            rcases g3 with g3 | g3
            · exact absurd g3 hne
            · exact ⟨Fin.ext h1, g3.1, g3.2⟩
        · intro h
          refine ⟨fun h => absurd h.1 (by omega), fun h => absurd h.1 (by omega), fun _ => ?_,
            fun h => absurd h.1.1 (by omega)⟩
          by_cases hp : p.1 = p.2
          · exact Or.inl ⟨pc_lt _ _, pc_lt _ _, p, rfl, hp⟩
          · obtain ⟨g1, g2, g3⟩ := h hp
            exact Or.inr ⟨congrArg Fin.val g1, kc_lt _ _, pc_lt _ _, _, _, rfl, rfl, Or.inr ⟨g2, g3⟩⟩
    · exact iff_of_true (nt (fun h => (ap p).1 h.1)) (by rcases b <;> trivial)
  case inr.inl.inr.inr =>
    have hj : 2+(2*P+1)+j'.val - (2+(2*P+1)) = j'.val := by omega
    have hj2 : 2+j.val - 2 = j.val := by omega
    have := j.isLt
    rcases a with x | p
    · exact iff_of_false (fun h => absurd (h.2.2.2 ⟨⟨by omega, by omega⟩, by omega⟩).1
        (by have := (ctl_facts M P x).1; omega)) (fun h => by rcases b <;> exact h)
    · rcases b with e | p'
      · exact iff_of_false (fun h => absurd (h.2.2.2 ⟨⟨by omega, by omega⟩, by omega⟩).2.1
          (by have := (ctl_facts M P e).1; omega)) (fun h => h)
      · obtain ⟨p1, p2⟩ := ap p
        obtain ⟨p1', p2'⟩ := ap p'
        simp only [crN, p2, p2', hj, hj2, CR]
        constructor
        · rintro ⟨-, -, -, h⟩ h1
          obtain ⟨-, -, y, z, g1, g2, g3⟩ := (h ⟨⟨by omega, by omega⟩, by omega⟩).2.2 (congrArg Fin.val h1)
          rw [← pc_inj M g1, ← pc_inj M g2] at g3; exact g3
        · intro h
          exact ⟨fun h => absurd h.1 (by omega), fun h => absurd h.1 (by omega), fun h => absurd h.1.1 (by omega),
            fun _ => ⟨by omega, by omega, fun h1 => ⟨pc_lt _ _, pc_lt _ _, _, _, rfl, rfl, h (Fin.ext h1)⟩⟩⟩
  all_goals
    refine triv ⟨fun h => absurd h ?_, fun h => absurd h ?_, fun h => absurd h.1 ?_, fun h => absurd h ?_⟩ <;>
      first | omega | (have := j'.isLt; omega) | (have := j.isLt; omega) | (have := j.isLt; have := j'.isLt; omega)
theorem RepN.eq2 {f g} (hf : RepN f) (hg : RepN g) : RepP (fun w env => f w env = g w env) :=
  RepP.eq hf hg
theorem cA_pos (M : Machine) : 0 < cA M := lt_of_le_of_lt (Nat.zero_le _) (kc_lt M (0, none))
theorem rep_crN (M : Machine) {P u v a b : LN} (hP : RepN P) (hu : RepN u) (hv : RepN v)
    (ha : RepN a) (hb : RepN b) :
    RepP (fun w env => crN M (P w env) (u w env) (v w env) (a w env) (b w env)) := by
  have hN : RepN (fun w env => 2*P w env+1) := ((RepN.const 2).mul hP).add (RepN.const 1)
  have hH := hN.mul (RepN.const (cA M))
  have h2 := (RepN.const 2).add hN
  have am := ha.mod (RepN.const (cA M)) (fun _ _ => cA_pos M)
  have bm := hb.mod (RepN.const (cA M)) (fun _ _ => cA_pos M)
  have ad := ha.div (RepN.const (cA M)) (fun _ _ => cA_pos M)
  have bd := hb.div (RepN.const (cA M)) (fun _ _ => cA_pos M)
  have as := ha.sub hH
  have bs := hb.sub hH
  have k := RepN.const
  have vj := hv.sub h2
  unfold crN
  exact (((hu.eq2 (k 0)).and (hv.eq2 (k 1))).imp ((RepP.lt ha hH).and ((RepP.lt hb hH).and ((RepP.eq ha hb).or
      (((RepP.tab2 am bm (cA M) (cA M) (tL M)).and (RepP.eq (ad.add (k 1)) bd)).or
      (((RepP.tab2 am bm (cA M) (cA M) (tR M)).and (RepP.eq ad (bd.add (k 1)))).or
      ((RepP.tab2 am bm (cA M) (cA M) (tW M)).and (RepP.eq ad bd)))))))).and
    ((((hu.eq2 (k 0)).and (RepP.le h2 hv)).imp ((RepP.lt ha hH).and ((RepP.le hH hb).and
      ((RepP.eq ad vj).imp (RepP.tab2 am bs (cA M) (cB M) (t1 M)))))).and
    ((((((hu.eq2 (k 1)).and (RepP.le h2 hv)).and ((RepP.lt ha hH).and (RepP.le hH hb))).imp
      ((RepP.tab2 bs bs (cB M) (cB M) (fun x _ => tD M x)).or
        ((RepP.eq ad vj).and (RepP.tab2 am bs (cA M) (cB M) (t2 M)))))).and
    ((((RepP.le (k 2) hu).and (RepP.lt hu h2)).and (RepP.le h2 hv)).imp ((RepP.le hH ha).and ((RepP.le hH hb).and
      ((RepP.eq (hu.sub (k 2)) vj).imp (RepP.tab2 as bs (cB M) (cB M) (t3 M))))))))
def srelN (q m : ℕ) (R : ℕ → ℕ → ℕ → ℕ → Prop) (S : ℕ → ℕ) (T : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  ((x < m*(q+1) ∧ y < m*(q+1)) ∧ (¬ x/(q+1) = y/(q+1) ∧ (x%(q+1) < q ∧ y%(q+1) < q →
    R (x/(q+1)) (y/(q+1)) (x%(q+1)) (y%(q+1)) ∧ R (y/(q+1)) (x/(q+1)) (y%(q+1)) (x%(q+1))))) ∨
  ((m*(q+1)+4 ≤ x ∧ y < m*(q+1)) ∨
  (((m*(q+1) ≤ x ∧ x < m*(q+1)+4) ∧ (m*(q+1)+4 ≤ y ∧ ((x = m*(q+1) ∧ y = m*(q+1)+4) ∨
    ((x = m*(q+1)+1 ∧ y = m*(q+1)+4) ∨ (x = m*(q+1)+2 ∨ (x = m*(q+1)+3 ∧ y = m*(q+1)+5)))))) ∨
  ((m*(q+1) ≤ x ∧ x < m*(q+1)+4) ∧ (y < m*(q+1) ∧ ((x = m*(q+1) ∧ y%(q+1) = S (y/(q+1))) ∨
    ((x = m*(q+1)+1 ∧ ¬ y%(q+1) = q) ∨ ((x = m*(q+1)+2 ∧ ((y%(q+1) < q ∧ T (y/(q+1)) (y%(q+1))) ∨ y%(q+1) = q)) ∨
      x = m*(q+1)+3)))))))
theorem slot_code_data {m q : ℕ} (v : Fin m) (c : Fin (q+1)) :
    (slotEquiv m q (.inl (v, c))).val < m*(q+1) ∧ (slotEquiv m q (.inl (v, c))).val / (q+1) = v.val ∧
    (slotEquiv m q (.inl (v, c))).val % (q+1) = c.val := by
  have e : (slotEquiv m q (.inl (v, c))).val = c.val + (q+1)*v.val := by simp [slotEquiv]
  refine ⟨?_, ?_, ?_⟩
  · have := (finProdFinEquiv (v, c)).isLt
    rw [e]; simpa using this
  · rw [e, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt c.isLt, Nat.zero_add]
  · rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
theorem slot_code_mode {m q : ℕ} (md : Fin 4) :
    (slotEquiv m q (.inr (.inl md))).val = m*(q+1) + md.val := by simp [slotEquiv]; rfl
theorem slot_code_lock {m q : ℕ} (lk : Fin 2) :
    (slotEquiv m q (.inr (.inr lk))).val = m*(q+1) + 4 + lk.val := by
  simp [slotEquiv]; rw [show (finSumFinEquiv (m := 4) (Sum.inr lk)).val = 4 + lk.val from rfl]; omega
theorem srelN_iff {m q : ℕ} {X : XR m q} {s : Fin m → Fin q}
    {t : XT m q} {R : ℕ → ℕ → ℕ → ℕ → Prop} {S : ℕ → ℕ} {T : ℕ → ℕ → Prop}
    (hX : ∀ (v v' : Fin m) (a b : Fin q), R v.val v'.val a.val b.val ↔ X v v' a b)
    (hS : ∀ v : Fin m, S v.val = (s v).val) (hT : ∀ (v : Fin m) (a : Fin q), T v.val a.val ↔ t v a)
    (x y : SlotV m q) :
    srelN q m R S T (slotEquiv m q x).val (slotEquiv m q y).val ↔ slotRel X s t x y := by
  rcases x with ⟨v, c⟩ | md | lk <;> rcases y with ⟨v', c'⟩ | md' | lk'
  · obtain ⟨a1, a2, a3⟩ := slot_code_data v c
    obtain ⟨b1, b2, b3⟩ := slot_code_data v' c'
    simp only [srelN, a2, a3, b2, b3, slotRel]
    constructor
    · rintro (⟨-, h1, h2⟩ | h | h | h)
      · refine ⟨fun e => h1 (congrArg Fin.val e), ?_⟩
        rintro a b rfl rfl
        have := h2 ⟨a.isLt, b.isLt⟩
        exact ⟨(hX _ _ _ _).1 this.1, (hX _ _ _ _).1 this.2⟩
      · omega
      · omega
      · omega
    · rintro ⟨h1, h2⟩
      refine Or.inl ⟨⟨a1, b1⟩, fun e => h1 (Fin.ext e), fun ⟨h3, h4⟩ => ?_⟩
      have := h2 ⟨c.val, h3⟩ ⟨c'.val, h4⟩ rfl rfl
      exact ⟨(hX _ _ ⟨c.val, h3⟩ ⟨c'.val, h4⟩).2 this.1, (hX _ _ ⟨c'.val, h4⟩ ⟨c.val, h3⟩).2 this.2⟩
  · have a1 := (slot_code_data v c).1
    rw [slot_code_mode]
    exact iff_of_false (by unfold srelN; rintro (⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩) <;> omega) (fun h => h)
  · have a1 := (slot_code_data v c).1
    rw [slot_code_lock]
    exact iff_of_false (by unfold srelN; rintro (⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩) <;> omega) (fun h => h)
  · obtain ⟨b1, b2, b3⟩ := slot_code_data v' c'
    have hm := md.isLt
    simp only [srelN, slot_code_mode, b2, b3, slotRel, hS]
    have e1 : c' = (s v').castSucc ↔ c'.val = (s v').val := by simp [Fin.ext_iff]
    have e2 : c' = Fin.last q ↔ c'.val = q := by simp [Fin.ext_iff]
    have e3 : (∃ a, c' = Fin.castSucc a ∧ t v' a) ↔ (c'.val < q ∧ T v'.val c'.val) := by
      constructor
      · rintro ⟨a, rfl, h⟩; exact ⟨a.isLt, (hT v' a).2 h⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨c'.val, h1⟩, rfl, (hT v' ⟨c'.val, h1⟩).1 h2⟩
    have f0 : md = 0 ↔ m*(q+1)+md.val = m*(q+1) := by rw [Fin.ext_iff]; simp
    have f1 : md = 1 ↔ m*(q+1)+md.val = m*(q+1)+1 := by rw [Fin.ext_iff]; simp
    have f2 : md = 2 ↔ m*(q+1)+md.val = m*(q+1)+2 := by rw [Fin.ext_iff]; simp
    have f3 : md = 3 ↔ m*(q+1)+md.val = m*(q+1)+3 := by rw [Fin.ext_iff]; simp
    rw [e1, ne_eq, e2, e3, f0, f1, f2, f3]
    constructor
    · rintro (⟨h, -⟩ | h | ⟨-, h, -⟩ | ⟨-, -, h⟩)
      · omega
      · omega
      · omega
      · exact h
    · intro h
      exact Or.inr (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, b1, h⟩))
  · rw [slot_code_mode, slot_code_mode]
    have := md'.isLt; have := md.isLt
    exact iff_of_false (by unfold srelN; rintro (⟨h, -⟩ | h | ⟨-, h, -⟩ | ⟨-, h, -⟩) <;> omega) (fun h => h)
  · rw [slot_code_mode, slot_code_lock]
    have := md.isLt; have := lk'.isLt
    simp only [srelN, slotRel, Fin.ext_iff]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4).val) = 3 from rfl]
    constructor
    · rintro (⟨h, -⟩ | h | ⟨-, -, h⟩ | ⟨-, h, -⟩) <;> omega
    · intro h
      exact Or.inr (Or.inr (Or.inl ⟨⟨by omega, by omega⟩, by omega, by omega⟩))
  · obtain ⟨b1, -⟩ := slot_code_data v' c'
    rw [slot_code_lock]
    exact iff_of_true (Or.inr (Or.inl ⟨by omega, b1⟩)) trivial
  · rw [slot_code_mode, slot_code_lock]
    have := md'.isLt; have := lk.isLt
    exact iff_of_false (by unfold srelN; rintro (⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩) <;> omega) (fun h => h)
  · rw [slot_code_lock, slot_code_lock]
    exact iff_of_false (by unfold srelN; rintro (⟨h, -⟩ | h | ⟨h, -⟩ | ⟨h, -⟩) <;> omega) (fun h => h)
def hostN (q m : ℕ) (R : ℕ → ℕ → ℕ → ℕ → Prop) (S : ℕ → ℕ) (T : ℕ → ℕ → Prop) (x y : ℕ) : Prop :=
  ¬ x = y ∧ (m*(q+1)+6 ≤ x ∨ (m*(q+1)+6 ≤ y ∨ (srelN q m R S T x y ∨ srelN q m R S T y x)))
theorem hostN_iff {m q : ℕ} {X : XR m q} {s : Fin m → Fin q}
    {t : XT m q} {R : ℕ → ℕ → ℕ → ℕ → Prop} {S : ℕ → ℕ} {T : ℕ → ℕ → Prop}
    (hX : ∀ (v v' : Fin m) (a b : Fin q), R v.val v'.val a.val b.val ↔ X v v' a b)
    (hS : ∀ v : Fin m, S v.val = (s v).val) (hT : ∀ (v : Fin m) (a : Fin q), T v.val a.val ↔ t v a)
    (x y : Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1))) :
    (hostGraph X s t).Adj x y ↔ hostN q m R S T x.val y.val := by
  unfold hostN
  by_cases hxy : x = y
  · subst hxy; exact iff_of_false (fun h => h.ne rfl) (fun h => h.1 rfl)
  have hne : ¬ x.val = y.val := fun h => hxy (Fin.ext h)
  by_cases hx : x.val < m*(q+1) + (4+2)
  · by_cases hy : y.val < m*(q+1) + (4+2)
    · obtain ⟨a, rfl⟩ := hemb_surj x hx
      obtain ⟨b, rfl⟩ := hemb_surj y hy
      have ea : (hemb a).val = (slotEquiv m q a).val := by simp [hemb]
      have eb : (hemb b).val = (slotEquiv m q b).val := by simp [hemb]
      rw [hemb_adj, ea, eb, srelN_iff hX hS hT, srelN_iff hX hS hT]
      rw [ea, eb] at hne
      rw [ea] at hx; rw [eb] at hy
      constructor
      · rintro ⟨-, h⟩; exact ⟨hne, Or.inr (Or.inr h)⟩
      · rintro ⟨-, h | h | h⟩
        · omega
        · omega
        · exact ⟨fun e => hxy (by rw [e]), h⟩
    · exact iff_of_true (host_univ X s t y hy x (Ne.symm hxy)).symm ⟨hne, Or.inr (Or.inl (by omega))⟩
  · exact iff_of_true (host_univ X s t x hx y hxy) ⟨hne, Or.inl (by omega)⟩
noncomputable def dg (M : Machine) (o : Option Bool) : ℕ := pc M (o.map Sum.inl, o.map Sum.inl)
noncomputable def pick (z a b c : ℕ) : ℕ := if z = 0 then a else if z = 1 then b else c
theorem pick_bitv (o : Option Bool) (F : Option Bool → ℕ) :
    pick (bitv o) (F none) (F (some false)) (F (some true)) = F o := by
  rcases o with _ | _ | _ <;> simp [pick, bitv]
noncomputable def cellN (P : ℕ) (w : List Bool) (z : ℕ) : ℕ := if P ≤ z then bitv w[z-P]? else 0
noncomputable def sN (M : Machine) (P : ℕ) (w : List Bool) (v : ℕ) : ℕ :=
  if v < 2 then pick (bitv w[0]?) (kc M (0, none)) (kc M (0, some (.inl false))) (kc M (0, some (.inl true))) + cA M * P
  else (2*P+1)*cA M + pick (if v < 2+(2*P+1) then cellN P w (v-2) else cellN P w (v-(2+(2*P+1))))
    (dg M none) (dg M (some false)) (dg M (some true))
def tA (M : Machine) (a : ℕ) : Prop := ∃ x, a = kc M x ∧ M.δ x.1 x.2 = none ∧ M.accept x.1 = true
def tN (M : Machine) (P v a : ℕ) : Prop := v = 0 →
  a < (2*P+1)*cA M ∧ (a % cA M < cA M ∧ a % cA M < cA M ∧ tA M (a % cA M))
theorem cell_dg (M : Machine) (P : ℕ) (w : List Bool) (j : Fin (2*P+1)) :
    pick (cellN P w j.val) (dg M none) (dg M (some false)) (dg M (some true)) =
      pc M (tape0 M P w j, tape0 M P w j) := by
  unfold cellN tape0
  split_ifs with h
  · exact pick_bitv _ (dg M)
  · simp [pick, dg]
theorem sN_eq (M : Machine) (P : ℕ) (w : List Bool) (v : Fin (rm P)) :
    sN M P w v.val = (rS M P w v).val := by
  obtain ⟨u, rfl⟩ := (veq P).surjective v
  obtain ⟨c0, c1, c2, c3⟩ := cv_vals P
  have hc : pick (bitv w[0]?) (kc M (0, none)) (kc M (0, some (.inl false))) (kc M (0, some (.inl true))) =
      kc M (0, inTape M.extra w 0) := pick_bitv _ (fun o => kc M (0, o.map Sum.inl))
  unfold rS
  rw [Equiv.symm_apply_apply]
  rcases u with (⟨⟩ | ⟨⟩) | (j | j)
  · rw [c0]; unfold sN; rw [if_pos (by omega), hc]
    exact (code_ctl M P (ctl0 M P w)).symm
  · rw [c1]; unfold sN; rw [if_pos (by omega), hc]
    exact (code_ctl M P (ctl0 M P w)).symm
  · have := j.isLt
    rw [c2]; unfold sN
    rw [if_neg (by omega), if_pos (by omega), show 2 + j.val - 2 = j.val by omega, cell_dg]
    exact (code_pair M P _).symm
  · rw [c3]; unfold sN
    rw [if_neg (by omega), if_neg (by omega), show 2+(2*P+1)+j.val - (2+(2*P+1)) = j.val by omega, cell_dg]
    exact (code_pair M P _).symm
theorem tN_iff (M : Machine) (P : ℕ) (v : Fin (rm P)) (a : Fin (rq M P)) :
    tN M P v.val a.val ↔ rT M P v a := by
  obtain ⟨u, rfl⟩ := (veq P).surjective v
  obtain ⟨d, rfl⟩ := (deq M P).surjective a
  obtain ⟨c0, c1, c2, c3⟩ := cv_vals P
  unfold rT tN
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases u with (⟨⟩ | ⟨⟩) | (j | j)
  · rw [c0]
    rcases d with x | p
    · obtain ⟨x1, x2, x3⟩ := ctl_facts M P x
      rw [x2]
      constructor
      · intro h
        obtain ⟨-, -, -, y, h1, h2⟩ := h rfl
        rw [← kc_inj M h1] at h2; exact h2
      · intro h _; exact ⟨x1, kc_lt _ _, kc_lt _ _, _, rfl, h⟩
    · rw [code_pair]
      exact iff_of_false (fun h => by have := (h rfl).1; omega) (fun h => h)
  · rw [c1]; exact iff_of_true (fun h => by omega) (by rcases d <;> trivial)
  · rw [c2]; exact iff_of_true (fun h => by omega) (by rcases d <;> trivial)
  · rw [c3]; exact iff_of_true (fun h => by omega) (by rcases d <;> trivial)
theorem rX_iff (M : Machine) (P : ℕ) (v v' : Fin (rm P)) (a b : Fin (rq M P)) :
    crN M P v.val v'.val a.val b.val ↔ rX M P v v' a b := by
  unfold rX
  rw [← crN_iff]; simp only [Equiv.apply_symm_apply]
theorem rep_pick {z a b c : LN} (hz : RepN z) (ha : RepN a) (hb : RepN b) (hc : RepN c) :
    RepN (fun w env => pick (z w env) (a w env) (b w env) (c w env)) :=
  RepN.ite (RepP.eq hz (RepN.const 0)) ha (RepN.ite (RepP.eq hz (RepN.const 1)) hb hc)
theorem rep_cellN {P z : LN} (hP : RepN P) (hz : RepN z) :
    RepN (fun w env => cellN (P w env) w (z w env)) :=
  RepN.ite (RepP.le hP hz) (RepN.bit (hz.sub hP)) (RepN.const 0)
theorem rep_sN (M : Machine) {P v : LN} (hP : RepN P) (hv : RepN v) :
    RepN (fun w env => sN M (P w env) w (v w env)) := by
  have hN : RepN (fun w env => 2*P w env+1) := ((RepN.const 2).mul hP).add (RepN.const 1)
  exact RepN.ite (RepP.lt hv (RepN.const 2))
    ((rep_pick (RepN.bit (RepN.const 0)) (RepN.const _) (RepN.const _) (RepN.const _)).add
      ((RepN.const (cA M)).mul hP))
    ((hN.mul (RepN.const (cA M))).add (rep_pick
      (RepN.ite (RepP.lt hv ((RepN.const 2).add hN)) (rep_cellN hP (hv.sub (RepN.const 2)))
        (rep_cellN hP (hv.sub ((RepN.const 2).add hN)))) (RepN.const _) (RepN.const _) (RepN.const _)))
theorem rep_tN (M : Machine) {P v a : LN} (hP : RepN P) (hv : RepN v) (ha : RepN a) :
    RepP (fun w env => tN M (P w env) (v w env) (a w env)) := by
  have hN : RepN (fun w env => 2*P w env+1) := ((RepN.const 2).mul hP).add (RepN.const 1)
  have am := ha.mod (RepN.const (cA M)) (fun _ _ => cA_pos M)
  exact (RepP.eq hv (RepN.const 0)).imp ((RepP.lt ha (hN.mul (RepN.const (cA M)))).and
    (RepP.tab2 am am (cA M) (cA M) (fun a _ => tA M a)))
theorem rep_srelN {q m x y : LN} (hq : RepN q) (hm : RepN m) (hx : RepN x) (hy : RepN y)
    {R : List Bool → List ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {S : List Bool → List ℕ → ℕ → ℕ}
    {T : List Bool → List ℕ → ℕ → ℕ → Prop}
    (hR : ∀ {u v a b}, RepN u → RepN v → RepN a → RepN b →
      RepP (fun w env => R w env (u w env) (v w env) (a w env) (b w env)))
    (hS : ∀ {u}, RepN u → RepN (fun w env => S w env (u w env)))
    (hT : ∀ {u a}, RepN u → RepN a → RepP (fun w env => T w env (u w env) (a w env))) :
    RepP (fun w env => srelN (q w env) (m w env) (R w env) (S w env) (T w env) (x w env) (y w env)) := by
  have hq1 : RepN (fun w env => q w env + 1) := hq.add (RepN.const 1)
  have H : RepN (fun w env => m w env * (q w env + 1)) := hm.mul hq1
  have Hc : ∀ c, RepN (fun w env => m w env * (q w env + 1) + c) := fun c => H.add (RepN.const c)
  have xd := hx.div hq1 (fun _ _ => Nat.succ_pos _)
  have xm := hx.mod hq1 (fun _ _ => Nat.succ_pos _)
  have yd := hy.div hq1 (fun _ _ => Nat.succ_pos _)
  have ym := hy.mod hq1 (fun _ _ => Nat.succ_pos _)
  exact (((RepP.lt hx H).and (RepP.lt hy H)).and (((RepP.eq xd yd).not).and
      (((RepP.lt xm hq).and (RepP.lt ym hq)).imp ((hR xd yd xm ym).and (hR yd xd ym xm))))).or
    (((RepP.le (Hc 4) hx).and (RepP.lt hy H)).or
    ((((RepP.le H hx).and (RepP.lt hx (Hc 4))).and ((RepP.le (Hc 4) hy).and
      (((RepP.eq hx H).and (RepP.eq hy (Hc 4))).or (((RepP.eq hx (Hc 1)).and (RepP.eq hy (Hc 4))).or
        ((RepP.eq hx (Hc 2)).or ((RepP.eq hx (Hc 3)).and (RepP.eq hy (Hc 5)))))))).or
    (((RepP.le H hx).and (RepP.lt hx (Hc 4))).and ((RepP.lt hy H).and
      (((RepP.eq hx H).and (RepP.eq ym (hS yd))).or (((RepP.eq hx (Hc 1)).and (RepP.eq ym hq).not).or
        (((RepP.eq hx (Hc 2)).and (((RepP.lt ym hq).and (hT yd ym)).or (RepP.eq ym hq))).or
          (RepP.eq hx (Hc 3)))))))))
theorem rep_hostN {q m x y : LN} (hq : RepN q) (hm : RepN m) (hx : RepN x) (hy : RepN y)
    {R : List Bool → List ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {S : List Bool → List ℕ → ℕ → ℕ}
    {T : List Bool → List ℕ → ℕ → ℕ → Prop}
    (hR : ∀ {u v a b}, RepN u → RepN v → RepN a → RepN b →
      RepP (fun w env => R w env (u w env) (v w env) (a w env) (b w env)))
    (hS : ∀ {u}, RepN u → RepN (fun w env => S w env (u w env)))
    (hT : ∀ {u a}, RepN u → RepN a → RepP (fun w env => T w env (u w env) (a w env))) :
    RepP (fun w env => hostN (q w env) (m w env) (R w env) (S w env) (T w env) (x w env) (y w env)) := by
  have H : RepN (fun w env => m w env * (q w env + 1) + 6) :=
    (hm.mul (hq.add (RepN.const 1))).add (RepN.const 6)
  exact (RepP.eq hx hy).not.and ((RepP.le H hx).or ((RepP.le H hy).or
    ((rep_srelN hq hm hx hy hR hS hT).or (rep_srelN hq hm hy hx hR hS hT))))
theorem rep_bitN {n i : LN} (hn : RepN n) (hi : RepN i) (hn0 : ∀ w env, 0 < n w env)
    {A : List Bool → List ℕ → ℕ → ℕ → Prop} {T : List Bool → List ℕ → ℕ → Prop}
    (hA : ∀ {u v}, RepN u → RepN v → RepP (fun w env => A w env (u w env) (v w env)))
    (hT : ∀ {u}, RepN u → RepP (fun w env => T w env (u w env))) :
    RepP (fun w env => bitN (n w env) (A w env) (T w env) (i w env)) := by
  have h1 := hn.add (RepN.const 1)
  have h2 := h1.add (hn.mul hn)
  have h3 := hi.sub h1
  exact (RepP.lt hi hn).or (((RepP.le h1 hi).and ((RepP.lt hi h2).and
    (hA (h3.div hn hn0) (h3.mod hn hn0)))).or ((RepP.le h2 hi).and (hT (hi.sub h2))))
theorem print_gen (M : Machine) (C d : ℕ) (l : List Bool → ℕ) (T : List Bool → ℕ → Prop)
    (hl : RepN (fun w _ => l w)) (hT : ∀ {u}, RepN u → RepP (fun w env => T w (u w env))) :
    TimeComputed (fun w => graphCode (rG M C d w) ++
      (List.range (l w)).map (fun i => @decide (T w i) (Classical.propDecidable _))) := by
  have hP : RepN (fun w _ => winP C d w.length) :=
    ((RepN.const C).mul ((RepN.len.add (RepN.const 1)).pow d)).add RepN.len
  have hN : RepN (fun w _ => 2*winP C d w.length+1) := ((RepN.const 2).mul hP).add (RepN.const 1)
  have hm : RepN (fun w _ => rm (winP C d w.length)) := (RepN.const (1+1)).add (hN.add hN)
  have hq : RepN (fun w _ => rq M (winP C d w.length)) := (hN.mul (RepN.const (cA M))).add (RepN.const (cB M))
  have hB : RepN (fun w _ => rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2)) :=
    (hm.mul (hq.add (RepN.const 1))).add (RepN.const _)
  have hn := hB.add (hB.add (RepN.const 1))
  have key := timeComputed_of_rep (L := fun w => (rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2) +
        (rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2) + 1)) + 1 + (rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2) +
        (rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2) + 1)) * (rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2) +
        (rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2) + 1)) + l w) (((hn.add (RepN.const 1)).add (hn.mul hn)).add hl)
    (p := fun w i => bitN (rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2) +
        (rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2) + 1))
      (hostN (rq M (winP C d w.length)) (rm (winP C d w.length)) (crN M (winP C d w.length))
        (sN M (winP C d w.length) w) (tN M (winP C d w.length))) (T w) i)
    (rep_bitN hn RepN.v0 (fun _ _ => by positivity)
      (A := fun w _ => hostN (rq M (winP C d w.length)) (rm (winP C d w.length)) (crN M (winP C d w.length))
        (sN M (winP C d w.length) w) (tN M (winP C d w.length))) (T := fun w _ => T w)
      (fun hu hv => rep_hostN hq hm hu hv (R := fun w _ => crN M (winP C d w.length))
        (S := fun w _ => sN M (winP C d w.length) w) (T := fun w _ => tN M (winP C d w.length))
        (fun h1 h2 h3 h4 => rep_crN M hP h1 h2 h3 h4) (fun h1 => rep_sN M hP h1)
        (fun h1 h2 => rep_tN M hP h1 h2)) hT)
  have e : (fun w => graphCode (rG M C d w) ++
      (List.range (l w)).map (fun i => @decide (T w i) (Classical.propDecidable _))) = _ :=
    funext fun w => layout _ (l w) (rG M C d w) (hostN (rq M (winP C d w.length)) (rm (winP C d w.length))
      (crN M (winP C d w.length)) (sN M (winP C d w.length) w) (tN M (winP C d w.length)))
      (fun u v => hostN_iff (rX_iff M _) (sN_eq M _ w) (tN_iff M _) u v) (T w)
  rw [e]
  exact key
theorem unary_map (k : ℕ) : unary k = (List.range (k+1)).map
    (fun i => @decide (i < k) (Classical.propDecidable _)) := by
  rw [List.range_succ, List.map_append]
  unfold unary
  congr 1
  · apply List.ext_getElem (by simp)
    intro i h1 h2
    have : i < k := by simpa using h1
    simp [this]
  · simp
theorem rep_rR (M : Machine) (C d : ℕ) : RepN (fun w _ => rR M C d w) := by
  have hP : RepN (fun w _ => winP C d w.length) :=
    ((RepN.const C).mul ((RepN.len.add (RepN.const 1)).pow d)).add RepN.len
  have hN : RepN (fun w _ => 2*winP C d w.length+1) := ((RepN.const 2).mul hP).add (RepN.const 1)
  have hm : RepN (fun w _ => rm (winP C d w.length)) := (RepN.const (1+1)).add (hN.add hN)
  have hq : RepN (fun w _ => rq M (winP C d w.length)) := (hN.mul (RepN.const (cA M))).add (RepN.const (cB M))
  exact ((hm.mul (hq.add (RepN.const 1))).add (RepN.const (4+2))).add (hm.add (RepN.const 2))
theorem print_threshold : PrintThreshold := by
  intro M C d
  have := print_gen M C d (fun w => rR M C d w + 1) (fun w i => i < rR M C d w)
    ((rep_rR M C d).add (RepN.const 1)) (fun hu => RepP.lt hu (rep_rR M C d))
  convert this using 3 with w
  exact unary_map _
def occN (q m : ℕ) (S : ℕ → ℕ) (x : ℕ) : Prop :=
  (x < m*(q+1) ∧ x % (q+1) = S (x/(q+1))) ∨ (x = m*(q+1) ∨ (x = m*(q+1)+4 ∨ m*(q+1)+6 < x))
theorem occN_iff {m q : ℕ} {s : Fin m → Fin q} {S : ℕ → ℕ} (hS : ∀ v : Fin m, S v.val = (s v).val)
    (x : Fin (m*(q+1) + (4+2) + (m*(q+1) + (4+2) + 1))) :
    x ∈ occ (startCfg s) ↔ occN q m S x.val := by
  unfold occ occN
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hx : x.val < m*(q+1) + (4+2)
  · obtain ⟨y, rfl⟩ := hemb_surj x hx
    have ey : (hemb y).val = (slotEquiv m q y).val := by simp [hemb]
    have inj : ∀ a : SlotV m q, hemb a = hemb y ↔ a = y := fun a =>
      ⟨fun h => (slotEquiv m q).injective (Fin.castAdd_injective _ _ h), fun h => by rw [h]⟩
    rw [ey] at hx ⊢
    simp only [inj, exists_eq_right]
    have nolt : ¬ m*(q+1)+(4+2) < (slotEquiv m q y).val := by omega
    rw [or_iff_left nolt]
    rcases y with ⟨v, c⟩ | md | lk
    · obtain ⟨a1, a2, a3⟩ := slot_code_data v c
      have key : (.inl (v, c) : SlotV m q) ∈ cfgSet (startCfg s) ↔ c.val = (s v).val := by
        unfold cfgSet startCfg
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, false_or,
          Sum.inl.injEq, Prod.mk.injEq]
        constructor
        · rintro ⟨u, rfl, rfl⟩; rfl
        · intro h; exact ⟨v, rfl, Fin.ext h.symm⟩
      rw [key, a2, a3, hS]
      constructor
      · intro h; exact Or.inl ⟨a1, h⟩
      · rintro (h | h | h | h)
        · exact h.2
        · omega
        · omega
        · omega
    · have key : (.inr (.inl md) : SlotV m q) ∈ cfgSet (startCfg s) ↔ md.val = 0 := by
        unfold cfgSet startCfg
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, false_or,
          Sum.inr.injEq, Sum.inl.injEq, and_false, exists_false, or_false]
        rw [Fin.ext_iff]; rfl
      rw [key, slot_code_mode]
      have := md.isLt
      omega
    · have key : (.inr (.inr lk) : SlotV m q) ∈ cfgSet (startCfg s) ↔ lk.val = 0 := by
        unfold cfgSet startCfg
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, reduceCtorEq, false_or,
          Sum.inr.injEq, and_false, exists_false, or_false]
        rw [Fin.ext_iff]; rfl
      rw [key, slot_code_lock]
      have := lk.isLt
      omega
  · constructor
    · rintro (⟨a, -, rfl⟩ | h)
      · exact absurd (hemb_lt a) hx
      · right; right; right; omega
    · rintro (h | h | h | h)
      · omega
      · omega
      · omega
      · right; omega
theorem print_start : PrintStart := by
  intro M C d
  have hP : RepN (fun w _ => winP C d w.length) :=
    ((RepN.const C).mul ((RepN.len.add (RepN.const 1)).pow d)).add RepN.len
  have hN : RepN (fun w _ => 2*winP C d w.length+1) := ((RepN.const 2).mul hP).add (RepN.const 1)
  have hm : RepN (fun w _ => rm (winP C d w.length)) := (RepN.const (1+1)).add (hN.add hN)
  have hq : RepN (fun w _ => rq M (winP C d w.length)) := (hN.mul (RepN.const (cA M))).add (RepN.const (cB M))
  have hq1 := hq.add (RepN.const 1)
  have H := hm.mul hq1
  have hB := H.add (RepN.const (4+2))
  have := print_gen M C d (fun w => rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2) +
        (rm (winP C d w.length) * (rq M (winP C d w.length) + 1) + (4+2) + 1)) (fun w i => occN (rq M (winP C d w.length)) (rm (winP C d w.length))
      (sN M (winP C d w.length) w) i) (hB.add (hB.add (RepN.const 1)))
    (fun hu => ((RepP.lt hu H).and (RepP.eq (hu.mod hq1 (fun _ _ => Nat.succ_pos _))
      (rep_sN M hP (hu.div hq1 (fun _ _ => Nat.succ_pos _))))).or ((RepP.eq hu H).or
        ((RepP.eq hu (H.add (RepN.const 4))).or (RepP.lt (H.add (RepN.const 6)) hu))))
  convert this using 3 with w
  apply List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range])
  intro i h1 h2
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [decide_eq_decide]
  exact occN_iff (sN_eq M (winP C d w.length) w) _
open Classical in
noncomputable def qv (φ : List Bool → Prop) (Q : ℕ → Prop) : ℕ → List Bool → Prop
  | 0, x => φ x
  | k+1, x => if Q x.length then ∀ b, qv φ Q k (b::x) else ∃ b, qv φ Q k (b::x)
open Classical in
theorem qv_succ (φ : List Bool → Prop) (Q : ℕ → Prop) (k : ℕ) (x : List Bool) :
    qv φ Q (k+1) x = if Q x.length then ∀ b, qv φ Q k (b::x) else ∃ b, qv φ Q k (b::x) := rfl
noncomputable def testF {K : ℕ} (E : NE) : Frag K Bool :=
  bindF (comp E [2,3] 4) (fun _ => bindF (popN 4) (fun o => bindF (forL 4 (fun _ => pureF ()))
    (fun _ => pureF o.isSome)))
def tT (E : NE) (M : ℕ) : ℕ := tb E M + ((2*vb E M+6) + ((vb E M+1)*(1+2*vb E M+10) + 1))
theorem pb_tT (E : NE) : Pb (tT E) := by
  have c := Pb.const
  have e := pb_vb E
  exact (pb_tb E).add ((((c 2).mul e).add (c 6)).add (((e.add (c 1)).mul (((c 1).add ((c 2).mul e)).add (c 10))).add (c 1)))
theorem rn_test {K : ℕ} (E : NE) (w : List Bool) (env : List ℕ) (S : St) (M : ℕ)
    (hG : Good w [2,3] env 4 S M) (hK : 4 + rc E ≤ K) :
    Rn (testF (K := K) E) (tT E M) S (decide (0 < ev w E env)) S := by
  obtain ⟨u1, b1⟩ := comp_ok (K := K) w E [2,3] env 4 S _ hG hK
  have s4 : S 4 = [] := hG.h0 4 le_rfl
  set x := ev w E env with hx
  have b2 : Rn (popN (K := K) 4) (2*vb E M+6) (Function.update S 4 (rep x)) (if 0 < x then some true else none)
      (Function.update S 4 (rep (x-1))) := by
    rcases hx0 : x with _ | z
    · exact (rn_pop_nil (by omega) _ (by simp)).mono (by omega)
    · refine ((rn_pop_cons (b := true) (l := rep z) (by omega) _
        (by simp [List.replicate_succ])).mono (by simp; omega)).to (by simp)
  have b3 := rn_for (K := K) (c := 4) (by omega) (fun _ => pureF ()) 1 (vb E M) (rep (x-1))
      (fun i => Function.update S 4 ((rep (x-1)).drop i)) (by simp; omega) (fun i _ => by simp)
      (fun i _ => by simpa using rn_pure (K := K) () (Function.update S 4 ((rep (x-1)).drop (i+1))))
  have b4 : Rn (forL (K := K) 4 (fun _ => pureF ())) ((vb E M+1)*(1+2*vb E M+10))
      (Function.update S 4 (rep (x-1))) () S := by
    refine ((b3.frm (by simp)).to ?_).mono (Nat.mul_le_mul (by simp; omega) le_rfl)
    simp only [List.drop_length]
    rw [← s4, Function.update_eq_self]
  have b5 : Rn (pureF (K := K) (if 0 < x then some true else none).isSome) 1 S (decide (0 < x)) S := by
    have : (if 0 < x then some true else none).isSome = decide (0 < x) := by split_ifs with h <;> simp [h]
    rw [this]; exact rn_pure _ _
  exact rn_bind b1 (rn_bind b2 (rn_bind b4 b5))
def cf (w x m : List Bool) : St := fun j =>
  if j = 1 then x ++ w else if j = 2 then rep x.length else if j = 3 then rep w.length else if j = 4 then m else []
theorem cf_good (w x : List Bool) (M : ℕ) (h : x.length + w.length ≤ M) :
    Good (x++w) [2,3] [x.length, w.length] 4 (cf w x []) M where
  hl := rfl
  hv := by
    intro i hi
    have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl
    · refine ⟨by simp, by simp [cf], by simp; omega⟩
    · refine ⟨by simp, by simp [cf], by simp; omega⟩
  h1 := by omega
  hw := by simp [cf]
  hM := by simpa using h
  h0 := by
    intro j hj
    unfold cf
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    split_ifs <;> rfl
theorem cf_4 (w x m m' : List Bool) : Function.update (cf w x m) 4 m' = cf w x m' := by
  funext j
  by_cases h : j = 4
  · subst h; simp [cf]
  · simp [cf, Function.update_of_ne h, h]
theorem cf_push (w x m : List Bool) (b : Bool) :
    Function.update (Function.update (cf w x m) 1 (b :: cf w x m 1)) 2 (true :: Function.update (cf w x m) 1 (b :: cf w x m 1) 2)
      = cf w (b::x) m := by
  funext j
  by_cases h : j = 2
  · subst h; simp [cf, List.replicate_succ]
  · by_cases h1 : j = 1
    · subst h1; simp [cf]
    · simp [cf, h, h1]
theorem cf_pop (w x m : List Bool) (b : Bool) :
    Function.update (Function.update (cf w (b::x) m) 2 (rep x.length)) 1 (x++w) = cf w x m := by
  funext j
  by_cases h : j = 2
  · subst h; simp [cf]
  · by_cases h1 : j = 1
    · subst h1; simp [cf]
    · simp [cf, h, h1]
noncomputable def downF {K : ℕ} (b : Bool) : Frag K (Unit ⊕ Bool) :=
  bindF (pushN 1 b) (fun _ => bindF (pushN 2 true) (fun _ => pureF (.inl ())))
noncomputable def valF {K : ℕ} (v : Bool) : Frag K (Unit ⊕ Bool) :=
  bindF (pushN 4 v) (fun _ => pureF (.inl ()))
noncomputable def bodyF {K : ℕ} (E1 E2 E3 : NE) : Frag K (Unit ⊕ Bool) :=
  bindF (popN 4) (fun o => match o with
    | none => bindF (testF E1) (fun l => if l then bindF (testF E2) (fun v => valF v) else downF false)
    | some v => bindF (popN 2) (fun o => match o with
      | none => pureF (.inr v)
      | some _ => bindF (popN 1) (fun b => bindF (testF E3) (fun q =>
          if v = q ∧ b = some false then downF true else valF v))))
def tB (E1 E2 E3 : NE) (M : ℕ) : ℕ := (2*M+8) + (((2*M+6)+((2*M+6)+(tT E3 M))) + (tT E1 M + (tT E2 M + ((2*M+6)+((2*M+8)+1)))))
theorem rn_down {K : ℕ} (hK : 4 ≤ K) (w x : List Bool) (b : Bool) (M : ℕ) (h : x.length + w.length ≤ M) :
    Rn (downF (K := K) b) ((2*M+6)+((2*M+6)+1)) (cf w x []) (.inl ()) (cf w (b::x) []) := by
  refine rn_bind ((rn_push (by omega) b _).mono (by simp [cf]; omega))
    (rn_bind (((rn_push (by omega) true _).mono ?_).to (cf_push w x [] b)) (rn_pure _ _))
  simp [cf]; omega
theorem rn_val {K : ℕ} (hK : 4 ≤ K) (w x : List Bool) (v : Bool) :
    Rn (valF (K := K) v) (6+1) (cf w x []) (.inl ()) (cf w x [v]) := by
  refine rn_bind (((rn_push (by omega) v _).mono (by simp [cf])).to ?_) (rn_pure _ _)
  rw [show cf w x [] 4 = [] by simp [cf], cf_4]
theorem body_down {K : ℕ} (E1 E2 E3 : NE) (hK : 4 + (rc E1 + rc E2 + rc E3) ≤ K) (w x : List Bool) (M : ℕ)
    (h : x.length + w.length ≤ M) (h0 : ¬ 0 < ev (x++w) E1 [x.length, w.length]) :
    Rn (bodyF (K := K) E1 E2 E3) (tB E1 E2 E3 M) (cf w x []) (.inl ()) (cf w (false::x) []) := by
  have a := rn_test (K := K) E1 _ _ _ M (cf_good w x M h) (by omega)
  rw [decide_eq_false h0] at a
  refine (rn_bind (rn_pop_nil (by omega) _ (by simp [cf])) (rn_bind a
    (T' := (2*M+6)+((2*M+6)+1)) ?_)).mono (by unfold tB; omega)
  exact rn_down (by omega) w x false M h
theorem body_leaf {K : ℕ} (E1 E2 E3 : NE) (hK : 4 + (rc E1 + rc E2 + rc E3) ≤ K) (w x : List Bool) (M : ℕ)
    (h : x.length + w.length ≤ M) (h0 : 0 < ev (x++w) E1 [x.length, w.length]) :
    Rn (bodyF (K := K) E1 E2 E3) (tB E1 E2 E3 M) (cf w x []) (.inl ())
      (cf w x [decide (0 < ev (x++w) E2 [x.length, w.length])]) := by
  have a := rn_test (K := K) E1 _ _ _ M (cf_good w x M h) (by omega)
  have b := rn_test (K := K) E2 _ _ _ M (cf_good w x M h) (by omega)
  rw [decide_eq_true h0] at a
  refine (rn_bind (rn_pop_nil (by omega) _ (by simp [cf])) (rn_bind a
    (T' := tT E2 M+(6+1)) ?_)).mono (by unfold tB; omega)
  exact rn_bind b (rn_val (by omega) w x _)
theorem body_up {K : ℕ} (E1 E2 E3 : NE) (hK : 4 + (rc E1 + rc E2 + rc E3) ≤ K) (w x : List Bool) (M : ℕ)
    (h : x.length + 1 + w.length ≤ M) (v b : Bool) :
    Rn (bodyF (K := K) E1 E2 E3) (tB E1 E2 E3 M) (cf w (b::x) [v]) (.inl ())
      (if v = decide (0 < ev (x++w) E3 [x.length, w.length]) ∧ b = false then cf w (true::x) [] else cf w x [v]) := by
  have a := rn_test (K := K) E3 _ _ _ M (cf_good w x M (by omega)) (by omega)
  have p1 := (rn_pop_cons (K := K) (r := 4) (by omega) (cf w (b::x) [v]) (b := v) (l := []) (by simp [cf])).to
    (cf_4 w (b::x) [v] [])
  have p2 := rn_pop_cons (K := K) (r := 2) (by omega) (cf w (b::x) []) (b := true) (l := rep x.length)
    (by simp [cf, List.replicate_succ])
  have p3 := (rn_pop_cons (K := K) (r := 1) (by omega) (Function.update (cf w (b::x) []) 2 (rep x.length))
    (b := b) (l := x++w) (by simp [cf])).to (cf_pop w x [] b)
  refine (rn_bind (p1.mono (T' := 8) (by simp [cf])) (rn_bind (p2.mono (T' := 2*M+6) (by simp [cf]; omega))
    (rn_bind (p3.mono (T' := 2*M+6) (by simp [cf]; omega)) (rn_bind a
    (T' := (2*M+6)+((2*M+6)+1)) ?_)))).mono (by unfold tB; omega)
  simp only [Option.some.injEq]
  split_ifs with hc
  · exact rn_down (by omega) w x true M (by omega)
  · exact (rn_val (by omega) w x v).mono (by omega)
theorem body_end {K : ℕ} (E1 E2 E3 : NE) (hK : 4 + (rc E1 + rc E2 + rc E3) ≤ K) (w : List Bool) (M : ℕ) (v : Bool) :
    Rn (bodyF (K := K) E1 E2 E3) (tB E1 E2 E3 M) (cf w [] [v]) (.inr v) (cf w [] []) := by
  have p1 := (rn_pop_cons (K := K) (r := 4) (by omega) (cf w [] [v]) (b := v) (l := []) (by simp [cf])).to
    (cf_4 w [] [v] [])
  refine (rn_bind (p1.mono (T' := 8) (by simp [cf])) (rn_bind (rn_pop_nil (K := K) (r := 2) (by omega) (cf w [] []) (by simp [cf]))
    (T' := 1) ?_)).mono (by unfold tB; omega)
  exact rn_pure _ _
def GoL {K : ℕ} (A : Frag K (Unit ⊕ Bool)) (B : ℕ) (S S' : St) : Prop :=
  ∀ m y S'', Runs (loopF A) B (fun k : Fin (K+1) => S' k.val) m y S'' →
    ∃ m', Runs (loopF A) B (fun k : Fin (K+1) => S k.val) m' y S''
theorem GoL.of_rn {K : ℕ} {A : Frag K (Unit ⊕ Bool)} {B : ℕ} {S S' : St} (h : Rn A B S (.inl ()) S') :
    GoL A B S S' := by
  intro m y S'' h2
  obtain ⟨n, -, h⟩ := h
  exact ⟨n+m, runs_loop_again h h2⟩
theorem GoL.trans {K : ℕ} {A : Frag K (Unit ⊕ Bool)} {B : ℕ} {S S' S2 : St} (h : GoL A B S S') (h2 : GoL A B S' S2) :
    GoL A B S S2 := by
  intro m y S'' h3
  obtain ⟨n, h4⟩ := h2 _ _ _ h3
  exact h _ _ _ h4
theorem go_qv {K : ℕ} (E1 E2 E3 : NE) (hK : 4 + (rc E1 + rc E2 + rc E3) ≤ K) (w : List Bool) (N M : ℕ)
    (hM : N + w.length ≤ M) (φ : List Bool → Prop) (Q : ℕ → Prop)
    (h1 : ∀ x : List Bool, 0 < ev (x++w) E1 [x.length, w.length] ↔ x.length = N)
    (h2 : ∀ x : List Bool, 0 < ev (x++w) E2 [x.length, w.length] ↔ φ x)
    (h3 : ∀ x : List Bool, 0 < ev (x++w) E3 [x.length, w.length] ↔ Q x.length) :
    ∀ k (x : List Bool), k + x.length = N → ∃ v : Bool, (v = true ↔ qv φ Q k x) ∧
      GoL (bodyF (K := K) E1 E2 E3) (tB E1 E2 E3 M) (cf w x []) (cf w x [v]) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    refine ⟨_, ?_, GoL.of_rn (body_leaf E1 E2 E3 hK w x M (by omega) ((h1 x).2 (by omega)))⟩
    rw [decide_eq_true_iff, h2]; rfl
  | succ k ih =>
    intro x hx
    obtain ⟨v0, e0, g0⟩ := ih (false::x) (by simp; omega)
    obtain ⟨v1, e1, g1⟩ := ih (true::x) (by simp; omega)
    have s0 := GoL.of_rn (body_down E1 E2 E3 hK w x M (by omega) (fun h => by have := (h1 x).1 h; omega))
    have s1 := GoL.of_rn (body_up E1 E2 E3 hK w x M (by omega) v0 false)
    have s2 := GoL.of_rn (body_up E1 E2 E3 hK w x M (by omega) v1 true)
    rw [if_neg (by simp)] at s2
    have hqb := h3 x
    rw [← decide_eq_true_iff (p := 0 < _)] at hqb
    generalize decide (0 < ev (x++w) E3 [x.length, w.length]) = qb at s1 hqb
    simp only [and_true] at s1
    by_cases hv : v0 = qb
    · rw [if_pos hv] at s1
      refine ⟨v1, ?_, s0.trans (g0.trans (s1.trans (g1.trans s2)))⟩
      rw [e1, qv_succ]
      by_cases hQ : Q x.length
      · rw [if_pos hQ, Bool.forall_bool]
        have : qv φ Q k (false::x) := e0.1 (hv.trans (hqb.2 hQ))
        exact ⟨fun h => ⟨this, h⟩, fun h => h.2⟩
      · rw [if_neg hQ, Bool.exists_bool]
        have : ¬ qv φ Q k (false::x) := fun h => hQ (hqb.1 (hv.symm.trans (e0.2 h)))
        exact ⟨fun h => Or.inr h, fun h => h.resolve_left this⟩
    · rw [if_neg hv] at s1
      refine ⟨v0, ?_, s0.trans (g0.trans s1)⟩
      rw [e0, qv_succ]
      by_cases hQ : Q x.length
      · rw [if_pos hQ, Bool.forall_bool]
        have : ¬ qv φ Q k (false::x) := fun h => hv ((e0.2 h).trans (hqb.2 hQ).symm)
        exact ⟨fun h => absurd h this, fun h => h.1⟩
      · rw [if_neg hQ, Bool.exists_bool]
        have : qv φ Q k (false::x) := e0.1 (by
          cases qb
          · simpa using hv
          · exact absurd (hqb.1 rfl) hQ)
        exact ⟨fun h => Or.inl h, fun _ => this⟩
theorem qbf_inPSPACE (L : Set (List Bool)) (N : ℕ → ℕ) (φ : ℕ → List Bool → Prop) (Q : ℕ → ℕ → Prop)
    (hN : RepN (fun _ env => N (env.getD 1 0))) (hNp : Pb N)
    (hφ : RepP (fun z env => φ (env.getD 1 0) z))
    (hQ : RepP (fun _ env => Q (env.getD 1 0) (env.getD 0 0)))
    (h : ∀ w, w ∈ L ↔ qv (fun x => φ w.length (x++w)) (Q w.length) (N w.length) []) : InPSPACE L := by
  obtain ⟨E1, h1⟩ := RepP.eq RepN.v0 hN
  obtain ⟨E2, h2⟩ := hφ
  obtain ⟨E3, h3⟩ := hQ
  let T : ℕ → ℕ := fun n => ((n+1)*(2*0+4*n+16) + tb .len n) + tB E1 E2 E3 (N n + n)
  have hT : Pb T := by
    have c := Pb.const
    have i := Pb.id
    have m := hNp.add i
    have m2 := (c 2).mul m
    have t := fun E => (pb_tT E).comp m
    exact (((i.add (c 1)).mul (((c (2*0)).add ((c 4).mul i)).add (c 16))).add (pb_tb .len)).add
      ((m2.add (c 8)).add (((m2.add (c 6)).add ((m2.add (c 6)).add (t E3))).add
        ((t E1).add ((t E2).add ((m2.add (c 6)).add ((m2.add (c 8)).add (c 1)))))))
  obtain ⟨C, d, hC⟩ := hT
  let K := 4 + (rc E1 + rc E2 + rc E3)
  refine dec_wrap (K := K) L (bindF (moveF 0 1) (fun _ => bindF (comp .len [] 3) (fun _ =>
    loopF (bodyF E1 E2 E3)))) (C+1) d (by omega) (fun w => ?_)
  have hTw : T w.length ≤ polynomial (C+1) d w.length :=
    (hC _).trans (Nat.mul_le_mul (by omega) le_rfl)
  have hK2 : 5 ≤ K := by
    have : 1 ≤ rc E1 := by cases E1 <;> simp [rc]
    omega
  have a0 : Rn (moveF (K := K) 0 1) ((w.length+1)*(2*0+4*w.length+16))
      (Function.update (fun _ => []) 0 w.reverse) () (Function.update (fun _ => []) 1 w) := by
    refine (rn_move (by omega) (by omega) (by omega) _ w.length 0 (by simp) (by simp)).to ?_
    simp
  have hG : Good w [] [] 3 (Function.update (fun _ => []) 1 w) w.length :=
    ⟨rfl, fun i hi => by simp at hi, by omega, by simp, le_rfl, fun j hj => by
      simp [Function.update_of_ne (show j ≠ 1 by omega)]⟩
  have a1 : Rn (comp (K := K) .len [] 3) (tb .len w.length) (Function.update (fun _ => []) 1 w) () (cf w [] []) := by
    refine (comp_ok (K := K) w .len [] [] 3 _ _ hG (by simp [rc]; omega)).2.to ?_
    funext j
    by_cases h3 : j = 3
    · subst h3; simp [cf, ev]
    · by_cases h1 : j = 1
      · subst h1; simp [cf]
      · by_cases h2 : j = 2
        · subst h2; simp [cf]
        · simp [cf, h1, h2, h3]
  obtain ⟨n, hn, hr⟩ := rn_bind (C := fun _ => comp (K := K) .len [] 3) a0 a1
  obtain ⟨v, hv, hgo⟩ := go_qv (K := K) E1 E2 E3 le_rfl w (N w.length) (N w.length + w.length) le_rfl
    (fun x => φ w.length (x++w)) (Q w.length) (fun x => by rw [h1]; simp) (fun x => by rw [h2]; simp)
    (fun x => by rw [h3]; simp) (N w.length) [] (by simp)
  obtain ⟨n2, -, hr2⟩ := body_end (K := K) E1 E2 E3 le_rfl w (N w.length + w.length) v
  obtain ⟨m, hm⟩ := hgo _ _ _ (runs_loop_out hr2)
  have hs0 : (S0 (K := K) w) = fun k => Function.update (fun _ => []) 0 w.reverse k.val := by
    have := up_fin (K := K) (r := 0) (by omega) (fun _ => []) w.reverse
    rw [this]; rfl
  obtain ⟨n0, hn0, r0⟩ := a0
  obtain ⟨n1, hn1, r1⟩ := a1
  refine ⟨n0+(n1+m), v, (fun k => cf w [] [] k.val), ?_, hv.trans (h w).symm⟩
  rw [hs0]
  exact runs_bind (runs_mono (le_trans (by simp only [T]; omega) hTw) r0)
    (runs_bind (runs_mono (le_trans (by simp only [T]; omega) hTw) r1)
      (runs_mono (le_trans (by simp only [T]; omega) hTw) hm))
def RT {X : Type} (r : X → X → Prop) : ℕ → X → X → Prop
  | 0, a, b => r a b
  | k+1, a, b => ∃ m, RT r k a m ∧ RT r k m b
def It {X : Type} (r : X → X → Prop) : ℕ → X → X → Prop
  | 0, a, b => a = b
  | k+1, a, b => ∃ m, It r k a m ∧ r m b
theorem It_add {X : Type} (r : X → X → Prop) (i j : ℕ) (a b : X) :
    It r (i+j) a b ↔ ∃ m, It r i a m ∧ It r j m b := by
  induction j generalizing b with
  | zero => exact ⟨fun h => ⟨b, h, rfl⟩, fun ⟨m, h, e⟩ => by have e' : m = b := e; rw [← e']; exact h⟩
  | succ j ih =>
    constructor
    · rintro ⟨m, h, h2⟩
      obtain ⟨m', h3, h4⟩ := (ih m).1 h
      exact ⟨m', h3, m, h4, h2⟩
    · rintro ⟨m', h3, m, h4, h2⟩
      exact ⟨m, (ih m).2 ⟨m', h3, h4⟩, h2⟩
theorem RT_It {X : Type} (r : X → X → Prop) (k : ℕ) (a b : X) : RT r k a b ↔ It r (2^k) a b := by
  induction k generalizing a b with
  | zero =>
    constructor
    · intro h; exact ⟨a, rfl, h⟩
    · rintro ⟨m, h, h2⟩
      have h' : a = m := h
      rw [h']; exact h2
  | succ k ih =>
    rw [pow_succ, mul_two, It_add]
    exact exists_congr fun m => and_congr (ih _ _) (ih _ _)
theorem It_mono {X : Type} (r : X → X → Prop) (hr : ∀ a, r a a) (i j : ℕ) (h : i ≤ j) (a b : X) (hi : It r i a b) :
    It r j a b := by
  induction j, h using Nat.le_induction with
  | base => exact hi
  | succ j _ ih => exact ⟨b, ih, hr b⟩
open Classical in
theorem It_card {X : Type} [Fintype X] (r : X → X → Prop) (hr : ∀ a, r a a) (a : X) (j : ℕ) (b : X)
    (hj : It r j a b) : It r (Fintype.card X) a b := by
  let D : ℕ → Finset X := fun i => Finset.univ.filter (fun b => It r i a b)
  have hD : ∀ i b, b ∈ D i ↔ It r i a b := fun i b => by simp [D]
  have key : ∀ i, i + 1 ≤ (D i).card ∨ ∀ j, i ≤ j → D j = D i := by
    intro i
    induction i with
    | zero => exact Or.inl (Finset.card_pos.2 ⟨a, (hD _ _).2 rfl⟩)
    | succ i ih =>
      rcases ih with ih | ih
      · have hsub : D i ⊆ D (i+1) := fun x hx => (hD _ _).2 (It_mono r hr i (i+1) (by omega) a x ((hD _ _).1 hx))
        by_cases he : D (i+1) = D i
        · right
          intro j hj
          induction j, hj using Nat.le_induction with
          | base => rfl
          | succ j _ ih2 =>
            ext x
            rw [hD, hD]
            constructor
            · rintro ⟨m, h1, h2⟩
              have : m ∈ D i := by rw [← he, ← ih2]; exact (hD _ _).2 h1
              exact ⟨m, (hD _ _).1 this, h2⟩
            · rintro ⟨m, h1, h2⟩
              have : m ∈ D j := by rw [ih2, he]; exact (hD _ _).2 h1
              exact ⟨m, (hD _ _).1 this, h2⟩
        · left
          have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun h => he h.symm⟩)
          omega
      · right
        intro j hj
        rw [ih j (by omega), ih (i+1) (by omega)]
  rcases key (Fintype.card X) with h | h
  · have := Finset.card_le_univ (D (Fintype.card X)); omega
  · rcases le_total j (Fintype.card X) with h2 | h2
    · exact It_mono r hr _ _ h2 a b hj
    · rw [← hD, ← h j h2, hD]; exact hj
theorem RT_iff {X : Type} [Fintype X] (r : X → X → Prop) (hr : ∀ a, r a a) (k : ℕ) (hk : Fintype.card X ≤ 2^k) (a b : X) :
    RT r k a b ↔ Relation.ReflTransGen r a b := by
  rw [RT_It]
  constructor
  · generalize 2^k = i
    intro h
    induction i generalizing b with
    | zero => have h' : a = b := h; rw [h']
    | succ i ih => obtain ⟨m, h1, h2⟩ := h; exact (ih m h1).tail h2
  · intro h
    have : ∃ j, It r j a b := by
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ h2 ih => obtain ⟨j, hj⟩ := ih; exact ⟨j+1, _, hj, h2⟩
    obtain ⟨j, hj⟩ := this
    exact It_mono r hr _ _ hk a b (It_card r hr a j b hj)
theorem qv_ex (φ : List Bool → Prop) (Q : ℕ → Prop) (k j : ℕ) (x : List Bool) (hQ : ∀ i < j, ¬ Q (x.length + i)) :
    qv φ Q (k+j) x ↔ ∃ m : List Bool, m.length = j ∧ qv φ Q k (m++x) := by
  induction j generalizing x with
  | zero => exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨m, h1, h2⟩ => by rw [List.length_eq_zero_iff.1 h1] at h2; exact h2⟩
  | succ j ih =>
    rw [← add_assoc, qv_succ, if_neg (by simpa using hQ 0 (by omega))]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨m, h1, h2⟩ := (ih (b::x) (fun i hi => by
        have := hQ (i+1) (by omega)
        rwa [List.length_cons, show x.length + 1 + i = x.length + (i+1) by omega])).1 hb
      exact ⟨m++[b], by simp [h1], by simpa using h2⟩
    · rintro ⟨m, h1, h2⟩
      have hm : m ≠ [] := by rintro rfl; simp at h1
      refine ⟨m.getLast hm, (ih _ (fun i hi => by
        have := hQ (i+1) (by omega)
        rwa [List.length_cons, show x.length + 1 + i = x.length + (i+1) by omega])).2 ⟨m.dropLast, by simp [h1], ?_⟩⟩
      have : m.dropLast ++ m.getLast hm :: x = m ++ x := by
        conv_rhs => rw [← List.dropLast_append_getLast hm]
        simp
      rw [this]; exact h2
def sel (s : ℕ) (β : Bool) (t : ℕ) (z : List Bool) (p : ℕ) : Prop :=
  ∃ j < t, z[j*(s+1)]? = some β ∧ (∀ j' < j, ¬ z[j'*(s+1)]? = some β) ∧ z[j*(s+1)+1+p]? = some β
theorem sel_idx (c : Bool) (m x : List Bool) (j q : ℕ) :
    (c::(m++x))[(j+1)*(m.length+1)+q]? = x[j*(m.length+1)+q]? := by
  rw [show (j+1)*(m.length+1)+q = (m.length + (j*(m.length+1)+q)) + 1 by ring, List.getElem?_cons_succ,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
theorem sel_cons (β c : Bool) (m x : List Bool) (t p : ℕ) (hp : p < m.length) :
    sel m.length β (t+1) (c::(m++x)) p ↔ if c = β then m[p]? = some β else sel m.length β t x p := by
  have i0 : (c::(m++x))[0*(m.length+1)]? = some c := by simp
  have i1 : (c::(m++x))[0*(m.length+1)+1+p]? = m[p]? := by
    rw [show 0*(m.length+1)+1+p = p+1 by ring, List.getElem?_cons_succ, List.getElem?_append_left hp]
  have i2 : ∀ j, (c::(m++x))[(j+1)*(m.length+1)]? = x[j*(m.length+1)]? := fun j => sel_idx c m x j 0
  have i3 : ∀ j, (c::(m++x))[(j+1)*(m.length+1)+1+p]? = x[j*(m.length+1)+1+p]? := fun j => by
    rw [add_assoc, sel_idx, add_assoc]
  unfold sel
  split_ifs with hc
  · constructor
    · rintro ⟨j, hj, h1, h2, h3⟩
      rcases j with _ | j
      · rw [i1] at h3; exact h3
      · exact absurd (by rw [i0, hc]) (h2 0 (by omega))
    · intro h
      exact ⟨0, by omega, by rw [i0, hc], fun j' hj' => absurd hj' (by omega), by rw [i1]; exact h⟩
  · constructor
    · rintro ⟨j, hj, h1, h2, h3⟩
      rcases j with _ | j
      · rw [i0] at h1; exact absurd (Option.some.inj h1) hc
      · rw [i2] at h1; rw [i3] at h3
        exact ⟨j, by omega, h1, fun j' hj' => by have := h2 (j'+1) (by omega); rwa [i2] at this, h3⟩
    · rintro ⟨j, hj, h1, h2, h3⟩
      refine ⟨j+1, by omega, by rw [i2]; exact h1, fun j' hj' => ?_, by rw [i3]; exact h3⟩
      rcases j' with _ | j'
      · rw [i0]; exact fun h => hc (Option.some.inj h)
      · rw [i2]; exact h2 j' (by omega)
open Classical in
noncomputable def stA (s t : ℕ) (x : List Bool) : Fin s → Bool := fun p => decide (sel s true t x p.val)
open Classical in
noncomputable def stB (s t : ℕ) (x : List Bool) : Fin s → Bool := fun p => ! decide (sel s false t x p.val)
theorem stA_iff (s t : ℕ) (x : List Bool) (p : Fin s) : stA s t x p = true ↔ sel s true t x p.val := by
  unfold stA; simp
theorem stB_iff (s t : ℕ) (x : List Bool) (p : Fin s) : stB s t x p = true ↔ ¬ sel s false t x p.val := by
  unfold stB; simp
theorem stA_true (m x : List Bool) (t : ℕ) : stA m.length (t+1) (true::(m++x)) = fun p => m[p.val] := by
  funext p
  rw [Bool.eq_iff_iff, stA_iff, sel_cons _ _ _ _ _ _ p.isLt, if_pos rfl]
  simp
theorem stA_false (m x : List Bool) (t : ℕ) : stA m.length (t+1) (false::(m++x)) = stA m.length t x := by
  funext p
  rw [Bool.eq_iff_iff, stA_iff, stA_iff, sel_cons _ _ _ _ _ _ p.isLt, if_neg (by simp)]
theorem stB_false (m x : List Bool) (t : ℕ) : stB m.length (t+1) (false::(m++x)) = fun p => m[p.val] := by
  funext p
  rw [Bool.eq_iff_iff, stB_iff, sel_cons _ _ _ _ _ _ p.isLt, if_pos rfl]
  simp
theorem stB_true (m x : List Bool) (t : ℕ) : stB m.length (t+1) (true::(m++x)) = stB m.length t x := by
  funext p
  rw [Bool.eq_iff_iff, stB_iff, stB_iff, sel_cons _ _ _ _ _ _ p.isLt, if_neg (by simp)]
theorem mmod (t s i : ℕ) (h : i < s) : (t*s+i) % s = i := by
  rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]
theorem qv_savitch (s T : ℕ) (r : (Fin s → Bool) → (Fin s → Bool) → Prop) (φ : List Bool → Prop)
    (hφ : ∀ x : List Bool, x.length = T*(s+1) → (φ x ↔ r (stA s T x) (stB s T x))) :
    ∀ k t (x : List Bool), k + t = T → x.length = t*(s+1) →
      (qv φ (fun i => i % (s+1) = s) (k*(s+1)) x ↔ RT r k (stA s t x) (stB s t x)) := by
  intro k
  induction k with
  | zero =>
    intro t x hk hx
    have : t = T := by omega
    subst this
    rw [Nat.zero_mul]; exact hφ x hx
  | succ k ih =>
    intro t x hk hx
    have hmod : ∀ i < s, ¬ (x.length + i) % (s+1) = s := by
      intro i hi
      rw [hx, mmod _ _ _ (by omega)]
      omega
    rw [show (k+1)*(s+1) = (k*(s+1)+1)+s by ring, qv_ex _ _ _ _ _ hmod]
    have step : ∀ m : List Bool, m.length = s → (qv φ (fun i => i % (s+1) = s) (k*(s+1)+1) (m++x) ↔
        RT r k (stA s t x) (fun p => m[p.val]?.getD false) ∧ RT r k (fun p => m[p.val]?.getD false) (stB s t x)) := by
      intro m hm
      rw [qv_succ, if_pos (by rw [List.length_append, hm, hx, add_comm, mmod _ _ _ (by omega)])]
      rw [Bool.forall_bool, ih (t+1) _ (by omega) (by simp [hm, hx]; ring), ih (t+1) _ (by omega) (by simp [hm, hx]; ring)]
      subst hm
      have e : (fun p : Fin m.length => m[p.val]?.getD false) = fun p => m[p.val] := by funext p; simp
      rw [stA_true, stA_false, stB_true, stB_false, e]
    constructor
    · rintro ⟨m, hm, h⟩
      exact ⟨_, (step m hm).1 h⟩
    · rintro ⟨f, h⟩
      refine ⟨List.ofFn f, by simp, (step _ (by simp)).2 ?_⟩
      have e : (fun p : Fin s => (List.ofFn f)[p.val]?.getD false) = f := by funext p; simp
      rw [e]; exact h
theorem st_zero (s : ℕ) : stA s 0 [] = (fun _ => false) ∧ stB s 0 [] = (fun _ => true) := by
  constructor
  · funext p; simp [stA, sel]
  · funext p; simp [stB, sel]
theorem RepP.ex {f : LN} {p : List Bool → List ℕ → ℕ → Prop} (hf : RepN f)
    (hp : RepP (fun z env => p z env.tail (env.getD 0 0))) : RepP (fun z env => ∃ i < f z env, p z env i) := by
  obtain ⟨a, ha⟩ := hf; obtain ⟨b, hb⟩ := hp
  refine ⟨.sum a b, fun w env => ?_⟩
  simp only [ev, ha, Finset.sum_pos_iff, Finset.mem_range]
  exact exists_congr fun i => and_congr Iff.rfl (hb w (i::env))
theorem RepP.all {f : LN} {p : List Bool → List ℕ → ℕ → Prop} (hf : RepN f)
    (hp : RepP (fun z env => p z env.tail (env.getD 0 0))) : RepP (fun z env => ∀ i < f z env, p z env i) := by
  obtain ⟨e, he⟩ := (RepP.ex (p := fun z env i => ¬ p z env i) hf hp.not).not
  refine ⟨e, fun z env => (he z env).trans ?_⟩
  beta_reduce
  push Not
  rfl
open Classical in
noncomputable def sumP (n : ℕ) (p : ℕ → Prop) (g : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, if p i then g i else 0
abbrev RW (W : List Bool → ℕ → ℕ) : Prop := ∀ {u}, RepN u → RepN (fun z env => W z (u z env))
abbrev RA (a : List Bool → ℕ → Prop) : Prop := ∀ {u}, RepN u → RepP (fun z env => a z (u z env))
open Classical in
theorem RepN.cnt {f : LN} {p : List Bool → List ℕ → ℕ → Prop} {g : List Bool → List ℕ → ℕ → ℕ} (hf : RepN f)
    (hp : RepP (fun z env => p z env.tail (env.getD 0 0))) (hg : RepN (fun z env => g z env.tail (env.getD 0 0))) :
    RepN (fun z env => sumP (f z env) (p z env) (g z env)) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := RepN.ite hp hg (RepN.const 0)
  refine ⟨.sum a b, fun w env => ?_⟩
  simp only [ev, ha]
  exact Finset.sum_congr rfl fun i _ => hb w (i::env)
theorem sumP_card (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    sumP n p (fun _ => 1) = (Finset.univ.filter (fun u : Fin n => p u.val)).card := by
  rw [Finset.card_filter]
  unfold sumP
  rw [← Fin.sum_univ_eq_sum_range (fun i => @ite _ (p i) (Classical.propDecidable _) 1 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p i.val <;> simp [h]
theorem RepN.var (k : ℕ) : RepN (fun _ env => env.getD k 0) := ⟨.var k, fun _ _ => rfl⟩
theorem RepN.v1 : RepN (fun _ env => env.tail.getD 0 0) := ⟨.var 1, fun _ env => by cases env <;> rfl⟩
theorem RepN.v2 : RepN (fun _ env => env.tail.tail.getD 0 0) :=
  ⟨.var 2, fun _ env => by rcases env with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl⟩
theorem RepN.v3 : RepN (fun _ env => env.tail.tail.tail.getD 0 0) :=
  ⟨.var 3, fun _ env => by rcases env with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> rfl⟩
def StpP (σ : ℕ) (I A : (ℕ → Prop) → Prop) (Mv : (ℕ → Prop) → (ℕ → Prop) → Prop) (a b : ℕ → Prop) : Prop :=
  (∀ p < σ, (a p → b p) ∧ (b p → a p)) ∨
  (((¬ a 0 ∧ ¬ a 1) ∧ ((¬ b 0 ∧ b 1) ∧ I (fun p => b (p+2)))) ∨
  (((¬ a 0 ∧ a 1) ∧ (b 0 ∧ A (fun p => a (p+2)))) ∨
  ((¬ a 0 ∧ a 1) ∧ ((¬ b 0 ∧ b 1) ∧ Mv (fun p => a (p+2)) (fun p => b (p+2))))))
def xt {s : ℕ} (a : Fin s → Bool) (p : ℕ) : Prop := ∃ h : p < s, a ⟨p, h⟩ = true
theorem xt_ext {s : ℕ} {a b : Fin s → Bool} (h : ∀ p < s, (xt a p → xt b p) ∧ (xt b p → xt a p)) : a = b := by
  funext p
  rw [Bool.eq_iff_iff]
  have := h p.val p.isLt
  exact ⟨fun h1 => (this.1 ⟨p.isLt, h1⟩).2, fun h1 => (this.2 ⟨p.isLt, h1⟩).2⟩
def tl {s : ℕ} (a : Fin (s+2) → Bool) : Fin s → Bool := fun p => a ⟨p.val+2, by omega⟩
def mk1 {s : ℕ} (a : Fin s → Bool) : Fin (s+2) → Bool := fun p =>
  if h : 2 ≤ p.val then a ⟨p.val-2, by omega⟩ else decide (p.val = 1)
theorem xt_tl {s : ℕ} (a : Fin (s+2) → Bool) : (fun p => xt a (p+2)) = xt (tl a) := by
  funext p; apply propext
  constructor
  · rintro ⟨h, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h, h2⟩; exact ⟨by omega, h2⟩
theorem xt_mk1 {s : ℕ} (a : Fin s → Bool) : (fun p => xt (mk1 a) (p+2)) = xt a ∧ ¬ xt (mk1 a) 0 ∧ xt (mk1 a) 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [xt_tl]; congr 1
  · rintro ⟨h, h2⟩; simp [mk1] at h2
  · exact ⟨by omega, by simp [mk1]⟩
theorem tag_reach {s : ℕ} (I A : (ℕ → Prop) → Prop) (Mv : (ℕ → Prop) → (ℕ → Prop) → Prop) :
    Relation.ReflTransGen (fun a b : Fin (s+2) → Bool => StpP (s+2) I A Mv (xt a) (xt b)) (fun _ => false) (fun _ => true) ↔
    ∃ s0 s1 : Fin s → Bool, I (xt s0) ∧ Relation.ReflTransGen (fun a b => Mv (xt a) (xt b)) s0 s1 ∧ A (xt s1) := by
  constructor
  · intro h
    have key : ∀ c : Fin (s+2) → Bool,
        Relation.ReflTransGen (fun a b : Fin (s+2) → Bool => StpP (s+2) I A Mv (xt a) (xt b)) (fun _ => false) c →
        (¬ xt c 0 ∧ ¬ xt c 1) ∨ (¬ xt c 0 ∧ xt c 1 ∧ ∃ s0, I (xt s0) ∧
          Relation.ReflTransGen (fun a b : Fin s → Bool => Mv (xt a) (xt b)) s0 (tl c)) ∨
        (xt c 0 ∧ ∃ s0 s1 : Fin s → Bool, I (xt s0) ∧ Relation.ReflTransGen (fun a b => Mv (xt a) (xt b)) s0 s1 ∧ A (xt s1)) := by
      intro c hc
      induction hc with
      | refl => left; constructor <;> rintro ⟨h, h2⟩ <;> simp at h2
      | @tail b c _ h2 ih =>
        unfold StpP at h2
        simp only [xt_tl] at h2
        rcases h2 with h2 | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
        · rw [← xt_ext h2]; exact ih
        · right; left; exact ⟨h2.1, h2.2, _, h3, .refl⟩
        · right; right
          rcases ih with ih | ⟨_, _, s0, i1, i2⟩ | ih
          · exact absurd h1.2 ih.2
          · exact ⟨h2, s0, _, i1, i2, h3⟩
          · exact absurd ih.1 h1.1
        · rcases ih with ih | ⟨_, _, s0, i1, i2⟩ | ih
          · exact absurd h1.2 ih.2
          · right; left; exact ⟨h2.1, h2.2, s0, i1, i2.tail h3⟩
          · exact absurd ih.1 h1.1
    rcases key _ h with h | h | h
    · exact absurd ⟨by omega, rfl⟩ h.1
    · exact absurd ⟨by omega, rfl⟩ h.1
    · exact h.2
  · rintro ⟨s0, s1, h1, h2, h3⟩
    have a1 : StpP (s+2) I A Mv (xt (fun _ : Fin (s+2) => false)) (xt (mk1 s0)) := by
      obtain ⟨e, e0, e1⟩ := xt_mk1 s0
      right; left
      refine ⟨⟨?_, ?_⟩, ⟨e0, e1⟩, by rw [e]; exact h1⟩ <;> rintro ⟨h, h2⟩ <;> simp at h2
    have a3 : StpP (s+2) I A Mv (xt (mk1 s1)) (xt (fun _ : Fin (s+2) => true)) := by
      obtain ⟨e, e0, e1⟩ := xt_mk1 s1
      right; right; left
      exact ⟨⟨e0, e1⟩, ⟨by omega, rfl⟩, by rw [e]; exact h3⟩
    refine Relation.ReflTransGen.tail (b := mk1 s1) (Relation.ReflTransGen.head (b := mk1 s0) a1 ?_) a3
    clear a1 a3 h3
    induction h2 with
    | refl => exact .refl
    | @tail b c _ hs ih =>
      refine ih.tail ?_
      obtain ⟨e, e0, e1⟩ := xt_mk1 b
      obtain ⟨e', e0', e1'⟩ := xt_mk1 c
      right; right; right
      exact ⟨⟨e0, e1⟩, ⟨e0', e1'⟩, by rw [e, e']; exact hs⟩
theorem sel_append (s : ℕ) (β : Bool) (t : ℕ) (x w : List Bool) (hx : x.length = t*(s+1)) (p : ℕ) (hp : p < s) :
    sel s β t (x++w) p ↔ sel s β t x p := by
  have hj : ∀ j < t, j*(s+1)+1+p < x.length := by
    intro j hj
    have := Nat.mul_le_mul_right (s+1) (show j+1 ≤ t by omega)
    rw [Nat.add_mul] at this
    omega
  unfold sel
  refine exists_congr fun j => and_congr_right fun h1 => ?_
  have := hj j h1
  rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
  refine and_congr_right fun _ => and_congr_left fun _ => ?_
  refine forall_congr' fun j' => forall_congr' fun h2 => ?_
  have := hj j' (by omega)
  rw [List.getElem?_append_left (by omega)]
def nN (s0 : ℕ → ℕ) (n : ℕ) : ℕ := (s0 n + 2)*(s0 n + 2+1)
noncomputable def nz (s0 : ℕ → ℕ) (z : List Bool) : ℕ :=
  sumP (z.length+1) (fun m => nN s0 m + m = z.length) (fun m => m)
theorem nz_eq (s0 : ℕ → ℕ) (hm : Monotone s0) (z : List Bool) (n : ℕ) (h : z.length = nN s0 n + n) : nz s0 z = n := by
  have inj : ∀ m, nN s0 m + m = z.length ↔ m = n := by
    have mono : ∀ a b, a < b → nN s0 a + a < nN s0 b + b := by
      intro a b hab
      have := hm hab.le
      have : nN s0 a ≤ nN s0 b := Nat.mul_le_mul (by omega) (by omega)
      omega
    intro m
    constructor
    · intro h2
      rcases lt_trichotomy m n with h3 | h3 | h3
      · have := mono _ _ h3; omega
      · exact h3
      · have := mono _ _ h3; omega
    · rintro rfl; omega
  unfold nz sumP
  simp only [inj]
  rw [Finset.sum_ite_eq' (Finset.range (z.length+1)) n (fun m => m), if_pos (by simp; omega)]
theorem pspace_of_reach (L : Set (List Bool)) (s0 : ℕ → ℕ) (hm : Monotone s0) (hp : Pb s0)
    (hs : ∀ {u}, RepN u → RepN (fun z env => s0 (u z env)))
    (I A : ℕ → (ℕ → ℕ) → (ℕ → Prop) → Prop) (Mv : ℕ → (ℕ → ℕ) → (ℕ → Prop) → (ℕ → Prop) → Prop)
    (hI : ∀ {l : List Bool → ℕ} {W : List Bool → ℕ → ℕ} {a : List Bool → ℕ → Prop}, RepN (fun z _ => l z) →
      RW W → RA a →
      RepP (fun z _ => I (l z) (W z) (a z)))
    (hA : ∀ {l : List Bool → ℕ} {W : List Bool → ℕ → ℕ} {a : List Bool → ℕ → Prop}, RepN (fun z _ => l z) →
      RW W → RA a →
      RepP (fun z _ => A (l z) (W z) (a z)))
    (hM : ∀ {l : List Bool → ℕ} {W : List Bool → ℕ → ℕ} {a b : List Bool → ℕ → Prop}, RepN (fun z _ => l z) →
      RW W → RA a →
      RA b → RepP (fun z _ => Mv (l z) (W z) (a z) (b z)))
    (h : ∀ w, w ∈ L ↔ ∃ a b : Fin (s0 w.length) → Bool, I w.length (fun i => bitv w[i]?) (xt a) ∧
      Relation.ReflTransGen (fun a b => Mv w.length (fun i => bitv w[i]?) (xt a) (xt b)) a b ∧
      A w.length (fun i => bitv w[i]?) (xt b)) : InPSPACE L := by
  have hNr : ∀ {u}, RepN u → RepN (fun z env => nN s0 (u z env)) := fun hu =>
    ((hs hu).add (RepN.const 2)).mul (((hs hu).add (RepN.const 2)).add (RepN.const 1))
  have hnz : RepN (fun z _ => nz s0 z) := RepN.cnt (p := fun z _ m => nN s0 m + m = z.length) (g := fun _ _ m => m) (RepN.len.add (RepN.const 1))
    (RepP.eq ((hNr RepN.v0).add RepN.v0) RepN.len) RepN.v0
  have hσ := (hs hnz).add (RepN.const 2)
  have hσ1 := hσ.add (RepN.const 1)
  let W : List Bool → ℕ → ℕ := fun z i => bitv z[nN s0 (nz s0 z) + i]?
  let S : Bool → List Bool → ℕ → Prop := fun β z p => sel (s0 (nz s0 z) + 2) β (s0 (nz s0 z) + 2) z p
  have hW : ∀ {u}, RepN u → RepN (fun z env => W z (u z env)) := fun hu => RepN.bit ((hNr hnz).add hu)
  have bitP : ∀ (β : Bool) {u}, RepN u → RepP (fun z env => z[u z env]? = some β) := by
    intro β u hu
    obtain ⟨e, he⟩ := RepP.eq (RepN.bit hu) (RepN.const (bitv (some β)))
    refine ⟨e, fun z env => (he z env).trans ?_⟩
    beta_reduce
    rcases z[u z env]? with _ | _ | _ <;> cases β <;> simp [bitv]
  have hS : ∀ (β : Bool) {u}, RepN u → RepP (fun z env => S β z (u z env)) := by
    intro β u hu
    have hu' : RepN (fun z env => u z env.tail) := by
      obtain ⟨e, he⟩ := hu
      exact ⟨lift 0 e, fun z env => by rw [ev_lift, he, List.eraseIdx_zero]⟩
    have jj := RepN.v0.mul hσ1
    exact RepP.ex (p := fun z env j => z[j*(s0 (nz s0 z) + 2+1)]? = some β ∧
      (∀ j' < j, ¬ z[j'*(s0 (nz s0 z) + 2+1)]? = some β) ∧ z[j*(s0 (nz s0 z) + 2+1)+1+u z env]? = some β) hσ
      ((bitP β jj).and ((RepP.all (p := fun z env j' => ¬ z[j'*(s0 (nz s0 z) + 2+1)]? = some β) RepN.v0 (bitP β jj).not).and
        (bitP β ((jj.add (RepN.const 1)).add hu'))))
  let a : List Bool → ℕ → Prop := fun z p => p < s0 (nz s0 z) + 2 ∧ S true z p
  let b : List Bool → ℕ → Prop := fun z p => p < s0 (nz s0 z) + 2 ∧ ¬ S false z p
  have ha : ∀ {u}, RepN u → RepP (fun z env => a z (u z env)) := fun hu => (RepP.lt hu hσ).and (hS true hu)
  have hb : ∀ {u}, RepN u → RepP (fun z env => b z (u z env)) := fun hu => (RepP.lt hu hσ).and (hS false hu).not
  have c := RepN.const
  have hφ : RepP (fun z _ => StpP (s0 (nz s0 z) + 2) (I (nz s0 z) (W z)) (A (nz s0 z) (W z)) (Mv (nz s0 z) (W z)) (a z) (b z)) := by
    have ha2 : ∀ {u}, RepN u → RepP (fun z env => a z (u z env + 2)) := fun hu => ha (hu.add (c 2))
    have hb2 : ∀ {u}, RepN u → RepP (fun z env => b z (u z env + 2)) := fun hu => hb (hu.add (c 2))
    exact (RepP.all (p := fun z _ p => (a z p → b z p) ∧ (b z p → a z p)) hσ
        (((ha RepN.v0).imp (hb RepN.v0)).and ((hb RepN.v0).imp (ha RepN.v0)))).or
      ((((ha (c 0)).not.and (ha (c 1)).not).and (((hb (c 0)).not.and (hb (c 1))).and (hI (a := fun z p => b z (p+2)) hnz hW hb2))).or
      ((((ha (c 0)).not.and (ha (c 1))).and ((hb (c 0)).and (hA (a := fun z p => a z (p+2)) hnz hW ha2))).or
      (((ha (c 0)).not.and (ha (c 1))).and (((hb (c 0)).not.and (hb (c 1))).and
        (hM (a := fun z p => a z (p+2)) (b := fun z p => b z (p+2)) hnz hW ha2 hb2)))))
  refine qbf_inPSPACE L (nN s0) (fun _ z => StpP (s0 (nz s0 z) + 2) (I (nz s0 z) (W z)) (A (nz s0 z) (W z))
    (Mv (nz s0 z) (W z)) (a z) (b z)) (fun n i => i % (s0 n + 2 + 1) = s0 n + 2) (hNr (RepN.var 1))
    ((hp.add (Pb.const 2)).mul ((hp.add (Pb.const 2)).add (Pb.const 1))) hφ
    (RepP.eq (RepN.v0.mod (((hs (RepN.var 1)).add (c 2)).add (c 1)) (fun _ _ => Nat.succ_pos _)) ((hs (RepN.var 1)).add (c 2)))
    (fun w => ?_)
  rw [h w, ← tag_reach]
  set s := s0 w.length + 2 with hsd
  let r : (Fin s → Bool) → (Fin s → Bool) → Prop := fun a b =>
    StpP s (I w.length (fun i => bitv w[i]?)) (A w.length (fun i => bitv w[i]?)) (Mv w.length (fun i => bitv w[i]?)) (xt a) (xt b)
  have hr : ∀ a, r a a := fun a => Or.inl fun p _ => ⟨id, id⟩
  have main := qv_savitch s s r (fun x => StpP (s0 (nz s0 (x++w)) + 2) (I (nz s0 (x++w)) (W (x++w))) (A (nz s0 (x++w)) (W (x++w)))
    (Mv (nz s0 (x++w)) (W (x++w))) (a (x++w)) (b (x++w))) (fun x hx => by
      have hl : x.length = nN s0 w.length := hx
      have e1 : nz s0 (x++w) = w.length := nz_eq s0 hm _ _ (by rw [List.length_append, hl])
      have e2 : W (x++w) = fun i => bitv w[i]? := by
        funext i
        simp only [W]
        rw [e1, ← hl, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      have e3 : a (x++w) = xt (stA s s x) := by
        funext p; apply propext
        simp only [a, S]
        rw [e1]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, (stA_iff _ _ _ _).2 ((sel_append s true s x w hx p h1).1 h2)⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, (sel_append s true s x w hx p h1).2 ((stA_iff _ _ _ _).1 h2)⟩
      have e4 : b (x++w) = xt (stB s s x) := by
        funext p; apply propext
        simp only [b, S]
        rw [e1]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, (stB_iff _ _ _ _).2 (fun h => h2 ((sel_append s false s x w hx p h1).2 h))⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => (stB_iff _ _ _ _).1 h2 ((sel_append s false s x w hx p h1).1 h)⟩
      rw [e1, e2, e3, e4]) s 0 [] (by omega) (by simp)
  rw [(st_zero s).1, (st_zero s).2, RT_iff r hr s (by simp)] at main
  exact main.symm
noncomputable def pn (l : ℕ) (W : ℕ → ℕ) : ℕ := sumP l (fun i => ∀ j < i+1, W j = 2) (fun _ => 1)
def AA (n : ℕ) (W : ℕ → ℕ) (u v : ℕ) : Prop := W (n+1+u*n+v) = 2
def VV (n l : ℕ) (W : ℕ → ℕ) : Prop :=
  (∀ i < n, W i = 2) ∧ (W n = 1 ∧ (n+1+n*n ≤ l ∧ ((∀ u < n, ∀ v < n, AA n W u v → AA n W v u) ∧
  ((∀ u < n, ¬ AA n W u u) ∧ ((∃ u < n, ∃ v < n, ¬ u = v ∧ ¬ AA n W u v) ∧
  ((∀ u < n, ∀ v < n, u = v ∨ (AA n W u v ∨ ∃ x < n, AA n W u x ∧ AA n W x v)) ∧
  n < 2*sumP n (fun u => ∀ v < n, ¬ u = v → AA n W u v) (fun _ => 1)))))))
theorem all_fin (n : ℕ) (p : ℕ → Prop) : (∀ i < n, p i) ↔ ∀ i : Fin n, p i.val :=
  ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
theorem ex_fin (n : ℕ) (p : ℕ → Prop) : (∃ i < n, p i) ↔ ∃ i : Fin n, p i.val :=
  ⟨fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩, fun ⟨i, h⟩ => ⟨i.val, i.isLt, h⟩⟩
theorem pn_eq (n l : ℕ) (W : ℕ → ℕ) (hn : n ≤ l) (h1 : ∀ i < n, W i = 2) (h2 : W n = 1) : pn l W = n := by
  classical
  have e : ∀ i, (∀ j < i+1, W j = 2) ↔ i < n := by
    intro i
    constructor
    · intro h; by_contra hc
      have := h n (by omega); omega
    · intro h j hj; exact h1 j (by omega)
  unfold pn
  simp only [e]
  rw [sumP_card]
  have : (Finset.univ.filter (fun u : Fin l => u.val < n)).card = ((Finset.range l).filter (fun i => i < n)).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Fin.sum_univ_eq_sum_range (fun i => if i < n then 1 else 0) l
  rw [this]
  have : (Finset.range l).filter (fun i => i < n) = Finset.range n := by
    ext i; simp; omega
  rw [this, Finset.card_range]
theorem maj_iff {n : ℕ} (G : SimpleGraph (Fin n)) (W : ℕ → ℕ) (hG : ∀ u v : Fin n, G.Adj u v ↔ AA n W u.val v.val) :
    UniversalMajority G ↔ n < 2*sumP n (fun u => ∀ v < n, ¬ u = v → AA n W u v) (fun _ => 1) := by
  classical
  rw [sumP_card]
  unfold UniversalMajority
  rw [← Set.ncard_coe_finset]
  have : {u | ∀ v : Fin n, u ≠ v → G.Adj u v} =
      ((Finset.univ.filter (fun u : Fin n => ∀ v < n, ¬ u.val = v → AA n W u.val v) : Finset (Fin n)) : Set (Fin n)) := by
    ext u
    simp only [Set.mem_setOf_eq, Finset.coe_filter, Finset.mem_univ, true_and]
    rw [all_fin n (fun v => ¬ u.val = v → AA n W u.val v)]
    exact forall_congr' fun v => by rw [hG, ne_eq, Fin.ext_iff]
  rw [this]
theorem bitv_two (o : Option Bool) : bitv o = 2 ↔ o = some true := by rcases o with _ | _ | _ <;> simp [bitv]
theorem bitv_one (o : Option Bool) : bitv o = 1 ↔ o = some false := by rcases o with _ | _ | _ <;> simp [bitv]
theorem bitv_inj {o o' : Option Bool} (h : bitv o = bitv o') : o = o' := by
  rcases o with _ | _ | _ <;> rcases o' with _ | _ | _ <;> simp_all [bitv]
theorem code_facts {n : ℕ} (G : SimpleGraph (Fin n)) (t : List Bool) (W : ℕ → ℕ)
    (hW : W = fun i => bitv (graphCode G ++ t)[i]?) :
    (graphCode G ++ t).length = n+1+n*n+t.length ∧ (∀ i < n, W i = 2) ∧ W n = 1 ∧
    (∀ u v : Fin n, G.Adj u v ↔ AA n W u.val v.val) ∧ ∀ i, W (n+1+n*n+i) = bitv t[i]? := by
  classical
  let A : ℕ → ℕ → Prop := fun u v => ∃ h : u < n, ∃ h' : v < n, G.Adj ⟨u, h⟩ ⟨v, h'⟩
  have L := layout n 0 G A (fun u v => ⟨fun h => ⟨u.isLt, v.isLt, h⟩, fun ⟨_, _, h⟩ => h⟩) (fun _ => False)
  simp only [List.range_zero, List.map_nil, List.append_nil, Nat.add_zero] at L
  have hl : (graphCode G).length = n+1+n*n := by rw [L]; simp
  have hg : ∀ i < n+1+n*n, W i = if bitN n A (fun _ => False) i then 2 else 1 := by
    intro i hi
    rw [hW]; beta_reduce
    rw [List.getElem?_append_left (by omega), L, List.getElem?_map, List.getElem?_range hi]
    simp only [Option.map_some]
    by_cases h : bitN n A (fun _ => False) i <;> simp [h, bitv]
  refine ⟨by rw [List.length_append, hl], fun i hi => ?_, ?_, fun u v => ?_, fun i => ?_⟩
  · rw [hg i (by nlinarith), if_pos (show bitN n A (fun _ => False) i from Or.inl hi)]
  · rw [hg n (by omega), if_neg]
    rintro (h | h | h)
    · omega
    · omega
    · exact h.2
  · have hu := u.isLt
    have hv := v.isLt
    have b1 : u.val*n+v.val < n*n := by nlinarith
    unfold AA
    rw [show n+1+u.val*n+v.val = n+1+(u.val*n+v.val) by ring, hg _ (by omega)]
    have d1 : (u.val*n+v.val)/n = u.val := by
      rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hv, Nat.add_zero]
    have d2 : (u.val*n+v.val)%n = v.val := by rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
    have : bitN n A (fun _ => False) (n+1+(u.val*n+v.val)) ↔ G.Adj u v := by
      unfold bitN
      rw [Nat.add_sub_cancel_left, d1, d2]
      constructor
      · rintro (h | h | h)
        · omega
        · obtain ⟨_, _, _, _, h⟩ := h; exact h
        · exact h.2.elim
      · intro h; exact Or.inr (Or.inl ⟨by omega, by omega, hu, hv, h⟩)
    rw [← this]
    split_ifs with h <;> simp [h]
  · rw [hW]; beta_reduce
    rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]
theorem VV_of {n : ℕ} (G : SimpleGraph (Fin n)) (t : List Bool) (W : ℕ → ℕ)
    (hW : W = fun i => bitv (graphCode G ++ t)[i]?) (hd : DiameterTwo G) (hm : UniversalMajority G) :
    pn (graphCode G ++ t).length W = n ∧ VV n (graphCode G ++ t).length W := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := code_facts G t W hW
  refine ⟨pn_eq n _ W (by rw [c1]; nlinarith) c2 c3, c2, c3, by omega, ?_, ?_, ?_, ?_, (maj_iff G W c4).1 hm⟩
  · intro u hu v hv h
    exact (c4 ⟨v, hv⟩ ⟨u, hu⟩).1 ((c4 ⟨u, hu⟩ ⟨v, hv⟩).2 h).symm
  · intro u hu h
    exact ((c4 ⟨u, hu⟩ ⟨u, hu⟩).2 h).ne rfl
  · obtain ⟨u, v, h1, h2⟩ := hd.1
    exact ⟨u, u.isLt, v, v.isLt, fun h => h1 (Fin.ext h), fun h => h2 ((c4 u v).2 h)⟩
  · intro u hu v hv
    rcases hd.2 ⟨u, hu⟩ ⟨v, hv⟩ with h | h | ⟨x, h1, h2⟩
    · left; exact congrArg Fin.val h
    · right; left; exact (c4 _ _).1 h
    · right; right; exact ⟨x, x.isLt, (c4 _ _).1 h1, (c4 _ _).1 h2⟩
theorem VV_to (w : List Bool) (n : ℕ) (W : ℕ → ℕ) (hW : W = fun i => bitv w[i]?) (h : VV n w.length W) :
    ∃ G : SimpleGraph (Fin n), (∀ u v : Fin n, G.Adj u v ↔ AA n W u.val v.val) ∧ DiameterTwo G ∧ UniversalMajority G ∧
      w = graphCode G ++ w.drop (n+1+n*n) := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  let G : SimpleGraph (Fin n) :=
    { Adj := fun u v => AA n W u.val v.val
      symm := ⟨fun u v h => h4 u u.isLt v v.isLt h⟩
      loopless := ⟨fun u h => h5 u u.isLt h⟩ }
  have hG : ∀ u v : Fin n, G.Adj u v ↔ AA n W u.val v.val := fun u v => Iff.rfl
  refine ⟨G, hG, ⟨?_, ?_⟩, (maj_iff G W hG).2 h8, ?_⟩
  · obtain ⟨u, hu, v, hv, a, b⟩ := h6
    exact ⟨⟨u, hu⟩, ⟨v, hv⟩, fun e => a (congrArg Fin.val e), b⟩
  · intro u v
    rcases h7 u u.isLt v v.isLt with h | h | ⟨x, hx, a, b⟩
    · left; exact Fin.ext h
    · right; left; exact h
    · right; right; exact ⟨⟨x, hx⟩, a, b⟩
  · obtain ⟨c1, c2, c3, c4, c5⟩ := code_facts G (w.drop (n+1+n*n)) _ rfl
    apply List.ext_getElem?
    intro i
    apply bitv_inj
    have key : ∀ i, W i = bitv (graphCode G ++ w.drop (n+1+n*n))[i]? := by
      intro i
      by_cases a1 : i < n
      · rw [h1 i a1]; exact (c2 i a1).symm
      · by_cases a2 : i = n
        · subst a2; rw [h2]; exact c3.symm
        · by_cases a3 : i < n+1+n*n
          · have hn : 0 < n := by rcases Nat.eq_zero_or_pos n with h | h
                                  · subst h; omega
                                  · exact h
            have hq : (i-(n+1))/n < n := Nat.div_lt_of_lt_mul (by omega)
            have hr : (i-(n+1))%n < n := Nat.mod_lt _ hn
            have he : n+1+(i-(n+1))/n*n+(i-(n+1))%n = i := by
              have := Nat.div_add_mod (i-(n+1)) n
              rw [mul_comm] at this; omega
            have h := (hG ⟨_, hq⟩ ⟨_, hr⟩).symm.trans (c4 ⟨_, hq⟩ ⟨_, hr⟩)
            unfold AA at h
            simp only [he] at h
            have l1 : i < w.length := by omega
            have l2 : i < (graphCode G ++ w.drop (n+1+n*n)).length := by rw [c1]; omega
            rw [hW] at h ⊢
            beta_reduce at h ⊢
            rw [bitv_two, bitv_two] at h
            rw [List.getElem?_eq_getElem l1, List.getElem?_eq_getElem l2] at h ⊢
            congr 2
            rw [Bool.eq_iff_iff]
            simpa using h
          · have := c5 (i-(n+1+n*n))
            rw [show n+1+n*n+(i-(n+1+n*n)) = i by omega] at this
            rw [this, List.getElem?_drop, hW, show n+1+n*n+(i-(n+1+n*n)) = i by omega]
    rw [← key, hW]
theorem gp_diam {n : ℕ} (G : SimpleGraph (Fin n)) (hd : DiameterTwo G) (S : Finset (Fin n)) :
    GeneralPosition G.Adj S ↔ ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ S, u ≠ v → u ≠ x → v ≠ x → G.Adj u v → G.Adj v x → G.Adj u x := by
  constructor
  · intro h u hu v hv x hx h1 h2 h3 a1 a2
    by_contra hc
    refine h u hu v hv x hx h1 h2 h3 ⟨1, 1, (walk_one_iff _ _ _).2 a1, (walk_one_iff _ _ _).2 a2, fun d hd => ?_⟩
    rcases d with _ | _ | d
    · exact absurd ((walk_zero_iff _ _ _).1 hd) h2
    · exact absurd ((walk_one_iff _ _ _).1 hd) hc
    · omega
  · rintro h u hu v hv x hx h1 h2 h3 ⟨a, b, w1, w2, hm⟩
    have a0 : a ≠ 0 := by rintro rfl; exact h1 ((walk_zero_iff _ _ _).1 w1)
    have b0 : b ≠ 0 := by rintro rfl; exact h3 ((walk_zero_iff _ _ _).1 w2)
    rcases hd.2 u x with e | e | ⟨y, e1, e2⟩
    · exact h2 e
    · have := hm 1 ((walk_one_iff _ _ _).2 e); omega
    · have := hm 2 (walk_snoc _ _ _ _ _ ((walk_one_iff _ _ _).2 e1) e2)
      have ha : a = 1 := by omega
      have hb : b = 1 := by omega
      subst ha; subst hb
      have := hm 1 ((walk_one_iff _ _ _).2 (h u hu v hv x hx h1 h2 h3 ((walk_one_iff _ _ _).1 w1) ((walk_one_iff _ _ _).1 w2)))
      omega
theorem seq_iff {X Y : Type} (r : X → X → Prop) (oc : X → Set Y) (a : X) :
    (∃ t : ℕ, ∃ S : Fin (t+1) → X, S 0 = a ∧ (∀ i : Fin t, r (S i.castSucc) (S i.succ)) ∧ ∀ y, ∃ i, y ∈ oc (S i)) ↔
    ∃ x, Relation.ReflTransGen (fun p q : X × Set Y => r p.1 q.1 ∧ q.2 = p.2 ∪ oc q.1) (a, oc a) (x, Set.univ) := by
  constructor
  · rintro ⟨t, S, h0, hs, hc⟩
    have key : ∀ i (hi : i < t+1), Relation.ReflTransGen (fun p q : X × Set Y => r p.1 q.1 ∧ q.2 = p.2 ∪ oc q.1) (a, oc a)
        (S ⟨i, hi⟩, {y | ∃ j : Fin (t+1), j.val ≤ i ∧ y ∈ oc (S j)}) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have e : ({y | ∃ j : Fin (t+1), j.val ≤ 0 ∧ y ∈ oc (S j)} : Set Y) = oc a := by
          ext y
          constructor
          · rintro ⟨j, h1, h2⟩
            have : j = 0 := Fin.ext (by simpa using h1)
            rw [this, h0] at h2; exact h2
          · intro h; exact ⟨0, by simp, by rw [h0]; exact h⟩
        rw [e, show S ⟨0, hi⟩ = a from h0]
      | succ i ih =>
        intro hi
        refine (ih (by omega)).tail ⟨hs ⟨i, by omega⟩, ?_⟩
        ext y
        constructor
        · rintro ⟨j, h1, h2⟩
          rcases Nat.lt_or_ge j.val (i+1) with h | h
          · left; exact ⟨j, by omega, h2⟩
          · right
            have : j = ⟨i+1, hi⟩ := Fin.ext (by simp; omega)
            rw [this] at h2; exact h2
        · rintro (⟨j, h1, h2⟩ | h)
          · exact ⟨j, by omega, h2⟩
          · exact ⟨⟨i+1, hi⟩, le_rfl, h⟩
    refine ⟨S ⟨t, by omega⟩, ?_⟩
    have := key t (by omega)
    rwa [show ({y | ∃ j : Fin (t+1), j.val ≤ t ∧ y ∈ oc (S j)} : Set Y) = Set.univ from
      Set.eq_univ_of_forall fun y => by obtain ⟨i, hi⟩ := hc y; exact ⟨i, by omega, hi⟩] at this
  · rintro ⟨x, h⟩
    have key : ∀ p : X × Set Y, Relation.ReflTransGen (fun p q : X × Set Y => r p.1 q.1 ∧ q.2 = p.2 ∪ oc q.1) (a, oc a) p →
        ∃ t : ℕ, ∃ S : ℕ → X, S 0 = a ∧ (∀ i < t, r (S i) (S (i+1))) ∧ S t = p.1 ∧ ∀ y ∈ p.2, ∃ i ≤ t, y ∈ oc (S i) := by
      intro p hp
      induction hp with
      | refl => exact ⟨0, fun _ => a, rfl, fun i hi => by omega, rfl, fun y hy => ⟨0, le_rfl, hy⟩⟩
      | @tail p q _ hr ih =>
        obtain ⟨t, S, h0, h1, h2, h3⟩ := ih
        refine ⟨t+1, fun i => if i ≤ t then S i else q.1, by simp [h0], fun i hi => ?_, by simp, fun y hy => ?_⟩
        · by_cases h : i + 1 ≤ t
          · simp only [if_pos h, if_pos (show i ≤ t by omega)]; exact h1 i (by omega)
          · have : i = t := by omega
            subst this
            simp only [if_pos (le_refl i), if_neg h, h2]; exact hr.1
        · rw [hr.2] at hy
          rcases hy with hy | hy
          · obtain ⟨i, hi, hy⟩ := h3 y hy
            exact ⟨i, by omega, by simp only [if_pos hi]; exact hy⟩
          · exact ⟨t+1, le_rfl, by simpa using hy⟩
    obtain ⟨t, S, h0, h1, h2, h3⟩ := key _ h
    refine ⟨t, fun i => S i.val, h0, fun i => h1 i.val i.isLt, fun y => ?_⟩
    obtain ⟨i, hi, hy⟩ := h3 y (Set.mem_univ y)
    exact ⟨⟨i, by omega⟩, hy⟩
theorem reach_transfer {A B : Type} (R : A → B → Prop) (r : A → A → Prop) (r' : B → B → Prop) (F : A → Prop) (F' : B → Prop)
    (hc : ∀ a b x y, R a x → R b y → (r a b ↔ r' x y)) (hd : ∀ a b, r a b → ∃ y, R b y) (he : ∀ y, ∃ b, R b y)
    (hF : ∀ b y, R b y → (F b ↔ F' y)) (a : A) (x : B) (hR : R a x) :
    (∃ b, Relation.ReflTransGen r a b ∧ F b) ↔ ∃ y, Relation.ReflTransGen r' x y ∧ F' y := by
  constructor
  · rintro ⟨b, h, hb⟩
    have : ∃ y, R b y ∧ Relation.ReflTransGen r' x y := by
      clear hb
      induction h with
      | refl => exact ⟨x, hR, .refl⟩
      | @tail b c _ h2 ih =>
        obtain ⟨y, h3, h4⟩ := ih
        obtain ⟨y', h5⟩ := hd _ _ h2
        exact ⟨y', h5, h4.tail ((hc _ _ _ _ h3 h5).1 h2)⟩
    obtain ⟨y, h1, h2⟩ := this
    exact ⟨y, h2, (hF _ _ h1).1 hb⟩
  · rintro ⟨y, h, hy⟩
    have : ∃ b, R b y ∧ Relation.ReflTransGen r a b := by
      clear hy
      induction h with
      | refl => exact ⟨a, hR, .refl⟩
      | @tail y z _ h2 ih =>
        obtain ⟨b, h3, h4⟩ := ih
        obtain ⟨b', h5⟩ := he z
        exact ⟨b', h5, h4.tail ((hc _ _ _ _ h3 h5).2 h2)⟩
    obtain ⟨b, h1, h2⟩ := this
    exact ⟨b, h2, (hF _ _ h1).2 hy⟩
def GPb (n : ℕ) (W : ℕ → ℕ) (a : ℕ → Prop) : Prop := ∀ u < n, ∀ v < n, ∀ x < n,
  (a u ∧ (a v ∧ (a x ∧ (¬ u = v ∧ (¬ u = x ∧ (¬ v = x ∧ (AA n W u v ∧ AA n W v x))))))) → AA n W u x
def MvO (n l : ℕ) (W : ℕ → ℕ) (a b : ℕ → Prop) : Prop := GPb n W b ∧
  ((∃ u < n, ∃ v < n, (a u ∧ (¬ a v ∧ AA n W u v)) ∧
    ∀ x < n, (b x → (x = v ∨ (a x ∧ ¬ x = u))) ∧ ((x = v ∨ (a x ∧ ¬ x = u)) → b x)) ∧
  ∀ x < n, (b (l+x) → (a (l+x) ∨ b x)) ∧ ((a (l+x) ∨ b x) → b (l+x)))
def IvO (n l : ℕ) (W : ℕ → ℕ) (a : ℕ → Prop) : Prop := GPb n W a ∧ ∀ x < n, (a (l+x) → a x) ∧ (a x → a (l+x))
def AcO (n l : ℕ) (a : ℕ → Prop) : Prop := ∀ x < n, a (l+x)
theorem gpb_iff {n : ℕ} (G : SimpleGraph (Fin n)) (hd : DiameterTwo G) (W : ℕ → ℕ)
    (hG : ∀ u v : Fin n, G.Adj u v ↔ AA n W u.val v.val) (a : ℕ → Prop) (S : Finset (Fin n))
    (hS : ∀ v : Fin n, a v.val ↔ v ∈ S) : GPb n W a ↔ GeneralPosition G.Adj S := by
  rw [gp_diam G hd]
  constructor
  · intro h u hu v hv x hx h1 h2 h3 a1 a2
    exact (hG u x).2 (h u u.isLt v v.isLt x x.isLt ⟨(hS u).2 hu, (hS v).2 hv, (hS x).2 hx, fun e => h1 (Fin.ext e),
      fun e => h2 (Fin.ext e), fun e => h3 (Fin.ext e), (hG u v).1 a1, (hG v x).1 a2⟩)
  · rintro h u hu v hv x hx ⟨b1, b2, b3, h1, h2, h3, a1, a2⟩
    exact (hG ⟨u, hu⟩ ⟨x, hx⟩).1 (h ⟨u, hu⟩ ((hS ⟨u, hu⟩).1 b1) ⟨v, hv⟩ ((hS ⟨v, hv⟩).1 b2) ⟨x, hx⟩ ((hS ⟨x, hx⟩).1 b3)
      (fun e => h1 (congrArg Fin.val e)) (fun e => h2 (congrArg Fin.val e)) (fun e => h3 (congrArg Fin.val e))
      ((hG ⟨u, hu⟩ ⟨v, hv⟩).2 a1) ((hG ⟨v, hv⟩ ⟨x, hx⟩).2 a2))
def rO {n : ℕ} (G : SimpleGraph (Fin n)) (p q : Finset (Fin n)) : Prop :=
  GeneralPosition G.Adj q ∧ ∃ u v : Fin n, u ∈ p ∧ v ∉ p ∧ G.Adj u v ∧ q = insert v (p.erase u)
def ocO {n : ℕ} (p : Finset (Fin n)) : Set (Fin n) := {v | v ∈ p}
theorem cov_iff {n : ℕ} (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    CoversFrom G A ↔ GeneralPosition G.Adj A ∧ ∃ x, Relation.ReflTransGen
      (fun p q : Finset (Fin n) × Set (Fin n) => rO G p.1 q.1 ∧ q.2 = p.2 ∪ ocO q.1) (A, ocO A) (x, Set.univ) := by
  rw [← seq_iff]
  constructor
  · rintro ⟨t, S, h0, h1, h2, h3⟩
    exact ⟨h0 ▸ h1 0, t, S, h0, fun i => ⟨h1 _, h2 i⟩, h3⟩
  · rintro ⟨hA, t, S, h0, h1, h3⟩
    refine ⟨t, S, h0, fun i => ?_, fun i => (h1 i).2, h3⟩
    refine Fin.cases ?_ (fun j => (h1 j).1) i
    rw [h0]; exact hA
def RO {n : ℕ} (l : ℕ) (a : Fin (2*l) → Bool) (x : Finset (Fin n) × Set (Fin n)) : Prop :=
  (∀ v : Fin n, xt a v.val ↔ v ∈ x.1) ∧ ∀ v : Fin n, xt a (l+v.val) ↔ v ∈ x.2
open Classical in
theorem RO_enc {n l : ℕ} (hn : n ≤ l) (x : Finset (Fin n) × Set (Fin n)) : ∃ a, RO l a x := by
  refine ⟨fun p => decide ((∃ v ∈ x.1, p.val = v.val) ∨ ∃ v ∈ x.2, p.val = l + v.val), fun v => ?_, fun v => ?_⟩
  · have := v.isLt
    constructor
    · rintro ⟨h, h2⟩
      rcases of_decide_eq_true h2 with ⟨u, h3, h4⟩ | ⟨u, h3, h4⟩
      · rw [show v = u from Fin.ext h4]; exact h3
      · simp only at h4; omega
    · intro h; exact ⟨by omega, decide_eq_true (Or.inl ⟨v, h, rfl⟩)⟩
  · have := v.isLt
    constructor
    · rintro ⟨h, h2⟩
      rcases of_decide_eq_true h2 with ⟨u, h3, h4⟩ | ⟨u, h3, h4⟩
      · have := u.isLt; simp only at h4; omega
      · rw [show v = u from Fin.ext (by simp only at h4; omega)]; exact h3
    · intro h; exact ⟨by omega, decide_eq_true (Or.inr ⟨v, h, rfl⟩)⟩
theorem ord_iff {n l : ℕ} (hn : n ≤ l) (G : SimpleGraph (Fin n)) (hd : DiameterTwo G) (W : ℕ → ℕ)
    (hG : ∀ u v : Fin n, G.Adj u v ↔ AA n W u.val v.val) (J' : (ℕ → Prop) → Prop) (J : Finset (Fin n) → Prop)
    (hJ : ∀ a S, (∀ v : Fin n, a v.val ↔ v ∈ S) → (J' a ↔ J S)) :
    (∃ a b : Fin (2*l) → Bool, (IvO n l W (xt a) ∧ J' (xt a)) ∧
      Relation.ReflTransGen (fun a b => MvO n l W (xt a) (xt b)) a b ∧ AcO n l (xt b)) ↔
    ∃ S, J S ∧ CoversFrom G S := by
  classical
  have tr := reach_transfer (RO (n := n) l) (fun a b => MvO n l W (xt a) (xt b))
    (fun p q => rO G p.1 q.1 ∧ q.2 = p.2 ∪ ocO q.1) (fun b => AcO n l (xt b)) (fun y => y.2 = Set.univ)
    (by
      rintro a b ⟨S, V⟩ ⟨S', V'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
      simp only at h1 h2 h3 h4
      unfold MvO rO
      rw [and_assoc, gpb_iff G hd W hG (xt b) S' h3]
      refine and_congr Iff.rfl (and_congr ?_ ?_)
      · constructor
        · rintro ⟨u, hu, v, hv, ⟨a1, a2, a3⟩, a4⟩
          refine ⟨⟨u, hu⟩, ⟨v, hv⟩, (h1 ⟨u, hu⟩).1 a1, fun h => a2 ((h1 ⟨v, hv⟩).2 h), (hG ⟨u, hu⟩ ⟨v, hv⟩).2 a3, ?_⟩
          ext x
          have := a4 x x.isLt
          rw [h1, h3] at this
          simp only [Finset.mem_insert, Finset.mem_erase, Fin.ext_iff, ne_eq]
          tauto
        · rintro ⟨u, v, a1, a2, a3, a4⟩
          refine ⟨u, u.isLt, v, v.isLt, ⟨(h1 u).2 a1, fun h => a2 ((h1 v).1 h), (hG u v).1 a3⟩, ?_⟩
          rw [all_fin n (fun x => (xt b x → (x = v.val ∨ (xt a x ∧ ¬ x = u.val))) ∧ ((x = v.val ∨ (xt a x ∧ ¬ x = u.val)) → xt b x))]
          intro x
          have a4' : S' = insert v (S.erase u) := a4
          rw [h1, h3, a4']
          simp only [Finset.mem_insert, Finset.mem_erase, Fin.ext_iff, ne_eq]
          tauto
      · rw [all_fin n (fun x => (xt b (l+x) → (xt a (l+x) ∨ xt b x)) ∧ ((xt a (l+x) ∨ xt b x) → xt b (l+x)))]
        rw [Set.ext_iff]
        refine forall_congr' fun x => ?_
        rw [h2, h3, h4]
        simp only [Set.mem_union, ocO, Set.mem_setOf_eq]
        exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩)
    (fun a b _ => ⟨(Finset.univ.filter (fun v : Fin n => xt b v.val), {v | xt b (l+v.val)}),
      fun v => by simp, fun v => Iff.rfl⟩)
    (RO_enc hn)
    (by
      rintro b ⟨S, V⟩ ⟨h1, h2⟩
      unfold AcO
      rw [all_fin n (fun x => xt b (l+x)), Set.eq_univ_iff_forall]
      exact forall_congr' h2)
  have ini : ∀ a (S : Finset (Fin n)), RO l a (S, ocO S) → (IvO n l W (xt a) ↔ GeneralPosition G.Adj S) := by
    rintro a S ⟨h1, h2⟩
    unfold IvO
    rw [gpb_iff G hd W hG (xt a) S h1]
    refine and_iff_left ?_
    rw [all_fin n (fun x => (xt a (l+x) → xt a x) ∧ (xt a x → xt a (l+x)))]
    intro x
    rw [h1, h2]
    exact ⟨id, id⟩
  constructor
  · rintro ⟨a, b, ⟨hI, hj⟩, hr, hA⟩
    let S : Finset (Fin n) := Finset.univ.filter (fun v : Fin n => xt a v.val)
    have h1 : ∀ v : Fin n, xt a v.val ↔ v ∈ S := fun v => by simp [S]
    have hR : RO l a (S, ocO S) := ⟨h1, fun v => by
      have := hI.2 v v.isLt
      exact Iff.trans ⟨this.1, this.2⟩ (h1 v)⟩
    refine ⟨S, (hJ _ S h1).1 hj, (cov_iff G S).2 ⟨(ini a S hR).1 hI, ?_⟩⟩
    obtain ⟨⟨x, V⟩, h2, h3⟩ := (tr a _ hR).1 ⟨b, hr, hA⟩
    simp only at h3
    subst h3
    exact ⟨x, h2⟩
  · rintro ⟨S, hj, hc⟩
    obtain ⟨hg, x, hx⟩ := (cov_iff G S).1 hc
    obtain ⟨a, hR⟩ := RO_enc hn (S, ocO S)
    obtain ⟨b, h2, h3⟩ := (tr a _ hR).2 ⟨_, hx, rfl⟩
    exact ⟨a, b, ⟨(ini a S hR).2 hg, (hJ _ S hR.1).2 hj⟩, h2, h3⟩
theorem RepN.lft {u : LN} (hu : RepN u) : RepN (fun z env => u z env.tail) := by
  obtain ⟨e, he⟩ := hu
  exact ⟨lift 0 e, fun z env => by rw [ev_lift, he, List.eraseIdx_zero]⟩
theorem rep_pn {l : List Bool → ℕ} {W : List Bool → ℕ → ℕ} (hl : RepN (fun z _ => l z))
    (hW : RW W) : RepN (fun z _ => pn (l z) (W z)) :=
  RepN.cnt (p := fun z _ i => ∀ j < i+1, W z j = 2) (g := fun _ _ _ => 1) hl
    (RepP.all (RepN.v0.add (RepN.const 1)) (RepP.eq (hW RepN.v0) (RepN.const 2))) (RepN.const 1)
theorem rep_AA {n : List Bool → ℕ} {W : List Bool → ℕ → ℕ} (hn : RepN (fun z _ => n z))
    (hW : RW W) {u v : LN} (hu : RepN u) (hv : RepN v) :
    RepP (fun z env => AA (n z) (W z) (u z env) (v z env)) :=
  RepP.eq (hW (((hn.add (RepN.const 1)).add (hu.mul hn)).add hv)) (RepN.const 2)
theorem rep_VV {n l : List Bool → ℕ} {W : List Bool → ℕ → ℕ} (hn : RepN (fun z _ => n z)) (hl : RepN (fun z _ => l z))
    (hW : RW W) : RepP (fun z _ => VV (n z) (l z) (W z)) := by
  have A := @rep_AA n W hn hW
  have c := RepN.const
  have v0 := RepN.v0
  have v1 := RepN.v1
  have v2 := RepN.v2
  exact (RepP.all (p := fun z _ i => W z i = 2) hn (RepP.eq (hW v0) (c 2))).and ((RepP.eq (hW hn) (c 1)).and
    ((RepP.le ((hn.add (c 1)).add (hn.mul hn)) hl).and
    ((RepP.all (p := fun z _ u => ∀ v < n z, AA (n z) (W z) u v → AA (n z) (W z) v u) hn
      (RepP.all (p := fun z env v => AA (n z) (W z) (env.getD 0 0) v → AA (n z) (W z) v (env.getD 0 0)) hn
        ((A v1 v0).imp (A v0 v1)))).and
    ((RepP.all (p := fun z _ u => ¬ AA (n z) (W z) u u) hn (A v0 v0).not).and
    ((RepP.ex (p := fun z _ u => ∃ v < n z, ¬ u = v ∧ ¬ AA (n z) (W z) u v) hn
      (RepP.ex (p := fun z env v => ¬ env.getD 0 0 = v ∧ ¬ AA (n z) (W z) (env.getD 0 0) v) hn
        ((RepP.eq v1 v0).not.and (A v1 v0).not))).and
    ((RepP.all (p := fun z _ u => ∀ v < n z, u = v ∨ (AA (n z) (W z) u v ∨ ∃ x < n z, AA (n z) (W z) u x ∧ AA (n z) (W z) x v)) hn
      (RepP.all (p := fun z env v => env.getD 0 0 = v ∨ (AA (n z) (W z) (env.getD 0 0) v ∨
          ∃ x < n z, AA (n z) (W z) (env.getD 0 0) x ∧ AA (n z) (W z) x v)) hn
        ((RepP.eq v1 v0).or ((A v1 v0).or (RepP.ex (p := fun z env x => AA (n z) (W z) (env.tail.getD 0 0) x ∧
          AA (n z) (W z) x (env.getD 0 0)) hn ((A v2 v0).and (A v0 v1))))))).and
    (RepP.lt hn ((c 2).mul (RepN.cnt (p := fun z _ u => ∀ v < n z, ¬ u = v → AA (n z) (W z) u v) (g := fun _ _ _ => 1) hn
      (RepP.all (p := fun z env v => ¬ env.getD 0 0 = v → AA (n z) (W z) (env.getD 0 0) v) hn
        ((RepP.eq v1 v0).not.imp (A v1 v0))) (c 1))))))))))
theorem rep_GPb {n : List Bool → ℕ} {W : List Bool → ℕ → ℕ} {a : List Bool → ℕ → Prop} (hn : RepN (fun z _ => n z))
    (hW : RW W) (ha : RA a) :
    RepP (fun z _ => GPb (n z) (W z) (a z)) := by
  have A := @rep_AA n W hn hW
  have v0 := RepN.v0
  have v1 := RepN.v1
  have v2 := RepN.v2
  unfold GPb
  refine RepP.all hn (RepP.all hn (RepP.all hn ?_))
  exact ((ha v2).and ((ha v1).and ((ha v0).and ((RepP.eq v2 v1).not.and ((RepP.eq v2 v0).not.and ((RepP.eq v1 v0).not.and
    ((A v2 v1).and (A v1 v0)))))))).imp (A v2 v0)
theorem rep_MvO {n l : List Bool → ℕ} {W : List Bool → ℕ → ℕ} {a b : List Bool → ℕ → Prop} (hn : RepN (fun z _ => n z))
    (hl : RepN (fun z _ => l z))
    (hW : RW W) (ha : RA a)
    (hb : RA b) :
    RepP (fun z _ => MvO (n z) (l z) (W z) (a z) (b z)) := by
  have A := @rep_AA n W hn hW
  have v0 := RepN.v0
  have v1 := RepN.v1
  have v2 := RepN.v2
  have e := (RepP.eq v0 v1).or ((ha v0).and (RepP.eq v0 v2).not)
  have f := (ha (hl.add v0)).or (hb v0)
  unfold MvO
  refine (rep_GPb hn hW hb).and (RepP.and (RepP.ex hn (RepP.ex hn (((ha v1).and ((ha v0).not.and (A v1 v0))).and
    (RepP.all hn ?_)))) (RepP.all hn ?_))
  · exact ((hb v0).imp e).and (e.imp (hb v0))
  · exact ((hb (hl.add v0)).imp f).and (f.imp (hb (hl.add v0)))
theorem rep_IvO {n l : List Bool → ℕ} {W : List Bool → ℕ → ℕ} {a : List Bool → ℕ → Prop} (hn : RepN (fun z _ => n z))
    (hl : RepN (fun z _ => l z))
    (hW : RW W) (ha : RA a) :
    RepP (fun z _ => IvO (n z) (l z) (W z) (a z)) := by
  unfold IvO
  refine (rep_GPb hn hW ha).and (RepP.all hn ?_)
  exact ((ha (hl.add RepN.v0)).imp (ha RepN.v0)).and ((ha RepN.v0).imp (ha (hl.add RepN.v0)))
def Un (o l : ℕ) (W : ℕ → ℕ) : Prop := o + 1 ≤ l ∧ ((∀ i < l-o-1, W (o+i) = 2) ∧ W (o+(l-o-1)) = 1)
theorem rep_Un {o l : List Bool → ℕ} {W : List Bool → ℕ → ℕ} (ho : RepN (fun z _ => o z)) (hl : RepN (fun z _ => l z))
    (hW : RW W) : RepP (fun z _ => Un (o z) (l z) (W z)) := by
  have c := RepN.const
  unfold Un
  refine (RepP.le (ho.add (c 1)) hl).and ((RepP.all ((hl.sub ho).sub (c 1)) ?_).and
    (RepP.eq (hW (ho.add ((hl.sub ho).sub (c 1)))) (c 1)))
  exact RepP.eq (hW (ho.add RepN.v0)) (c 2)
theorem Un_drop (w : List Bool) (o : ℕ) (h : Un o w.length (fun i => bitv w[i]?)) : w.drop o = unary (w.length-o-1) := by
  obtain ⟨h1, h2, h3⟩ := h
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_drop]
  unfold unary
  rcases lt_trichotomy i (w.length-o-1) with h | h | h
  · rw [List.getElem?_append_left (by simpa using h), (bitv_two _).1 (h2 i h)]
    simp [h]
  · rw [h, (bitv_one _).1 h3, List.getElem?_append_right (by simp)]
    simp
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
theorem Un_of (w : List Bool) (o k : ℕ) (hl : w.length = o + (k+1)) (h : ∀ i, bitv w[o+i]? = bitv (unary k)[i]?) :
    Un o w.length (fun i => bitv w[i]?) ∧ w.length-o-1 = k := by
  have e : w.length-o-1 = k := by omega
  refine ⟨⟨by omega, fun i hi => ?_, ?_⟩, e⟩
  · beta_reduce
    rw [h, bitv_two]; unfold unary
    have hi' : i < k := by omega
    rw [List.getElem?_append_left (by simpa using hi')]; simp [hi']
  · beta_reduce
    rw [e, h, bitv_one]; unfold unary
    rw [List.getElem?_append_right (by simp)]; simp
theorem threshold_inPSPACE : InPSPACE thresholdLanguage := by
  refine pspace_of_reach thresholdLanguage (fun n => 2*n) (fun a b h => by simp only; omega) ((Pb.const 2).mul Pb.id)
    (fun hu => (RepN.const 2).mul hu)
    (fun l W a => (VV (pn l W) l W ∧ Un (pn l W+1+pn l W*pn l W) l W) ∧ (IvO (pn l W) l W a ∧
      l-(pn l W+1+pn l W*pn l W)-1 ≤ sumP (pn l W) a (fun _ => 1)))
    (fun l W a => AcO (pn l W) l a) (fun l W a b => MvO (pn l W) l W a b) ?_ ?_ ?_ ?_
  · intro l W a hl hW ha
    have hn := rep_pn hl hW
    have ho := (hn.add (RepN.const 1)).add (hn.mul hn)
    exact ((rep_VV hn hl hW).and (rep_Un ho hl hW)).and ((rep_IvO hn hl hW ha).and
      (RepP.le ((hl.sub ho).sub (RepN.const 1)) (RepN.cnt (p := fun z _ i => a z i) (g := fun _ _ _ => 1) hn (ha RepN.v0) (RepN.const 1))))
  · intro l W a hl hW ha
    exact RepP.all (p := fun z _ x => a z (l z + x)) (rep_pn hl hW) (ha (hl.add RepN.v0))
  · intro l W a b hl hW ha hb
    exact rep_MvO (rep_pn hl hW) hl hW ha hb
  · intro w
    classical
    have hJ : ∀ n k : ℕ, ∀ a (S : Finset (Fin n)), (∀ v : Fin n, a v.val ↔ v ∈ S) →
        (k ≤ sumP n a (fun _ => 1) ↔ k ≤ S.card) := by
      intro n k a S h
      rw [sumP_card]
      have : Finset.univ.filter (fun u : Fin n => a u.val) = S := by ext v; simp [h]
      rw [this]
    constructor
    · rintro ⟨n, k, G, hw, hd, hm, S, hk, hc⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := code_facts G (unary k) _ rfl
      obtain ⟨e1, e2⟩ := VV_of G (unary k) _ rfl hd hm
      rw [← hw] at c1 c4 c5 e1 e2
      have u := Un_of w (n+1+n*n) k (by rw [c1]; simp [unary]) c5
      obtain ⟨a, b, ⟨h1, h2⟩, h3, h4⟩ := (ord_iff (l := w.length) (by omega) G hd _ c4 _ _ (hJ n k)).2 ⟨S, hk, hc⟩
      refine ⟨a, b, ?_, ?_, ?_⟩
      · rw [e1, u.2]; exact ⟨⟨e2, u.1⟩, h1, h2⟩
      · rw [e1]; exact h3
      · rw [e1]; exact h4
    · rintro ⟨a, b, ⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      revert h1 h2 h3 h4 h5 h6
      generalize pn w.length (fun i => bitv w[i]?) = n
      intro h1 h2 h3 h4 h5 h6
      obtain ⟨G, g1, g2, g3, g4⟩ := VV_to w n _ rfl h1
      rw [Un_drop w _ h2] at g4
      have := h2.1
      obtain ⟨S, s1, s2⟩ := (ord_iff (l := w.length) (by omega) G g2 _ g1 _ _ (hJ n _)).1 ⟨a, b, ⟨h3, h4⟩, h5, h6⟩
      exact ⟨n, _, G, g4, g2, g3, S, s1, s2⟩
theorem start_inPSPACE : InPSPACE startLanguage := by
  refine pspace_of_reach startLanguage (fun n => 2*n) (fun a b h => by simp only; omega) ((Pb.const 2).mul Pb.id)
    (fun hu => (RepN.const 2).mul hu)
    (fun l W a => (VV (pn l W) l W ∧ l = (pn l W+1+pn l W*pn l W) + pn l W) ∧ (IvO (pn l W) l W a ∧
      ∀ x < pn l W, (a x → W ((pn l W+1+pn l W*pn l W)+x) = 2) ∧ (W ((pn l W+1+pn l W*pn l W)+x) = 2 → a x)))
    (fun l W a => AcO (pn l W) l a) (fun l W a b => MvO (pn l W) l W a b) ?_ ?_ ?_ ?_
  · intro l W a hl hW ha
    have hn := rep_pn hl hW
    have ho := (hn.add (RepN.const 1)).add (hn.mul hn)
    have e := RepP.eq (hW (ho.add RepN.v0)) (RepN.const 2)
    refine ((rep_VV hn hl hW).and (RepP.eq hl (ho.add hn))).and ((rep_IvO hn hl hW ha).and (RepP.all hn ?_))
    exact ((ha RepN.v0).imp e).and (e.imp (ha RepN.v0))
  · intro l W a hl hW ha
    exact RepP.all (p := fun z _ x => a z (l z + x)) (rep_pn hl hW) (ha (hl.add RepN.v0))
  · intro l W a b hl hW ha hb
    exact rep_MvO (rep_pn hl hW) hl hW ha hb
  · intro w
    classical
    have hJ : ∀ n : ℕ, ∀ W : ℕ → ℕ, ∀ (a : ℕ → Prop) (S : Finset (Fin n)), (∀ v : Fin n, a v.val ↔ v ∈ S) →
        ((∀ x < n, (a x → W ((n+1+n*n)+x) = 2) ∧ (W ((n+1+n*n)+x) = 2 → a x)) ↔ ∀ v : Fin n, v ∈ S ↔ W ((n+1+n*n)+v.val) = 2) := by
      intro n W a S h
      rw [all_fin n (fun x => (a x → W ((n+1+n*n)+x) = 2) ∧ (W ((n+1+n*n)+x) = 2 → a x))]
      refine forall_congr' fun v => ?_
      rw [h]
      exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
    constructor
    · rintro ⟨n, G, S, hw, hd, hm, hc⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := code_facts G (List.ofFn (fun v : Fin n => decide (v ∈ S))) _ rfl
      obtain ⟨e1, e2⟩ := VV_of G (List.ofFn (fun v : Fin n => decide (v ∈ S))) _ rfl hd hm
      have hw' : w = graphCode G ++ List.ofFn (fun v : Fin n => decide (v ∈ S)) := by rw [hw]
      rw [← hw'] at c1 c4 c5 e1 e2
      rw [List.length_ofFn] at c1
      obtain ⟨a, b, ⟨h1, h2⟩, h3, h4⟩ := (ord_iff (l := w.length) (by omega) G hd _ c4 _ _ (hJ n (fun i => bitv w[i]?))).2 ⟨S, fun v => by
        rw [c5, bitv_two, List.getElem?_eq_getElem (by simp)]; simp, hc⟩
      refine ⟨a, b, ?_, ?_, ?_⟩
      · rw [e1]; exact ⟨⟨e2, c1⟩, h1, h2⟩
      · rw [e1]; exact h3
      · rw [e1]; exact h4
    · rintro ⟨a, b, ⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      revert h1 h2 h3 h4 h5 h6
      generalize pn w.length (fun i => bitv w[i]?) = n
      intro h1 h2 h3 h4 h5 h6
      obtain ⟨G, g1, g2, g3, g4⟩ := VV_to w n _ rfl h1
      obtain ⟨S, s1, s2⟩ := (ord_iff (l := w.length) (by omega) G g2 _ g1 _ _ (hJ n (fun i => bitv w[i]?))).1 ⟨a, b, ⟨h3, h4⟩, h5, h6⟩
      refine ⟨n, G, S, ?_, g2, g3, s2⟩
      have : w.drop (n+1+n*n) = List.ofFn (fun v : Fin n => decide (v ∈ S)) := by
        apply List.ext_getElem (by simp; omega)
        intro i i1 i2
        have hi : i < n := by simpa using i2
        have := s1 ⟨i, hi⟩
        rw [bitv_two, List.getElem?_eq_getElem (by omega)] at this
        rw [List.getElem_drop, List.getElem_ofFn, Bool.eq_iff_iff, decide_eq_true_iff, this]
        simp
      rw [this] at g4
      rw [g4]
def rL {n k : ℕ} (G : SimpleGraph (Fin n)) (p q : Fin k → Fin n) : Prop :=
  (Function.Injective q ∧ GeneralPosition G.Adj (Finset.univ.image q)) ∧
    ∃ r, G.Adj (p r) (q r) ∧ ∀ s, s ≠ r → p s = q s
def ocL {n k : ℕ} (p : Fin k → Fin n) : Set (Fin k × Fin n) := {y | p y.1 = y.2}
theorem CC_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    CoversCompletely G k ↔ ∃ p0 : Fin k → Fin n, (Function.Injective p0 ∧ GeneralPosition G.Adj (Finset.univ.image p0)) ∧
      ∃ x, Relation.ReflTransGen (fun p q : (Fin k → Fin n) × Set (Fin k × Fin n) => rL G p.1 q.1 ∧ q.2 = p.2 ∪ ocL q.1)
        (p0, ocL p0) (x, Set.univ) := by
  constructor
  · rintro ⟨t, p, h1, h2, h3⟩
    refine ⟨p 0, ⟨(p 0).injective, h1 0⟩, (seq_iff _ _ _).1 ⟨t, fun i => p i, rfl, fun i => ⟨⟨(p _).injective, h1 _⟩, h2 i⟩, ?_⟩⟩
    rintro ⟨r, v⟩
    exact h3 r v
  · rintro ⟨p0, hp, h⟩
    obtain ⟨t, S, h0, h1, h2⟩ := (seq_iff _ _ _).2 h
    have hg : ∀ i, Function.Injective (S i) ∧ GeneralPosition G.Adj (Finset.univ.image (S i)) := by
      intro i
      refine Fin.cases ?_ (fun j => (h1 j).1) i
      rw [h0]; exact hp
    exact ⟨t, fun i => ⟨S i, (hg i).1⟩, fun i => (hg i).2, fun i => (h1 i).2, fun r v => h2 (r, v)⟩
theorem CC_mono {n : ℕ} (G : SimpleGraph (Fin n)) {k m : ℕ} (hkm : k ≤ m) (h : CoversCompletely G m) :
    CoversCompletely G k := by
  obtain ⟨p0, ⟨i1, i2⟩, x, hx⟩ := (CC_iff G m).1 h
  let f : (Fin m → Fin n) → (Fin k → Fin n) := fun p r => p (Fin.castLE hkm r)
  let g : Set (Fin m × Fin n) → Set (Fin k × Fin n) := fun V => {y | (Fin.castLE hkm y.1, y.2) ∈ V}
  have good : ∀ p : Fin m → Fin n, Function.Injective p ∧ GeneralPosition G.Adj (Finset.univ.image p) →
      Function.Injective (f p) ∧ GeneralPosition G.Adj (Finset.univ.image (f p)) := by
    rintro p ⟨h1, h2⟩
    have hs : ∀ u ∈ Finset.univ.image (f p), u ∈ Finset.univ.image p := by
      intro u hu
      obtain ⟨r, -, rfl⟩ := Finset.mem_image.1 hu
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact ⟨h1.comp (Fin.castLE_injective hkm), fun u hu v hv w hw => h2 u (hs u hu) v (hs v hv) w (hs w hw)⟩
  refine (CC_iff G k).2 ⟨f p0, good _ ⟨i1, i2⟩, f x, ?_⟩
  have key : ∀ y : (Fin m → Fin n) × Set (Fin m × Fin n), Relation.ReflTransGen
      (fun p q : (Fin m → Fin n) × Set (Fin m × Fin n) => rL G p.1 q.1 ∧ q.2 = p.2 ∪ ocL q.1) (p0, ocL p0) y →
      ocL y.1 ⊆ y.2 ∧ Relation.ReflTransGen
      (fun p q : (Fin k → Fin n) × Set (Fin k × Fin n) => rL G p.1 q.1 ∧ q.2 = p.2 ∪ ocL q.1) (f p0, ocL (f p0)) (f y.1, g y.2) := by
    intro y hy
    induction hy with
    | refl => exact ⟨le_rfl, .refl⟩
    | @tail y z _ hs ih =>
      obtain ⟨⟨hg, r, a1, a2⟩, h2⟩ := hs
      refine ⟨by rw [h2]; exact Set.subset_union_right, ?_⟩
      have hV : g z.2 = g y.2 ∪ ocL (f z.1) := by rw [h2]; rfl
      by_cases hr : r.val < k
      · refine ih.2.tail ⟨⟨good _ hg, ⟨r.val, hr⟩, a1, fun s hs => a2 _ (fun e => hs (Fin.ext ?_))⟩, hV⟩
        have := congrArg Fin.val e
        exact this
      · have e : f z.1 = f y.1 := by
          funext s
          refine (a2 (Fin.castLE hkm s) (fun e => hr ?_)).symm
          rw [← e]; exact s.isLt
        have : g y.2 ∪ ocL (f z.1) = g y.2 := by
          rw [e]
          refine Set.union_eq_left.2 (fun p hp => ih.1 ?_)
          exact hp
        rw [hV, this, e]; exact ih.2
  exact (key _ hx).2
def PL (n k l : ℕ) (W : ℕ → ℕ) (b : ℕ → Prop) : Prop :=
  ((∀ r < k, ∃ v < n, b (r*l+v)) ∧ (∀ r < k, ∀ v < n, ∀ x < n, (b (r*l+v) ∧ b (r*l+x)) → v = x)) ∧
  ((∀ r < k, ∀ s < k, ∀ v < n, (b (r*l+v) ∧ b (s*l+v)) → r = s) ∧ GPb n W (fun v => ∃ r < k, b (r*l+v)))
def MvL (n k l : ℕ) (W : ℕ → ℕ) (a b : ℕ → Prop) : Prop := PL n k l W b ∧
  ((∃ r < k, ∃ u < n, ∃ v < n, (a (r*l+u) ∧ (b (r*l+v) ∧ AA n W u v)) ∧
    ∀ s < k, ¬ s = r → ∀ x < n, (a (s*l+x) → b (s*l+x)) ∧ (b (s*l+x) → a (s*l+x))) ∧
  ∀ r < k, ∀ v < n, (b (l*l+(r*l+v)) → (a (l*l+(r*l+v)) ∨ b (r*l+v))) ∧ ((a (l*l+(r*l+v)) ∨ b (r*l+v)) → b (l*l+(r*l+v))))
def IvL (n k l : ℕ) (W : ℕ → ℕ) (a : ℕ → Prop) : Prop := PL n k l W a ∧
  ∀ r < k, ∀ v < n, (a (l*l+(r*l+v)) → a (r*l+v)) ∧ (a (r*l+v) → a (l*l+(r*l+v)))
def AcL (n k l : ℕ) (a : ℕ → Prop) : Prop := ∀ r < k, ∀ v < n, a (l*l+(r*l+v))
theorem idx_inj {l r r' v v' : ℕ} (hv : v < l) (hv' : v' < l) (h : r*l+v = r'*l+v') : r = r' ∧ v = v' := by
  have : r = r' := by
    rcases lt_trichotomy r r' with h1 | h1 | h1
    · have := Nat.mul_le_mul_right l (show r+1 ≤ r' from h1); rw [Nat.add_mul] at this; omega
    · exact h1
    · have := Nat.mul_le_mul_right l (show r'+1 ≤ r from h1); rw [Nat.add_mul] at this; omega
  subst this
  exact ⟨rfl, by omega⟩
theorem idx_lt {l r v : ℕ} (hr : r < l) (hv : v < l) : r*l+v < l*l := by
  have := Nat.mul_le_mul_right l (show r+1 ≤ l from hr); rw [Nat.add_mul] at this; omega
theorem PL_iff {n k : ℕ} (l : ℕ) (G : SimpleGraph (Fin n)) (hd : DiameterTwo G) (W : ℕ → ℕ)
    (hG : ∀ u v : Fin n, G.Adj u v ↔ AA n W u.val v.val) (b : ℕ → Prop) (q : Fin k → Fin n)
    (hq : ∀ r v, b (r.val*l+v.val) ↔ q r = v) :
    PL n k l W b ↔ Function.Injective q ∧ GeneralPosition G.Adj (Finset.univ.image q) := by
  unfold PL
  rw [gpb_iff G hd W hG _ (Finset.univ.image q) (fun v => by
    rw [ex_fin k (fun r => b (r*l+v.val)), Finset.mem_image]
    exact exists_congr fun r => by rw [hq]; simp)]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨fun r s h => Fin.ext (h1 r r.isLt s s.isLt (q r) (q r).isLt ⟨(hq _ _).2 rfl, (hq _ _).2 h.symm⟩), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun r hr => ⟨q ⟨r, hr⟩, (q ⟨r, hr⟩).isLt, (hq ⟨r, hr⟩ _).2 rfl⟩, ?_⟩, ?_, h2⟩
    · rintro r hr v hv x hx ⟨a1, a2⟩
      have b1 := (hq ⟨r, hr⟩ ⟨v, hv⟩).1 a1
      have b2 := (hq ⟨r, hr⟩ ⟨x, hx⟩).1 a2
      exact congrArg Fin.val (b1.symm.trans b2)
    · rintro r hr s hs v hv ⟨a1, a2⟩
      have b1 := (hq ⟨r, hr⟩ ⟨v, hv⟩).1 a1
      have b2 := (hq ⟨s, hs⟩ ⟨v, hv⟩).1 a2
      exact congrArg Fin.val (h1 (b1.trans b2.symm))
def RL {n k : ℕ} (l : ℕ) (a : Fin (2*(l*l)) → Bool) (x : (Fin k → Fin n) × Set (Fin k × Fin n)) : Prop :=
  (∀ (r : Fin k) (v : Fin n), xt a (r.val*l+v.val) ↔ x.1 r = v) ∧
    ∀ (r : Fin k) (v : Fin n), xt a (l*l+(r.val*l+v.val)) ↔ (r, v) ∈ x.2
open Classical in
theorem RL_enc {n k l : ℕ} (hn : n ≤ l) (hk : k ≤ l) (x : (Fin k → Fin n) × Set (Fin k × Fin n)) : ∃ a, RL l a x := by
  refine ⟨fun p => decide ((∃ r, p.val = r.val*l+(x.1 r).val) ∨ ∃ y ∈ x.2, p.val = l*l+(y.1.val*l+y.2.val)), fun r v => ?_, fun r v => ?_⟩
  · have hv := v.isLt
    have hr := r.isLt
    have hi := idx_lt (l := l) (r := r.val) (v := v.val) (by omega) (by omega)
    constructor
    · rintro ⟨h, h2⟩
      rcases of_decide_eq_true h2 with ⟨u, h3⟩ | ⟨u, h3, h4⟩
      · have := (x.1 u).isLt
        obtain ⟨e1, e2⟩ := idx_inj (by omega) (by omega) h3
        rw [show r = u from Fin.ext e1]; exact Fin.ext e2.symm
      · simp only at h4; omega
    · intro h; exact ⟨by omega, decide_eq_true (Or.inl ⟨r, by rw [h]⟩)⟩
  · have hv := v.isLt
    have hr := r.isLt
    have hi := idx_lt (l := l) (r := r.val) (v := v.val) (by omega) (by omega)
    constructor
    · rintro ⟨h, h2⟩
      rcases of_decide_eq_true h2 with ⟨u, h3⟩ | ⟨u, h3, h4⟩
      · have := (x.1 u).isLt
        have := u.isLt
        have := idx_lt (l := l) (r := u.val) (v := (x.1 u).val) (by omega) (by omega)
        simp only at h3; omega
      · have := u.2.isLt
        obtain ⟨e1, e2⟩ := idx_inj (l := l) (by omega) (by omega) (Nat.add_left_cancel h4)
        rw [show (r, v) = u from Prod.ext (Fin.ext e1) (Fin.ext e2)]; exact h3
    · intro h; exact ⟨by omega, decide_eq_true (Or.inr ⟨_, h, rfl⟩)⟩
theorem all_fin2 (k n : ℕ) (p : ℕ → ℕ → Prop) : (∀ r < k, ∀ v < n, p r v) ↔ ∀ y : Fin k × Fin n, p y.1.val y.2.val :=
  ⟨fun h y => h _ y.1.isLt _ y.2.isLt, fun h r hr v hv => h (⟨r, hr⟩, ⟨v, hv⟩)⟩
theorem lab_iff {n k l : ℕ} (hn : n ≤ l) (hk : k ≤ l) (G : SimpleGraph (Fin n)) (hd : DiameterTwo G) (W : ℕ → ℕ)
    (hG : ∀ u v : Fin n, G.Adj u v ↔ AA n W u.val v.val) :
    (∃ a b : Fin (2*(l*l)) → Bool, IvL n k l W (xt a) ∧
      Relation.ReflTransGen (fun a b => MvL n k l W (xt a) (xt b)) a b ∧ AcL n k l (xt b)) ↔ CoversCompletely G k := by
  have dec : ∀ b : Fin (2*(l*l)) → Bool, PL n k l W (xt b) →
      ∃ p : Fin k → Fin n, ∀ r v, xt b (r.val*l+v.val) ↔ p r = v := by
    rintro b ⟨⟨h1, h2⟩, -⟩
    choose f hf hf2 using h1
    refine ⟨fun r => ⟨f r r.isLt, hf r r.isLt⟩, fun r v => ⟨fun h => Fin.ext ?_, fun h => ?_⟩⟩
    · exact h2 r r.isLt _ (hf r r.isLt) _ v.isLt ⟨hf2 r r.isLt, h⟩
    · rw [← h]; exact hf2 r r.isLt
  have tr := reach_transfer (RL (n := n) (k := k) l) (fun a b => MvL n k l W (xt a) (xt b))
    (fun p q => rL G p.1 q.1 ∧ q.2 = p.2 ∪ ocL q.1) (fun b => AcL n k l (xt b)) (fun y => y.2 = Set.univ)
    (by
      rintro a b ⟨p, V⟩ ⟨q, V'⟩ ⟨h1, h2⟩ ⟨h3, h4⟩
      simp only at h1 h2 h3 h4
      unfold MvL rL
      rw [and_assoc, PL_iff l G hd W hG (xt b) q h3]
      refine and_congr Iff.rfl (and_congr ?_ ?_)
      · constructor
        · rintro ⟨r, hr, u, hu, v, hv, ⟨a1, a2, a3⟩, a4⟩
          have b1 := (h1 ⟨r, hr⟩ ⟨u, hu⟩).1 a1
          have b2 := (h3 ⟨r, hr⟩ ⟨v, hv⟩).1 a2
          refine ⟨⟨r, hr⟩, ?_, fun s hs => ?_⟩
          · show G.Adj (p ⟨r, hr⟩) (q ⟨r, hr⟩)
            rw [b1, b2]; exact (hG ⟨u, hu⟩ ⟨v, hv⟩).2 a3
          · have := (a4 s s.isLt (fun e => hs (Fin.ext e)) (p s) (p s).isLt).1 ((h1 s _).2 rfl)
            exact ((h3 s _).1 this).symm
        · rintro ⟨r, a1, a2⟩
          refine ⟨r, r.isLt, p r, (p r).isLt, q r, (q r).isLt, ⟨(h1 _ _).2 rfl, (h3 _ _).2 rfl, (hG _ _).1 a1⟩, ?_⟩
          intro s hs hsr x hx
          have e : p ⟨s, hs⟩ = q ⟨s, hs⟩ := a2 ⟨s, hs⟩ (fun e => hsr (congrArg Fin.val e))
          have c1 := h1 ⟨s, hs⟩ ⟨x, hx⟩
          have c2 := h3 ⟨s, hs⟩ ⟨x, hx⟩
          rw [e] at c1
          exact ⟨fun h => c2.2 (c1.1 h), fun h => c1.2 (c2.1 h)⟩
      · rw [all_fin2 k n (fun r v => (xt b (l*l+(r*l+v)) → (xt a (l*l+(r*l+v)) ∨ xt b (r*l+v))) ∧
          ((xt a (l*l+(r*l+v)) ∨ xt b (r*l+v)) → xt b (l*l+(r*l+v))))]
        rw [Set.ext_iff]
        refine forall_congr' fun y => ?_
        rw [h2, h3, h4]
        simp only [Set.mem_union, ocL, Set.mem_setOf_eq]
        exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩)
    (fun a b h => by
      obtain ⟨p, hp⟩ := dec b h.1
      exact ⟨(p, {y | xt b (l*l+(y.1.val*l+y.2.val))}), hp, fun r v => Iff.rfl⟩)
    (RL_enc hn hk)
    (by
      rintro b ⟨q, V⟩ ⟨h1, h2⟩
      unfold AcL
      rw [all_fin2 k n (fun r v => xt b (l*l+(r*l+v))), Set.eq_univ_iff_forall]
      exact forall_congr' fun y => h2 y.1 y.2)
  rw [CC_iff]
  constructor
  · rintro ⟨a, b, hI, hr, hA⟩
    obtain ⟨p, hp⟩ := dec a hI.1
    have hR : RL l a (p, ocL p) := ⟨hp, fun r v => by
      have := hI.2 r r.isLt v v.isLt
      exact Iff.trans ⟨this.1, this.2⟩ (hp r v)⟩
    refine ⟨p, (PL_iff l G hd W hG _ p hp).1 hI.1, ?_⟩
    obtain ⟨⟨x, V⟩, h2, h3⟩ := (tr a _ hR).1 ⟨b, hr, hA⟩
    simp only at h3
    subst h3
    exact ⟨x, h2⟩
  · rintro ⟨p, hg, x, hx⟩
    obtain ⟨a, hR⟩ := RL_enc hn hk (p, ocL p)
    obtain ⟨b, h2, h3⟩ := (tr a _ hR).2 ⟨_, hx, rfl⟩
    refine ⟨a, b, ⟨(PL_iff l G hd W hG _ p hR.1).2 hg, fun r hr v hv => ?_⟩, h2, h3⟩
    have c1 := hR.1 ⟨r, hr⟩ ⟨v, hv⟩
    have c2 := hR.2 ⟨r, hr⟩ ⟨v, hv⟩
    exact ⟨fun h => c1.2 (c2.1 h), fun h => c2.2 (c1.1 h)⟩
theorem rep_PL {n k l : List Bool → ℕ} {W : List Bool → ℕ → ℕ} {b : List Bool → ℕ → Prop} (hn : RepN (fun z _ => n z))
    (hk : RepN (fun z _ => k z)) (hl : RepN (fun z _ => l z))
    (hW : RW W)
    (hb : RA b) :
    RepP (fun z _ => PL (n z) (k z) (l z) (W z) (b z)) := by
  have v0 := RepN.v0
  have v1 := RepN.v1
  have v2 := RepN.v2
  have P : ∀ {r v}, RepN r → RepN v → RepP (fun z env => b z (r z env * l z + v z env)) :=
    fun hr hv => hb ((hr.mul hl).add hv)
  unfold PL
  refine ((RepP.all hk (RepP.ex hn ?_)).and (RepP.all hk (RepP.all hn (RepP.all hn ?_)))).and
    ((RepP.all hk (RepP.all hk (RepP.all hn ?_))).and
      (rep_GPb (a := fun z v => ∃ r < k z, b z (r*l z+v)) hn hW (fun hu => RepP.ex hk ?_)))
  · exact P v1 v0
  · exact ((P v2 v1).and (P v2 v0)).imp (RepP.eq v1 v0)
  · exact ((P v2 v0).and (P v1 v0)).imp (RepP.eq v2 v1)
  · exact P v0 hu.lft
theorem rep_MvL {n k l : List Bool → ℕ} {W : List Bool → ℕ → ℕ} {a b : List Bool → ℕ → Prop} (hn : RepN (fun z _ => n z))
    (hk : RepN (fun z _ => k z)) (hl : RepN (fun z _ => l z))
    (hW : RW W) (ha : RA a)
    (hb : RA b) :
    RepP (fun z _ => MvL (n z) (k z) (l z) (W z) (a z) (b z)) := by
  have v0 := RepN.v0
  have v1 := RepN.v1
  have v2 := RepN.v2
  have v3 := RepN.v3
  have v4 := v3.lft
  have ll := hl.mul hl
  have A := @rep_AA n W hn hW
  have ix : ∀ {r v}, RepN r → RepN v → RepN (fun z env => r z env * l z + v z env) := fun hr hv => (hr.mul hl).add hv
  unfold MvL
  refine (rep_PL hn hk hl hW hb).and ((RepP.ex hk (RepP.ex hn (RepP.ex hn
    (((ha (ix v2 v1)).and ((hb (ix v2 v0)).and (A v1 v0))).and (RepP.all hk (RepP.imp ?_ (RepP.all hn ?_))))))).and
      (RepP.all hk (RepP.all hn ?_)))
  · exact (RepP.eq v0 v3).not
  · exact ((ha (ix v1 v0)).imp (hb (ix v1 v0))).and ((hb (ix v1 v0)).imp (ha (ix v1 v0)))
  · have e := (ha (ll.add (ix v1 v0))).or (hb (ix v1 v0))
    have f := hb (ll.add (ix v1 v0))
    exact (f.imp e).and (e.imp f)
theorem labelled_inPSPACE : InPSPACE labelledLanguage := by
  refine pspace_of_reach labelledLanguage (fun n => 2*(n*n))
    (fun a b h => by have := Nat.mul_le_mul h h; simp only; omega) ((Pb.const 2).mul (Pb.id.mul Pb.id))
    (fun hu => (RepN.const 2).mul (hu.mul hu))
    (fun l W a => (VV (pn l W) l W ∧ Un (pn l W+1+pn l W*pn l W) l W) ∧
      IvL (pn l W) (l-(pn l W+1+pn l W*pn l W)-1) l W a)
    (fun l W a => AcL (pn l W) (l-(pn l W+1+pn l W*pn l W)-1) l a)
    (fun l W a b => MvL (pn l W) (l-(pn l W+1+pn l W*pn l W)-1) l W a b) ?_ ?_ ?_ ?_
  · intro l W a hl hW ha
    have hn := rep_pn hl hW
    have ho := (hn.add (RepN.const 1)).add (hn.mul hn)
    have hk := (hl.sub ho).sub (RepN.const 1)
    have ix := (RepN.v1.mul hl).add RepN.v0
    have ll := hl.mul hl
    unfold IvL
    refine ((rep_VV hn hl hW).and (rep_Un ho hl hW)).and ((rep_PL hn hk hl hW ha).and (RepP.all hk (RepP.all hn ?_)))
    exact ((ha (ll.add ix)).imp (ha ix)).and ((ha ix).imp (ha (ll.add ix)))
  · intro l W a hl hW ha
    have hn := rep_pn hl hW
    have ho := (hn.add (RepN.const 1)).add (hn.mul hn)
    have hk := (hl.sub ho).sub (RepN.const 1)
    unfold AcL
    refine RepP.all hk (RepP.all hn ?_)
    exact ha ((hl.mul hl).add ((RepN.v1.mul hl).add RepN.v0))
  · intro l W a b hl hW ha hb
    have hn := rep_pn hl hW
    have ho := (hn.add (RepN.const 1)).add (hn.mul hn)
    exact rep_MvL hn ((hl.sub ho).sub (RepN.const 1)) hl hW ha hb
  · intro w
    constructor
    · rintro ⟨n, k, G, hw, hd, hm, m, hk, hc⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := code_facts G (unary k) _ rfl
      obtain ⟨e1, e2⟩ := VV_of G (unary k) _ rfl hd hm
      rw [← hw] at c1 c4 c5 e1 e2
      have hlen : w.length = n+1+n*n+(k+1) := by rw [c1]; simp [unary]
      have u := Un_of w (n+1+n*n) k hlen c5
      obtain ⟨a, b, h1, h3, h4⟩ := (lab_iff (l := w.length) (by omega) (by omega) G hd _ c4).2 (CC_mono G hk hc)
      refine ⟨a, b, ?_, ?_, ?_⟩
      · rw [e1, u.2]; exact ⟨⟨e2, u.1⟩, h1⟩
      · rw [e1, u.2]; exact h3
      · rw [e1, u.2]; exact h4
    · rintro ⟨a, b, hI, h5, h6⟩
      revert hI h5 h6
      generalize pn w.length (fun i => bitv w[i]?) = n
      rintro ⟨⟨h1, h2⟩, h3⟩ h5 h6
      obtain ⟨G, g1, g2, g3, g4⟩ := VV_to w n _ rfl h1
      rw [Un_drop w _ h2] at g4
      have := h2.1
      exact ⟨n, _, G, g4, g2, g3, _, le_rfl, (lab_iff (l := w.length) (by omega) (by omega) G g2 _ g1).1 ⟨a, b, h3, h5, h6⟩⟩
theorem threshold_hard : ∀ K : Set (List Bool), InPSPACE K → Reduces K thresholdLanguage :=
  threshold_hard_of print_threshold
theorem start_hard : ∀ K : Set (List Bool), InPSPACE K → Reduces K startLanguage :=
  start_hard_of print_start
theorem labelled_hard : ∀ K : Set (List Bool), InPSPACE K → Reduces K labelledLanguage :=
  labelled_hard_of print_threshold

end Prove2MeMobileGeneralPositionComplexity.Proof_mobile_cover_complexity

open Prove2MeMobileGeneralPositionComplexity.Proof_mobile_cover_complexity

theorem Prove2MeMobileGeneralPositionComplexity.mobile_cover_complexity :
    PSPACEComplete thresholdLanguage ∧ PSPACEComplete startLanguage ∧
    PSPACEComplete labelledLanguage := ⟨⟨threshold_inPSPACE, threshold_hard⟩, ⟨start_inPSPACE, start_hard⟩,
    ⟨labelled_inPSPACE, labelled_hard⟩⟩
