/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import PostMillenniumProblems.Combinatorics.H54DP
import PostMillenniumProblems.Combinatorics.BunkbedConjecture

/-!
# Correctness of the H54 Transfer-Matrix DP (Problem 19)

Piece 1: Defines `H54 : SimpleGraph (Fin 54)` (`0..50` path, `51 = A`, `52 = B`,
`53 = C` hubs) and proves data-fidelity lemmas:
- `h54_graph_edge_count`: `H54.edgeFinset.card = 130`.
- `h54_spoke_count_eq`: the number of actual spoke edges in `H54` from hub `h`
  to `[s, t]` equals `H54DP.spokeCount h s t`.
-/

namespace PostMillenniumProblems.Combinatorics.H54Correctness

open H54DP

/-- Adjacency predicate for `H54` on `Fin 54`:
- path edges `{i, i + 1}` for `i < 50`,
- spoke edges `{i, 51}` (`hasSpokeA i`), `{i, 52}` (`hasSpokeB i`), `{i, 53}` (`hasSpokeC i`). -/
def h54Adj (a b : Fin 54) : Bool :=
  (a.1 < 50 && b.1 == a.1 + 1) ||
  (b.1 < 50 && a.1 == b.1 + 1) ||
  (a.1 < 51 && ((b.1 == 51 && hasSpokeA a.1) ||
                (b.1 == 52 && hasSpokeB a.1) ||
                (b.1 == 53 && hasSpokeC a.1))) ||
  (b.1 < 51 && ((a.1 == 51 && hasSpokeA b.1) ||
                (a.1 == 52 && hasSpokeB b.1) ||
                (a.1 == 53 && hasSpokeC b.1)))

/-- The 54-vertex, 130-edge counterexample graph `H54`. -/
def H54 : SimpleGraph (Fin 54) where
  Adj a b := h54Adj a b = true
  symm := ⟨by
    intro a b h
    simp only [h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
    rcases h with (((h1 | h2) | h3) | h4)
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inl (Or.inl h2))
    · exact Or.inr h3
    · exact Or.inl (Or.inr h4)⟩
  loopless := ⟨by
    intro a h
    simp only [h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    rcases h with (((⟨_, h1⟩ | ⟨_, h2⟩) | ⟨h3, h4⟩) | ⟨h3, h4⟩)
    · omega
    · omega
    · rcases h4 with (⟨h4, _⟩ | ⟨h4, _⟩) | ⟨h4, _⟩ <;> omega
    · rcases h4 with (⟨h4, _⟩ | ⟨h4, _⟩) | ⟨h4, _⟩ <;> omega⟩

instance : DecidableRel H54.Adj := fun a b => inferInstanceAs (Decidable (h54Adj a b = true))

/-- Spoke predicate for hub `h : Fin 3`. -/
def hasSpoke (h : Fin 3) (i : ℕ) : Bool :=
  match h.1 with
  | 0 => hasSpokeA i
  | 1 => hasSpokeB i
  | _ => hasSpokeC i

/-- Actual spoke-edge set from hub `h : Fin 3` (`0=A, 1=B, 2=C`) to `[s, t]` in `H54`. -/
def h54SpokeEdges (h : Fin 3) (s t : ℕ) : Finset (Sym2 (Fin 54)) :=
  H54.edgeFinset.filter fun e =>
    ∃ i : Fin 51, s ≤ i.1 ∧ i.1 ≤ t ∧ e = s(⟨i.1, by omega⟩, ⟨51 + h.1, by omega⟩)

/-- Data-fidelity lemma: for every hub `h : Fin 3` and every interval `[s, t] ⊆ [0, 50]`,
the number of spoke edges in `H54` between `h` and `[s, t]` equals `spokeCount h.1 s t`. -/
theorem h54_spoke_count_eq (h : Fin 3) (s t : ℕ) (hs : s ≤ t) (ht : t < N) :
    (h54SpokeEdges h s t).card = spokeCount h.1 s t := by
  have hN : N = 51 := rfl
  let f : ℕ → Sym2 (Fin 54) := fun k =>
    if hk : s + k < 51 then s(⟨s + k, by omega⟩, ⟨51 + h.1, by omega⟩) else s(0, 0)
  let S : Finset ℕ := (Finset.range (t + 1 - s)).filter (fun k => hasSpoke h (s + k) = true)
  have h_eq : h54SpokeEdges h s t = S.image f := by
    ext e
    simp only [h54SpokeEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
      Finset.mem_image, S]
    constructor
    · rintro ⟨he_adj, i, hsi, hit, rfl⟩
      refine ⟨i.1 - s, ⟨Finset.mem_range.mpr (by omega), ?_⟩, ?_⟩
      · have h_adj : H54.Adj ⟨i.1, by omega⟩ ⟨51 + h.1, by omega⟩ := he_adj
        simp only [H54, h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h_adj
        have hi_lt : i.1 < 51 := i.2
        have h_sp : hasSpoke h i.1 = true := by
          rcases h_adj with (((⟨_, h1⟩ | ⟨_, h2⟩) | ⟨_, h4⟩) | ⟨h3, _⟩)
          · have := i.2; omega
          · have := i.2; omega
          · rcases h4 with (⟨h4, hsp⟩ | ⟨h4, hsp⟩) | ⟨h4, hsp⟩ <;>
              fin_cases h <;> simp_all [hasSpoke]
          · omega
        simpa [Nat.add_sub_cancel' hsi] using h_sp
      · simp only [f, Nat.add_sub_cancel' hsi, i.2, ↓reduceDIte]
    · rintro ⟨k, ⟨hk_rng, hk_sp⟩, rfl⟩
      have hkt : k < t + 1 - s := Finset.mem_range.mp hk_rng
      have hk_lt : s + k < 51 := by omega
      simp only [f, hk_lt, ↓reduceDIte]
      refine ⟨?_, ⟨s + k, hk_lt⟩, by simp, by simp; omega, rfl⟩
      change h54Adj ⟨s + k, by omega⟩ ⟨51 + h.1, by omega⟩ = true
      simp only [h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
      left; right
      refine ⟨decide_eq_true hk_lt, ?_⟩
      fin_cases h <;> simp_all [hasSpoke]
  rw [h_eq, Finset.card_image_of_injOn]
  · simp only [S, spokeCount, List.countP_eq_length_filter]
    have h_l : (List.range (t + 1 - s)).Nodup := List.nodup_range
    rw [← List.toFinset_card_of_nodup (h_l.filter _)]
    congr 1
    ext k
    simp
    fin_cases h <;> simp [hasSpoke]
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    have h1 : s + k₁ < 51 := by omega
    have h2 : s + k₂ < 51 := by omega
    simp only [f, h1, h2, ↓reduceDIte, Sym2.eq_iff] at heq
    rcases heq with ⟨ha, _⟩ | ⟨ha, _⟩
    · have := congrArg Fin.val ha; simp at this; omega
    · have := congrArg Fin.val ha; simp at this; omega

/-- `H54` has exactly `130` edges: `50` path edges plus `20 + 30 + 30` spoke edges. -/
theorem h54_graph_edge_count : H54.edgeFinset.card = 130 := by
  let pathEdges : Finset (Sym2 (Fin 54)) :=
    (Finset.range 50).image (fun i =>
      if hi : i < 50 then s(⟨i, by omega⟩, ⟨i + 1, by omega⟩) else s(0, 0))
  have h_path_card : pathEdges.card = 50 := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_range 50
    · intro i hi j hj heq
      rw [Finset.mem_coe, Finset.mem_range] at hi hj
      simp only [hi, hj, ↓reduceDIte, Sym2.eq_iff] at heq
      rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
      · have := congrArg Fin.val ha; simp at this; exact this
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; simp at *; omega
  have h_union : H54.edgeFinset =
      pathEdges ∪ (h54SpokeEdges 0 0 50 ∪ (h54SpokeEdges 1 0 50 ∪ h54SpokeEdges 2 0 50)) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_union,
        Finset.mem_image, Finset.mem_range, h54SpokeEdges, Finset.mem_filter,
        SimpleGraph.mem_edgeFinset, pathEdges]
      constructor
      · intro hadj
        have hadj' : h54Adj a b = true := hadj
        simp only [h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hadj'
        rcases hadj' with (((⟨ha, hb⟩ | ⟨hb, ha⟩) | ⟨ha, hb⟩) | ⟨hb, ha⟩)
        · left; refine ⟨a.1, ha, ?_⟩
          simp [ha, Fin.ext_iff, hb]
        · left; refine ⟨b.1, hb, ?_⟩
          simp [hb, Fin.ext_iff, ha]
        · right
          rcases hb with (⟨hb51, hsp⟩ | ⟨hb52, hsp⟩) | ⟨hb53, hsp⟩
          · left; exact ⟨hadj, ⟨a.1, ha⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, hb51]⟩
          · right; left; exact ⟨hadj, ⟨a.1, ha⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, hb52]⟩
          · right; right; exact ⟨hadj, ⟨a.1, ha⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, hb53]⟩
        · right
          rcases ha with (⟨ha51, hsp⟩ | ⟨ha52, hsp⟩) | ⟨ha53, hsp⟩
          · left; exact ⟨hadj, ⟨b.1, hb⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, ha51]⟩
          · right; left; exact ⟨hadj, ⟨b.1, hb⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, ha52]⟩
          · right; right; exact ⟨hadj, ⟨b.1, hb⟩, Nat.zero_le _, by omega, by simp [Fin.ext_iff, ha53]⟩
      · rintro (⟨i, hi, heq⟩ | ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩)
        · simp only [hi, ↓reduceDIte, Sym2.eq_iff] at heq
          change h54Adj a b = true
          simp only [h54Adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left; left; left; exact ⟨by rw [← ha]; exact hi, by rw [← ha, ← hb]⟩
          · left; left; right; exact ⟨by rw [← ha]; exact hi, by rw [← ha, ← hb]⟩
        · exact h0
        · exact h1
        · exact h2
  have h_disj_p : Disjoint pathEdges (h54SpokeEdges 0 0 50 ∪ (h54SpokeEdges 1 0 50 ∪ h54SpokeEdges 2 0 50)) := by
    rw [Finset.disjoint_left]
    intro e hp hs
    simp only [pathEdges, Finset.mem_image, Finset.mem_range] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    simp only [hi, ↓reduceDIte] at hs
    simp only [Finset.mem_union, h54SpokeEdges, Finset.mem_filter, Sym2.eq_iff] at hs
    rcases hs with ⟨_, j, _, _, h⟩ | ⟨_, j, _, _, h⟩ | ⟨_, j, _, _, h⟩ <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;> simp at * <;> omega
  have h_disj_0 : Disjoint (h54SpokeEdges 0 0 50) (h54SpokeEdges 1 0 50 ∪ h54SpokeEdges 2 0 50) := by
    rw [Finset.disjoint_left]
    intro e h0 h12
    simp only [h54SpokeEdges, Finset.mem_filter] at h0
    obtain ⟨_, i, _, _, rfl⟩ := h0
    simp only [Finset.mem_union, h54SpokeEdges, Finset.mem_filter, Sym2.eq_iff] at h12
    rcases h12 with ⟨_, j, _, _, h⟩ | ⟨_, j, _, _, h⟩ <;>
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      have := congrArg Fin.val h1 <;> have := congrArg Fin.val h2 <;> simp at * <;> omega
  have h_disj_12 : Disjoint (h54SpokeEdges 1 0 50) (h54SpokeEdges 2 0 50) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [h54SpokeEdges, Finset.mem_filter] at h1 h2
    obtain ⟨_, i, _, _, rfl⟩ := h1
    obtain ⟨_, j, _, _, hj⟩ := h2
    rw [Sym2.eq_iff] at hj
    rcases hj with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have := congrArg Fin.val ha; have := congrArg Fin.val hb; simp at *
    · have := congrArg Fin.val ha; have := congrArg Fin.val hb; simp at *; omega
  rw [h_union, Finset.card_union_of_disjoint h_disj_p,
    Finset.card_union_of_disjoint h_disj_0, Finset.card_union_of_disjoint h_disj_12,
    h_path_card,
    h54_spoke_count_eq 0 0 50 (Nat.zero_le _) (by decide),
    h54_spoke_count_eq 1 0 50 (Nat.zero_le _) (by decide),
    h54_spoke_count_eq 2 0 50 (Nat.zero_le _) (by decide)]
  decide

/-- Prefix edge set `E_t` for `t : ℕ`: all edges of `H54` whose endpoints lie in
`{0..t} ∪ {51, 52, 53}`. -/
def prefixEdges (t : ℕ) : Finset (Sym2 (Fin 54)) :=
  H54.edgeFinset.filter fun e => ∀ v ∈ e, v.1 ≤ t ∨ 51 ≤ v.1

/-- The five terminal vertices `{A, B, C, u, v}` in `Fin 54`:
`0 ↦ 51 (A)`, `1 ↦ 52 (B)`, `2 ↦ 53 (C)`, `3 ↦ 0 (u)`, `4 ↦ 50 (v)`. -/
def terminalIdx (i : Fin 5) : Fin 54 :=
  match i.1 with
  | 0 => ⟨51, by decide⟩
  | 1 => ⟨52, by decide⟩
  | 2 => ⟨53, by decide⟩
  | 3 => ⟨0, by decide⟩
  | _ => ⟨50, by decide⟩

/-- Canonical RGS of the connectivity partition on `{A, B, C, u, v}` induced by
an edge subset `S : Finset (Sym2 (Fin 54))`. -/
noncomputable def inducedPartition (S : Finset (Sym2 (Fin 54))) : RGS :=
  let _ := Classical.propDecidable
  let G := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))
  let raw : List ℕ := (List.finRange 5).map fun i =>
    (List.finRange 5).findIdx (fun j => decide (G.Reachable (terminalIdx i) (terminalIdx j)))
  normalizeRGS raw

/-- Mathematical `D_t(π)` at `a = c = 1`: the number of subsets `S ⊆ prefixEdges t`
whose induced connectivity partition on `{A, B, C, u, v}` is `π`. -/
noncomputable def mathD (t : ℕ) (π : RGS) : ℕ :=
  let _ := Classical.propDecidable
  ((prefixEdges t).powerset.filter (fun S => inducedPartition S == π)).card

/-- At `t = 50`, `prefixEdges 50` is the entire edge set `H54.edgeFinset`. -/
theorem prefixEdges_50 : prefixEdges 50 = H54.edgeFinset := by
  ext e
  simp only [prefixEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
  exact ⟨fun h => h.1, fun h => ⟨h, fun v _ => by have := v.2; omega⟩⟩

/-- Consequently, `(prefixEdges 50).card = 130`. -/
theorem prefixEdges_card_50 : (prefixEdges 50).card = 130 := by
  rw [prefixEdges_50, h54_graph_edge_count]

/-- At `t = 0`, `prefixEdges 0` consists of exactly the two spokes `{0, A}` and `{0, C}`. -/
theorem prefixEdges_0 :
    prefixEdges 0 = {s(⟨0, by decide⟩, ⟨51, by decide⟩), s(⟨0, by decide⟩, ⟨53, by decide⟩)} := by
  decide

set_option maxHeartbeats 2000000 in
private lemma normalizeRGS_mem_allPartitions_of_lt5 :
    ∀ (a b c d e : Fin 5), normalizeRGS [a.1, b.1, c.1, d.1, e.1] ∈ allPartitions := by
  decide

private lemma findIdx_lt_five (S : Finset (Sym2 (Fin 54))) (i : Fin 5) :
    (let _inst := Classical.propDecidable
     (List.finRange 5).findIdx
       (fun j => decide ((SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Reachable
         (terminalIdx i) (terminalIdx j)))) < 5 := by
  let _inst := Classical.propDecidable
  have hmem : i ∈ List.finRange 5 := List.mem_finRange i
  have hsat : decide ((SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Reachable
      (terminalIdx i) (terminalIdx i)) = true := by simp
  have hlt := List.findIdx_lt_length_of_exists (p := fun j =>
    decide ((SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Reachable
      (terminalIdx i) (terminalIdx j))) ⟨i, hmem, hsat⟩
  simpa using hlt

/-- Every `inducedPartition S` belongs to `allPartitions`. -/
theorem inducedPartition_mem_allPartitions (S : Finset (Sym2 (Fin 54))) :
    inducedPartition S ∈ allPartitions := by
  let _inst := Classical.propDecidable
  let f : Fin 5 → Fin 5 := fun i =>
    ⟨(List.finRange 5).findIdx
      (fun j => decide ((SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Reachable
        (terminalIdx i) (terminalIdx j))),
     findIdx_lt_five S i⟩
  have hraw : (List.finRange 5).map (fun i =>
      (List.finRange 5).findIdx
        (fun j => decide ((SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Reachable
          (terminalIdx i) (terminalIdx j)))) =
      [(f 0).1, (f 1).1, (f 2).1, (f 3).1, (f 4).1] := by
    simp [f, List.finRange_succ]
  show normalizeRGS _ ∈ allPartitions
  rw [hraw]
  exact normalizeRGS_mem_allPartitions_of_lt5 (f 0) (f 1) (f 2) (f 3) (f 4)

/-- Mass conservation for `mathD t`: summing `mathD t π` over all 52 partitions gives `2 ^ |E_t|`. -/
theorem mathD_sum_eq (t : ℕ) :
    allPartitions.toFinset.sum (mathD t) = 2 ^ (prefixEdges t).card := by
  have hmaps : ∀ S ∈ (prefixEdges t).powerset, inducedPartition S ∈ allPartitions.toFinset := by
    intro S _
    exact List.mem_toFinset.mpr (inducedPartition_mem_allPartitions S)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (prefixEdges t).powerset)
    (t := allPartitions.toFinset) (g := inducedPartition) hmaps (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_powerset] at hfib
  convert hfib using 2 with π _
  simp [mathD, beq_iff_eq]

private lemma reachable_empty_iff (a b : Fin 54) :
    (SimpleGraph.fromEdgeSet (∅ : Set (Sym2 (Fin 54)))).Reachable a b ↔ a = b := by
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => rfl
    | cons hadj _ => simp at hadj
  · rintro rfl; exact SimpleGraph.Reachable.refl _

private lemma reachable_singleton_iff (e : Sym2 (Fin 54)) (a b : Fin 54) :
    (SimpleGraph.fromEdgeSet ({e} : Set (Sym2 (Fin 54)))).Reachable a b ↔
      a = b ∨ (a ≠ b ∧ s(a, b) = e) := by
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => exact Or.inl rfl
    | @cons u v w hadj _ ih =>
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff] at hadj
      rcases hadj with ⟨rfl, hne⟩
      rcases ih with rfl | ⟨_, heq⟩
      · exact Or.inr ⟨hne, rfl⟩
      · have : u = w := by
          have := Sym2.eq_iff.mp heq
          rcases this with ⟨huv, _⟩ | ⟨_, hwu⟩
          · exact absurd huv.symm hne
          · exact hwu.symm
        exact Or.inl this
  · rintro (rfl | ⟨hne, rfl⟩)
    · exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.fromEdgeSet_adj, hne])

private lemma reachable_pair_AC_iff (a b : Fin 54) :
    (SimpleGraph.fromEdgeSet ({s(⟨0, by decide⟩, ⟨51, by decide⟩),
      s(⟨0, by decide⟩, ⟨53, by decide⟩)} : Set (Sym2 (Fin 54)))).Reachable a b ↔
      a = b ∨ (a ∈ ({⟨0, by decide⟩, ⟨51, by decide⟩, ⟨53, by decide⟩} : Finset (Fin 54)) ∧
        b ∈ ({⟨0, by decide⟩, ⟨51, by decide⟩, ⟨53, by decide⟩} : Finset (Fin 54))) := by
  let S : Finset (Fin 54) := {⟨0, by decide⟩, ⟨51, by decide⟩, ⟨53, by decide⟩}
  constructor
  · intro ⟨w⟩
    induction w with
    | nil => exact Or.inl rfl
    | @cons u v w hadj _ ih =>
      simp only [SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff] at hadj
      have hu : u ∈ S := by
        rcases hadj with ⟨(⟨rfl, _⟩ | ⟨rfl, _⟩) | (⟨rfl, _⟩ | ⟨rfl, _⟩), _⟩ <;> decide
      have hv : v ∈ S := by
        rcases hadj with ⟨(⟨_, rfl⟩ | ⟨_, rfl⟩) | (⟨_, rfl⟩ | ⟨_, rfl⟩), _⟩ <;> decide
      rcases ih with rfl | ⟨_, hw⟩
      · exact Or.inr ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hw⟩
  · rintro (rfl | ⟨ha, hb⟩)
    · exact SimpleGraph.Reachable.refl _
    · have h0 : ∀ x ∈ S, (SimpleGraph.fromEdgeSet ({s(⟨0, by decide⟩, ⟨51, by decide⟩),
          s(⟨0, by decide⟩, ⟨53, by decide⟩)} : Set (Sym2 (Fin 54)))).Reachable
          ⟨0, by decide⟩ x := by
        intro x hx
        fin_cases hx
        · exact SimpleGraph.Reachable.refl _
        · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.fromEdgeSet_adj])
        · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.fromEdgeSet_adj])
      exact (h0 a ha).symm.trans (h0 b hb)

private lemma inducedPartition_eq_of_iff (S : Finset (Sym2 (Fin 54)))
    (p : Fin 5 → Fin 5 → Bool)
    (hp : ∀ i j : Fin 5, (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Reachable
      (terminalIdx i) (terminalIdx j) ↔ p i j = true) :
    inducedPartition S = normalizeRGS ((List.finRange 5).map fun i =>
      (List.finRange 5).findIdx (fun j => p i j)) := by
  simp only [inducedPartition]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  ext j
  simp [hp i j]

/-- `t = 0` anchor: `mathD 0` is `1` on the four partitions `[0,1,2,3,4]`, `[0,1,2,0,3]`,
`[0,1,2,2,3]`, `[0,1,0,0,2]`, and `0` on all other partitions. -/
theorem mathD_0_eq (π : RGS) :
    mathD 0 π =
      (if π = [0, 1, 2, 3, 4] then 1 else 0) +
      (if π = [0, 1, 2, 0, 3] then 1 else 0) +
      (if π = [0, 1, 2, 2, 3] then 1 else 0) +
      (if π = [0, 1, 0, 0, 2] then 1 else 0) := by
  have hp : (prefixEdges 0).powerset =
      {∅, {s(⟨0, by decide⟩, ⟨51, by decide⟩)}, {s(⟨0, by decide⟩, ⟨53, by decide⟩)},
       {s(⟨0, by decide⟩, ⟨51, by decide⟩), s(⟨0, by decide⟩, ⟨53, by decide⟩)}} := by
    rw [prefixEdges_0, Finset.powerset_insert]
    ext S
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_powerset, Finset.subset_singleton_iff,
      Finset.mem_insert, Finset.mem_singleton]
    aesop
  have h1 : inducedPartition ∅ = [0, 1, 2, 3, 4] := by
    rw [inducedPartition_eq_of_iff _ (fun i j => decide (terminalIdx i = terminalIdx j))
      (fun i j => by simp)]
    rfl
  have h2 : inducedPartition {s(⟨0, by decide⟩, ⟨51, by decide⟩)} = [0, 1, 2, 0, 3] := by
    rw [inducedPartition_eq_of_iff _
      (fun i j => decide (terminalIdx i = terminalIdx j ∨
        (terminalIdx i ≠ terminalIdx j ∧
          s(terminalIdx i, terminalIdx j) = s(⟨0, by decide⟩, ⟨51, by decide⟩))))
      (fun i j => by simp [reachable_singleton_iff])]
    rfl
  have h3 : inducedPartition {s(⟨0, by decide⟩, ⟨53, by decide⟩)} = [0, 1, 2, 2, 3] := by
    rw [inducedPartition_eq_of_iff _
      (fun i j => decide (terminalIdx i = terminalIdx j ∨
        (terminalIdx i ≠ terminalIdx j ∧
          s(terminalIdx i, terminalIdx j) = s(⟨0, by decide⟩, ⟨53, by decide⟩))))
      (fun i j => by simp [reachable_singleton_iff])]
    rfl
  have h4 : inducedPartition {s(⟨0, by decide⟩, ⟨51, by decide⟩), s(⟨0, by decide⟩, ⟨53, by decide⟩)} =
      [0, 1, 0, 0, 2] := by
    rw [inducedPartition_eq_of_iff _
      (p := fun i j => decide (terminalIdx i = terminalIdx j ∨
        (terminalIdx i ∈ ({0, 51, 53} : Finset (Fin 54)) ∧
         terminalIdx j ∈ ({0, 51, 53} : Finset (Fin 54)))))
      (fun i j => by
        simp only [Finset.coe_insert, Finset.coe_singleton, reachable_pair_AC_iff,
          decide_eq_true_iff]
        rfl)]
    rfl
  simp only [mathD, hp, Finset.filter_insert, Finset.filter_singleton, h1, h2, h3, h4, beq_iff_eq]
  by_cases c1 : ([0, 1, 2, 3, 4] : RGS) = π
  · subst c1; simp
  · by_cases c2 : ([0, 1, 2, 0, 3] : RGS) = π
    · subst c2; simp
    · by_cases c3 : ([0, 1, 2, 2, 3] : RGS) = π
      · subst c3; simp
      · by_cases c4 : ([0, 1, 0, 0, 2] : RGS) = π
        · subst c4; simp
        · simp [c1, c2, c3, c4, Ne.symm c1, Ne.symm c2, Ne.symm c3, Ne.symm c4]

/-- The new edges added when advancing from `prefixEdges t` to `prefixEdges (t + 1)`:
the path edge `{t, t + 1}` and all spokes incident to `t + 1`. -/
def stepEdges (t : ℕ) : Finset (Sym2 (Fin 54)) :=
  (prefixEdges (t + 1)) \ (prefixEdges t)

theorem disjoint_prefixEdges_stepEdges (t : ℕ) :
    Disjoint (prefixEdges t) (stepEdges t) :=
  Finset.disjoint_sdiff

theorem prefixEdges_succ (t : ℕ) :
    prefixEdges (t + 1) = prefixEdges t ∪ stepEdges t := by
  rw [stepEdges, Finset.union_sdiff_of_subset]
  intro e he
  simp only [prefixEdges, Finset.mem_filter] at he ⊢
  refine ⟨he.1, fun v hv => ?_⟩
  rcases he.2 v hv with h | h
  · exact Or.inl (Nat.le_succ_of_le h)
  · exact Or.inr h

/-- The path edge `{i, i + 1}` in `Fin 54` (valid for `i < 53`). -/
def pathEdge (i : ℕ) (hi : i + 1 < 54 := by omega) : Sym2 (Fin 54) :=
  s(⟨i, by omega⟩, ⟨i + 1, hi⟩)

/-- For `S : Finset (Sym2 (Fin 54))` and `t < 51`, `lastComponentStart S t` is the smallest
`s ≤ t` such that every path edge `{i, i + 1}` for `s ≤ i < t` belongs to `S`. -/
def lastComponentStart (S : Finset (Sym2 (Fin 54))) (t : ℕ) (_ht : t < 51) : ℕ :=
  ((Finset.range (t + 1)).filter fun s =>
    ∀ i ∈ Finset.Ico s t, ∃ hi : i + 1 < 54, pathEdge i hi ∈ S).min'
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self t),
      fun i hi => by simp at hi⟩⟩

theorem lastComponentStart_le (S : Finset (Sym2 (Fin 54))) (t : ℕ) (ht : t < 51) :
    lastComponentStart S t ht ≤ t := by
  have hmem := Finset.min'_mem ((Finset.range (t + 1)).filter fun s =>
    ∀ j ∈ Finset.Ico s t, ∃ hj : j + 1 < 54, pathEdge j hj ∈ S)
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self t),
      fun j hj => by simp at hj⟩⟩
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hmem).1)

theorem pathEdge_mem_of_lastComponentStart_le (S : Finset (Sym2 (Fin 54))) (t : ℕ) (ht : t < 51)
    {i : ℕ} (hi1 : lastComponentStart S t ht ≤ i) (hi2 : i < t) :
    ∃ hi : i + 1 < 54, pathEdge i hi ∈ S := by
  have hmem := Finset.min'_mem ((Finset.range (t + 1)).filter fun s =>
    ∀ j ∈ Finset.Ico s t, ∃ hj : j + 1 < 54, pathEdge j hj ∈ S)
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self t),
      fun j hj => by simp at hj⟩⟩
  exact (Finset.mem_filter.mp hmem).2 i (Finset.mem_Ico.mpr ⟨hi1, hi2⟩)

theorem pathEdge_pred_notMem_lastComponentStart (S : Finset (Sym2 (Fin 54))) (t : ℕ) (ht : t < 51)
    (hpos : 0 < lastComponentStart S t ht) :
    ∀ hi : lastComponentStart S t ht - 1 + 1 < 54, pathEdge (lastComponentStart S t ht - 1) hi ∉ S := by
  intro hi hmem
  set s := lastComponentStart S t ht
  have hs_le : s ≤ t := lastComponentStart_le S t ht
  have hmin : s ≤ s - 1 := by
    apply Finset.min'_le
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun j hj => ?_⟩
    rw [Finset.mem_Ico] at hj
    by_cases hjs : j = s - 1
    · subst hjs; exact ⟨hi, hmem⟩
    · exact pathEdge_mem_of_lastComponentStart_le S t ht (by omega) hj.2
  omega

/-- Every `blockRGS mask s t` produced by `H54DP` is a canonical partition in `allPartitions`. -/
theorem blockRGS_mem_allPartitions :
    ∀ (mask : Fin 8) (s t : Fin 51), blockRGS mask.1 s.1 t.1 ∈ allPartitions := by
  have h32 : ∀ b0 b1 b2 b3 b4 : Bool,
      normalizeRGS [if b0 then 0 else 1, if b1 then 0 else 2, if b2 then 0 else 3,
        if b3 then 0 else 4, if b4 then 0 else 5] ∈ allPartitions := by
    decide
  intro mask s t
  exact h32 (mask.1 &&& 1 != 0) (mask.1 &&& 2 != 0) (mask.1 &&& 4 != 0) (s.1 == 0) (t.1 == N - 1)

/-- Canonical block edge set on `[s, t]` with hub mask `mask`: all path edges `{i, i+1}` for
`s ≤ i < t`, plus a spoke from `t` to each hub `h ∈ {A, B, C}` enabled in `mask`. -/
def blockEdgeSet (mask : Fin 8) (s t : ℕ) (_hs : s ≤ t) (ht : t < 51) :
    Finset (Sym2 (Fin 54)) :=
  ((Finset.Ico s t).attach.map
    ⟨fun ⟨i, hi⟩ => pathEdge i (by have := (Finset.mem_Ico.mp hi).2; omega),
     fun ⟨i, hi⟩ ⟨j, hj⟩ h => by
       have hi' := (Finset.mem_Ico.mp hi).2
       have hj' := (Finset.mem_Ico.mp hj).2
       simp only [pathEdge, Sym2.eq_iff, Fin.ext_iff] at h
       rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
       · exact Subtype.ext h1
       · omega⟩) ∪
  (if mask.1 &&& 1 != 0 then {s(⟨t, by omega⟩, ⟨51, by decide⟩)} else ∅) ∪
  (if mask.1 &&& 2 != 0 then {s(⟨t, by omega⟩, ⟨52, by decide⟩)} else ∅) ∪
  (if mask.1 &&& 4 != 0 then {s(⟨t, by omega⟩, ⟨53, by decide⟩)} else ∅)

private def inBlockTerm (mask : Fin 8) (s t : ℕ) (i : Fin 5) : Bool :=
  match i.1 with
  | 0 => mask.1 &&& 1 != 0
  | 1 => mask.1 &&& 2 != 0
  | 2 => mask.1 &&& 4 != 0
  | 3 => s == 0
  | _ => t == N - 1

private def inBlockVertex (mask : Fin 8) (s t : ℕ) (v : Fin 54) : Prop :=
  (s ≤ v.1 ∧ v.1 ≤ t) ∨
  (v.1 = 51 ∧ (mask.1 &&& 1 != 0) = true) ∨
  (v.1 = 52 ∧ (mask.1 &&& 2 != 0) = true) ∨
  (v.1 = 53 ∧ (mask.1 &&& 4 != 0) = true)

/-- General invariance lemma: any edge set `S` whose edges stay inside `inBlockVertex mask s t`
and which connects every active terminal `terminalIdx k` to `t` induces `blockRGS mask.1 s t`. -/
theorem inducedPartition_eq_blockRGS_of_spanning (mask : Fin 8) (s t : ℕ) (hs : s ≤ t) (ht : t < 51)
    (S : Finset (Sym2 (Fin 54)))
    (hB_edge : ∀ u v : Fin 54,
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Adj u v →
      inBlockVertex mask s t u ∧ inBlockVertex mask s t v)
    (hreach_t : ∀ k : Fin 5, inBlockTerm mask s t k = true →
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Reachable
        (terminalIdx k) ⟨t, by omega⟩) :
    blockRGS mask.1 s t = inducedPartition S := by
  have hB_term : ∀ k : Fin 5, inBlockVertex mask s t (terminalIdx k) ↔
      inBlockTerm mask s t k = true := by
    intro k
    fin_cases k <;> simp [inBlockVertex, terminalIdx, inBlockTerm, N] <;> omega
  have hreach_fwd : ∀ x y : Fin 54,
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Reachable x y →
      x = y ∨ (inBlockVertex mask s t x ∧ inBlockVertex mask s t y) := by
    intro x y ⟨w⟩
    induction w with
    | nil => exact Or.inl rfl
    | @cons u v w hadj _ ih =>
      obtain ⟨hu, hv⟩ := hB_edge u v hadj
      rcases ih with rfl | ⟨_, hw⟩
      · exact Or.inr ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hw⟩
  have hreach : ∀ i j : Fin 5,
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Reachable
        (terminalIdx i) (terminalIdx j) ↔
      (i = j ∨ (inBlockTerm mask s t i = true ∧ inBlockTerm mask s t j = true)) := by
    intro i j
    constructor
    · intro h
      rcases hreach_fwd (terminalIdx i) (terminalIdx j) h with heq | ⟨hi, hj⟩
      · exact Or.inl (by fin_cases i <;> fin_cases j <;> simp [terminalIdx, Fin.ext_iff] at heq ⊢)
      · exact Or.inr ⟨(hB_term i).mp hi, (hB_term j).mp hj⟩
    · rintro (rfl | ⟨hi, hj⟩)
      · exact SimpleGraph.Reachable.refl _
      · exact (hreach_t i hi).trans (hreach_t j hj).symm
  rw [inducedPartition_eq_of_iff _
    (fun i j => decide (i = j ∨ (inBlockTerm mask s t i = true ∧ inBlockTerm mask s t j = true)))
    (fun i j => by rw [hreach i j]; simp)]
  have h32 : ∀ b0 b1 b2 b3 b4 : Bool,
      normalizeRGS [if b0 then 0 else 1, if b1 then 0 else 2, if b2 then 0 else 3,
        if b3 then 0 else 4, if b4 then 0 else 5] =
      normalizeRGS ((List.finRange 5).map fun i =>
        (List.finRange 5).findIdx fun j =>
          decide (i = j ∨
            ((match i.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) = true ∧
             (match j.1 with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | _ => b4) = true))) := by
    decide
  exact h32 (mask.1 &&& 1 != 0) (mask.1 &&& 2 != 0) (mask.1 &&& 4 != 0) (s == 0) (t == N - 1)

/-- `blockRGS mask s t` equals `inducedPartition (blockEdgeSet mask s t hs ht)`. -/
theorem blockRGS_eq_inducedPartition (mask : Fin 8) (s t : ℕ) (hs : s ≤ t) (ht : t < 51) :
    blockRGS mask.1 s t = inducedPartition (blockEdgeSet mask s t hs ht) := by
  apply inducedPartition_eq_blockRGS_of_spanning mask s t hs ht (blockEdgeSet mask s t hs ht)
  · intro u v hadj
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    rcases hadj with ⟨hmem, _⟩
    have hsub : ∀ {a b : Fin 54}, s(a, b) ∈ blockEdgeSet mask s t hs ht →
        inBlockVertex mask s t a ∧ inBlockVertex mask s t b := by
      intro a b hab
      simp only [blockEdgeSet, Finset.mem_union, Finset.mem_map, Finset.mem_attach, true_and,
        Subtype.exists, Finset.mem_Ico] at hab
      rcases hab with ((⟨i, hi, heq⟩ | h1) | h2) | h3
      · simp only [Function.Embedding.coeFn_mk, pathEdge, Sym2.eq_iff, Fin.ext_iff] at heq
        rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> constructor <;> left <;> omega
      · split_ifs at h1 with hm1
        · simp only [Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff] at h1
          rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inr (Or.inl ⟨hb, hm1⟩)⟩
          · exact ⟨Or.inr (Or.inl ⟨ha, hm1⟩), Or.inl ⟨by omega, by omega⟩⟩
        · simp at h1
      · split_ifs at h2 with hm2
        · simp only [Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff] at h2
          rcases h2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inl ⟨hb, hm2⟩))⟩
          · exact ⟨Or.inr (Or.inr (Or.inl ⟨ha, hm2⟩)), Or.inl ⟨by omega, by omega⟩⟩
        · simp at h2
      · split_ifs at h3 with hm3
        · simp only [Finset.mem_singleton, Sym2.eq_iff, Fin.ext_iff] at h3
          rcases h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact ⟨Or.inl ⟨by omega, by omega⟩, Or.inr (Or.inr (Or.inr ⟨hb, hm3⟩))⟩
          · exact ⟨Or.inr (Or.inr (Or.inr ⟨ha, hm3⟩)), Or.inl ⟨by omega, by omega⟩⟩
        · simp at h3
    exact hsub hmem
  · have hpath : ∀ k : ℕ, s ≤ k → k ≤ t → ∀ hk : k < 54,
        (SimpleGraph.fromEdgeSet (blockEdgeSet mask s t hs ht : Set (Sym2 (Fin 54)))).Reachable
          ⟨k, hk⟩ ⟨t, by omega⟩ := by
      intro k hk1 hk2 hk
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk2
      induction d generalizing k with
      | zero =>
        have : k = t := by omega
        subst this; exact SimpleGraph.Reachable.refl _
      | succ d ih =>
        have hstep : (SimpleGraph.fromEdgeSet (blockEdgeSet mask s t hs ht : Set (Sym2 (Fin 54)))).Adj
            ⟨k, hk⟩ ⟨k + 1, by omega⟩ := by
          rw [SimpleGraph.fromEdgeSet_adj]
          refine ⟨?_, by simp [Fin.ext_iff]⟩
          simp only [Finset.mem_coe, blockEdgeSet, Finset.mem_union, Finset.mem_map,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
          left; left; left
          exact ⟨k, ⟨hk1, by omega⟩, rfl⟩
        exact (SimpleGraph.Adj.reachable hstep).trans (ih (k + 1) (by omega) (by omega) (by omega) (by omega))
    intro k hk
    fin_cases k
    · simp only [inBlockTerm] at hk
      refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, by simp [terminalIdx, Fin.ext_iff]; omega⟩
      simp only [Finset.mem_coe, blockEdgeSet, Finset.mem_union, hk, ↓reduceIte,
        Finset.mem_singleton, terminalIdx]
      left; left; right; simp
    · simp only [inBlockTerm] at hk
      refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, by simp [terminalIdx, Fin.ext_iff]; omega⟩
      simp only [Finset.mem_coe, blockEdgeSet, Finset.mem_union, hk, ↓reduceIte,
        Finset.mem_singleton, terminalIdx]
      left; right; simp
    · simp only [inBlockTerm] at hk
      refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, by simp [terminalIdx, Fin.ext_iff]; omega⟩
      simp only [Finset.mem_coe, blockEdgeSet, Finset.mem_union, hk, ↓reduceIte,
        Finset.mem_singleton, terminalIdx]
      right; simp
    · simp only [inBlockTerm, beq_iff_eq] at hk
      subst hk
      exact hpath 0 le_rfl hs (by decide)
    · simp only [inBlockTerm, beq_iff_eq, N] at hk
      have : t = 50 := by omega
      subst this
      exact SimpleGraph.Reachable.refl _

/-- Counting non-empty subsets of `h54SpokeEdges h s t`: there are `2 ^ spokeCount h s t - 1` of them,
which is `stepColumn`'s `hubWt` factor. -/
theorem card_nonempty_spoke_subsets (h : Fin 3) (s t : ℕ) (hs : s ≤ t) (ht : t < N) :
    ((h54SpokeEdges h s t).powerset.erase ∅).card = 2 ^ spokeCount h s t - 1 := by
  rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
    h54_spoke_count_eq h s t hs ht]

/-- Invariance for arbitrary non-empty spoke subsets: for any `T_A ⊆ h54SpokeEdges 0 s t`,
`T_B ⊆ h54SpokeEdges 1 s t`, `T_C ⊆ h54SpokeEdges 2 s t` that are non-empty whenever the
corresponding bit of `mask` is set (and empty otherwise), the union of the path edges on `[s, t]`
with `T_A ∪ T_B ∪ T_C` induces `blockRGS mask.1 s t`.
This non-emptiness requirement is why `stepColumn` weights each active hub by `2 ^ spokeCount - 1`. -/
theorem inducedPartition_path_union_spokes (mask : Fin 8) (s t : ℕ) (hs : s ≤ t) (ht : t < 51)
    (TA TB TC : Finset (Sym2 (Fin 54)))
    (hTA_sub : TA ⊆ h54SpokeEdges 0 s t) (hTB_sub : TB ⊆ h54SpokeEdges 1 s t)
    (hTC_sub : TC ⊆ h54SpokeEdges 2 s t)
    (hTA_ne : (mask.1 &&& 1 != 0) = true → TA.Nonempty)
    (hTB_ne : (mask.1 &&& 2 != 0) = true → TB.Nonempty)
    (hTC_ne : (mask.1 &&& 4 != 0) = true → TC.Nonempty)
    (hTA_emp : (mask.1 &&& 1 != 0) = false → TA = ∅)
    (hTB_emp : (mask.1 &&& 2 != 0) = false → TB = ∅)
    (hTC_emp : (mask.1 &&& 4 != 0) = false → TC = ∅) :
    blockRGS mask.1 s t = inducedPartition
      (((Finset.Ico s t).attach.map
        ⟨fun ⟨i, hi⟩ => pathEdge i (by have := (Finset.mem_Ico.mp hi).2; omega),
         fun ⟨i, hi⟩ ⟨j, hj⟩ h => by
           have _hi' := (Finset.mem_Ico.mp hi).2
           have _hj' := (Finset.mem_Ico.mp hj).2
           simp only [pathEdge, Sym2.eq_iff, Fin.ext_iff] at h
           rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
           · exact Subtype.ext h1
           · omega⟩) ∪ TA ∪ TB ∪ TC) := by
  set P := (Finset.Ico s t).attach.map
    ⟨fun ⟨i, hi⟩ => pathEdge i (by have := (Finset.mem_Ico.mp hi).2; omega),
     fun ⟨i, hi⟩ ⟨j, hj⟩ h => by
       have hi' := (Finset.mem_Ico.mp hi).2
       have hj' := (Finset.mem_Ico.mp hj).2
       simp only [pathEdge, Sym2.eq_iff, Fin.ext_iff] at h
       rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
       · exact Subtype.ext h1
       · omega⟩
  apply inducedPartition_eq_blockRGS_of_spanning mask s t hs ht (P ∪ TA ∪ TB ∪ TC)
  · intro u v hadj
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    rcases hadj with ⟨hmem, _⟩
    simp only [Finset.mem_coe, Finset.mem_union] at hmem
    have hspoke : ∀ (h : Fin 3) (T : Finset (Sym2 (Fin 54))),
        T ⊆ h54SpokeEdges h s t →
        ((h = 0 → (mask.1 &&& 1 != 0) = true) ∧
         (h = 1 → (mask.1 &&& 2 != 0) = true) ∧
         (h = 2 → (mask.1 &&& 4 != 0) = true)) →
        s(u, v) ∈ T → inBlockVertex mask s t u ∧ inBlockVertex mask s t v := by
      intro h T hsub hbit huT
      have huS := hsub huT
      simp only [h54SpokeEdges, Finset.mem_filter] at huS
      rcases huS with ⟨_, k, hks, hkt, heq⟩
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨hku, hhv⟩ | ⟨hkv, hhu⟩
      · constructor
        · left; omega
        · fin_cases h
          · right; left; exact ⟨by omega, hbit.1 rfl⟩
          · right; right; left; exact ⟨by omega, hbit.2.1 rfl⟩
          · right; right; right; exact ⟨by omega, hbit.2.2 rfl⟩
      · constructor
        · fin_cases h
          · right; left; exact ⟨by omega, hbit.1 rfl⟩
          · right; right; left; exact ⟨by omega, hbit.2.1 rfl⟩
          · right; right; right; exact ⟨by omega, hbit.2.2 rfl⟩
        · left; omega
    rcases hmem with ((hP | hA) | hB) | hC
    · simp only [P, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
        Finset.mem_Ico] at hP
      rcases hP with ⟨i, hi, heq⟩
      simp only [Function.Embedding.coeFn_mk, pathEdge, Sym2.eq_iff, Fin.ext_iff] at heq
      rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> constructor <;> left <;> omega
    · by_cases hm : (mask.1 &&& 1 != 0) = true
      · exact hspoke 0 TA hTA_sub ⟨fun _ => hm, fun h => by simp at h, fun h => by simp at h⟩ hA
      · simp [hTA_emp (Bool.eq_false_iff.mpr hm)] at hA
    · by_cases hm : (mask.1 &&& 2 != 0) = true
      · exact hspoke 1 TB hTB_sub ⟨fun h => by simp at h, fun _ => hm, fun h => by simp at h⟩ hB
      · simp [hTB_emp (Bool.eq_false_iff.mpr hm)] at hB
    · by_cases hm : (mask.1 &&& 4 != 0) = true
      · exact hspoke 2 TC hTC_sub ⟨fun h => by simp at h, fun h => by simp at h, fun _ => hm⟩ hC
      · simp [hTC_emp (Bool.eq_false_iff.mpr hm)] at hC
  · have hpath : ∀ k : ℕ, s ≤ k → k ≤ t → ∀ hk : k < 54,
        (SimpleGraph.fromEdgeSet ((P ∪ TA ∪ TB ∪ TC : Finset (Sym2 (Fin 54))) : Set (Sym2 (Fin 54)))).Reachable
          ⟨k, hk⟩ ⟨t, by omega⟩ := by
      intro k hk1 hk2 hk
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk2
      induction d generalizing k with
      | zero =>
        have : k = t := by omega
        subst this; exact SimpleGraph.Reachable.refl _
      | succ d ih =>
        have hstep : (SimpleGraph.fromEdgeSet ((P ∪ TA ∪ TB ∪ TC : Finset (Sym2 (Fin 54))) : Set (Sym2 (Fin 54)))).Adj
            ⟨k, hk⟩ ⟨k + 1, by omega⟩ := by
          rw [SimpleGraph.fromEdgeSet_adj]
          refine ⟨?_, by simp [Fin.ext_iff]⟩
          simp only [Finset.mem_coe, Finset.mem_union, P, Finset.mem_map, Finset.mem_attach,
            true_and, Subtype.exists, Finset.mem_Ico]
          left; left; left
          exact ⟨k, ⟨hk1, by omega⟩, rfl⟩
        exact (SimpleGraph.Adj.reachable hstep).trans (ih (k + 1) (by omega) (by omega) (by omega) (by omega))
    intro k hk
    fin_cases k
    · simp only [inBlockTerm] at hk
      obtain ⟨e, he⟩ := hTA_ne hk
      have heS := hTA_sub he
      simp only [h54SpokeEdges, Finset.mem_filter] at heS
      rcases heS with ⟨_, v, hvs, hvt, rfl⟩
      have hadj : (SimpleGraph.fromEdgeSet ((P ∪ TA ∪ TB ∪ TC : Finset _) : Set _)).Adj
          (terminalIdx 0) ⟨v.1, by omega⟩ := by
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, by simp [terminalIdx, Fin.ext_iff]; omega⟩
        simp only [Finset.mem_coe, Finset.mem_union]
        left; left; right
        convert he using 1
        simp [terminalIdx]
      exact (SimpleGraph.Adj.reachable hadj).trans (hpath v.1 hvs hvt (by omega))
    · simp only [inBlockTerm] at hk
      obtain ⟨e, he⟩ := hTB_ne hk
      have heS := hTB_sub he
      simp only [h54SpokeEdges, Finset.mem_filter] at heS
      rcases heS with ⟨_, v, hvs, hvt, rfl⟩
      have hadj : (SimpleGraph.fromEdgeSet ((P ∪ TA ∪ TB ∪ TC : Finset _) : Set _)).Adj
          (terminalIdx 1) ⟨v.1, by omega⟩ := by
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, by simp [terminalIdx, Fin.ext_iff]; omega⟩
        simp only [Finset.mem_coe, Finset.mem_union]
        left; right
        convert he using 1
        simp [terminalIdx]
      exact (SimpleGraph.Adj.reachable hadj).trans (hpath v.1 hvs hvt (by omega))
    · simp only [inBlockTerm] at hk
      obtain ⟨e, he⟩ := hTC_ne hk
      have heS := hTC_sub he
      simp only [h54SpokeEdges, Finset.mem_filter] at heS
      rcases heS with ⟨_, v, hvs, hvt, rfl⟩
      have hadj : (SimpleGraph.fromEdgeSet ((P ∪ TA ∪ TB ∪ TC : Finset _) : Set _)).Adj
          (terminalIdx 2) ⟨v.1, by omega⟩ := by
        rw [SimpleGraph.fromEdgeSet_adj]
        refine ⟨?_, by simp [terminalIdx, Fin.ext_iff]; omega⟩
        simp only [Finset.mem_coe, Finset.mem_union]
        right
        convert he using 1
        simp [terminalIdx]
      exact (SimpleGraph.Adj.reachable hadj).trans (hpath v.1 hvs hvt (by omega))
    · simp only [inBlockTerm, beq_iff_eq] at hk
      subst hk
      exact hpath 0 le_rfl hs (by decide)
    · simp only [inBlockTerm, beq_iff_eq, N] at hk
      have : t = 50 := by omega
      subst this
      exact SimpleGraph.Reachable.refl _

/-- Path edges `{i, i + 1}` for `s ≤ i < t` (with `t < 51`). -/
def pathEdgesIco (s t : ℕ) (ht : t < 51) : Finset (Sym2 (Fin 54)) :=
  (Finset.Ico s t).attach.map
    ⟨fun ⟨i, hi⟩ => pathEdge i (by have := (Finset.mem_Ico.mp hi).2; omega),
     fun ⟨i, hi⟩ ⟨j, hj⟩ h => by
       have _hi' := (Finset.mem_Ico.mp hi).2
       have _hj' := (Finset.mem_Ico.mp hj).2
       simp only [pathEdge, Sym2.eq_iff, Fin.ext_iff] at h
       rcases h with ⟨h1, _⟩ | ⟨h1, h2⟩
       · exact Subtype.ext h1
       · omega⟩

/-- For `t < 51`, `prefixEdges t` decomposes at `s = 0` into `pathEdgesIco 0 t ht` and the
three spoke sets `h54SpokeEdges h 0 t` (`h = 0, 1, 2`). -/
theorem prefixEdges_split_zero (t : ℕ) (ht : t < 51) :
    prefixEdges t = pathEdgesIco 0 t ht ∪
      h54SpokeEdges 0 0 t ∪ h54SpokeEdges 1 0 t ∪ h54SpokeEdges 2 0 t := by
  ext e
  induction e using Sym2.ind with | _ u v =>
  simp only [prefixEdges, Finset.mem_filter, Finset.mem_union, pathEdgesIco, Finset.mem_map,
    Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico, h54SpokeEdges]
  constructor
  · rintro ⟨he, hsub⟩
    have hadj := SimpleGraph.mem_edgeFinset.mp he
    simp only [H54, h54Adj, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq] at hadj
    have hu : u.1 ≤ t ∨ 51 ≤ u.1 := hsub u (Sym2.mem_mk_left u v)
    have hv : v.1 ≤ t ∨ 51 ≤ v.1 := hsub v (Sym2.mem_mk_right u v)
    rcases hadj with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · left; left; left
      have h1' : u.1 < 50 := h1
      have h2' : v.1 = u.1 + 1 := h2
      refine ⟨u.1, ⟨Nat.zero_le _, by omega⟩, ?_⟩
      simp [Function.Embedding.coeFn_mk, pathEdge, Fin.ext_iff]; omega
    · left; left; left
      have h1' : v.1 < 50 := h1
      have h2' : u.1 = v.1 + 1 := h2
      refine ⟨v.1, ⟨Nat.zero_le _, by omega⟩, ?_⟩
      simp [Function.Embedding.coeFn_mk, pathEdge, Fin.ext_iff]; omega
    · rcases h2 with (⟨h2, _hA⟩ | ⟨h2, _hB⟩) | ⟨h2, _hC⟩
      · left; left; right
        have h1' : u.1 < 51 := h1
        have h2' : v.1 = 51 := h2
        rcases hu with hu | hu; swap; omega
        refine ⟨he, ⟨u.1, h1'⟩, Nat.zero_le _, hu, ?_⟩
        simp [Fin.ext_iff, h2']
      · left; right
        have h1' : u.1 < 51 := h1
        have h2' : v.1 = 52 := h2
        rcases hu with hu | hu; swap; omega
        refine ⟨he, ⟨u.1, h1'⟩, Nat.zero_le _, hu, ?_⟩
        simp [Fin.ext_iff, h2']
      · right
        have h1' : u.1 < 51 := h1
        have h2' : v.1 = 53 := h2
        rcases hu with hu | hu; swap; omega
        refine ⟨he, ⟨u.1, h1'⟩, Nat.zero_le _, hu, ?_⟩
        simp [Fin.ext_iff, h2']
    · rcases h2 with (⟨h2, _hA⟩ | ⟨h2, _hB⟩) | ⟨h2, _hC⟩
      · left; left; right
        have h1' : v.1 < 51 := h1
        have h2' : u.1 = 51 := h2
        rcases hv with hv | hv; swap; omega
        refine ⟨he, ⟨v.1, h1'⟩, Nat.zero_le _, hv, ?_⟩
        simp [Fin.ext_iff, h2']
      · left; right
        have h1' : v.1 < 51 := h1
        have h2' : u.1 = 52 := h2
        rcases hv with hv | hv; swap; omega
        refine ⟨he, ⟨v.1, h1'⟩, Nat.zero_le _, hv, ?_⟩
        simp [Fin.ext_iff, h2']
      · right
        have h1' : v.1 < 51 := h1
        have h2' : u.1 = 53 := h2
        rcases hv with hv | hv; swap; omega
        refine ⟨he, ⟨v.1, h1'⟩, Nat.zero_le _, hv, ?_⟩
        simp [Fin.ext_iff, h2']
  · rintro (((⟨i, hi, heq⟩ | ⟨hmem, k, hk1, hk2, heq⟩) | ⟨hmem, k, hk1, hk2, heq⟩) | ⟨hmem, k, hk1, hk2, heq⟩)
    · simp only [Function.Embedding.coeFn_mk, pathEdge, Sym2.eq_iff, Fin.ext_iff] at heq
      refine ⟨SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
      · rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> simp [H54, h54Adj] <;> omega
      · intro x hx
        simp only [Sym2.mem_iff] at hx
        rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hx with rfl | rfl <;> left <;> omega
    · refine ⟨hmem, ?_⟩
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      intro x hx; simp only [Sym2.mem_iff] at hx
      rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hx with rfl | rfl <;> [left; right; right; left] <;> omega
    · refine ⟨hmem, ?_⟩
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      intro x hx; simp only [Sym2.mem_iff] at hx
      rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hx with rfl | rfl <;> [left; right; right; left] <;> omega
    · refine ⟨hmem, ?_⟩
      simp only [Sym2.eq_iff, Fin.ext_iff] at heq
      intro x hx; simp only [Sym2.mem_iff] at hx
      rcases heq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rcases hx with rfl | rfl <;> [left; right; right; left] <;> omega

/-- Splitting `pathEdgesIco 0 t ht` at `1 ≤ s ≤ t`: `[0, t) = [0, s-1) ∪ {s-1} ∪ [s, t)`. -/
theorem pathEdgesIco_split (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t) (ht : t < 51) :
    pathEdgesIco 0 t ht =
      pathEdgesIco 0 (s - 1) (by omega) ∪ {pathEdge (s - 1) (by omega)} ∪ pathEdgesIco s t ht := by
  ext e
  simp only [pathEdgesIco, Finset.mem_union, Finset.mem_singleton, Finset.mem_map,
    Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    by_cases h1 : i < s - 1
    · left; left; exact ⟨i, ⟨Nat.zero_le _, h1⟩, rfl⟩
    · by_cases h2 : i = s - 1
      · subst h2; left; right; rfl
      · right; exact ⟨i, ⟨by omega, hi.2⟩, rfl⟩
  · rintro ((⟨i, hi, rfl⟩ | rfl) | ⟨i, hi, rfl⟩)
    · exact ⟨i, ⟨Nat.zero_le _, by omega⟩, rfl⟩
    · exact ⟨s - 1, ⟨Nat.zero_le _, by omega⟩, rfl⟩
    · exact ⟨i, ⟨Nat.zero_le _, hi.2⟩, rfl⟩

/-- Splitting `h54SpokeEdges h 0 t` at `1 ≤ s ≤ t`: `[0, t] = [0, s-1] ∪ [s, t]`. -/
theorem h54SpokeEdges_split (h : Fin 3) (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t) :
    h54SpokeEdges h 0 t = h54SpokeEdges h 0 (s - 1) ∪ h54SpokeEdges h s t := by
  ext e
  simp only [h54SpokeEdges, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨he, k, hk1, hk2, rfl⟩
    by_cases hk : k.1 ≤ s - 1
    · left; exact ⟨he, k, Nat.zero_le _, hk, rfl⟩
    · right; exact ⟨he, k, by omega, hk2, rfl⟩
  · rintro (⟨he, k, hk1, hk2, rfl⟩ | ⟨he, k, hk1, hk2, rfl⟩) <;>
    exact ⟨he, k, Nat.zero_le _, by omega, rfl⟩

/-- General four-part decomposition of `prefixEdges t` for `1 ≤ s ≤ t < 51`:
`prefixEdges t = prefixEdges (s - 1) ∪ {pathEdge (s - 1)} ∪ pathEdgesIco s t ht ∪ spokes`. -/
theorem prefixEdges_split (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t) (ht : t < 51) :
    prefixEdges t = prefixEdges (s - 1) ∪ {pathEdge (s - 1) (by omega)} ∪
      pathEdgesIco s t ht ∪
      (h54SpokeEdges 0 s t ∪ h54SpokeEdges 1 s t ∪ h54SpokeEdges 2 s t) := by
  rw [prefixEdges_split_zero t ht, prefixEdges_split_zero (s - 1) (by omega),
    pathEdgesIco_split s t hs hst ht,
    h54SpokeEdges_split 0 s t hs hst,
    h54SpokeEdges_split 1 s t hs hst,
    h54SpokeEdges_split 2 s t hs hst]
  ac_rfl

set_option maxHeartbeats 400000 in
/-- Cardinality of `prefixEdges t` split at `1 ≤ s ≤ t < 51`:
`|E_t| = |E_{s-1}| + 1 + (t - s) + spokeCount 0 s t + spokeCount 1 s t + spokeCount 2 s t`.
Proved via pairwise disjointness of the four parts in `prefixEdges_split`. -/
theorem prefixEdges_card_split (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t) (ht : t < 51) :
    (prefixEdges t).card = (prefixEdges (s - 1)).card + 1 + (t - s) +
      spokeCount 0 s t + spokeCount 1 s t + spokeCount 2 s t := by
  have h_ico_card : (pathEdgesIco s t ht).card = t - s := by
    simp [pathEdgesIco]
  have h_ep_lt : ∀ e ∈ prefixEdges (s - 1), ∀ v ∈ e, v.1 ≤ s - 1 ∨ 51 ≤ v.1 := by
    intro e he v hv
    exact (Finset.mem_filter.mp he).2 v hv
  have h_spoke_hi : ∀ (h : Fin 3) (e : Sym2 (Fin 54)), e ∈ h54SpokeEdges h s t →
      ∃ u ∈ e, 51 ≤ u.1 := by
    intro h e he
    simp only [h54SpokeEdges, Finset.mem_filter] at he
    rcases he with ⟨_, k, _, _, rfl⟩
    exact ⟨⟨51 + h.1, by omega⟩, Sym2.mem_mk_right _ _, by simp⟩
  have h_spoke_lo : ∀ (h : Fin 3) (e : Sym2 (Fin 54)), e ∈ h54SpokeEdges h s t →
      ∃ u ∈ e, s ≤ u.1 ∧ u.1 ≤ t := by
    intro h e he
    simp only [h54SpokeEdges, Finset.mem_filter] at he
    rcases he with ⟨_, k, hks, hkt, rfl⟩
    exact ⟨⟨k.1, by omega⟩, Sym2.mem_mk_left _ _, hks, hkt⟩
  have d_pre_bd : Disjoint (prefixEdges (s - 1)) {pathEdge (s - 1) (by omega)} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem
    have hlt := h_ep_lt _ hmem ⟨s, by omega⟩ (by simp [pathEdge, Sym2.mem_iff, Fin.ext_iff]; right; omega)
    dsimp only at hlt
    omega
  have d_pre_ico : Disjoint (prefixEdges (s - 1)) (pathEdgesIco s t ht) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [pathEdgesIco, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_Ico] at he2
    rcases he2 with ⟨i, hi, rfl⟩
    have hlt := h_ep_lt _ he1 ⟨i + 1, by omega⟩ (by simp [Function.Embedding.coeFn_mk, pathEdge, Sym2.mem_iff, Fin.ext_iff])
    dsimp only at hlt
    omega
  have d_bd_ico : Disjoint {pathEdge (s - 1) (by omega)} (pathEdgesIco s t ht) := by
    rw [Finset.disjoint_singleton_left]
    intro hmem
    simp only [pathEdgesIco, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_Ico] at hmem
    rcases hmem with ⟨i, hi, heq⟩
    simp only [Function.Embedding.coeFn_mk, pathEdge, Sym2.eq_iff, Fin.ext_iff] at heq
    omega
  have d_pre_sp : ∀ h : Fin 3, Disjoint (prefixEdges (s - 1)) (h54SpokeEdges h s t) := by
    intro h
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨u, hu, hu1, hu2⟩ := h_spoke_lo h e he2
    have := h_ep_lt _ he1 u hu
    omega
  have d_bd_sp : ∀ h : Fin 3, Disjoint {pathEdge (s - 1) (by omega)} (h54SpokeEdges h s t) := by
    intro h
    rw [Finset.disjoint_singleton_left]
    intro he
    obtain ⟨u, hu, hu51⟩ := h_spoke_hi h _ he
    simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff] at hu
    rcases hu with hu | hu <;> omega
  have d_ico_sp : ∀ h : Fin 3, Disjoint (pathEdgesIco s t ht) (h54SpokeEdges h s t) := by
    intro h
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨u, hu, hu51⟩ := h_spoke_hi h e he2
    simp only [pathEdgesIco, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      Finset.mem_Ico] at he1
    rcases he1 with ⟨i, hi, rfl⟩
    simp only [Function.Embedding.coeFn_mk, pathEdge, Sym2.mem_iff, Fin.ext_iff] at hu
    rcases hu with hu | hu <;> omega
  have d_sp_sp : ∀ h₁ h₂ : Fin 3, h₁ ≠ h₂ →
      Disjoint (h54SpokeEdges h₁ s t) (h54SpokeEdges h₂ s t) := by
    intro h₁ h₂ hne
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [h54SpokeEdges, Finset.mem_filter] at he1 he2
    rcases he1 with ⟨_, k₁, _, _, rfl⟩
    rcases he2 with ⟨_, k₂, _, _, heq⟩
    simp only [Sym2.eq_iff, Fin.ext_iff] at heq
    rcases heq with ⟨_, h2⟩ | ⟨h1, _⟩ <;> exact hne (Fin.ext (by omega))
  rw [prefixEdges_split s t hs hst ht]
  generalize hE0 : prefixEdges (s - 1) = E0
  rw [hE0] at d_pre_bd d_pre_ico d_pre_sp
  set Bd : Finset (Sym2 (Fin 54)) := {pathEdge (s - 1) (by omega)}
  set Ico := pathEdgesIco s t ht
  set S0 := h54SpokeEdges 0 s t
  set S1 := h54SpokeEdges 1 s t
  set S2 := h54SpokeEdges 2 s t
  have hc1 : (E0 ∪ Bd ∪ Ico ∪ (S0 ∪ S1 ∪ S2)).card = (E0 ∪ Bd ∪ Ico).card + (S0 ∪ S1 ∪ S2).card :=
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨d_pre_sp 0, d_pre_sp 1⟩, d_pre_sp 2⟩,
         Finset.disjoint_union_right.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨d_bd_sp 0, d_bd_sp 1⟩, d_bd_sp 2⟩⟩,
       Finset.disjoint_union_right.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨d_ico_sp 0, d_ico_sp 1⟩, d_ico_sp 2⟩⟩)
  have hc2 : (E0 ∪ Bd ∪ Ico).card = (E0 ∪ Bd).card + Ico.card :=
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d_pre_ico, d_bd_ico⟩)
  have hc3 : (E0 ∪ Bd).card = E0.card + Bd.card :=
    Finset.card_union_of_disjoint d_pre_bd
  have hc4 : (S0 ∪ S1 ∪ S2).card = (S0 ∪ S1).card + S2.card :=
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨d_sp_sp 0 2 (by simp [Fin.ext_iff]), d_sp_sp 1 2 (by simp [Fin.ext_iff])⟩)
  have hc5 : (S0 ∪ S1).card = S0.card + S1.card :=
    Finset.card_union_of_disjoint (d_sp_sp 0 1 (by simp))
  rw [hc1, hc2, hc3, hc4, hc5]
  rw [Finset.card_singleton, h_ico_card,
    h54_spoke_count_eq 0 s t hst ht,
    h54_spoke_count_eq 1 s t hst ht,
    h54_spoke_count_eq 2 s t hst ht]
  simp only [Fin.val_zero, Fin.val_one]
  have h2 : (2 : Fin 3).1 = 2 := rfl
  rw [h2]
  omega

/-- Any list of 5 natural numbers normalizes into `allPartitions`. -/
theorem normalizeRGS_mem_allPartitions_of_length_five (xs : List ℕ) (hlen : xs.length = 5) :
    normalizeRGS xs ∈ allPartitions := by
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩ <;>
    simp at hlen
  let f : ℕ → Fin 5 := fun x =>
    if x = x0 then 0
    else if x = x1 then 1
    else if x = x2 then 2
    else if x = x3 then 3
    else 4
  have hmap : normalizeRGS [x0, x1, x2, x3, x4] =
      normalizeRGS [(f x0).1, (f x1).1, (f x2).1, (f x3).1, (f x4).1] := by
    simp only [normalizeRGS, f]
    split_ifs <;> simp_all [normalizeRGS.go, beq_iff_eq, Ne.symm]
  rw [hmap]
  exact normalizeRGS_mem_allPartitions_of_lt5 (f x0) (f x1) (f x2) (f x3) (f x4)

/-- `joinRGS p1 p2` always belongs to `allPartitions`, so `findIdx?` in `joinTable` never
returns `none` and `getD 0` never falls back. -/
theorem joinRGS_mem_allPartitions (p1 p2 : RGS) :
    joinRGS p1 p2 ∈ allPartitions := by
  simp only [joinRGS]
  apply normalizeRGS_mem_allPartitions_of_length_five
  have hinner : ∀ (f : List ℕ → ℕ → List ℕ), (∀ l x, (f l x).length = l.length) →
      ∀ (xs : List ℕ) (l : List ℕ), (List.foldl f l xs).length = l.length := by
    intro f hf xs
    induction xs with
    | nil => intro l; rfl
    | cons x xs ih => intro l; simp only [List.foldl_cons, ih, hf]
  have h1 : ∀ (l : List ℕ) (i j : ℕ),
      (if p1.getD i 0 == p1.getD j 0 || p2.getD i 0 == p2.getD j 0 then
        if l.getD i 0 != l.getD j 0 then
          l.map (fun v => if v == l.getD i 0 || v == l.getD j 0 then
            min (l.getD i 0) (l.getD j 0) else v)
        else l
      else l).length = l.length := by
    intro l i j
    split_ifs <;> simp
  have h2 : ∀ (l : List ℕ) (i : ℕ),
      (List.foldl (fun lbl j =>
        if p1.getD i 0 == p1.getD j 0 || p2.getD i 0 == p2.getD j 0 then
          if lbl.getD i 0 != lbl.getD j 0 then
            lbl.map (fun v => if v == lbl.getD i 0 || v == lbl.getD j 0 then
              min (lbl.getD i 0) (lbl.getD j 0) else v)
          else lbl
        else lbl) l (List.range 5)).length = l.length := by
    intro l i
    exact hinner _ (fun lbl j => h1 lbl i j) (List.range 5) l
  have h3 : ∀ (l : List ℕ),
      (List.foldl (fun lbl i =>
        List.foldl (fun lbl j =>
          if p1.getD i 0 == p1.getD j 0 || p2.getD i 0 == p2.getD j 0 then
            if lbl.getD i 0 != lbl.getD j 0 then
              lbl.map (fun v => if v == lbl.getD i 0 || v == lbl.getD j 0 then
                min (lbl.getD i 0) (lbl.getD j 0) else v)
            else lbl
          else lbl) lbl (List.range 5)) l (List.range 5)).length = l.length :=
    fun l => hinner _ h2 (List.range 5) l
  rw [h3, h3, h3, h3, h3]
  rfl

section JoinRGSSpec

private def mergeLabels (p1 p2 lbl : List ℕ) (i j : ℕ) : List ℕ :=
  if (p1.getD i 0 == p1.getD j 0) || (p2.getD i 0 == p2.getD j 0) then
    let li := lbl.getD i 0
    let lj := lbl.getD j 0
    let m := min li lj
    if li != lj then lbl.map (fun v => if v == li || v == lj then m else v) else lbl
  else lbl

private lemma mergeLabels_length (p1 p2 lbl : List ℕ) (i j : ℕ) :
    (mergeLabels p1 p2 lbl i j).length = lbl.length := by
  simp only [mergeLabels]
  split_ifs <;> simp

private lemma getD_eq_getD_of_mergeLabels (p1 p2 lbl : List ℕ) (i j a b : ℕ)
    (ha : a < lbl.length) (hb : b < lbl.length)
    (h : lbl.getD a 0 = lbl.getD b 0) :
    (mergeLabels p1 p2 lbl i j).getD a 0 = (mergeLabels p1 p2 lbl i j).getD b 0 := by
  simp only [mergeLabels]
  split_ifs with h1 h2
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    simp only [List.getD_eq_getElem?_getD] at h
    rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] at h ⊢
    simp only [Option.map_some, Option.getD_some] at h ⊢
    rw [h]
  · exact h
  · exact h

private lemma mergeLabels_self_eq (p1 p2 lbl : List ℕ) (i j : ℕ)
    (hi : i < lbl.length) (hj : j < lbl.length)
    (hrel : p1.getD i 0 = p1.getD j 0 ∨ p2.getD i 0 = p2.getD j 0) :
    (mergeLabels p1 p2 lbl i j).getD i 0 = (mergeLabels p1 p2 lbl i j).getD j 0 := by
  simp only [mergeLabels]
  have hcond : ((p1.getD i 0 == p1.getD j 0) || (p2.getD i 0 == p2.getD j 0)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq]
    exact hrel
  simp only [hcond, ↓reduceIte]
  split_ifs with hne
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.map_some, Option.getD_some]
    simp
  · simp only [bne_iff_ne, ne_eq, not_not] at hne
    exact hne

private lemma mergeLabels_sound (p1 p2 lbl : List ℕ) (i j : ℕ)
    (hi : i < 5) (hj : j < 5)
    (R : Fin 5 → Fin 5 → Prop)
    (hR : p1.getD i 0 = p1.getD j 0 ∨ p2.getD i 0 = p2.getD j 0 →
      Relation.EqvGen R ⟨i, hi⟩ ⟨j, hj⟩)
    (hlen : lbl.length = 5)
    (hsound : ∀ a b : Fin 5, lbl.getD a.1 0 = lbl.getD b.1 0 → Relation.EqvGen R a b) :
    ∀ a b : Fin 5, (mergeLabels p1 p2 lbl i j).getD a.1 0 =
      (mergeLabels p1 p2 lbl i j).getD b.1 0 → Relation.EqvGen R a b := by
  intro a b hab
  simp only [mergeLabels] at hab
  split_ifs at hab with hcond hne
  · have hrel : p1.getD i 0 = p1.getD j 0 ∨ p2.getD i 0 = p2.getD j 0 := by
      simpa [beq_iff_eq] using hcond
    have hij := hR hrel
    have ha : a.1 < lbl.length := by omega
    have hb : b.1 < lbl.length := by omega
    have hi_len : i < lbl.length := by omega
    have hj_len : j < lbl.length := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
      Option.map_some, Option.getD_some] at hab
    split_ifs at hab with ha_ij hb_ij hb_ij
    · have ha_rel : Relation.EqvGen R a ⟨i, hi⟩ := by
        rcases (by simpa [beq_iff_eq] using ha_ij : lbl[a.1] = lbl.getD i 0 ∨ lbl[a.1] = lbl.getD j 0) with h | h
        · exact hsound a ⟨i, hi⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hi_len] using h)
        · exact Relation.EqvGen.trans _ _ _ (hsound a ⟨j, hj⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hj_len] using h)) hij.symm
      have hb_rel : Relation.EqvGen R b ⟨i, hi⟩ := by
        rcases (by simpa [beq_iff_eq] using hb_ij : lbl[b.1] = lbl.getD i 0 ∨ lbl[b.1] = lbl.getD j 0) with h | h
        · exact hsound b ⟨i, hi⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hi_len] using h)
        · exact Relation.EqvGen.trans _ _ _ (hsound b ⟨j, hj⟩ (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, List.getElem?_eq_getElem hj_len] using h)) hij.symm
      exact Relation.EqvGen.trans _ _ _ ha_rel hb_rel.symm
    · exfalso
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hb_ij
      omega
    · exfalso
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at ha_ij
      omega
    all_goals exact hsound a b (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] using hab)
  · exact hsound a b hab
  · exact hsound a b hab

private def joinStep (p1 p2 lbl : List ℕ) : List ℕ :=
  (List.range 5).foldl (fun lbl i =>
    (List.range 5).foldl (fun lbl j => mergeLabels p1 p2 lbl i j) lbl) lbl

private lemma joinStep_length (p1 p2 lbl : List ℕ) :
    (joinStep p1 p2 lbl).length = lbl.length := by
  simp only [joinStep]
  have hinner : ∀ (f : List ℕ → ℕ → List ℕ), (∀ l x, (f l x).length = l.length) →
      ∀ (xs : List ℕ) (l : List ℕ), (List.foldl f l xs).length = l.length := by
    intro f hf xs
    induction xs with
    | nil => intro l; rfl
    | cons x xs ih => intro l; simp only [List.foldl_cons, ih, hf]
  exact hinner _ (fun l i => hinner _ (fun l' j => mergeLabels_length p1 p2 l' i j) (List.range 5) l) (List.range 5) lbl

private lemma joinStep_sound (p1 p2 lbl : List ℕ)
    (R : Fin 5 → Fin 5 → Prop)
    (hR : ∀ i j : Fin 5, p1.getD i.1 0 = p1.getD j.1 0 ∨ p2.getD i.1 0 = p2.getD j.1 0 → Relation.EqvGen R i j)
    (hlen : lbl.length = 5)
    (hsound : ∀ a b : Fin 5, lbl.getD a.1 0 = lbl.getD b.1 0 → Relation.EqvGen R a b) :
    ∀ a b : Fin 5, (joinStep p1 p2 lbl).getD a.1 0 = (joinStep p1 p2 lbl).getD b.1 0 → Relation.EqvGen R a b := by
  simp only [joinStep]
  have hfold : ∀ (f : List ℕ → ℕ → List ℕ) (xs : List ℕ) (l : List ℕ),
      (∀ x ∈ xs, ∀ l', l'.length = 5 → (f l' x).length = 5 ∧
        ((∀ a b : Fin 5, l'.getD a.1 0 = l'.getD b.1 0 → Relation.EqvGen R a b) →
          ∀ a b : Fin 5, (f l' x).getD a.1 0 = (f l' x).getD b.1 0 → Relation.EqvGen R a b)) →
      l.length = 5 →
      (∀ a b : Fin 5, l.getD a.1 0 = l.getD b.1 0 → Relation.EqvGen R a b) →
      (List.foldl f l xs).length = 5 ∧
        (∀ a b : Fin 5, (List.foldl f l xs).getD a.1 0 = (List.foldl f l xs).getD b.1 0 → Relation.EqvGen R a b) := by
    intro f xs l hf hl hls
    induction xs generalizing l with
    | nil => exact ⟨hl, hls⟩
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have hx := hf x List.mem_cons_self l hl
      exact ih (f l x) (fun y hy => hf y (List.mem_cons_of_mem x hy)) hx.1 (hx.2 hls)
  refine (hfold _ (List.range 5) lbl (fun i hi l hl => ?_) hlen hsound).2
  have hi5 : i < 5 := List.mem_range.mp hi
  refine ⟨?_, fun hls => (hfold _ (List.range 5) l (fun j hj l' hl' =>
    ⟨(mergeLabels_length p1 p2 l' i j).trans hl',
     mergeLabels_sound p1 p2 l' i j hi5 (List.mem_range.mp hj) R (fun h => hR ⟨i, hi5⟩ ⟨j, List.mem_range.mp hj⟩ h) hl'⟩) hl hls).2⟩
  have hlen_fn : ∀ (zs : List ℕ) (l' : List ℕ), l'.length = 5 →
      (List.foldl (fun lbl j => mergeLabels p1 p2 lbl i j) l' zs).length = 5 := by
    intro zs; induction zs with
    | nil => intro l' h; exact h
    | cons z zs' ihz => intro l' h; simp only [List.foldl_cons]; exact ihz _ ((mergeLabels_length _ _ _ _ _).trans h)
  exact hlen_fn (List.range 5) l hl

private lemma joinStep_complete (p1 p2 lbl : List ℕ) (hlen : lbl.length = 5)
    (i j : Fin 5) (hrel : p1.getD i.1 0 = p1.getD j.1 0 ∨ p2.getD i.1 0 = p2.getD j.1 0) :
    (joinStep p1 p2 lbl).getD i.1 0 = (joinStep p1 p2 lbl).getD j.1 0 := by
  simp only [joinStep]
  have hpres : ∀ (f : List ℕ → ℕ → List ℕ) (xs : List ℕ) (l : List ℕ),
      (∀ x ∈ xs, ∀ l', l'.length = 5 → (f l' x).length = 5 ∧
        (l'.getD i.1 0 = l'.getD j.1 0 → (f l' x).getD i.1 0 = (f l' x).getD j.1 0)) →
      l.length = 5 → l.getD i.1 0 = l.getD j.1 0 →
      (List.foldl f l xs).getD i.1 0 = (List.foldl f l xs).getD j.1 0 := by
    intro f xs l hf hl hle
    induction xs generalizing l with
    | nil => exact hle
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have hx := hf x List.mem_cons_self l hl
      exact ih (f l x) (fun y hy => hf y (List.mem_cons_of_mem x hy)) hx.1 (hx.2 hle)
  have hhit : ∀ (xs ys : List ℕ) (l : List ℕ), i.1 ∈ xs → j.1 ∈ ys → l.length = 5 →
      (List.foldl (fun lbl i' =>
        List.foldl (fun lbl j' => mergeLabels p1 p2 lbl i' j') lbl ys) l xs).getD i.1 0 =
      (List.foldl (fun lbl i' =>
        List.foldl (fun lbl j' => mergeLabels p1 p2 lbl i' j') lbl ys) l xs).getD j.1 0 := by
    intro xs ys l hix hjy hl
    induction xs generalizing l with
    | nil => simp at hix
    | cons x xs ih =>
      simp only [List.foldl_cons]
      have hys_len : ∀ (x' : ℕ) (l' : List ℕ), l'.length = 5 →
          (List.foldl (fun lbl j' => mergeLabels p1 p2 lbl x' j') l' ys).length = 5 := by
        intro x' l' hl'
        clear ih hix hjy hl
        induction ys generalizing l' with
        | nil => exact hl'
        | cons y ys' ihy => simp only [List.foldl_cons]; exact ihy _ ((mergeLabels_length _ _ _ _ _).trans hl')
      rcases List.mem_cons.mp hix with rfl | hix'
      · have hinner_hit : ∀ (zs : List ℕ) (l' : List ℕ), j.1 ∈ zs → l'.length = 5 →
            (List.foldl (fun lbl j' => mergeLabels p1 p2 lbl i.1 j') l' zs).getD i.1 0 =
            (List.foldl (fun lbl j' => mergeLabels p1 p2 lbl i.1 j') l' zs).getD j.1 0 := by
          intro zs l' hjz hl'
          induction zs generalizing l' with
          | nil => simp at hjz
          | cons z zs' ihz =>
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp hjz with rfl | hjz'
            · exact hpres _ zs' _ (fun w _ l'' hl'' =>
                ⟨(mergeLabels_length _ _ _ _ _).trans hl'',
                 fun h => getD_eq_getD_of_mergeLabels p1 p2 l'' i.1 w i.1 j.1 (by omega) (by omega) h⟩)
                ((mergeLabels_length _ _ _ _ _).trans hl')
                (mergeLabels_self_eq p1 p2 l' i.1 j.1 (by omega) (by omega) hrel)
            · exact ihz _ hjz' ((mergeLabels_length _ _ _ _ _).trans hl')
        have heq := hinner_hit ys l hjy hl
        exact hpres _ xs _ (fun i' hi' l' hl' =>
          ⟨hys_len i' l' hl',
           fun h => hpres _ ys l' (fun j' _ l'' hl'' =>
            ⟨(mergeLabels_length _ _ _ _ _).trans hl'',
             fun h' => getD_eq_getD_of_mergeLabels p1 p2 l'' i' j' i.1 j.1 (by omega) (by omega) h'⟩) hl' h⟩)
          (hys_len i.1 l hl) heq
      · exact ih _ hix' (hys_len x l hl)
  exact hhit (List.range 5) (List.range 5) lbl (List.mem_range.mpr i.2) (List.mem_range.mpr j.2) hlen

private lemma normalizeRGS_go_length (xs : List ℕ) (acc : List (ℕ × ℕ)) (nextId : ℕ) :
    (normalizeRGS.go xs acc nextId).length = xs.length := by
  induction xs generalizing acc nextId with
  | nil => rfl
  | cons x xs ih =>
    simp only [normalizeRGS.go]
    cases acc.find? (fun p => p.1 == x) <;> simp [ih]

private lemma normalizeRGS_go_getD_eq_iff (xs : List ℕ) (acc : List (ℕ × ℕ)) (nextId : ℕ)
    (h_fun : ∀ x v1 v2, (x, v1) ∈ acc → (x, v2) ∈ acc → v1 = v2)
    (h_inj : ∀ x1 x2 v, (x1, v) ∈ acc → (x2, v) ∈ acc → x1 = x2)
    (h_lt : ∀ x v, (x, v) ∈ acc → v < nextId)
    (a b : ℕ) (ha : a < xs.length) (hb : b < xs.length) :
    (normalizeRGS.go xs acc nextId).getD a 0 = (normalizeRGS.go xs acc nextId).getD b 0 ↔
      xs.getD a 0 = xs.getD b 0 := by
  have hhead : ∀ (zs : List ℕ) (y : ℕ) (hy : y < zs.length) (acc' : List (ℕ × ℕ)) (nid' : ℕ),
      (∀ x v1 v2, (x, v1) ∈ acc' → (x, v2) ∈ acc' → v1 = v2) →
      (∀ x1 x2 v, (x1, v) ∈ acc' → (x2, v) ∈ acc' → x1 = x2) →
      (∀ x v, (x, v) ∈ acc' → v < nid') →
      ∀ x v, (x, v) ∈ acc' →
      ((normalizeRGS.go zs acc' nid').getD y 0 = v ↔ zs.getD y 0 = x) := by
    intro zs
    induction zs with
    | nil => intro y hy; simp at hy
    | cons z zs ihz =>
      intro y hy acc' nid' hfun' hinj' hlt' x v hv
      simp only [normalizeRGS.go]
      cases y with
      | zero =>
        simp only [List.getD_cons_zero]
        cases hfind : acc'.find? (fun p => p.1 == z) with
        | none =>
          have hzx : z ≠ x := by
            intro h; subst h
            have := List.find?_eq_none.mp hfind (z, v) hv
            simp at this
          have hv_ne : nid' ≠ v := Nat.ne_of_gt (hlt' x v hv)
          simp [hzx, hv_ne]
        | some p =>
          have hp : p ∈ acc' := List.mem_of_find?_eq_some hfind
          have hp1 : p.1 = z := by simpa [beq_iff_eq] using List.find?_some hfind
          simp only [List.getD_cons_zero]
          constructor
          · intro h; rw [← h] at hv; exact ((hinj' p.1 x p.2 hp hv).symm.trans hp1).symm
          · intro h; subst h; rw [← hp1] at hv; exact hfun' p.1 p.2 v hp hv
      | succ y' =>
        simp only [List.getD_cons_succ]
        have hy' : y' < zs.length := by simpa using hy
        cases hfind : acc'.find? (fun p => p.1 == z) with
        | none =>
          have hz : ∀ v', (z, v') ∉ acc' := fun v' hv' => by
            have := List.find?_eq_none.mp hfind (z, v') hv'
            simp at this
          refine ihz y' hy' ((z, nid') :: acc') (nid' + 1) ?_ ?_ ?_ x v (List.mem_cons_of_mem _ hv)
          · intro x0 v1 v2 h1 h2
            rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
            · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
            · exact absurd ((Prod.mk.inj h1).1 ▸ h2) (hz v2)
            · exact absurd ((Prod.mk.inj h2).1 ▸ h1) (hz v1)
            · exact hfun' x0 v1 v2 h1 h2
          · intro x1 x2 v0 h1 h2
            rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
            · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
            · exact absurd ((Prod.mk.inj h1).2.symm ▸ hlt' x2 v0 h2) (Nat.lt_irrefl _)
            · exact absurd ((Prod.mk.inj h2).2.symm ▸ hlt' x1 v0 h1) (Nat.lt_irrefl _)
            · exact hinj' x1 x2 v0 h1 h2
          · intro x0 v0 h0
            rcases List.mem_cons.mp h0 with h0 | h0
            · rw [(Prod.mk.inj h0).2]; omega
            · exact Nat.lt_trans (hlt' x0 v0 h0) (Nat.lt_succ_self _)
        | some p =>
          exact ihz y' hy' acc' nid' hfun' hinj' hlt' x v hv
  induction xs generalizing acc nextId a b with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [normalizeRGS.go]
    cases hfind : acc.find? (fun p => p.1 == x) with
    | none =>
      have hx : ∀ v', (x, v') ∉ acc := fun v' hv' => by
        have := List.find?_eq_none.mp hfind (x, v') hv'
        simp at this
      have h_fun' : ∀ x0 v1 v2, (x0, v1) ∈ (x, nextId) :: acc → (x0, v2) ∈ (x, nextId) :: acc → v1 = v2 := by
        intro x0 v1 v2 h1 h2
        rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
        · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
        · exact absurd ((Prod.mk.inj h1).1 ▸ h2) (hx v2)
        · exact absurd ((Prod.mk.inj h2).1 ▸ h1) (hx v1)
        · exact h_fun x0 v1 v2 h1 h2
      have h_inj' : ∀ x1 x2 v0, (x1, v0) ∈ (x, nextId) :: acc → (x2, v0) ∈ (x, nextId) :: acc → x1 = x2 := by
        intro x1 x2 v0 h1 h2
        rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
        · exact (Prod.mk.inj h1).1.trans (Prod.mk.inj h2).1.symm
        · exact absurd ((Prod.mk.inj h1).2.symm ▸ h_lt x2 v0 h2) (Nat.lt_irrefl _)
        · exact absurd ((Prod.mk.inj h2).2.symm ▸ h_lt x1 v0 h1) (Nat.lt_irrefl _)
        · exact h_inj x1 x2 v0 h1 h2
      have h_lt' : ∀ x0 v0, (x0, v0) ∈ (x, nextId) :: acc → v0 < nextId + 1 := by
        intro x0 v0 h0
        rcases List.mem_cons.mp h0 with h0 | h0
        · rw [(Prod.mk.inj h0).2]; omega
        · exact Nat.lt_trans (h_lt x0 v0 h0) (Nat.lt_succ_self _)
      cases a with
      | zero =>
        cases b with
        | zero => simp
        | succ b' =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          rw [eq_comm, hhead xs b' (by simpa using hb) ((x, nextId) :: acc) (nextId + 1) h_fun' h_inj' h_lt' x nextId List.mem_cons_self]
          exact eq_comm
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          exact hhead xs a' (by simpa using ha) ((x, nextId) :: acc) (nextId + 1) h_fun' h_inj' h_lt' x nextId List.mem_cons_self
        | succ b' =>
          simp only [List.getD_cons_succ]
          exact ih ((x, nextId) :: acc) (nextId + 1) h_fun' h_inj' h_lt' a' b' (by simpa using ha) (by simpa using hb)
    | some p =>
      have hp : p ∈ acc := List.mem_of_find?_eq_some hfind
      have hp1 : p.1 = x := by simpa [beq_iff_eq] using List.find?_some hfind
      cases a with
      | zero =>
        cases b with
        | zero => simp
        | succ b' =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          rw [eq_comm, hhead xs b' (by simpa using hb) acc nextId h_fun h_inj h_lt x p.2 (hp1 ▸ hp)]
          exact eq_comm
      | succ a' =>
        cases b with
        | zero =>
          simp only [List.getD_cons_zero, List.getD_cons_succ]
          exact hhead xs a' (by simpa using ha) acc nextId h_fun h_inj h_lt x p.2 (hp1 ▸ hp)
        | succ b' =>
          simp only [List.getD_cons_succ]
          exact ih acc nextId h_fun h_inj h_lt a' b' (by simpa using ha) (by simpa using hb)

theorem joinRGS_getD_eq_iff (p1 p2 : RGS) (a b : Fin 5) :
    (joinRGS p1 p2).getD a.1 0 = (joinRGS p1 p2).getD b.1 0 ↔
      Relation.EqvGen (fun i j : Fin 5 => p1.getD i.1 0 = p1.getD j.1 0 ∨ p2.getD i.1 0 = p2.getD j.1 0) a b := by
  let R : Fin 5 → Fin 5 → Prop := fun i j => p1.getD i.1 0 = p1.getD j.1 0 ∨ p2.getD i.1 0 = p2.getD j.1 0
  have hstep_eq : joinRGS p1 p2 = normalizeRGS (joinStep p1 p2 (joinStep p1 p2 (joinStep p1 p2 (joinStep p1 p2 (joinStep p1 p2 [0, 1, 2, 3, 4]))))) := rfl
  rw [hstep_eq]
  have hlen5 : ∀ l : List ℕ, l.length = 5 → (joinStep p1 p2 l).length = 5 := fun l hl => (joinStep_length p1 p2 l).trans hl
  have hlen_final : (joinStep p1 p2 (joinStep p1 p2 (joinStep p1 p2 (joinStep p1 p2 (joinStep p1 p2 [0, 1, 2, 3, 4]))))).length = 5 := by
    repeat rw [joinStep_length]
    rfl
  rw [normalizeRGS]
  rw [normalizeRGS_go_getD_eq_iff _ [] 0 (by simp) (by simp) (by simp) a.1 b.1 (by omega) (by omega)]
  constructor
  · intro hab
    have h0 : ∀ x y : Fin 5, ([0, 1, 2, 3, 4] : List ℕ).getD x.1 0 = ([0, 1, 2, 3, 4] : List ℕ).getD y.1 0 → Relation.EqvGen R x y := by
      intro x y hxy
      fin_cases x <;> fin_cases y <;> simp at hxy <;> exact Relation.EqvGen.refl _
    have h1 := joinStep_sound p1 p2 [0, 1, 2, 3, 4] R (fun _ _ h => Relation.EqvGen.rel _ _ h) rfl h0
    have h2 := joinStep_sound p1 p2 _ R (fun _ _ h => Relation.EqvGen.rel _ _ h) (hlen5 _ rfl) h1
    have h3 := joinStep_sound p1 p2 _ R (fun _ _ h => Relation.EqvGen.rel _ _ h) (hlen5 _ (hlen5 _ rfl)) h2
    have h4 := joinStep_sound p1 p2 _ R (fun _ _ h => Relation.EqvGen.rel _ _ h) (hlen5 _ (hlen5 _ (hlen5 _ rfl))) h3
    have h5 := joinStep_sound p1 p2 _ R (fun _ _ h => Relation.EqvGen.rel _ _ h) (hlen5 _ (hlen5 _ (hlen5 _ (hlen5 _ rfl)))) h4
    exact h5 a b hab
  · intro hrel
    induction hrel with
    | rel x y hxy =>
      have hlen4 : (joinStep p1 p2 (joinStep p1 p2 (joinStep p1 p2 (joinStep p1 p2 [0, 1, 2, 3, 4])))).length = 5 := by
        repeat rw [joinStep_length]
        rfl
      exact joinStep_complete p1 p2 _ hlen4 x y hxy
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

end JoinRGSSpec

section Recurrence

private lemma inducedPartition_getD_eq_iff (S : Finset (Sym2 (Fin 54))) (i j : Fin 5) :
    (inducedPartition S).getD i.1 0 = (inducedPartition S).getD j.1 0 ↔
      (SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))).Reachable (terminalIdx i) (terminalIdx j) := by
  let _ := Classical.propDecidable
  let G := SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin 54)))
  let f : Fin 5 → ℕ := fun k =>
    (List.finRange 5).findIdx (fun m => decide (G.Reachable (terminalIdx k) (terminalIdx m)))
  have hraw : inducedPartition S = normalizeRGS ((List.finRange 5).map f) := rfl
  rw [hraw, normalizeRGS]
  rw [normalizeRGS_go_getD_eq_iff _ [] 0 (by simp) (by simp) (by simp) i.1 j.1 (by simp) (by simp)]
  have hget : ∀ k : Fin 5, ((List.finRange 5).map f).getD k.1 0 = f k := by
    intro k
    fin_cases k <;> rfl
  rw [hget i, hget j]
  have hf_le : ∀ k : Fin 5, f k < 5 := by
    intro k
    rw [← List.length_finRange (n := 5)]
    exact List.findIdx_lt_length.mpr ⟨k, List.mem_finRange k, by simp⟩
  have hf_reach : ∀ k : Fin 5, G.Reachable (terminalIdx k) (terminalIdx ⟨f k, hf_le k⟩) := by
    intro k
    have hsat := List.findIdx_getElem (w := hf_le k)
    simp only [decide_eq_true_eq] at hsat
    exact (congrArg (fun x => G.Reachable (terminalIdx k) (terminalIdx x)) (List.getElem_finRange _)).mp hsat
  have hf_min : ∀ k m : Fin 5, G.Reachable (terminalIdx k) (terminalIdx m) → f k ≤ m.1 := by
    intro k m hkm
    simp only [f]
    rw [show List.finRange 5 = [0, 1, 2, 3, 4] from rfl]
    simp only [List.findIdx_cons, decide_eq_true_eq]
    fin_cases m <;> repeat (split_ifs <;> try exact Nat.zero_le _ <;> try exact Nat.succ_le_succ (Nat.zero_le _))
    all_goals (dsimp at hkm ⊢; first | contradiction | repeat (first | exact Nat.le_refl _ | apply Nat.le_step))
  constructor
  · intro hij
    have hi := hf_reach i
    have hj := hf_reach j
    have hfin : (⟨f i, hf_le i⟩ : Fin 5) = ⟨f j, hf_le j⟩ := Fin.ext hij
    rw [hfin] at hi
    exact hi.trans hj.symm
  · intro hij
    have h1 : f i ≤ f j := hf_min i ⟨f j, hf_le j⟩ (hij.trans (hf_reach j))
    have h2 : f j ≤ f i := hf_min j ⟨f i, hf_le i⟩ (hij.symm.trans (hf_reach i))
    exact Nat.le_antisymm h1 h2

private lemma normalize_findIdx_eq_of_mem_allPartitions (q : RGS) (hq : q ∈ allPartitions) :
    normalizeRGS ((List.finRange 5).map fun i : Fin 5 =>
      (List.finRange 5).findIdx (fun j : Fin 5 => decide (q.getD i.1 0 = q.getD j.1 0))) = q := by
  revert q hq
  decide

theorem inducedPartition_union_of_split {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t < 51)
    {S_pre S_post : Finset (Sym2 (Fin 54))}
    (hpre : S_pre ⊆ prefixEdges (s - 1))
    (hpost : S_post ⊆ pathEdgesIco s t ht ∪ h54SpokeEdges 0 s t ∪ h54SpokeEdges 1 s t ∪ h54SpokeEdges 2 s t) :
    inducedPartition (S_pre ∪ S_post) = joinRGS (inducedPartition S_pre) (inducedPartition S_post) := by
  let q := joinRGS (inducedPartition S_pre) (inducedPartition S_post)
  have hq_mem : q ∈ allPartitions := joinRGS_mem_allPartitions _ _
  rw [inducedPartition_eq_of_iff (S_pre ∪ S_post) (fun i j => decide (q.getD i.1 0 = q.getD j.1 0))]
  · exact normalize_findIdx_eq_of_mem_allPartitions q hq_mem
  · intro i j
    simp only [decide_eq_true_eq]
    rw [show q = joinRGS (inducedPartition S_pre) (inducedPartition S_post) from rfl]
    rw [joinRGS_getD_eq_iff]
    simp only [inducedPartition_getD_eq_iff]
    let G := SimpleGraph.fromEdgeSet ((S_pre ∪ S_post : Finset (Sym2 (Fin 54))) : Set (Sym2 (Fin 54)))
    let G1 := SimpleGraph.fromEdgeSet (S_pre : Set (Sym2 (Fin 54)))
    let G2 := SimpleGraph.fromEdgeSet (S_post : Set (Sym2 (Fin 54)))
    let R : Fin 5 → Fin 5 → Prop := fun a b => G1.Reachable (terminalIdx a) (terminalIdx b) ∨ G2.Reachable (terminalIdx a) (terminalIdx b)
    have hG1_le : G1 ≤ G := SimpleGraph.fromEdgeSet_mono (by simp)
    have hG2_le : G2 ≤ G := SimpleGraph.fromEdgeSet_mono (by simp)
    constructor
    · intro hreach
      -- Walk-splitting induction
      have hV_pre : ∀ e ∈ S_pre, ∀ u ∈ e, u.1 < s ∨ 51 ≤ u.1 := by
        intro e he u hu
        have he' := hpre he
        simp only [prefixEdges, Finset.mem_filter] at he'
        have hle : u.1 ≤ s - 1 ∨ 51 ≤ u.1 := by simpa using he'.2 u hu
        omega
      have hV_post : ∀ e ∈ S_post, ∀ u ∈ e, (s ≤ u.1 ∧ u.1 ≤ t) ∨ 51 ≤ u.1 := by
        intro e he u hu
        have he' := hpost he
        simp only [Finset.mem_union, pathEdgesIco, Finset.mem_map,
          h54SpokeEdges, Finset.mem_filter] at he'
        rcases he' with ((⟨a, _, heq⟩ | ⟨_, k, hsk, hkt, heq⟩) | ⟨_, k, hsk, hkt, heq⟩) | ⟨_, k, hsk, hkt, heq⟩
        · rw [← heq] at hu
          have hmem : a.1 ∈ Finset.Ico s t := a.2
          simp only [Finset.mem_Ico] at hmem
          rcases (by simpa [pathEdge] using hu : u = ⟨a.1, by omega⟩ ∨ u = ⟨a.1 + 1, by omega⟩) with h1 | h2 <;>
            [rw [h1]; rw [h2]] <;> (simp; try omega) <;> omega
        · rw [heq] at hu
          rcases (by simpa using hu : u = ⟨k.1, by omega⟩ ∨ u = ⟨51, by omega⟩) with h1 | h2 <;>
            [rw [h1]; rw [h2]] <;> (simp; try omega)
        · rw [heq] at hu
          rcases (by simpa using hu : u = ⟨k.1, by omega⟩ ∨ u = ⟨52, by omega⟩) with h1 | h2 <;>
            [rw [h1]; rw [h2]] <;> (simp; try omega)
        · rw [heq] at hu
          rcases (by simpa using hu : u = ⟨k.1, by omega⟩ ∨ u = ⟨53, by omega⟩) with h1 | h2 <;>
            [rw [h1]; rw [h2]] <;> (simp; try omega)
      have hwalk : ∀ {a b : Fin 54} (hb : b = terminalIdx j) (w : G.Walk a b),
          (∃ k : Fin 5, Relation.EqvGen R k j ∧ G1.Reachable a (terminalIdx k)) ∨
          (∃ k : Fin 5, Relation.EqvGen R k j ∧ G2.Reachable a (terminalIdx k)) := by
        intro a b hb w
        induction w with
        | nil => subst hb; exact Or.inl ⟨j, Relation.EqvGen.refl j, SimpleGraph.Reachable.refl _⟩
        | @cons a b c hadj _ ih =>
          have ih' := ih hb
          have hadj' : s(a, b) ∈ S_pre ∪ S_post := by
            simpa [G, SimpleGraph.fromEdgeSet_adj] using hadj.1
          rcases Finset.mem_union.mp hadj' with ha1 | ha2
          · have hG1ab : G1.Adj a b := ⟨by simpa [G1] using ha1, hadj.ne⟩
            rcases ih' with ⟨k, hkj, hbk⟩ | ⟨k, hkj, hbk⟩
            · exact Or.inl ⟨k, hkj, SimpleGraph.Reachable.trans ⟨.cons hG1ab .nil⟩ hbk⟩
            · -- b has edge in S_pre, and is G2-reachable to terminalIdx k
              have hb1 : b.1 < s ∨ 51 ≤ b.1 := hV_pre s(a, b) ha1 b (by simp)
              rcases hbk with ⟨wb⟩
              cases wb with
              | nil =>
                -- b = terminalIdx k, so G1.Reachable a (terminalIdx k)
                exact Or.inl ⟨k, hkj, ⟨SimpleGraph.Walk.cons hG1ab .nil⟩⟩
              | @cons _ d _ hbd wd =>
                have hbd' : s(b, d) ∈ S_post := by
                  simpa [G2, SimpleGraph.fromEdgeSet_adj] using hbd.1
                have hb2 : (s ≤ b.1 ∧ b.1 ≤ t) ∨ 51 ≤ b.1 := hV_post s(b, d) hbd' b (by simp)
                have hb51 : 51 ≤ b.1 := by omega
                have hterm : ∃ m : Fin 5, b = terminalIdx m := by
                  fin_cases b <;> simp at hb51 <;>
                    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
                rcases hterm with ⟨m, rfl⟩
                have hmk : G2.Reachable (terminalIdx m) (terminalIdx k) := ⟨SimpleGraph.Walk.cons hbd wd⟩
                have hmj : Relation.EqvGen R m j := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr hmk)) hkj
                exact Or.inl ⟨m, hmj, ⟨SimpleGraph.Walk.cons hG1ab .nil⟩⟩
          · have hG2ab : G2.Adj a b := ⟨by simpa [G2] using ha2, hadj.ne⟩
            rcases ih' with ⟨k, hkj, hbk⟩ | ⟨k, hkj, hbk⟩
            · have hb2 : (s ≤ b.1 ∧ b.1 ≤ t) ∨ 51 ≤ b.1 := hV_post s(a, b) ha2 b (by simp)
              rcases hbk with ⟨wb⟩
              cases wb with
              | nil =>
                exact Or.inr ⟨k, hkj, ⟨SimpleGraph.Walk.cons hG2ab .nil⟩⟩
              | @cons _ d _ hbd wd =>
                have hbd' : s(b, d) ∈ S_pre := by
                  simpa [G1, SimpleGraph.fromEdgeSet_adj] using hbd.1
                have hb1 : b.1 < s ∨ 51 ≤ b.1 := hV_pre s(b, d) hbd' b (by simp)
                have hb51 : 51 ≤ b.1 := by omega
                have hterm : ∃ m : Fin 5, b = terminalIdx m := by
                  fin_cases b <;> simp at hb51 <;>
                    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩
                rcases hterm with ⟨m, rfl⟩
                have hmk : G1.Reachable (terminalIdx m) (terminalIdx k) := ⟨SimpleGraph.Walk.cons hbd wd⟩
                have hmj : Relation.EqvGen R m j := Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hmk)) hkj
                exact Or.inr ⟨m, hmj, ⟨SimpleGraph.Walk.cons hG2ab .nil⟩⟩
            · exact Or.inr ⟨k, hkj, SimpleGraph.Reachable.trans ⟨.cons hG2ab .nil⟩ hbk⟩
      rcases hreach with ⟨w⟩
      rcases hwalk rfl w with ⟨k, hkj, hik⟩ | ⟨k, hkj, hik⟩
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inl hik)) hkj
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr hik)) hkj
    · intro hrel
      induction hrel with
      | rel a b hab =>
        rcases hab with h1 | h2
        · exact h1.mono hG1_le
        · exact h2.mono hG2_le
      | refl _ => exact SimpleGraph.Reachable.refl _
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Hub weight for a 3-bit mask `mask` on interval `[s, t]`, matching `stepColumn`. -/
def hubWt (mask s t : ℕ) : ℕ :=
  (if (mask &&& 1) != 0 then 2 ^ spokeCount 0 s t - 1 else 1) *
  (if (mask &&& 2) != 0 then 2 ^ spokeCount 1 s t - 1 else 1) *
  (if (mask &&& 4) != 0 then 2 ^ spokeCount 2 s t - 1 else 1)

lemma hubWt_eq_foldl (mask s t : ℕ) :
    (List.range 3).foldl (fun acc h =>
      if (mask &&& (1 <<< h)) != 0 then acc * (2 ^ spokeCount h s t - 1) else acc) 1 =
    hubWt mask s t := by
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [hubWt, List.foldl_cons, List.foldl_nil, Nat.shiftLeft_zero, Nat.one_mul,
    show (1 <<< 1) = 2 from rfl, show (1 <<< 2) = 4 from rfl]
  split_ifs <;> ring

private def spokeSubsets (h : Fin 3) (s t : ℕ) (active : Bool) : Finset (Finset (Sym2 (Fin 54))) :=
  if active then (h54SpokeEdges h s t).powerset.erase ∅ else {∅}

private lemma card_spokeSubsets (h : Fin 3) (s t : ℕ) (hst : s ≤ t) (ht : t < 51) (active : Bool) :
    (spokeSubsets h s t active).card =
      if active then 2 ^ spokeCount h.1 s t - 1 else 1 := by
  cases active
  · simp [spokeSubsets]
  · simp only [spokeSubsets, ↓reduceIte,
      Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset]
    rw [h54_spoke_count_eq h s t hst ht]

private def maskOfSpokes (S : Finset (Sym2 (Fin 54))) (s t : ℕ) : ℕ :=
  (if (S ∩ h54SpokeEdges 0 s t).Nonempty then 1 else 0) +
  (if (S ∩ h54SpokeEdges 1 s t).Nonempty then 2 else 0) +
  (if (S ∩ h54SpokeEdges 2 s t).Nonempty then 4 else 0)

private lemma maskOfSpokes_lt_eight (S : Finset (Sym2 (Fin 54))) (s t : ℕ) :
    maskOfSpokes S s t < 8 := by
  simp only [maskOfSpokes]
  split_ifs <;> omega

private lemma maskOfSpokes_bit0 (S : Finset (Sym2 (Fin 54))) (s t : ℕ) :
    ((maskOfSpokes S s t &&& 1) != 0) = decide (S ∩ h54SpokeEdges 0 s t).Nonempty := by
  by_cases h0 : (S ∩ h54SpokeEdges 0 s t).Nonempty <;>
    by_cases h1 : (S ∩ h54SpokeEdges 1 s t).Nonempty <;>
    by_cases h2 : (S ∩ h54SpokeEdges 2 s t).Nonempty <;>
    simp [maskOfSpokes, h0, h1, h2]

private lemma maskOfSpokes_bit1 (S : Finset (Sym2 (Fin 54))) (s t : ℕ) :
    ((maskOfSpokes S s t &&& 2) != 0) = decide (S ∩ h54SpokeEdges 1 s t).Nonempty := by
  by_cases h0 : (S ∩ h54SpokeEdges 0 s t).Nonempty <;>
    by_cases h1 : (S ∩ h54SpokeEdges 1 s t).Nonempty <;>
    by_cases h2 : (S ∩ h54SpokeEdges 2 s t).Nonempty <;>
    simp [maskOfSpokes, h0, h1, h2]

private lemma maskOfSpokes_bit2 (S : Finset (Sym2 (Fin 54))) (s t : ℕ) :
    ((maskOfSpokes S s t &&& 4) != 0) = decide (S ∩ h54SpokeEdges 2 s t).Nonempty := by
  by_cases h0 : (S ∩ h54SpokeEdges 0 s t).Nonempty <;>
    by_cases h1 : (S ∩ h54SpokeEdges 1 s t).Nonempty <;>
    by_cases h2 : (S ∩ h54SpokeEdges 2 s t).Nonempty <;>
    simp [maskOfSpokes, h0, h1, h2]

private lemma spokeSubsets_subset {h : Fin 3} {s t : ℕ} {active : Bool} {T : Finset (Sym2 (Fin 54))}
    (hT : T ∈ spokeSubsets h s t active) : T ⊆ h54SpokeEdges h s t := by
  cases active
  · simp only [spokeSubsets, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hT
    simp [hT]
  · simp only [spokeSubsets, ↓reduceIte] at hT
    exact Finset.mem_powerset.mp (Finset.mem_of_mem_erase hT)

private lemma mathD_fiber_zero (t : ℕ) (ht : t < 51) (π : RGS) (mask : ℕ) (hm : mask < 8) :
    ((prefixEdges t).powerset.filter (fun S =>
      inducedPartition S == π ∧ lastComponentStart S t ht = 0 ∧ maskOfSpokes S 0 t = mask)).card =
    if blockRGS mask 0 t == π then hubWt mask 0 t else 0 := by
  by_cases hpi : blockRGS mask 0 t == π
  · simp only [hpi, ↓reduceIte]
    have hcard_prod : (spokeSubsets 0 0 t ((mask &&& 1) != 0) ×ˢ
        spokeSubsets 1 0 t ((mask &&& 2) != 0) ×ˢ
        spokeSubsets 2 0 t ((mask &&& 4) != 0)).card = hubWt mask 0 t := by
      simp only [Finset.card_product, card_spokeSubsets _ 0 t (Nat.zero_le t) ht, hubWt,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      ring
    rw [← hcard_prod]
    refine Finset.card_bij
      (fun S _ => (S ∩ h54SpokeEdges 0 0 t, S ∩ h54SpokeEdges 1 0 t, S ∩ h54SpokeEdges 2 0 t))
      ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS
      rcases hS with ⟨hSub, _, hstart, hmask⟩
      simp only [Finset.mem_product]
      refine ⟨?_, ?_, ?_⟩
      · rw [← hmask, maskOfSpokes_bit0]
        by_cases hne : (S ∩ h54SpokeEdges 0 0 t).Nonempty
        · rw [decide_eq_true hne]
          simp only [spokeSubsets, ↓reduceIte, Finset.mem_erase, Finset.mem_powerset,
            Finset.ne_empty_iff_nonempty]
          exact ⟨hne, Finset.inter_subset_right⟩
        · rw [decide_eq_false hne]
          simp [spokeSubsets, Finset.not_nonempty_iff_eq_empty.mp hne]
      · rw [← hmask, maskOfSpokes_bit1]
        by_cases hne : (S ∩ h54SpokeEdges 1 0 t).Nonempty
        · rw [decide_eq_true hne]
          simp only [spokeSubsets, ↓reduceIte, Finset.mem_erase, Finset.mem_powerset,
            Finset.ne_empty_iff_nonempty]
          exact ⟨hne, Finset.inter_subset_right⟩
        · rw [decide_eq_false hne]
          simp [spokeSubsets, Finset.not_nonempty_iff_eq_empty.mp hne]
      · rw [← hmask, maskOfSpokes_bit2]
        by_cases hne : (S ∩ h54SpokeEdges 2 0 t).Nonempty
        · rw [decide_eq_true hne]
          simp only [spokeSubsets, ↓reduceIte, Finset.mem_erase, Finset.mem_powerset,
            Finset.ne_empty_iff_nonempty]
          exact ⟨hne, Finset.inter_subset_right⟩
        · rw [decide_eq_false hne]
          simp [spokeSubsets, Finset.not_nonempty_iff_eq_empty.mp hne]
    · intro S₁ hS₁ S₂ hS₂ heq
      simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
      rcases hS₁ with ⟨hSub₁, _, hstart₁, _⟩
      rcases hS₂ with ⟨hSub₂, _, hstart₂, _⟩
      have hico₁ : pathEdgesIco 0 t ht ⊆ S₁ := by
        intro e he
        simp only [pathEdgesIco, Finset.mem_map] at he
        rcases he with ⟨a, _, rfl⟩
        have ha : a.1 ∈ Finset.Ico 0 t := a.2
        simp only [Finset.mem_Ico] at ha
        exact (pathEdge_mem_of_lastComponentStart_le S₁ t ht (by omega) ha.2).2
      have hico₂ : pathEdgesIco 0 t ht ⊆ S₂ := by
        intro e he
        simp only [pathEdgesIco, Finset.mem_map] at he
        rcases he with ⟨a, _, rfl⟩
        have ha : a.1 ∈ Finset.Ico 0 t := a.2
        simp only [Finset.mem_Ico] at ha
        exact (pathEdge_mem_of_lastComponentStart_le S₂ t ht (by omega) ha.2).2
      have hsp := prefixEdges_split_zero t ht
      have h1 : S₁ = pathEdgesIco 0 t ht ∪ (S₁ ∩ h54SpokeEdges 0 0 t) ∪
          (S₁ ∩ h54SpokeEdges 1 0 t) ∪ (S₁ ∩ h54SpokeEdges 2 0 t) := by
        ext e; constructor
        · intro he
          have he' := hsp ▸ hSub₁ he
          simp only [Finset.mem_union] at he' ⊢
          rcases he' with ((h | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_inter.mpr ⟨he, h⟩)))
          · exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨he, h⟩))
          · exact Or.inr (Finset.mem_inter.mpr ⟨he, h⟩)
        · intro he
          simp only [Finset.mem_union, Finset.mem_inter] at he
          rcases he with ((h | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
          · exact hico₁ h
          · exact h
          · exact h
          · exact h
      have h2 : S₂ = pathEdgesIco 0 t ht ∪ (S₂ ∩ h54SpokeEdges 0 0 t) ∪
          (S₂ ∩ h54SpokeEdges 1 0 t) ∪ (S₂ ∩ h54SpokeEdges 2 0 t) := by
        ext e; constructor
        · intro he
          have he' := hsp ▸ hSub₂ he
          simp only [Finset.mem_union] at he' ⊢
          rcases he' with ((h | h) | h) | h
          · exact Or.inl (Or.inl (Or.inl h))
          · exact Or.inl (Or.inl (Or.inr (Finset.mem_inter.mpr ⟨he, h⟩)))
          · exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨he, h⟩))
          · exact Or.inr (Finset.mem_inter.mpr ⟨he, h⟩)
        · intro he
          simp only [Finset.mem_union, Finset.mem_inter] at he
          rcases he with ((h | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
          · exact hico₂ h
          · exact h
          · exact h
          · exact h
      have heq0 : S₁ ∩ h54SpokeEdges 0 0 t = S₂ ∩ h54SpokeEdges 0 0 t := congrArg Prod.fst heq
      have heq1 : S₁ ∩ h54SpokeEdges 1 0 t = S₂ ∩ h54SpokeEdges 1 0 t := congrArg (fun p => p.2.1) heq
      have heq2 : S₁ ∩ h54SpokeEdges 2 0 t = S₂ ∩ h54SpokeEdges 2 0 t := congrArg (fun p => p.2.2) heq
      calc S₁ = pathEdgesIco 0 t ht ∪ (S₁ ∩ h54SpokeEdges 0 0 t) ∪
            (S₁ ∩ h54SpokeEdges 1 0 t) ∪ (S₁ ∩ h54SpokeEdges 2 0 t) := h1
        _ = pathEdgesIco 0 t ht ∪ (S₂ ∩ h54SpokeEdges 0 0 t) ∪
            (S₂ ∩ h54SpokeEdges 1 0 t) ∪ (S₂ ∩ h54SpokeEdges 2 0 t) := by rw [heq0, heq1, heq2]
        _ = S₂ := h2.symm
    · intro ⟨T0, T1, T2⟩ hT
      simp only [Finset.mem_product] at hT
      rcases hT with ⟨hT0, hT1, hT2⟩
      have hT0_sub : T0 ⊆ h54SpokeEdges 0 0 t := spokeSubsets_subset hT0
      have hT1_sub : T1 ⊆ h54SpokeEdges 1 0 t := spokeSubsets_subset hT1
      have hT2_sub : T2 ⊆ h54SpokeEdges 2 0 t := spokeSubsets_subset hT2
      have hinter0 : (pathEdgesIco 0 t ht ∪ T0 ∪ T1 ∪ T2) ∩ h54SpokeEdges 0 0 t = T0 := by
        ext e; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨((he | he) | he) | he, hsp⟩
          · exfalso; simp only [pathEdgesIco, Finset.mem_map] at he; rcases he with ⟨a, _, rfl⟩
            simp only [h54SpokeEdges, Finset.mem_filter] at hsp
            rcases hsp with ⟨_, k, _, _, hk⟩
            have ha_lt : a.1 < t := (Finset.mem_Ico.mp a.2).2
            have : (⟨51, by omega⟩ : Fin 54) ∈ pathEdge a.1 (by omega) := by
              change pathEdge a.1 (by omega) = _ at hk; rw [hk]; simp
            simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff] at this; rcases this with h | h <;> simp_all <;> omega
          · exact he
          · exfalso; exact absurd (hT1_sub he) (fun h => by
              simp only [h54SpokeEdges, Finset.mem_filter] at h hsp
              rcases h with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k0, _, _, hk0⟩
              have heq' : s(⟨k1.1, by omega⟩, (⟨52, by omega⟩ : Fin 54)) = s(⟨k0.1, by omega⟩, (⟨51, by omega⟩ : Fin 54)) := hk1.symm.trans hk0
              have : (⟨51, by omega⟩ : Fin 54) ∈ s(⟨k1.1, by omega⟩, (⟨52, by omega⟩ : Fin 54)) := by rw [heq']; simp
              simp [Fin.ext_iff] at this; omega)
          · exfalso; exact absurd (hT2_sub he) (fun h => by
              simp only [h54SpokeEdges, Finset.mem_filter] at h hsp
              rcases h with ⟨_, k2, _, _, hk2⟩; rcases hsp with ⟨_, k0, _, _, hk0⟩
              have heq' : s(⟨k2.1, by omega⟩, (⟨53, by omega⟩ : Fin 54)) = s(⟨k0.1, by omega⟩, (⟨51, by omega⟩ : Fin 54)) := hk2.symm.trans hk0
              have : (⟨51, by omega⟩ : Fin 54) ∈ s(⟨k2.1, by omega⟩, (⟨53, by omega⟩ : Fin 54)) := by rw [heq']; simp
              simp [Fin.ext_iff] at this; omega)
        · intro he; exact ⟨Or.inl (Or.inl (Or.inr he)), hT0_sub he⟩
      have hinter1 : (pathEdgesIco 0 t ht ∪ T0 ∪ T1 ∪ T2) ∩ h54SpokeEdges 1 0 t = T1 := by
        ext e; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨((he | he) | he) | he, hsp⟩
          · exfalso; simp only [pathEdgesIco, Finset.mem_map] at he; rcases he with ⟨a, _, rfl⟩
            simp only [h54SpokeEdges, Finset.mem_filter] at hsp
            rcases hsp with ⟨_, k, _, _, hk⟩
            have ha_lt : a.1 < t := (Finset.mem_Ico.mp a.2).2
            have : (⟨52, by omega⟩ : Fin 54) ∈ pathEdge a.1 (by omega) := by
              change pathEdge a.1 (by omega) = _ at hk; rw [hk]; simp
            simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff] at this; rcases this with h | h <;> simp_all <;> omega
          · exfalso; exact absurd (hT0_sub he) (fun h => by
              simp only [h54SpokeEdges, Finset.mem_filter] at h hsp
              rcases h with ⟨_, k0, _, _, hk0⟩; rcases hsp with ⟨_, k1, _, _, hk1⟩
              have heq' : s(⟨k0.1, by omega⟩, (⟨51, by omega⟩ : Fin 54)) = s(⟨k1.1, by omega⟩, (⟨52, by omega⟩ : Fin 54)) := hk0.symm.trans hk1
              have : (⟨52, by omega⟩ : Fin 54) ∈ s(⟨k0.1, by omega⟩, (⟨51, by omega⟩ : Fin 54)) := by rw [heq']; simp
              simp [Fin.ext_iff] at this; omega)
          · exact he
          · exfalso; exact absurd (hT2_sub he) (fun h => by
              simp only [h54SpokeEdges, Finset.mem_filter] at h hsp
              rcases h with ⟨_, k2, _, _, hk2⟩; rcases hsp with ⟨_, k1, _, _, hk1⟩
              have heq' : s(⟨k2.1, by omega⟩, (⟨53, by omega⟩ : Fin 54)) = s(⟨k1.1, by omega⟩, (⟨52, by omega⟩ : Fin 54)) := hk2.symm.trans hk1
              have : (⟨52, by omega⟩ : Fin 54) ∈ s(⟨k2.1, by omega⟩, (⟨53, by omega⟩ : Fin 54)) := by rw [heq']; simp
              simp [Fin.ext_iff] at this; omega)
        · intro he; exact ⟨Or.inl (Or.inr he), hT1_sub he⟩
      have hinter2 : (pathEdgesIco 0 t ht ∪ T0 ∪ T1 ∪ T2) ∩ h54SpokeEdges 2 0 t = T2 := by
        ext e; simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨((he | he) | he) | he, hsp⟩
          · exfalso; simp only [pathEdgesIco, Finset.mem_map] at he; rcases he with ⟨a, _, rfl⟩
            simp only [h54SpokeEdges, Finset.mem_filter] at hsp
            rcases hsp with ⟨_, k, _, _, hk⟩
            have ha_lt : a.1 < t := (Finset.mem_Ico.mp a.2).2
            have : (⟨53, by omega⟩ : Fin 54) ∈ pathEdge a.1 (by omega) := by
              change pathEdge a.1 (by omega) = _ at hk; rw [hk]; simp
            simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff] at this; rcases this with h | h <;> simp_all <;> omega
          · exfalso; exact absurd (hT0_sub he) (fun h => by
              simp only [h54SpokeEdges, Finset.mem_filter] at h hsp
              rcases h with ⟨_, k0, _, _, hk0⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
              have heq' : s(⟨k0.1, by omega⟩, (⟨51, by omega⟩ : Fin 54)) = s(⟨k2.1, by omega⟩, (⟨53, by omega⟩ : Fin 54)) := hk0.symm.trans hk2
              have : (⟨53, by omega⟩ : Fin 54) ∈ s(⟨k0.1, by omega⟩, (⟨51, by omega⟩ : Fin 54)) := by rw [heq']; simp
              simp [Fin.ext_iff] at this; omega)
          · exfalso; exact absurd (hT1_sub he) (fun h => by
              simp only [h54SpokeEdges, Finset.mem_filter] at h hsp
              rcases h with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
              have heq' : s(⟨k1.1, by omega⟩, (⟨52, by omega⟩ : Fin 54)) = s(⟨k2.1, by omega⟩, (⟨53, by omega⟩ : Fin 54)) := hk1.symm.trans hk2
              have : (⟨53, by omega⟩ : Fin 54) ∈ s(⟨k1.1, by omega⟩, (⟨52, by omega⟩ : Fin 54)) := by rw [heq']; simp
              simp [Fin.ext_iff] at this; omega)
          · exact he
        · intro he; exact ⟨Or.inr he, hT2_sub he⟩
      refine ⟨pathEdgesIco 0 t ht ∪ T0 ∪ T1 ∪ T2, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_powerset]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [prefixEdges_split_zero t ht]
          exact Finset.union_subset (Finset.union_subset (Finset.union_subset
            (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
            (hT0_sub.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)))
            (hT1_sub.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
            (hT2_sub.trans Finset.subset_union_right)
        · erw [← inducedPartition_path_union_spokes (s := 0) (t := t) (mask := ⟨mask, hm⟩) (hs := Nat.zero_le t) (ht := ht) (TA := T0) (TB := T1) (TC := T2) hT0_sub hT1_sub hT2_sub]
          · exact hpi
          · intro h; simp only [spokeSubsets, h, ↓reduceIte, Finset.mem_erase, Finset.ne_empty_iff_nonempty] at hT0; exact hT0.1
          · intro h; simp only [spokeSubsets, h, ↓reduceIte, Finset.mem_erase, Finset.ne_empty_iff_nonempty] at hT1; exact hT1.1
          · intro h; simp only [spokeSubsets, h, ↓reduceIte, Finset.mem_erase, Finset.ne_empty_iff_nonempty] at hT2; exact hT2.1
          · intro h; simp only [spokeSubsets, h, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hT0; exact hT0
          · intro h; simp only [spokeSubsets, h, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hT1; exact hT1
          · intro h; simp only [spokeSubsets, h, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hT2; exact hT2
        · have h0_mem : 0 ∈ (Finset.range (t + 1)).filter (fun s =>
              ∀ i, s ≤ i → i < t → ∃ (hi : i + 1 < 54),
                pathEdge i hi ∈ pathEdgesIco 0 t ht ∪ T0 ∪ T1 ∪ T2) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨Nat.zero_lt_succ t, fun i _ hit => ⟨by omega, ?_⟩⟩
            refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ?_))
            simp only [pathEdgesIco, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
            exact ⟨i, Finset.mem_Ico.mpr ⟨Nat.zero_le i, hit⟩, rfl⟩
          exact Nat.eq_zero_of_le_zero (by simpa [lastComponentStart] using Finset.min'_le _ 0 h0_mem)
        · simp only [maskOfSpokes, hinter0, hinter1, hinter2]
          have hb0 : T0.Nonempty ↔ (mask &&& 1) != 0 := by
            simp only [spokeSubsets] at hT0
            cases h : (mask &&& 1) != 0 <;> simp_all [Finset.ne_empty_iff_nonempty]
          have hb1 : T1.Nonempty ↔ (mask &&& 2) != 0 := by
            simp only [spokeSubsets] at hT1
            cases h : (mask &&& 2) != 0 <;> simp_all [Finset.ne_empty_iff_nonempty]
          have hb2 : T2.Nonempty ↔ (mask &&& 4) != 0 := by
            simp only [spokeSubsets] at hT2
            cases h : (mask &&& 4) != 0 <;> simp_all [Finset.ne_empty_iff_nonempty]
          simp only [hb0, hb1, hb2]
          interval_cases mask <;> decide
      · exact Prod.ext hinter0 (Prod.ext hinter1 hinter2)
  · simp only [hpi, Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    simp only [Finset.mem_powerset] at hS
    rintro ⟨hS_pi, hstart, hmask⟩
    have hico : pathEdgesIco 0 t ht ⊆ S := by
      intro e he
      simp only [pathEdgesIco, Finset.mem_map] at he
      rcases he with ⟨a, _, rfl⟩
      have ha : a.1 ∈ Finset.Ico 0 t := a.2
      simp only [Finset.mem_Ico] at ha
      exact (pathEdge_mem_of_lastComponentStart_le S t ht (by omega) ha.2).2
    have hsp := prefixEdges_split_zero t ht
    have hS_eq : S = pathEdgesIco 0 t ht ∪ (S ∩ h54SpokeEdges 0 0 t) ∪
        (S ∩ h54SpokeEdges 1 0 t) ∪ (S ∩ h54SpokeEdges 2 0 t) := by
      ext e; constructor
      · intro he
        have he' := hsp ▸ hS he
        simp only [Finset.mem_union] at he' ⊢
        rcases he' with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl h))
        · exact Or.inl (Or.inl (Or.inr (Finset.mem_inter.mpr ⟨he, h⟩)))
        · exact Or.inl (Or.inr (Finset.mem_inter.mpr ⟨he, h⟩))
        · exact Or.inr (Finset.mem_inter.mpr ⟨he, h⟩)
      · intro he
        simp only [Finset.mem_union, Finset.mem_inter] at he
        rcases he with ((h | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩
        · exact hico h
        · exact h
        · exact h
        · exact h
    erw [hS_eq, ← inducedPartition_path_union_spokes (s := 0) (t := t) (mask := ⟨mask, hm⟩) (hs := Nat.zero_le t) (ht := ht)
      (S ∩ h54SpokeEdges 0 0 t) (S ∩ h54SpokeEdges 1 0 t) (S ∩ h54SpokeEdges 2 0 t)
      Finset.inter_subset_right Finset.inter_subset_right Finset.inter_subset_right] at hS_pi
    · exact absurd hS_pi hpi
    · dsimp only; rw [← hmask, maskOfSpokes_bit0]; simp
    · dsimp only; rw [← hmask, maskOfSpokes_bit1]; simp
    · dsimp only; rw [← hmask, maskOfSpokes_bit2]; simp
    · dsimp only; rw [← hmask, maskOfSpokes_bit0]; simp
    · dsimp only; rw [← hmask, maskOfSpokes_bit1]; simp
    · dsimp only; rw [← hmask, maskOfSpokes_bit2]; simp

set_option maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
private lemma mathD_fiber_succ (t : ℕ) (ht : t < 51) (π : RGS) (s : ℕ) (hs : 1 ≤ s) (hst : s ≤ t)
    (mask : ℕ) (hm : mask < 8) (ρ : RGS) (_hρ : ρ ∈ allPartitions) :
    ((prefixEdges t).powerset.filter (fun S =>
      inducedPartition S == π ∧ lastComponentStart S t ht = s ∧
      maskOfSpokes S s t = mask ∧ inducedPartition (S ∩ prefixEdges (s - 1)) == ρ)).card =
    if joinRGS ρ (blockRGS mask s t) == π then hubWt mask s t * mathD (s - 1) ρ else 0 := by
  by_cases hpi : joinRGS ρ (blockRGS mask s t) == π
  · simp only [hpi, ↓reduceIte]
    have hcard_prod : (((prefixEdges (s - 1)).powerset.filter (fun S' => inducedPartition S' == ρ)) ×ˢ
        spokeSubsets 0 s t ((mask &&& 1) != 0) ×ˢ
        spokeSubsets 1 s t ((mask &&& 2) != 0) ×ˢ
        spokeSubsets 2 s t ((mask &&& 4) != 0)).card = hubWt mask s t * mathD (s - 1) ρ := by
      simp only [Finset.card_product, card_spokeSubsets _ s t hst ht, hubWt,
        Fin.val_zero, Fin.val_one, Fin.val_two]
      have hmathD : ((prefixEdges (s - 1)).powerset.filter (fun S' => inducedPartition S' == ρ)).card =
          mathD (s - 1) ρ := by
        rw [mathD]
        apply congrArg Finset.card
        ext S
        simp
      rw [hmathD]
      ring
    have hbij : ((prefixEdges t).powerset.filter (fun S =>
        inducedPartition S == π ∧ lastComponentStart S t ht = s ∧
        maskOfSpokes S s t = mask ∧ inducedPartition (S ∩ prefixEdges (s - 1)) == ρ)).card =
        (((prefixEdges (s - 1)).powerset.filter (fun S' => inducedPartition S' == ρ)) ×ˢ
          spokeSubsets 0 s t ((mask &&& 1) != 0) ×ˢ
          spokeSubsets 1 s t ((mask &&& 2) != 0) ×ˢ
          spokeSubsets 2 s t ((mask &&& 4) != 0)).card := by
      refine Finset.card_bij
        (fun S _ => (S ∩ prefixEdges (s - 1), S ∩ h54SpokeEdges 0 s t,
          S ∩ h54SpokeEdges 1 s t, S ∩ h54SpokeEdges 2 s t))
        ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS
        have hmask : maskOfSpokes S s t = mask := hS.2.2.2.1
        have hS_rho : (inducedPartition (S ∩ prefixEdges (s - 1)) == ρ) = true := hS.2.2.2.2
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨⟨Finset.inter_subset_right, hS_rho⟩, ?_, ?_, ?_⟩
        · rw [← hmask, maskOfSpokes_bit0]
          by_cases hne : (S ∩ h54SpokeEdges 0 s t).Nonempty
          · rw [decide_eq_true hne]
            simp only [spokeSubsets, ↓reduceIte, Finset.mem_erase, Finset.mem_powerset,
              Finset.ne_empty_iff_nonempty]
            exact ⟨hne, Finset.inter_subset_right⟩
          · rw [decide_eq_false hne]
            simp [spokeSubsets, Finset.not_nonempty_iff_eq_empty.mp hne]
        · rw [← hmask, maskOfSpokes_bit1]
          by_cases hne : (S ∩ h54SpokeEdges 1 s t).Nonempty
          · rw [decide_eq_true hne]
            simp only [spokeSubsets, ↓reduceIte, Finset.mem_erase, Finset.mem_powerset,
              Finset.ne_empty_iff_nonempty]
            exact ⟨hne, Finset.inter_subset_right⟩
          · rw [decide_eq_false hne]
            simp [spokeSubsets, Finset.not_nonempty_iff_eq_empty.mp hne]
        · rw [← hmask, maskOfSpokes_bit2]
          by_cases hne : (S ∩ h54SpokeEdges 2 s t).Nonempty
          · rw [decide_eq_true hne]
            simp only [spokeSubsets, ↓reduceIte, Finset.mem_erase, Finset.mem_powerset,
              Finset.ne_empty_iff_nonempty]
            exact ⟨hne, Finset.inter_subset_right⟩
          · rw [decide_eq_false hne]
            simp [spokeSubsets, Finset.not_nonempty_iff_eq_empty.mp hne]
      · intro S₁ hS₁ S₂ hS₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hS₁ hS₂
        rcases hS₁ with ⟨hSub₁, _, hstart₁, _, _⟩
        rcases hS₂ with ⟨hSub₂, _, hstart₂, _, _⟩
        have hnot₁ : pathEdge (s - 1) (by omega) ∉ S₁ := by
          have := pathEdge_pred_notMem_lastComponentStart S₁ t ht (by omega)
          rw [hstart₁] at this
          exact this (by omega)
        have hnot₂ : pathEdge (s - 1) (by omega) ∉ S₂ := by
          have := pathEdge_pred_notMem_lastComponentStart S₂ t ht (by omega)
          rw [hstart₂] at this
          exact this (by omega)
        have hico₁ : pathEdgesIco s t ht ⊆ S₁ := by
          intro e he
          simp only [pathEdgesIco, Finset.mem_map] at he
          rcases he with ⟨a, _, rfl⟩
          have ha : a.1 ∈ Finset.Ico s t := a.2
          simp only [Finset.mem_Ico] at ha
          exact (pathEdge_mem_of_lastComponentStart_le S₁ t ht (by omega) ha.2).2
        have hico₂ : pathEdgesIco s t ht ⊆ S₂ := by
          intro e he
          simp only [pathEdgesIco, Finset.mem_map] at he
          rcases he with ⟨a, _, rfl⟩
          have ha : a.1 ∈ Finset.Ico s t := a.2
          simp only [Finset.mem_Ico] at ha
          exact (pathEdge_mem_of_lastComponentStart_le S₂ t ht (by omega) ha.2).2
        have hsp := prefixEdges_split s t hs hst ht
        have h1 : S₁ = (S₁ ∩ prefixEdges (s - 1)) ∪ pathEdgesIco s t ht ∪
            (S₁ ∩ h54SpokeEdges 0 s t) ∪ (S₁ ∩ h54SpokeEdges 1 s t) ∪ (S₁ ∩ h54SpokeEdges 2 s t) := by
          ext e; constructor
          · intro he
            have he' : e ∈ prefixEdges (s - 1) ∪ {pathEdge (s - 1) (by omega)} ∪
                pathEdgesIco s t ht ∪ (h54SpokeEdges 0 s t ∪ h54SpokeEdges 1 s t ∪
                h54SpokeEdges 2 s t) := by rw [← hsp]; exact hSub₁ he
            simp only [Finset.mem_union, Finset.mem_singleton] at he'
            simp only [Finset.mem_union, Finset.mem_inter]
            rcases he' with (((h | rfl) | h) | ((h | h) | h))
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨he, h⟩)))
            · exact absurd he hnot₁
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inl (Or.inr ⟨he, h⟩))
            · exact Or.inl (Or.inr ⟨he, h⟩)
            · exact Or.inr ⟨he, h⟩
          · intro he
            simp only [Finset.mem_union, Finset.mem_inter] at he
            rcases he with ((((⟨h, _⟩ | h) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩)
            · exact h
            · exact hico₁ h
            · exact h
            · exact h
            · exact h
        have h2 : S₂ = (S₂ ∩ prefixEdges (s - 1)) ∪ pathEdgesIco s t ht ∪
            (S₂ ∩ h54SpokeEdges 0 s t) ∪ (S₂ ∩ h54SpokeEdges 1 s t) ∪ (S₂ ∩ h54SpokeEdges 2 s t) := by
          ext e; constructor
          · intro he
            have he' : e ∈ prefixEdges (s - 1) ∪ {pathEdge (s - 1) (by omega)} ∪
                pathEdgesIco s t ht ∪ (h54SpokeEdges 0 s t ∪ h54SpokeEdges 1 s t ∪
                h54SpokeEdges 2 s t) := by rw [← hsp]; exact hSub₂ he
            simp only [Finset.mem_union, Finset.mem_singleton] at he'
            simp only [Finset.mem_union, Finset.mem_inter]
            rcases he' with (((h | rfl) | h) | ((h | h) | h))
            · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨he, h⟩)))
            · exact absurd he hnot₂
            · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
            · exact Or.inl (Or.inl (Or.inr ⟨he, h⟩))
            · exact Or.inl (Or.inr ⟨he, h⟩)
            · exact Or.inr ⟨he, h⟩
          · intro he
            simp only [Finset.mem_union, Finset.mem_inter] at he
            rcases he with ((((⟨h, _⟩ | h) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩)
            · exact h
            · exact hico₂ h
            · exact h
            · exact h
            · exact h
        have heqp : S₁ ∩ prefixEdges (s - 1) = S₂ ∩ prefixEdges (s - 1) := congrArg Prod.fst heq
        have heq0 : S₁ ∩ h54SpokeEdges 0 s t = S₂ ∩ h54SpokeEdges 0 s t := congrArg (fun p => p.2.1) heq
        have heq1 : S₁ ∩ h54SpokeEdges 1 s t = S₂ ∩ h54SpokeEdges 1 s t := congrArg (fun p => p.2.2.1) heq
        have heq2 : S₁ ∩ h54SpokeEdges 2 s t = S₂ ∩ h54SpokeEdges 2 s t := congrArg (fun p => p.2.2.2) heq
        calc S₁ = (S₁ ∩ prefixEdges (s - 1)) ∪ pathEdgesIco s t ht ∪
              (S₁ ∩ h54SpokeEdges 0 s t) ∪ (S₁ ∩ h54SpokeEdges 1 s t) ∪ (S₁ ∩ h54SpokeEdges 2 s t) := h1
          _ = (S₂ ∩ prefixEdges (s - 1)) ∪ pathEdgesIco s t ht ∪
              (S₂ ∩ h54SpokeEdges 0 s t) ∪ (S₂ ∩ h54SpokeEdges 1 s t) ∪ (S₂ ∩ h54SpokeEdges 2 s t) := by
            rw [heqp, heq0, heq1, heq2]
          _ = S₂ := h2.symm
      · intro ⟨S_pre, T0, T1, T2⟩ hT
        simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset] at hT
        rcases hT with ⟨⟨hpre_sub, hpre_rho⟩, hT0, hT1, hT2⟩
        have hT0_sub : T0 ⊆ h54SpokeEdges 0 s t := spokeSubsets_subset hT0
        have hT1_sub : T1 ⊆ h54SpokeEdges 1 s t := spokeSubsets_subset hT1
        have hT2_sub : T2 ⊆ h54SpokeEdges 2 s t := spokeSubsets_subset hT2
        have hinter_pre : (S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) ∩ prefixEdges (s - 1) = S_pre := by
          ext e; simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨((((he | he) | he) | he) | he), hpre⟩
            · exact he
            · exfalso
              simp only [pathEdgesIco, Finset.mem_map] at he
              rcases he with ⟨a, _, rfl⟩
              have ha : a.1 ∈ Finset.Ico s t := a.2
              simp only [Finset.mem_Ico] at ha
              simp only [prefixEdges, Finset.mem_filter] at hpre
              have hle : a.1 + 1 ≤ s - 1 ∨ 51 ≤ a.1 + 1 := by simpa [pathEdge] using hpre.2 ⟨a.1 + 1, by omega⟩ (by simp [pathEdge])
              omega
            · exfalso
              have hsp := hT0_sub he
              simp only [h54SpokeEdges, Finset.mem_filter] at hsp
              rcases hsp with ⟨_, k, hsk, _, hk⟩
              simp only [prefixEdges, Finset.mem_filter] at hpre
              have hle : k.1 ≤ s - 1 ∨ 51 ≤ k.1 := by simpa [hk] using hpre.2 ⟨k.1, by omega⟩ (by rw [hk]; simp)
              omega
            · exfalso
              have hsp := hT1_sub he
              simp only [h54SpokeEdges, Finset.mem_filter] at hsp
              rcases hsp with ⟨_, k, hsk, _, hk⟩
              simp only [prefixEdges, Finset.mem_filter] at hpre
              have hle : k.1 ≤ s - 1 ∨ 51 ≤ k.1 := by simpa [hk] using hpre.2 ⟨k.1, by omega⟩ (by rw [hk]; simp)
              omega
            · exfalso
              have hsp := hT2_sub he
              simp only [h54SpokeEdges, Finset.mem_filter] at hsp
              rcases hsp with ⟨_, k, hsk, _, hk⟩
              simp only [prefixEdges, Finset.mem_filter] at hpre
              have hle : k.1 ≤ s - 1 ∨ 51 ≤ k.1 := by simpa [hk] using hpre.2 ⟨k.1, by omega⟩ (by rw [hk]; simp)
              omega
          · intro he; exact ⟨Or.inl (Or.inl (Or.inl (Or.inl he))), hpre_sub he⟩
        refine ⟨S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · rw [prefixEdges_split s t hs hst ht]
            exact Finset.union_subset (Finset.union_subset (Finset.union_subset (Finset.union_subset
              (hpre_sub.trans (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)))
              (Finset.subset_union_right.trans Finset.subset_union_left))
              (hT0_sub.trans ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_right)))
              (hT1_sub.trans ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_right)))
              (hT2_sub.trans (Finset.subset_union_right.trans Finset.subset_union_right))
          · rw [show S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2 = S_pre ∪ (pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) by ac_rfl]
            rw [inducedPartition_union_of_split hs hst ht hpre_sub (by
              exact Finset.union_subset (Finset.union_subset (Finset.union_subset
                (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
                (by intro _ he; simp [hT0_sub he]))
                (hT1_sub.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
                (hT2_sub.trans Finset.subset_union_right))]
            erw [← inducedPartition_path_union_spokes (s := s) (t := t) (mask := ⟨mask, hm⟩) (hs := hst) (ht := ht) (TA := T0) (TB := T1) (TC := T2) hT0_sub hT1_sub hT2_sub]
            · rw [beq_iff_eq.mp hpre_rho]; exact hpi
            · intro h; simp only [spokeSubsets, h, ↓reduceIte, Finset.mem_erase, Finset.ne_empty_iff_nonempty] at hT0; exact hT0.1
            · intro h; simp only [spokeSubsets, h, ↓reduceIte, Finset.mem_erase, Finset.ne_empty_iff_nonempty] at hT1; exact hT1.1
            · intro h; simp only [spokeSubsets, h, ↓reduceIte, Finset.mem_erase, Finset.ne_empty_iff_nonempty] at hT2; exact hT2.1
            · intro h; simp only [spokeSubsets, h, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hT0; exact hT0
            · intro h; simp only [spokeSubsets, h, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hT1; exact hT1
            · intro h; simp only [spokeSubsets, h, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton] at hT2; exact hT2
          · -- lastComponentStart = s
            have hs_mem : s ∈ (Finset.range (t + 1)).filter (fun s' =>
                ∀ i, s' ≤ i → i < t → ∃ (hi : i + 1 < 54),
                  pathEdge i hi ∈ S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) := by
              simp only [Finset.mem_filter, Finset.mem_range]
              refine ⟨by omega, fun i hsi hit => ⟨by omega, ?_⟩⟩
              refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ?_)))
              simp only [pathEdgesIco, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
              exact ⟨i, Finset.mem_Ico.mpr ⟨hsi, hit⟩, rfl⟩
            have hle_s : lastComponentStart (S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) t ht ≤ s := by
              simpa [lastComponentStart] using Finset.min'_le _ s hs_mem
            have hge_s : s ≤ lastComponentStart (S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) t ht := by
              by_contra hlt
              push Not at hlt
              have hmem := (pathEdge_mem_of_lastComponentStart_le (S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) t ht (i := s - 1) (by omega) (by omega)).2
              simp only [Finset.mem_union] at hmem
              rcases hmem with ((((h | h) | h) | h) | h)
              · have hpre := hpre_sub h
                simp only [prefixEdges, Finset.mem_filter] at hpre
                have : s ≤ s - 1 ∨ 51 ≤ s := hpre.2 ⟨s, by omega⟩ (by simp [pathEdge]; omega)
                omega
              · simp only [pathEdgesIco, Finset.mem_map] at h
                rcases h with ⟨a, _, ha_eq⟩
                have ha_mem : a.1 ∈ Finset.Ico s t := a.2
                simp only [Finset.mem_Ico] at ha_mem
                have : (⟨s - 1, by omega⟩ : Fin 54) ∈ pathEdge a.1 (by omega) := by
                  change pathEdge a.1 (by omega) = _ at ha_eq; rw [ha_eq]; simp [pathEdge]
                simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff] at this
                rcases this with h1 | h1 <;> omega
              · have hsp := hT0_sub h
                simp only [h54SpokeEdges, Finset.mem_filter] at hsp
                rcases hsp with ⟨_, k, _, _, hk⟩
                have : (⟨51, by omega⟩ : Fin 54) ∈ pathEdge (s - 1) (by omega) := by rw [hk]; simp
                simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff] at this
                rcases this with h1 | h1 <;> omega
              · have hsp := hT1_sub h
                simp only [h54SpokeEdges, Finset.mem_filter] at hsp
                rcases hsp with ⟨_, k, _, _, hk⟩
                have : (⟨52, by omega⟩ : Fin 54) ∈ pathEdge (s - 1) (by omega) := by rw [hk]; simp
                simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff] at this
                rcases this with h1 | h1 <;> omega
              · have hsp := hT2_sub h
                simp only [h54SpokeEdges, Finset.mem_filter] at hsp
                rcases hsp with ⟨_, k, _, _, hk⟩
                have : (⟨53, by omega⟩ : Fin 54) ∈ pathEdge (s - 1) (by omega) := by rw [hk]; simp
                simp only [pathEdge, Sym2.mem_iff, Fin.ext_iff] at this
                rcases this with h1 | h1 <;> omega
            omega
          · have hinter_0 : (S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) ∩ h54SpokeEdges 0 s t = T0 := by
              ext e; simp only [Finset.mem_inter, Finset.mem_union]; constructor
              · rintro ⟨(((h | h) | h) | h) | h, hsp⟩
                · have h1 := hpre_sub h
                  simp only [prefixEdges, h54SpokeEdges, Finset.mem_filter] at h1 hsp
                  rcases hsp with ⟨_, k, _, _, hk⟩
                  have hle := h1.2 ⟨k.1, by omega⟩ (by rw [hk]; simp); simp at hle; omega
                · simp only [pathEdgesIco, h54SpokeEdges, Finset.mem_map, Finset.mem_filter] at h hsp
                  rcases h with ⟨a, _, rfl⟩; rcases hsp with ⟨_, k, _, _, hk⟩
                  have ha := a.2; simp only [Finset.mem_Ico] at ha
                  simp [pathEdge, Fin.ext_iff] at hk; omega
                · exact h
                · have h1 := hT1_sub h
                  simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                  rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                  rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
                · have h1 := hT2_sub h
                  simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                  rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                  rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
              · intro h; exact ⟨Or.inl (Or.inl (Or.inr h)), hT0_sub h⟩
            have hinter_1 : (S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) ∩ h54SpokeEdges 1 s t = T1 := by
              ext e; simp only [Finset.mem_inter, Finset.mem_union]; constructor
              · rintro ⟨(((h | h) | h) | h) | h, hsp⟩
                · have h1 := hpre_sub h
                  simp only [prefixEdges, h54SpokeEdges, Finset.mem_filter] at h1 hsp
                  rcases hsp with ⟨_, k, _, _, hk⟩
                  have hle := h1.2 ⟨k.1, by omega⟩ (by rw [hk]; simp); simp at hle; omega
                · simp only [pathEdgesIco, h54SpokeEdges, Finset.mem_map, Finset.mem_filter] at h hsp
                  rcases h with ⟨a, _, rfl⟩; rcases hsp with ⟨_, k, _, _, hk⟩
                  have ha := a.2; simp only [Finset.mem_Ico] at ha
                  simp [pathEdge, Fin.ext_iff] at hk; omega
                · have h1 := hT0_sub h
                  simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                  rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                  rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
                · exact h
                · have h1 := hT2_sub h
                  simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                  rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                  rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
              · intro h; exact ⟨Or.inl (Or.inr h), hT1_sub h⟩
            have hinter_2 : (S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) ∩ h54SpokeEdges 2 s t = T2 := by
              ext e; simp only [Finset.mem_inter, Finset.mem_union]; constructor
              · rintro ⟨(((h | h) | h) | h) | h, hsp⟩
                · have h1 := hpre_sub h
                  simp only [prefixEdges, h54SpokeEdges, Finset.mem_filter] at h1 hsp
                  rcases hsp with ⟨_, k, _, _, hk⟩
                  have hle := h1.2 ⟨k.1, by omega⟩ (by rw [hk]; simp); simp at hle; omega
                · simp only [pathEdgesIco, h54SpokeEdges, Finset.mem_map, Finset.mem_filter] at h hsp
                  rcases h with ⟨a, _, rfl⟩; rcases hsp with ⟨_, k, _, _, hk⟩
                  have ha := a.2; simp only [Finset.mem_Ico] at ha
                  simp [pathEdge, Fin.ext_iff] at hk; omega
                · have h1 := hT0_sub h
                  simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                  rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                  rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
                · have h1 := hT1_sub h
                  simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                  rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                  rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
                · exact h
              · intro h; exact ⟨Or.inr h, hT2_sub h⟩
            simp only [maskOfSpokes]
            rw [hinter_0, hinter_1, hinter_2]
            interval_cases mask <;> simp_all [spokeSubsets]
          · rw [hinter_pre]; exact hpre_rho
        · have hinter_0 : (S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) ∩ h54SpokeEdges 0 s t = T0 := by
            ext e; simp only [Finset.mem_inter, Finset.mem_union]; constructor
            · rintro ⟨(((h | h) | h) | h) | h, hsp⟩
              · have h1 := hpre_sub h
                simp only [prefixEdges, h54SpokeEdges, Finset.mem_filter] at h1 hsp
                rcases hsp with ⟨_, k, _, _, hk⟩
                have hle := h1.2 ⟨k.1, by omega⟩ (by rw [hk]; simp); simp at hle; omega
              · simp only [pathEdgesIco, h54SpokeEdges, Finset.mem_map, Finset.mem_filter] at h hsp
                rcases h with ⟨a, _, rfl⟩; rcases hsp with ⟨_, k, _, _, hk⟩
                have ha := a.2; simp only [Finset.mem_Ico] at ha
                simp [pathEdge, Fin.ext_iff] at hk; omega
              · exact h
              · have h1 := hT1_sub h
                simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
              · have h1 := hT2_sub h
                simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
            · intro h; exact ⟨Or.inl (Or.inl (Or.inr h)), hT0_sub h⟩
          have hinter_1 : (S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) ∩ h54SpokeEdges 1 s t = T1 := by
            ext e; simp only [Finset.mem_inter, Finset.mem_union]; constructor
            · rintro ⟨(((h | h) | h) | h) | h, hsp⟩
              · have h1 := hpre_sub h
                simp only [prefixEdges, h54SpokeEdges, Finset.mem_filter] at h1 hsp
                rcases hsp with ⟨_, k, _, _, hk⟩
                have hle := h1.2 ⟨k.1, by omega⟩ (by rw [hk]; simp); simp at hle; omega
              · simp only [pathEdgesIco, h54SpokeEdges, Finset.mem_map, Finset.mem_filter] at h hsp
                rcases h with ⟨a, _, rfl⟩; rcases hsp with ⟨_, k, _, _, hk⟩
                have ha := a.2; simp only [Finset.mem_Ico] at ha
                simp [pathEdge, Fin.ext_iff] at hk; omega
              · have h1 := hT0_sub h
                simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
              · exact h
              · have h1 := hT2_sub h
                simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
            · intro h; exact ⟨Or.inl (Or.inr h), hT1_sub h⟩
          have hinter_2 : (S_pre ∪ pathEdgesIco s t ht ∪ T0 ∪ T1 ∪ T2) ∩ h54SpokeEdges 2 s t = T2 := by
            ext e; simp only [Finset.mem_inter, Finset.mem_union]; constructor
            · rintro ⟨(((h | h) | h) | h) | h, hsp⟩
              · have h1 := hpre_sub h
                simp only [prefixEdges, h54SpokeEdges, Finset.mem_filter] at h1 hsp
                rcases hsp with ⟨_, k, _, _, hk⟩
                have hle := h1.2 ⟨k.1, by omega⟩ (by rw [hk]; simp); simp at hle; omega
              · simp only [pathEdgesIco, h54SpokeEdges, Finset.mem_map, Finset.mem_filter] at h hsp
                rcases h with ⟨a, _, rfl⟩; rcases hsp with ⟨_, k, _, _, hk⟩
                have ha := a.2; simp only [Finset.mem_Ico] at ha
                simp [pathEdge, Fin.ext_iff] at hk; omega
              · have h1 := hT0_sub h
                simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
              · have h1 := hT1_sub h
                simp only [h54SpokeEdges, Finset.mem_filter] at h1 hsp
                rcases h1 with ⟨_, k1, _, _, hk1⟩; rcases hsp with ⟨_, k2, _, _, hk2⟩
                rw [hk1] at hk2; have := k1.isLt; simp [Fin.ext_iff] at hk2; omega
              · exact h
            · intro h; exact ⟨Or.inr h, hT2_sub h⟩
          exact Prod.ext hinter_pre (Prod.ext hinter_0 (Prod.ext hinter_1 hinter_2))
    exact hbij.trans hcard_prod
  · simp only [hpi, Bool.false_eq_true, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS
    simp only [Finset.mem_powerset] at hS
    rintro ⟨hS_pi, hstart, hmask, hS_rho⟩
    have hnot : pathEdge (s - 1) (by omega) ∉ S := by
      have := pathEdge_pred_notMem_lastComponentStart S t ht (by omega)
      rw [hstart] at this
      exact this (by omega)
    have hico : pathEdgesIco s t ht ⊆ S := by
      intro e he
      simp only [pathEdgesIco, Finset.mem_map] at he
      rcases he with ⟨a, _, rfl⟩
      have ha : a.1 ∈ Finset.Ico s t := a.2
      simp only [Finset.mem_Ico] at ha
      exact (pathEdge_mem_of_lastComponentStart_le S t ht (by omega) ha.2).2
    have hsp := prefixEdges_split s t hs hst ht
    have hS_eq : S = (S ∩ prefixEdges (s - 1)) ∪ (pathEdgesIco s t ht ∪
        (S ∩ h54SpokeEdges 0 s t) ∪ (S ∩ h54SpokeEdges 1 s t) ∪ (S ∩ h54SpokeEdges 2 s t)) := by
      ext e; constructor
      · intro he
        have he' : e ∈ prefixEdges (s - 1) ∪ {pathEdge (s - 1) (by omega)} ∪
            pathEdgesIco s t ht ∪ (h54SpokeEdges 0 s t ∪ h54SpokeEdges 1 s t ∪
            h54SpokeEdges 2 s t) := by rw [← hsp]; exact hS he
        simp only [Finset.mem_union, Finset.mem_singleton] at he'
        simp only [Finset.mem_union, Finset.mem_inter]
        rcases he' with (((h | rfl) | h) | ((h | h) | h))
        · exact Or.inl ⟨he, h⟩
        · exact absurd he hnot
        · exact Or.inr (Or.inl (Or.inl (Or.inl h)))
        · exact Or.inr (Or.inl (Or.inl (Or.inr ⟨he, h⟩)))
        · exact Or.inr (Or.inl (Or.inr ⟨he, h⟩))
        · exact Or.inr (Or.inr ⟨he, h⟩)
      · intro he
        simp only [Finset.mem_union, Finset.mem_inter] at he
        rcases he with ⟨h, _⟩ | (((h | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩)
        · exact h
        · exact hico h
        · exact h
        · exact h
        · exact h
    rw [hS_eq, inducedPartition_union_of_split hs hst ht Finset.inter_subset_right (by
      exact Finset.union_subset (Finset.union_subset (Finset.union_subset
        (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        (Finset.inter_subset_right.trans (Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left))))
        (Finset.inter_subset_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
        (Finset.inter_subset_right.trans Finset.subset_union_right))] at hS_pi
    erw [← inducedPartition_path_union_spokes (s := s) (t := t) (mask := ⟨mask, hm⟩) (hs := hst) (ht := ht)
      (TA := S ∩ h54SpokeEdges 0 s t) (TB := S ∩ h54SpokeEdges 1 s t) (TC := S ∩ h54SpokeEdges 2 s t)
      Finset.inter_subset_right Finset.inter_subset_right Finset.inter_subset_right] at hS_pi
    · rw [beq_iff_eq.mp hS_rho] at hS_pi; exact absurd hS_pi hpi
    · dsimp only; rw [← hmask, maskOfSpokes_bit0]; simp
    · dsimp only; rw [← hmask, maskOfSpokes_bit1]; simp
    · dsimp only; rw [← hmask, maskOfSpokes_bit2]; simp
    · dsimp only; rw [← hmask, maskOfSpokes_bit0]; simp
    · dsimp only; rw [← hmask, maskOfSpokes_bit1]; simp
    · dsimp only; rw [← hmask, maskOfSpokes_bit2]; simp

theorem mathD_eq_sum_recurrence (t : ℕ) (ht : t < 51) (π : RGS) :
    mathD t π = ∑ s ∈ Finset.range (t + 1), ∑ mask ∈ Finset.range 8,
      if s = 0 then
        (if blockRGS mask 0 t == π then hubWt mask 0 t else 0)
      else
        ∑ ρ ∈ allPartitions.toFinset,
          (if joinRGS ρ (blockRGS mask s t) == π then hubWt mask s t * mathD (s - 1) ρ else 0) := by
  rw [mathD]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun S => lastComponentStart S t ht)
    (t := Finset.range (t + 1)) (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (lastComponentStart_le S t ht)))]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs_lt : s < t + 1 := Finset.mem_range.mp hs
  rw [Finset.card_eq_sum_card_fiberwise (f := fun S => maskOfSpokes S s t)
    (t := Finset.range 8) (fun S _ => Finset.mem_range.mpr (maskOfSpokes_lt_eight S s t))]
  refine Finset.sum_congr rfl fun mask hm => ?_
  have hm_lt : mask < 8 := Finset.mem_range.mp hm
  by_cases hs0 : s = 0
  · subst hs0
    simp only [↓reduceIte]
    rw [← mathD_fiber_zero t ht π mask hm_lt]
    refine congrArg Finset.card (Finset.ext fun S => ?_); simp only [Finset.mem_filter, and_assoc, beq_iff_eq]
  · simp only [hs0, ↓reduceIte]
    rw [Finset.card_eq_sum_card_fiberwise (f := fun S => inducedPartition (S ∩ prefixEdges (s - 1)))
      (t := allPartitions.toFinset) (fun S _ => List.mem_toFinset.mpr (inducedPartition_mem_allPartitions _))]
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [← mathD_fiber_succ t ht π s (Nat.pos_of_ne_zero hs0) (Nat.lt_succ_iff.mp hs_lt) mask hm_lt ρ (List.mem_toFinset.mp hρ)]
    refine congrArg Finset.card (Finset.ext fun S => ?_); simp only [Finset.mem_filter, and_assoc, beq_iff_eq]

end Recurrence

section Bridge

private lemma allPartitions_nodup : allPartitions.Nodup := by decide

private lemma listAddAt_length (xs : List ℕ) (idx v : ℕ) :
    (listAddAt xs idx v).length = xs.length := by
  induction xs generalizing idx with
  | nil => simp [listAddAt]
  | cons a t ih =>
    cases idx with
    | zero => simp [listAddAt]
    | succ n => simp [listAddAt, ih]

private lemma listAddAt_getD (xs : List ℕ) (idx v p : ℕ) :
    (listAddAt xs idx v).getD p 0 =
      xs.getD p 0 + (if idx == p ∧ idx < xs.length then v else 0) := by
  induction xs generalizing idx p with
  | nil => simp [listAddAt]
  | cons a t ih =>
    cases idx with
    | zero =>
      cases p with
      | zero => simp [listAddAt]
      | succ q => simp [listAddAt]
    | succ n =>
      cases p with
      | zero => simp [listAddAt]
      | succ q =>
        simp only [listAddAt, List.getD_cons_succ, List.length_cons, ih]
        congr 2; simp

private lemma foldl_listAddAt_length {α : Type*} (xs : List α) (f : α → ℕ × ℕ) (dt0 : List ℕ) :
    (xs.foldl (fun dt x => listAddAt dt (f x).1 (f x).2) dt0).length = dt0.length := by
  induction xs generalizing dt0 with
  | nil => rfl
  | cons a t ih => simp only [List.foldl_cons, ih, listAddAt_length]

private lemma foldl_listAddAt_getD {α : Type*} (xs : List α) (f : α → ℕ × ℕ)
    (dt0 : List ℕ) (p : ℕ) :
    (xs.foldl (fun dt x => listAddAt dt (f x).1 (f x).2) dt0).getD p 0 =
      dt0.getD p 0 + (xs.map (fun x => if (f x).1 == p ∧ (f x).1 < dt0.length then (f x).2 else 0)).sum := by
  induction xs generalizing dt0 with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, listAddAt_getD, listAddAt_length]
    omega

private lemma joinTable_getD (rIdx bIdx : ℕ) (hr : rIdx < 52) (hb : bIdx < 52) :
    (joinTable.getD rIdx []).getD bIdx 0 =
      (allPartitions.findIdx? (· == joinRGS (allPartitions.getD rIdx []) (allPartitions.getD bIdx []))).getD 0 := by
  have hlen : allPartitions.length = 52 := bell5_eq_52
  simp only [joinTable, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by omega : rIdx < allPartitions.length),
    List.getElem?_eq_getElem (by omega : bIdx < allPartitions.length),
    Option.map_some, Option.getD_some]

private lemma findIdx?_getD_eq_iff (x : RGS) (hx : x ∈ allPartitions) (pIdx : ℕ) (hp : pIdx < 52) :
    ((allPartitions.findIdx? (· == x)).getD 0 == pIdx) = (x == allPartitions.getD pIdx []) := by
  have hlen : allPartitions.length = 52 := bell5_eq_52
  cases h : allPartitions.findIdx? (· == x) with
  | none =>
    simp only [List.findIdx?_eq_none_iff] at h
    exact absurd (h x hx) (by simp)
  | some k =>
    obtain ⟨hk_lt, hk_eq, _⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp only [Option.getD_some, beq_iff_eq] at hk_eq ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← hk_eq]
    rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]
    exact (allPartitions_nodup.getElem_inj_iff).symm

set_option maxRecDepth 100000 in
private lemma joinRGS_disc : ∀ p ∈ allPartitions, joinRGS [0, 1, 2, 3, 4] p = p := by decide

private lemma foldl_listAddAt_if_length {α : Type*} (xs : List α) (cond : α → Bool)
    (f : α → ℕ × ℕ) (dt0 : List ℕ) :
    (xs.foldl (fun dt x => if cond x then listAddAt dt (f x).1 (f x).2 else dt) dt0).length = dt0.length := by
  induction xs generalizing dt0 with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    split_ifs <;> simp [ih, listAddAt_length]

private lemma foldl_listAddAt_if_getD {α : Type*} (xs : List α) (cond : α → Bool)
    (f : α → ℕ × ℕ) (dt0 : List ℕ) (p : ℕ) :
    (xs.foldl (fun dt x => if cond x then listAddAt dt (f x).1 (f x).2 else dt) dt0).getD p 0 =
      dt0.getD p 0 + (xs.map (fun x =>
        if cond x ∧ (f x).1 == p ∧ (f x).1 < dt0.length then (f x).2 else 0)).sum := by
  induction xs generalizing dt0 with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases hcond : cond a = true
    · simp only [hcond, ↓reduceIte, true_and, ih, listAddAt_getD, listAddAt_length]
      omega
    · simp only [hcond, ↓reduceIte, Bool.false_eq_true, false_and, zero_add, ih]

private lemma foldl_length_eq {α : Type*} (xs : List α) (f : List ℕ → α → List ℕ)
    (hf : ∀ dt x, dt.length = 52 → (f dt x).length = 52) (dt0 : List ℕ) (h0 : dt0.length = 52) :
    (xs.foldl f dt0).length = 52 := by
  induction xs generalizing dt0 with
  | nil => exact h0
  | cons a t ih => exact ih (f dt0 a) (hf dt0 a h0)

private lemma foldl_getD_add {α : Type*} (xs : List α) (f : List ℕ → α → List ℕ) (g : α → ℕ)
    (p : ℕ)
    (hf : ∀ dt x, x ∈ xs → dt.length = 52 → (f dt x).length = 52 ∧ (f dt x).getD p 0 = dt.getD p 0 + g x)
    (dt0 : List ℕ) (h0 : dt0.length = 52) :
    (xs.foldl f dt0).getD p 0 = dt0.getD p 0 + (xs.map g).sum := by
  induction xs generalizing dt0 with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    obtain ⟨hlen, hget⟩ := hf dt0 a List.mem_cons_self h0
    rw [ih (fun dt x hx => hf dt x (List.mem_cons_of_mem a hx)) (f dt0 a) hlen, hget]
    omega

private lemma sum_map_range (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private lemma stepColumn_length (t : ℕ) (dp : List (List ℕ)) :
    (stepColumn t dp).length = 52 :=
  foldl_length_eq _ _ (fun dt s hs =>
    foldl_length_eq _ _ (fun dt' mask hm =>
      (foldl_listAddAt_if_length (List.range 52) _ (fun rIdx =>
        ((joinTable.getD rIdx []).getD ((allPartitions.findIdx? (· == blockRGS mask s t)).getD 0) 0,
         (List.range 3).foldl (fun acc h =>
           if (mask &&& (1 <<< h)) != 0 then acc * (2 ^ spokeCount h s t - 1) else acc) 1 *
           (if s == 0 then initDP else dp.getD (s - 1) (List.replicate 52 0)).getD rIdx 0)) dt').trans hm)
      dt hs)
    (List.replicate 52 0) List.length_replicate

private lemma sum_allPartitions_toFinset (g : RGS → ℕ) :
    ∑ ρ ∈ allPartitions.toFinset, g ρ = ∑ rIdx ∈ Finset.range 52, g (allPartitions.getD rIdx []) := by
  rw [List.sum_toFinset _ allPartitions_nodup, ← sum_map_range]
  congr 1

private lemma initDP_getD (rIdx : ℕ) (hr : rIdx < 52) :
    initDP.getD rIdx 0 = if allPartitions.getD rIdx [] == [0, 1, 2, 3, 4] then 1 else 0 := by
  have hmem : [0, 1, 2, 3, 4] ∈ allPartitions := by decide
  simp only [initDP, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hr, Option.map_some, Option.getD_some]
  split_ifs with h1 h2 h2
  · rfl
  · have := findIdx?_getD_eq_iff [0, 1, 2, 3, 4] hmem rIdx hr
    rw [Bool.eq_iff_iff] at this; simp only [beq_iff_eq] at h1 h2 this
    exact absurd (this.mp h1.symm).symm h2
  · have := findIdx?_getD_eq_iff [0, 1, 2, 3, 4] hmem rIdx hr
    rw [Bool.eq_iff_iff] at this; simp only [beq_iff_eq] at h1 h2 this
    exact absurd (this.mpr h2.symm).symm h1
  · rfl

private lemma stepInner_getD (prev : List ℕ) (bIdx hwt : ℕ) (dt' : List ℕ) (hdt' : dt'.length = 52) (pIdx : ℕ) :
    ((List.range 52).foldl (fun dt rIdx =>
      let w := prev.getD rIdx 0
      if w != 0 then
        let jIdx := (joinTable.getD rIdx []).getD bIdx 0
        listAddAt dt jIdx (hwt * w)
      else dt) dt').getD pIdx 0 =
    dt'.getD pIdx 0 + ∑ rIdx ∈ Finset.range 52,
      if (prev.getD rIdx 0 != 0) = true ∧
          ((joinTable.getD rIdx []).getD bIdx 0 == pIdx) = true ∧
          (joinTable.getD rIdx []).getD bIdx 0 < 52 then
        hwt * prev.getD rIdx 0
      else 0 := by
  rw [foldl_listAddAt_if_getD (xs := List.range 52)
    (cond := fun rIdx => prev.getD rIdx 0 != 0)
    (f := fun rIdx => ((joinTable.getD rIdx []).getD bIdx 0, hwt * prev.getD rIdx 0))
    (dt0 := dt') (p := pIdx), hdt', sum_map_range]

set_option maxHeartbeats 1600000 in
private lemma stepColumn_getD (t : ℕ) (ht : t < 51) (dp : List (List ℕ))
    (hdp_val : ∀ s < t, ∀ rIdx < 52, (dp.getD s []).getD rIdx 0 = mathD s (allPartitions.getD rIdx []))
    (pIdx : ℕ) (hp : pIdx < 52) :
    (stepColumn t dp).getD pIdx 0 = mathD t (allPartitions.getD pIdx []) := by
  rw [mathD_eq_sum_recurrence t ht]
  simp only [stepColumn]
  rw [foldl_getD_add (g := fun s => ∑ mask ∈ Finset.range 8,
    if s = 0 then (if blockRGS mask 0 t == allPartitions.getD pIdx [] then hubWt mask 0 t else 0)
    else ∑ ρ ∈ allPartitions.toFinset,
      if joinRGS ρ (blockRGS mask s t) == allPartitions.getD pIdx [] then hubWt mask s t * mathD (s - 1) ρ else 0)
    (p := pIdx)]
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate, show pIdx < 52 from hp, ↓reduceIte,
      Option.getD_some, zero_add, sum_map_range]
  · intro dt s hs_mem hdt_len
    have hs_lt : s < t + 1 := List.mem_range.mp hs_mem
    refine ⟨?_, ?_⟩
    · apply foldl_length_eq
      · intro dt' mask hm_mem
        exact (foldl_listAddAt_if_length (List.range 52) _ (fun rIdx =>
          ((joinTable.getD rIdx []).getD ((allPartitions.findIdx? (· == blockRGS mask s t)).getD 0) 0, _)) dt').trans hm_mem
      · exact hdt_len
    · rw [foldl_getD_add (g := fun mask =>
        if s = 0 then (if blockRGS mask 0 t == allPartitions.getD pIdx [] then hubWt mask 0 t else 0)
        else ∑ ρ ∈ allPartitions.toFinset,
          if joinRGS ρ (blockRGS mask s t) == allPartitions.getD pIdx [] then hubWt mask s t * mathD (s - 1) ρ else 0)
        (p := pIdx)]
      · simp only [sum_map_range]
      · intro dt' mask hm_mem hdt'_len
        have hm_lt : mask < 8 := List.mem_range.mp hm_mem
        refine ⟨?_, ?_⟩
        · exact (foldl_listAddAt_if_length (List.range 52) _ (fun rIdx =>
            ((joinTable.getD rIdx []).getD ((allPartitions.findIdx? (· == blockRGS mask s t)).getD 0) 0, _)) dt').trans hdt'_len
        · refine (stepInner_getD
            (if s == 0 then initDP else dp.getD (s - 1) (List.replicate 52 0))
            ((allPartitions.findIdx? (· == blockRGS mask s t)).getD 0)
            ((List.range 3).foldl (fun acc h =>
              if (mask &&& (1 <<< h)) != 0 then acc * (2 ^ spokeCount h s t - 1) else acc) 1)
            dt' hdt'_len pIdx).trans ?_
          apply congrArg (dt'.getD pIdx 0 + ·)
          by_cases hs0 : s = 0
          · subst hs0
            simp only [beq_self_eq_true, ↓reduceIte, ← hubWt_eq_foldl]
            have hmem_b : blockRGS mask 0 t ∈ allPartitions := blockRGS_mem_allPartitions ⟨mask, hm_lt⟩ ⟨0, by omega⟩ ⟨t, ht⟩
            have hb_lt : (allPartitions.findIdx? (· == blockRGS mask 0 t)).getD 0 < 52 := by
              cases h : allPartitions.findIdx? (· == blockRGS mask 0 t) with
              | none => simp
              | some k =>
                have := (List.findIdx?_eq_some_iff_getElem.mp h).1
                have : allPartitions.length = 52 := bell5_eq_52
                simp; omega
            refine (Finset.sum_eq_single_of_mem ((allPartitions.findIdx? (· == [0, 1, 2, 3, 4])).getD 0) ?_ ?_).trans ?_
            · simp only [Finset.mem_range]
              cases h : allPartitions.findIdx? (· == [0, 1, 2, 3, 4]) with
              | none => simp
              | some k =>
                have := (List.findIdx?_eq_some_iff_getElem.mp h).1
                have : allPartitions.length = 52 := bell5_eq_52
                simp; omega
            · intro rIdx hr_mem hr_ne
              have hr_lt : rIdx < 52 := Finset.mem_range.mp hr_mem
              rw [initDP_getD rIdx hr_lt]
              have hmem_d : [0, 1, 2, 3, 4] ∈ allPartitions := by decide
              have hne : (allPartitions.getD rIdx [] == [0, 1, 2, 3, 4]) = false := by
                by_contra h
                simp only [Bool.not_eq_false] at h
                have := findIdx?_getD_eq_iff [0, 1, 2, 3, 4] hmem_d rIdx hr_lt
                rw [Bool.eq_iff_iff] at this; simp only [beq_iff_eq] at this h
                exact hr_ne (this.mpr h.symm).symm
              simp only [hne, Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, false_and]
            · have hmem_d : [0, 1, 2, 3, 4] ∈ allPartitions := by decide
              have hd_lt : (allPartitions.findIdx? (· == [0, 1, 2, 3, 4])).getD 0 < 52 := by
                cases h : allPartitions.findIdx? (· == [0, 1, 2, 3, 4]) with
                | none => simp
                | some k =>
                  have := (List.findIdx?_eq_some_iff_getElem.mp h).1
                  have : allPartitions.length = 52 := bell5_eq_52
                  simp; omega
              have hd_eq : allPartitions.getD ((allPartitions.findIdx? (· == [0, 1, 2, 3, 4])).getD 0) [] = [0, 1, 2, 3, 4] := by
                have := findIdx?_getD_eq_iff [0, 1, 2, 3, 4] hmem_d _ hd_lt
                rw [Bool.eq_iff_iff] at this; simp only [beq_iff_eq] at this
                exact (this.mp trivial).symm
              rw [initDP_getD _ hd_lt, hd_eq]
              simp only [beq_self_eq_true, ↓reduceIte, mul_one]
              rw [joinTable_getD _ _ hd_lt hb_lt, hd_eq]
              have hb_eq : allPartitions.getD ((allPartitions.findIdx? (· == blockRGS mask 0 t)).getD 0) [] = blockRGS mask 0 t := by
                have := findIdx?_getD_eq_iff (blockRGS mask 0 t) hmem_b _ hb_lt
                rw [Bool.eq_iff_iff] at this; simp only [beq_iff_eq] at this
                exact (this.mp trivial).symm
              rw [hb_eq, joinRGS_disc _ hmem_b]
              have hlt : (allPartitions.findIdx? (· == blockRGS mask 0 t)).getD 0 < 52 := hb_lt
              simp only [hlt, and_true]
              rw [findIdx?_getD_eq_iff (blockRGS mask 0 t) hmem_b pIdx hp]
              by_cases hb : (blockRGS mask 0 t == allPartitions.getD pIdx []) = true
              · simp [hb]
              · simp [hb]
          · simp only [hs0, beq_iff_eq, ↓reduceIte, ← hubWt_eq_foldl, sum_allPartitions_toFinset]
            refine Finset.sum_congr rfl fun rIdx hr_mem => ?_
            have hr_lt : rIdx < 52 := Finset.mem_range.mp hr_mem
            have hprev : (dp.getD (s - 1) (List.replicate 52 0)).getD rIdx 0 = mathD (s - 1) (allPartitions.getD rIdx []) := by
              have h1 : (dp.getD (s - 1) (List.replicate 52 0)).getD rIdx 0 = (dp.getD (s - 1) []).getD rIdx 0 := by
                cases h : dp[s - 1]? with
                | none => simp only [List.getD_eq_getElem?_getD, h, Option.getD_none, List.getElem?_replicate, hr_lt, ↓reduceIte, Option.getD_some, List.getElem?_nil]
                | some v => simp [List.getD_eq_getElem?_getD, h]
              rw [h1]
              exact hdp_val (s - 1) (by omega) rIdx hr_lt
            rw [hprev]
            have hmem_b : blockRGS mask s t ∈ allPartitions :=
              blockRGS_mem_allPartitions ⟨mask, hm_lt⟩ ⟨s, by omega⟩ ⟨t, ht⟩
            have hb_lt : (allPartitions.findIdx? (· == blockRGS mask s t)).getD 0 < 52 := by
              cases h : allPartitions.findIdx? (· == blockRGS mask s t) with
              | none => simp
              | some k =>
                have := (List.findIdx?_eq_some_iff_getElem.mp h).1
                have : allPartitions.length = 52 := bell5_eq_52
                simp; omega
            have hb_eq : allPartitions.getD ((allPartitions.findIdx? (· == blockRGS mask s t)).getD 0) [] = blockRGS mask s t := by
              have := findIdx?_getD_eq_iff (blockRGS mask s t) hmem_b _ hb_lt
              rw [Bool.eq_iff_iff] at this; simp only [beq_iff_eq] at this
              exact (this.mp trivial).symm
            rw [joinTable_getD rIdx _ hr_lt hb_lt, hb_eq]
            have hmem_j : joinRGS (allPartitions.getD rIdx []) (blockRGS mask s t) ∈ allPartitions :=
              joinRGS_mem_allPartitions _ _
            have hj_lt : (allPartitions.findIdx? (· == joinRGS (allPartitions.getD rIdx []) (blockRGS mask s t))).getD 0 < 52 := by
              cases h : allPartitions.findIdx? (· == joinRGS (allPartitions.getD rIdx []) (blockRGS mask s t)) with
              | none => simp
              | some k =>
                have := (List.findIdx?_eq_some_iff_getElem.mp h).1
                have : allPartitions.length = 52 := bell5_eq_52
                simp; omega
            simp only [hj_lt, and_true]
            have h_idx := findIdx?_getD_eq_iff _ hmem_j pIdx hp
            rw [Bool.eq_iff_iff] at h_idx; simp only [beq_iff_eq] at h_idx
            simp only [h_idx]
            by_cases hmw : mathD (s - 1) (allPartitions.getD rIdx []) = 0
            · simp only [hmw, bne_self_eq_false, Bool.false_eq_true, false_and, ↓reduceIte, mul_zero,
                ite_self]
            · have hne : (mathD (s - 1) (allPartitions.getD rIdx []) != 0) = true := bne_iff_ne.mpr hmw
              simp only [hne, true_and]
      · exact hdt_len
  · exact List.length_replicate

/-- `H54DP.runAlg2` at index `pIdx < 52` equals `mathD 50 (allPartitions.getD pIdx [])`. -/
theorem runAlg2_eq_mathD (pIdx : ℕ) (hp : pIdx < 52) :
    runAlg2.getD pIdx 0 = mathD 50 (allPartitions.getD pIdx []) := by
  have hdp : ∀ k ≤ 51,
      ((List.range k).foldl (fun dp t => dp ++ [stepColumn t dp]) []).length = k ∧
      ∀ s < k, ∀ rIdx < 52,
        (((List.range k).foldl (fun dp t => dp ++ [stepColumn t dp]) []).getD s []).getD rIdx 0 =
          mathD s (allPartitions.getD rIdx []) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨hlen, hval⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      refine ⟨by simp [hlen], ?_⟩
      intro s hs rIdx hr
      by_cases hsk : s < k
      · have h1 : (((List.range k).foldl (fun dp t => dp ++ [stepColumn t dp]) [] ++
            [stepColumn k ((List.range k).foldl (fun dp t => dp ++ [stepColumn t dp]) [])]).getD s []) =
            ((List.range k).foldl (fun dp t => dp ++ [stepColumn t dp]) []).getD s [] := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_left (by rw [hlen]; exact hsk)]
        rw [h1]
        exact hval s hsk rIdx hr
      · have hsk_eq : s = k := by omega
        subst hsk_eq
        have h1 : (((List.range s).foldl (fun dp t => dp ++ [stepColumn t dp]) [] ++
            [stepColumn s ((List.range s).foldl (fun dp t => dp ++ [stepColumn t dp]) [])]).getD s []) =
            stepColumn s ((List.range s).foldl (fun dp t => dp ++ [stepColumn t dp]) []) := by
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        rw [h1]
        exact stepColumn_getD s (by omega) _ hval rIdx hr
  exact (hdp 51 le_rfl).2 50 (by omega) pIdx hp

private lemma list_sum_eq_sum_getD (xs : List ℕ) (hxs : xs.length = 52) :
    xs.sum = ((List.range 52).map (fun i => xs.getD i 0)).sum := by
  refine congrArg List.sum (List.ext_getElem (by simp [hxs]) fun i hi1 hi2 => ?_)
  rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : i < xs.length), Option.getD_some]

private lemma runAlg2_length : runAlg2.length = 52 := by
  have hlen : ∀ k, ((List.range k).foldl (fun dp t => dp ++ [stepColumn t dp]) []).length = k := by
    intro k; induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; simp [ih]
  have hlast : ∀ k, (((List.range (k + 1)).foldl (fun dp t => dp ++ [stepColumn t dp]) []).getD k []).length = 52 := by
    intro k
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen k]),
      hlen k, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact stepColumn_length k _
  exact hlast 50

/-- `H54DP.runAlg2` sums to `2 ^ 130` (proving `H54DP.lean:136` without `decide`). -/
theorem runAlg2_sum_eq : runAlg2.foldl (· + ·) 0 = 2 ^ 130 := by
  have hgen : ∀ (xs : List ℕ), xs.length = 52 →
      (∀ pIdx < 52, xs.getD pIdx 0 = mathD 50 (allPartitions.getD pIdx [])) →
      xs.foldl (· + ·) 0 = 2 ^ 130 := by
    intro xs hlen hval
    have hfold : xs.foldl (· + ·) 0 = xs.sum := by
      have h : ∀ (ys : List ℕ) (a : ℕ), ys.foldl (· + ·) a = a + ys.sum := by
        intro ys; induction ys with
        | nil => intro a; simp
        | cons y t ih => intro a; simp only [List.foldl_cons, List.sum_cons, ih]; omega
      exact (h xs 0).trans (zero_add _)
    rw [hfold, list_sum_eq_sum_getD xs hlen, sum_map_range]
    have h1 : ∑ pIdx ∈ Finset.range 52, xs.getD pIdx 0 =
        ∑ pIdx ∈ Finset.range 52, mathD 50 (allPartitions.getD pIdx []) :=
      Finset.sum_congr rfl fun pIdx hp => hval pIdx (Finset.mem_range.mp hp)
    rw [h1, ← sum_allPartitions_toFinset (mathD 50), mathD_sum_eq 50, prefixEdges_card_50]
  exact hgen runAlg2 runAlg2_length runAlg2_eq_mathD

end Bridge

section GapBridge

open H54DP

private def glueMap2 : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 5
  | _ => 6

/-- Equivalence relation on the 7 glued terminals `{0=A, 1=B, 2=C, 3=u⁺, 4=v⁺, 5=u⁻, 6=v⁻}`
induced by `p1` on `{0,1,2,3,4}` and `p2` on `{0,1,2,5,6}`. -/
def glueRel (p1 p2 : RGS) (a b : Fin 7) : Prop :=
  Relation.EqvGen (fun x y : Fin 7 =>
    (∃ i j : Fin 5, x.val = i.val ∧ y.val = j.val ∧ p1.getD i.val 0 = p1.getD j.val 0) ∨
    (∃ i j : Fin 5, x.val = glueMap2 i.val ∧ y.val = glueMap2 j.val ∧
      p2.getD i.val 0 = p2.getD j.val 0)) a b

private def glueMerge (a b : ℕ) (lbl : List ℕ) : List ℕ :=
  lbl.map (fun v => if v == a || v == b then min a b else v)

private lemma glueMerge_length (a b : ℕ) (lbl : List ℕ) :
    (glueMerge a b lbl).length = lbl.length := by
  simp [glueMerge]

private lemma glueMerge_mono (a b : ℕ) (lbl : List ℕ) (x y : ℕ)
    (hx : x < lbl.length) (hy : y < lbl.length)
    (h : lbl.getD x 0 = lbl.getD y 0) :
    (glueMerge a b lbl).getD x 0 = (glueMerge a b lbl).getD y 0 := by
  simp only [glueMerge, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy,
    Option.map_some, Option.getD_some] at h ⊢
  rw [h]

private lemma glueMerge_sound (R : Fin 7 → Fin 7 → Prop)
    (hR_symm : ∀ {x y}, R x y → R y x) (hR_trans : ∀ {x y z}, R x y → R y z → R x z)
    (lbl : List ℕ) (hlen : lbl.length = 7)
    (hsound : ∀ x y : Fin 7, lbl.getD x.val 0 = lbl.getD y.val 0 → R x y)
    (i0 j0 : Fin 7) (hij : R i0 j0) :
    ∀ x y : Fin 7,
      (glueMerge (lbl.getD i0.val 0) (lbl.getD j0.val 0) lbl).getD x.val 0 =
        (glueMerge (lbl.getD i0.val 0) (lbl.getD j0.val 0) lbl).getD y.val 0 → R x y := by
  intro x y hxy
  simp only [glueMerge, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by omega : x.val < lbl.length),
    List.getElem?_eq_getElem (by omega : y.val < lbl.length),
    Option.map_some, Option.getD_some] at hxy
  set a := lbl.getD i0.val 0
  set b := lbl.getD j0.val 0
  have ha_eq : ∀ z : Fin 7, lbl[z.val]'(by omega) = a → R z i0 := fun z hz =>
    hsound z i0 (by simp [a, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : z.val < lbl.length), hz])
  have hb_eq : ∀ z : Fin 7, lbl[z.val]'(by omega) = b → R z j0 := fun z hz =>
    hsound z j0 (by simp [b, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : z.val < lbl.length), hz])
  by_cases hxa : lbl[x.val] = a ∨ lbl[x.val] = b <;>
    by_cases hya : lbl[y.val] = a ∨ lbl[y.val] = b
  · rcases hxa with hx1 | hx2 <;> rcases hya with hy1 | hy2
    · exact hR_trans (ha_eq x hx1) (hR_symm (ha_eq y hy1))
    · exact hR_trans (ha_eq x hx1) (hR_trans hij (hR_symm (hb_eq y hy2)))
    · exact hR_trans (hb_eq x hx2) (hR_trans (hR_symm hij) (hR_symm (ha_eq y hy1)))
    · exact hR_trans (hb_eq x hx2) (hR_symm (hb_eq y hy2))
  · exfalso
    rw [ite_eq_left (by simpa [a, b, List.getD_eq_getElem?_getD] using hxa),
        ite_eq_right (by simpa [a, b, List.getD_eq_getElem?_getD] using hya)] at hxy
    rcases min_choice (lbl[i0.val]?.getD 0) (lbl[j0.val]?.getD 0) with hm | hm <;> rw [hm] at hxy
    · exact hya (Or.inl (by simpa [a, List.getD_eq_getElem?_getD] using hxy.symm))
    · exact hya (Or.inr (by simpa [b, List.getD_eq_getElem?_getD] using hxy.symm))
  · exfalso
    rw [ite_eq_right (by simpa [a, b, List.getD_eq_getElem?_getD] using hxa),
        ite_eq_left (by simpa [a, b, List.getD_eq_getElem?_getD] using hya)] at hxy
    rcases min_choice (lbl[i0.val]?.getD 0) (lbl[j0.val]?.getD 0) with hm | hm <;> rw [hm] at hxy
    · exact hxa (Or.inl (by simpa [a, List.getD_eq_getElem?_getD] using hxy))
    · exact hxa (Or.inr (by simpa [b, List.getD_eq_getElem?_getD] using hxy))
  · rw [ite_eq_right (by simpa [a, b, List.getD_eq_getElem?_getD] using hxa),
        ite_eq_right (by simpa [a, b, List.getD_eq_getElem?_getD] using hya)] at hxy
    exact hsound x y (by simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : x.val < lbl.length),
      List.getElem?_eq_getElem (by omega : y.val < lbl.length), hxy])

private lemma glueMerge_card_le (a b : ℕ) (lbl : List ℕ) :
    (glueMerge a b lbl).toFinset.card ≤ lbl.toFinset.card := by
  simp only [glueMerge, List.toFinset_map]
  exact Finset.card_image_le

private lemma glueMerge_card_lt (a b : ℕ) (lbl : List ℕ)
    (ha : a ∈ lbl) (hb : b ∈ lbl) (hab : a ≠ b) :
    (glueMerge a b lbl).toFinset.card < lbl.toFinset.card := by
  simp only [glueMerge, List.toFinset_map]
  have hsub : lbl.toFinset.image (fun v => if v == a || v == b then min a b else v) ⊆
      lbl.toFinset.erase (max a b) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨v, hv, rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · by_cases h : (v == a || v == b)
      · simp only [h, ↓reduceIte]; omega
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h
        omega
    · by_cases h : (v == a || v == b)
      · simp only [h, ↓reduceIte]
        rcases min_choice a b with hm | hm <;> rw [hm] <;> exact List.mem_toFinset.mpr (by assumption)
      · simp only [h, Bool.false_eq_true, ↓reduceIte]; exact hv
  have hmax : max a b ∈ lbl.toFinset := by
    rcases max_choice a b with hm | hm <;> rw [hm] <;> exact List.mem_toFinset.mpr (by assumption)
  calc (lbl.toFinset.image _).card
      ≤ (lbl.toFinset.erase (max a b)).card := Finset.card_le_card hsub
    _ = lbl.toFinset.card - 1 := Finset.card_erase_of_mem hmax
    _ < lbl.toFinset.card := Nat.sub_lt (Finset.card_pos.mpr ⟨_, hmax⟩) Nat.one_pos

private def gluePairStep (p1 p2 : RGS) (i j : ℕ) (lbl : List ℕ) : List ℕ :=
  let lbl :=
    if p1.getD i 0 == p1.getD j 0 then
      let li := lbl.getD i 0
      let lj := lbl.getD j 0
      if li != lj then glueMerge li lj lbl else lbl
    else lbl
  if p2.getD i 0 == p2.getD j 0 then
    let li := lbl.getD (glueMap2 i) 0
    let lj := lbl.getD (glueMap2 j) 0
    if li != lj then glueMerge li lj lbl else lbl
  else lbl

private def glueStep (p1 p2 : RGS) (lbl : List ℕ) : List ℕ :=
  (List.range 5).foldl (fun lbl i =>
    (List.range 5).foldl (fun lbl j => gluePairStep p1 p2 i j lbl) lbl) lbl

private lemma glueStep_eq_H54DP (p1 p2 : RGS) (targetIsPlus : Bool) :
    glueConnected p1 p2 targetIsPlus =
      let lbl := glueStep p1 p2 (glueStep p1 p2 (glueStep p1 p2 (glueStep p1 p2
        (glueStep p1 p2 (glueStep p1 p2 (glueStep p1 p2 [0, 1, 2, 3, 4, 5, 6]))))))
      (lbl.getD 3 0 == lbl.getD (if targetIsPlus then 4 else 6) 0) := rfl

private lemma gluePairStep_length (p1 p2 : RGS) (i j : ℕ) (lbl : List ℕ) :
    (gluePairStep p1 p2 i j lbl).length = lbl.length := by
  unfold gluePairStep; dsimp only
  have h1 : (if p1.getD i 0 == p1.getD j 0 then
      if lbl.getD i 0 != lbl.getD j 0 then glueMerge (lbl.getD i 0) (lbl.getD j 0) lbl else lbl
    else lbl).length = lbl.length := by split_ifs <;> simp [glueMerge_length]
  split_ifs <;> simp [glueMerge_length]

private lemma glueStep_length (p1 p2 : RGS) (lbl : List ℕ) :
    (glueStep p1 p2 lbl).length = lbl.length := by
  unfold glueStep
  have h_inner : ∀ (xs : List ℕ) (i : ℕ) (l : List ℕ),
      (xs.foldl (fun lbl j => gluePairStep p1 p2 i j lbl) l).length = l.length := by
    intro xs i; induction xs with
    | nil => intro l; rfl
    | cons j js ih => intro l; simp only [List.foldl_cons]; rw [ih, gluePairStep_length]
  have h_outer : ∀ (ys : List ℕ) (l : List ℕ),
      (ys.foldl (fun lbl i =>
        (List.range 5).foldl (fun lbl j => gluePairStep p1 p2 i j lbl) lbl) l).length = l.length := by
    intro ys; induction ys with
    | nil => intro l; rfl
    | cons i is ih => intro l; simp only [List.foldl_cons]; rw [ih, h_inner]
  exact h_outer (List.range 5) lbl

private lemma gluePairStep_mono (p1 p2 : RGS) (i j : ℕ) (lbl : List ℕ) (x y : ℕ)
    (hx : x < lbl.length) (hy : y < lbl.length)
    (h : lbl.getD x 0 = lbl.getD y 0) :
    (gluePairStep p1 p2 i j lbl).getD x 0 = (gluePairStep p1 p2 i j lbl).getD y 0 := by
  unfold gluePairStep; dsimp only
  set lbl1 := if p1.getD i 0 == p1.getD j 0 then
    if lbl.getD i 0 != lbl.getD j 0 then glueMerge (lbl.getD i 0) (lbl.getD j 0) lbl else lbl
  else lbl
  have hx1 : x < lbl1.length := by
    dsimp only [lbl1]; split_ifs <;> simp [glueMerge_length, hx]
  have hy1 : y < lbl1.length := by
    dsimp only [lbl1]; split_ifs <;> simp [glueMerge_length, hy]
  have h1 : lbl1.getD x 0 = lbl1.getD y 0 := by
    dsimp only [lbl1]; split_ifs
    · exact glueMerge_mono _ _ _ _ _ hx hy h
    · exact h
    · exact h
  split_ifs
  · exact glueMerge_mono _ _ _ _ _ hx1 hy1 h1
  · exact h1
  · exact h1

private lemma glueStep_mono (p1 p2 : RGS) (lbl : List ℕ) (x y : ℕ)
    (hx : x < lbl.length) (hy : y < lbl.length)
    (h : lbl.getD x 0 = lbl.getD y 0) :
    (glueStep p1 p2 lbl).getD x 0 = (glueStep p1 p2 lbl).getD y 0 := by
  unfold glueStep
  have h_inner : ∀ (xs : List ℕ) (i : ℕ) (l : List ℕ),
      x < l.length → y < l.length → l.getD x 0 = l.getD y 0 →
      (xs.foldl (fun lbl j => gluePairStep p1 p2 i j lbl) l).getD x 0 =
      (xs.foldl (fun lbl j => gluePairStep p1 p2 i j lbl) l).getD y 0 := by
    intro xs i; induction xs with
    | nil => intro l _ _ hl; exact hl
    | cons j js ih =>
      intro l hx' hy' hl; simp only [List.foldl_cons]
      exact ih _ (by rw [gluePairStep_length]; exact hx') (by rw [gluePairStep_length]; exact hy')
        (gluePairStep_mono p1 p2 i j l x y hx' hy' hl)
  have h_outer : ∀ (ys : List ℕ) (l : List ℕ),
      x < l.length → y < l.length → l.getD x 0 = l.getD y 0 →
      (ys.foldl (fun lbl i =>
        (List.range 5).foldl (fun lbl j => gluePairStep p1 p2 i j lbl) lbl) l).getD x 0 =
      (ys.foldl (fun lbl i =>
        (List.range 5).foldl (fun lbl j => gluePairStep p1 p2 i j lbl) lbl) l).getD y 0 := by
    intro ys; induction ys with
    | nil => intro l _ _ hl; exact hl
    | cons i is ih =>
      intro l hx' hy' hl; simp only [List.foldl_cons]
      have hlen : ∀ (xs : List ℕ) (l' : List ℕ),
          (xs.foldl (fun lbl j => gluePairStep p1 p2 i j lbl) l').length = l'.length := by
        intro xs; induction xs with
        | nil => intro l'; rfl
        | cons j js ihj => intro l'; simp only [List.foldl_cons]; rw [ihj, gluePairStep_length]
      exact ih _ (by rw [hlen]; exact hx') (by rw [hlen]; exact hy') (h_inner (List.range 5) i l hx' hy' hl)
  exact h_outer (List.range 5) lbl hx hy h

private lemma glueMap2_lt_seven (i : ℕ) (hi : i < 5) : glueMap2 i < 7 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
    simp [glueMap2]

private lemma gluePairStep_sound (p1 p2 : RGS) (i j : ℕ) (hi : i < 5) (hj : j < 5)
    (lbl : List ℕ) (hlen : lbl.length = 7)
    (hsound : ∀ x y : Fin 7, lbl.getD x.val 0 = lbl.getD y.val 0 → glueRel p1 p2 x y) :
    ∀ x y : Fin 7, (gluePairStep p1 p2 i j lbl).getD x.val 0 =
      (gluePairStep p1 p2 i j lbl).getD y.val 0 → glueRel p1 p2 x y := by
  unfold gluePairStep; dsimp only
  set lbl1 := if p1.getD i 0 == p1.getD j 0 then
    if lbl.getD i 0 != lbl.getD j 0 then glueMerge (lbl.getD i 0) (lbl.getD j 0) lbl else lbl
  else lbl
  have hlen1 : lbl1.length = 7 := by
    dsimp only [lbl1]; split_ifs <;> simp [glueMerge_length, hlen]
  have hsound1 : ∀ x y : Fin 7, lbl1.getD x.val 0 = lbl1.getD y.val 0 → glueRel p1 p2 x y := by
    dsimp only [lbl1]; split_ifs with hp1
    · refine glueMerge_sound (glueRel p1 p2) (fun h => Relation.EqvGen.symm _ _ h)
        (fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2) lbl hlen hsound ⟨i, by omega⟩ ⟨j, by omega⟩ ?_
      exact Relation.EqvGen.rel _ _ (Or.inl ⟨⟨i, hi⟩, ⟨j, hj⟩, rfl, rfl, beq_iff_eq.mp hp1⟩)
    · exact hsound
    · exact hsound
  split_ifs with hp2
  · refine glueMerge_sound (glueRel p1 p2) (fun h => Relation.EqvGen.symm _ _ h)
      (fun h1 h2 => Relation.EqvGen.trans _ _ _ h1 h2) lbl1 hlen1 hsound1
      ⟨glueMap2 i, glueMap2_lt_seven i hi⟩ ⟨glueMap2 j, glueMap2_lt_seven j hj⟩ ?_
    exact Relation.EqvGen.rel _ _ (Or.inr ⟨⟨i, hi⟩, ⟨j, hj⟩, rfl, rfl, beq_iff_eq.mp hp2⟩)
  · exact hsound1
  · exact hsound1

private lemma glueStep_sound (p1 p2 : RGS) (lbl : List ℕ) (hlen : lbl.length = 7)
    (hsound : ∀ x y : Fin 7, lbl.getD x.val 0 = lbl.getD y.val 0 → glueRel p1 p2 x y) :
    ∀ x y : Fin 7, (glueStep p1 p2 lbl).getD x.val 0 =
      (glueStep p1 p2 lbl).getD y.val 0 → glueRel p1 p2 x y := by
  unfold glueStep
  have h_inner : ∀ (xs : List ℕ) (i : ℕ) (hi : i < 5) (hxs : ∀ j ∈ xs, j < 5) (l : List ℕ),
      l.length = 7 → (∀ x y : Fin 7, l.getD x.val 0 = l.getD y.val 0 → glueRel p1 p2 x y) →
      ∀ x y : Fin 7,
        (xs.foldl (fun lbl j => gluePairStep p1 p2 i j lbl) l).getD x.val 0 =
        (xs.foldl (fun lbl j => gluePairStep p1 p2 i j lbl) l).getD y.val 0 → glueRel p1 p2 x y := by
    intro xs i hi; induction xs with
    | nil => intro _ l _ hl; exact hl
    | cons j js ih =>
      intro hxs l hl_len hl; simp only [List.foldl_cons]
      exact ih (fun k hk => hxs k (List.mem_cons_of_mem j hk)) _
        (by rw [gluePairStep_length, hl_len])
        (gluePairStep_sound p1 p2 i j hi (hxs j (List.mem_cons_self ..)) l hl_len hl)
  have h_outer : ∀ (ys : List ℕ) (hys : ∀ i ∈ ys, i < 5) (l : List ℕ),
      l.length = 7 → (∀ x y : Fin 7, l.getD x.val 0 = l.getD y.val 0 → glueRel p1 p2 x y) →
      ∀ x y : Fin 7,
        (ys.foldl (fun lbl i =>
          (List.range 5).foldl (fun lbl j => gluePairStep p1 p2 i j lbl) lbl) l).getD x.val 0 =
        (ys.foldl (fun lbl i =>
          (List.range 5).foldl (fun lbl j => gluePairStep p1 p2 i j lbl) lbl) l).getD y.val 0 →
        glueRel p1 p2 x y := by
    intro ys; induction ys with
    | nil => intro _ l _ hl; exact hl
    | cons i is ih =>
      intro hys l hl_len hl; simp only [List.foldl_cons]
      have hlen_in : ((List.range 5).foldl (fun lbl j => gluePairStep p1 p2 i j lbl) l).length = 7 := by
        have h : ∀ (xs : List ℕ) (l' : List ℕ),
            (xs.foldl (fun lbl j => gluePairStep p1 p2 i j lbl) l').length = l'.length := by
          intro xs; induction xs with
          | nil => intro l'; rfl
          | cons j js ihj => intro l'; simp only [List.foldl_cons]; rw [ihj, gluePairStep_length]
        rw [h, hl_len]
      exact ih (fun k hk => hys k (List.mem_cons_of_mem i hk)) _ hlen_in
        (h_inner (List.range 5) i (hys i (List.mem_cons_self ..))
          (fun j hj => List.mem_range.mp hj) l hl_len hl)
  exact h_outer (List.range 5) (fun i hi => List.mem_range.mp hi) lbl hlen hsound

private lemma gluePairStep_eq_or_card_lt (p1 p2 : RGS) (i j : ℕ) (hi : i < 5) (hj : j < 5)
    (lbl : List ℕ) (hlen : lbl.length = 7) :
    (gluePairStep p1 p2 i j lbl = lbl ∧
      (p1.getD i 0 = p1.getD j 0 → lbl.getD i 0 = lbl.getD j 0) ∧
      (p2.getD i 0 = p2.getD j 0 → lbl.getD (glueMap2 i) 0 = lbl.getD (glueMap2 j) 0)) ∨
    (gluePairStep p1 p2 i j lbl).toFinset.card < lbl.toFinset.card := by
  unfold gluePairStep; dsimp only
  have hmem : ∀ k < 7, lbl.getD k 0 ∈ lbl := fun k hk => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < lbl.length), Option.getD_some]
    exact List.getElem_mem _
  by_cases hp1 : (p1.getD i 0 == p1.getD j 0) = true <;>
    by_cases h1 : (lbl.getD i 0 != lbl.getD j 0) = true
  · right
    have hlt1 : (glueMerge (lbl.getD i 0) (lbl.getD j 0) lbl).toFinset.card < lbl.toFinset.card :=
      glueMerge_card_lt _ _ lbl (hmem i (by omega)) (hmem j (by omega)) (bne_iff_ne.mp h1)
    simp only [hp1, ↓reduceIte, h1]
    split_ifs
    · exact lt_of_le_of_lt (glueMerge_card_le _ _ _) hlt1
    · exact hlt1
    · exact hlt1
  · have h1eq : lbl.getD i 0 = lbl.getD j 0 := by simpa using h1
    simp only [hp1, ↓reduceIte, h1, Bool.false_eq_true]
    by_cases hp2 : (p2.getD i 0 == p2.getD j 0) = true <;>
      by_cases h2 : (lbl.getD (glueMap2 i) 0 != lbl.getD (glueMap2 j) 0) = true
    · right; simp only [hp2, ↓reduceIte, h2]
      exact glueMerge_card_lt _ _ lbl (hmem _ (glueMap2_lt_seven i hi))
        (hmem _ (glueMap2_lt_seven j hj)) (bne_iff_ne.mp h2)
    · left; simp only [hp2, ↓reduceIte, h2, Bool.false_eq_true]
      exact ⟨trivial, fun _ => h1eq, fun _ => by simpa using h2⟩
    · left; simp only [hp2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ => h1eq, fun h => absurd (beq_iff_eq.mpr h) hp2⟩
    · left; simp only [hp2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ => h1eq, fun h => absurd (beq_iff_eq.mpr h) hp2⟩
  · simp only [hp1, Bool.false_eq_true, ↓reduceIte]
    by_cases hp2 : (p2.getD i 0 == p2.getD j 0) = true <;>
      by_cases h2 : (lbl.getD (glueMap2 i) 0 != lbl.getD (glueMap2 j) 0) = true
    · right; simp only [hp2, ↓reduceIte, h2]
      exact glueMerge_card_lt _ _ lbl (hmem _ (glueMap2_lt_seven i hi))
        (hmem _ (glueMap2_lt_seven j hj)) (bne_iff_ne.mp h2)
    · left; simp only [hp2, ↓reduceIte, h2, Bool.false_eq_true]
      exact ⟨trivial, fun h => absurd (beq_iff_eq.mpr h) hp1, fun _ => by simpa using h2⟩
    · left; simp only [hp2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun h => absurd (beq_iff_eq.mpr h) hp1, fun h => absurd (beq_iff_eq.mpr h) hp2⟩
    · left; simp only [hp2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun h => absurd (beq_iff_eq.mpr h) hp1, fun h => absurd (beq_iff_eq.mpr h) hp2⟩
  · simp only [hp1, Bool.false_eq_true, ↓reduceIte]
    by_cases hp2 : (p2.getD i 0 == p2.getD j 0) = true <;>
      by_cases h2 : (lbl.getD (glueMap2 i) 0 != lbl.getD (glueMap2 j) 0) = true
    · right; simp only [hp2, ↓reduceIte, h2]
      exact glueMerge_card_lt _ _ lbl (hmem _ (glueMap2_lt_seven i hi))
        (hmem _ (glueMap2_lt_seven j hj)) (bne_iff_ne.mp h2)
    · left; simp only [hp2, ↓reduceIte, h2, Bool.false_eq_true]
      exact ⟨trivial, fun h => absurd (beq_iff_eq.mpr h) hp1, fun _ => by simpa using h2⟩
    · left; simp only [hp2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun h => absurd (beq_iff_eq.mpr h) hp1, fun h => absurd (beq_iff_eq.mpr h) hp2⟩
    · left; simp only [hp2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun h => absurd (beq_iff_eq.mpr h) hp1, fun h => absurd (beq_iff_eq.mpr h) hp2⟩

private lemma glueStep_eq_or_card_lt (p1 p2 : RGS) (lbl : List ℕ) (hlen : lbl.length = 7) :
    (∀ i j : Fin 5,
      (p1.getD i.val 0 = p1.getD j.val 0 → lbl.getD i.val 0 = lbl.getD j.val 0) ∧
      (p2.getD i.val 0 = p2.getD j.val 0 → lbl.getD (glueMap2 i.val) 0 = lbl.getD (glueMap2 j.val) 0)) ∨
    (glueStep p1 p2 lbl).toFinset.card < lbl.toFinset.card := by
  unfold glueStep
  have h_inner : ∀ (xs : List ℕ) (i : ℕ) (hi : i < 5) (hxs : ∀ j ∈ xs, j < 5) (l : List ℕ),
      l.length = 7 →
      (xs.foldl (fun lbl j => gluePairStep p1 p2 i j lbl) l = l ∧
        ∀ j ∈ xs,
          (p1.getD i 0 = p1.getD j 0 → l.getD i 0 = l.getD j 0) ∧
          (p2.getD i 0 = p2.getD j 0 → l.getD (glueMap2 i) 0 = l.getD (glueMap2 j) 0)) ∨
      (xs.foldl (fun lbl j => gluePairStep p1 p2 i j lbl) l).toFinset.card < l.toFinset.card := by
    intro xs i hi; induction xs with
    | nil => intro _ l _; left; exact ⟨rfl, fun j hj => by simp at hj⟩
    | cons j js ih =>
      intro hxs l hl_len
      have hj5 : j < 5 := hxs j (List.mem_cons_self ..)
      have hjs5 : ∀ k ∈ js, k < 5 := fun k hk => hxs k (List.mem_cons_of_mem j hk)
      simp only [List.foldl_cons]
      rcases gluePairStep_eq_or_card_lt p1 p2 i j hi hj5 l hl_len with ⟨heq, hp1j, hp2j⟩ | hlt
      · rw [heq]
        rcases ih hjs5 l hl_len with ⟨hfold_eq, hrest⟩ | hlt
        · left; refine ⟨hfold_eq, fun k hk => ?_⟩
          rcases List.mem_cons.mp hk with rfl | hk'
          · exact ⟨hp1j, hp2j⟩
          · exact hrest k hk'
        · right; exact hlt
      · right
        have hle : ∀ (ys : List ℕ) (l' : List ℕ),
            (ys.foldl (fun lbl k => gluePairStep p1 p2 i k lbl) l').toFinset.card ≤ l'.toFinset.card := by
          intro ys; induction ys with
          | nil => intro l'; exact le_rfl
          | cons k ks ihk =>
            intro l'; simp only [List.foldl_cons]
            refine le_trans (ihk _) ?_
            unfold gluePairStep; dsimp only
            have h1 : (if p1.getD i 0 == p1.getD k 0 then
                if l'.getD i 0 != l'.getD k 0 then glueMerge (l'.getD i 0) (l'.getD k 0) l' else l'
              else l').toFinset.card ≤ l'.toFinset.card := by
              split_ifs <;> first
              | exact le_trans (glueMerge_card_le _ _ _) (glueMerge_card_le _ _ _)
              | exact glueMerge_card_le _ _ _
              | exact le_rfl
            split_ifs <;> first
              | exact le_trans (glueMerge_card_le _ _ _) (glueMerge_card_le _ _ _)
              | exact glueMerge_card_le _ _ _
              | exact le_rfl
        exact lt_of_le_of_lt (hle js _) hlt
  have h_outer : ∀ (ys : List ℕ) (hys : ∀ i ∈ ys, i < 5) (l : List ℕ),
      l.length = 7 →
      (∀ i ∈ ys, ∀ j < 5,
        (p1.getD i 0 = p1.getD j 0 → l.getD i 0 = l.getD j 0) ∧
        (p2.getD i 0 = p2.getD j 0 → l.getD (glueMap2 i) 0 = l.getD (glueMap2 j) 0)) ∨
      (ys.foldl (fun lbl i =>
        (List.range 5).foldl (fun lbl j => gluePairStep p1 p2 i j lbl) lbl) l).toFinset.card < l.toFinset.card := by
    intro ys; induction ys with
    | nil => intro _ l _; left; intro i hi; simp at hi
    | cons i is ih =>
      intro hys l hl_len
      have hi5 : i < 5 := hys i (List.mem_cons_self ..)
      have his5 : ∀ k ∈ is, k < 5 := fun k hk => hys k (List.mem_cons_of_mem i hk)
      have hle_out : ∀ (zs : List ℕ) (l' : List ℕ),
          (zs.foldl (fun lbl k =>
            (List.range 5).foldl (fun lbl j => gluePairStep p1 p2 k j lbl) lbl) l').toFinset.card ≤ l'.toFinset.card := by
        intro zs; induction zs with
        | nil => intro l'; exact le_rfl
        | cons k ks ihk =>
          intro l'; simp only [List.foldl_cons]
          refine le_trans (ihk _) ?_
          have hle_in : ∀ (xs : List ℕ) (l'' : List ℕ),
              (xs.foldl (fun lbl j => gluePairStep p1 p2 k j lbl) l'').toFinset.card ≤ l''.toFinset.card := by
            intro xs; induction xs with
            | nil => intro l''; exact le_rfl
            | cons j js ihj =>
              intro l''; simp only [List.foldl_cons]; refine le_trans (ihj _) ?_
              unfold gluePairStep; dsimp only
              have h1 : (if p1.getD k 0 == p1.getD j 0 then
                  if l''.getD k 0 != l''.getD j 0 then glueMerge (l''.getD k 0) (l''.getD j 0) l'' else l''
                else l'').toFinset.card ≤ l''.toFinset.card := by
                split_ifs <;> first
              | exact le_trans (glueMerge_card_le _ _ _) (glueMerge_card_le _ _ _)
              | exact glueMerge_card_le _ _ _
              | exact le_rfl
              split_ifs <;> first
              | exact le_trans (glueMerge_card_le _ _ _) (glueMerge_card_le _ _ _)
              | exact glueMerge_card_le _ _ _
              | exact le_rfl
          exact hle_in (List.range 5) l'
      simp only [List.foldl_cons]
      rcases h_inner (List.range 5) i hi5 (fun j hj => List.mem_range.mp hj) l hl_len with ⟨hrow_eq, hrow⟩ | hlt
      · rw [hrow_eq]
        rcases ih his5 l hl_len with hrest | hlt
        · left; intro k hk j hj
          rcases List.mem_cons.mp hk with rfl | hk'
          · exact hrow j (List.mem_range.mpr hj)
          · exact hrest k hk' j hj
        · right; exact hlt
      · right; exact lt_of_le_of_lt (hle_out is _) hlt
  rcases h_outer (List.range 5) (fun i hi => List.mem_range.mp hi) lbl hlen with h | h
  · left; intro i j; exact h i.val (List.mem_range.mpr i.isLt) j.val j.isLt
  · right; exact h

/-- `glueConnected p1 p2 targetIsPlus = true` iff `3` (`u⁺`) and `target` (`4=v⁺` or `6=v⁻`)
are in the same equivalence class of `glueRel p1 p2`. -/
theorem glueConnected_eq_true_iff (p1 p2 : RGS) (targetIsPlus : Bool) :
    glueConnected p1 p2 targetIsPlus = true ↔
      glueRel p1 p2 3 ⟨if targetIsPlus then 4 else 6, by cases targetIsPlus <;> decide⟩ := by
  rw [glueStep_eq_H54DP]
  dsimp only
  set l0 : List ℕ := [0, 1, 2, 3, 4, 5, 6]
  set l1 := glueStep p1 p2 l0
  set l2 := glueStep p1 p2 l1
  set l3 := glueStep p1 p2 l2
  set l4 := glueStep p1 p2 l3
  set l5 := glueStep p1 p2 l4
  set l6 := glueStep p1 p2 l5
  set l7 := glueStep p1 p2 l6
  have hl0 : l0.length = 7 := rfl
  have hl1 : l1.length = 7 := (glueStep_length p1 p2 l0).trans hl0
  have hl2 : l2.length = 7 := (glueStep_length p1 p2 l1).trans hl1
  have hl3 : l3.length = 7 := (glueStep_length p1 p2 l2).trans hl2
  have hl4 : l4.length = 7 := (glueStep_length p1 p2 l3).trans hl3
  have hl5 : l5.length = 7 := (glueStep_length p1 p2 l4).trans hl4
  have hl6 : l6.length = 7 := (glueStep_length p1 p2 l5).trans hl5
  have hl7 : l7.length = 7 := (glueStep_length p1 p2 l6).trans hl6
  set tgt : Fin 7 := ⟨if targetIsPlus then 4 else 6, by cases targetIsPlus <;> decide⟩
  have htgt_val : tgt.val = if targetIsPlus then 4 else 6 := rfl
  rw [beq_iff_eq, ← htgt_val]
  constructor
  · intro heq
    have hs0 : ∀ x y : Fin 7, l0.getD x.val 0 = l0.getD y.val 0 → glueRel p1 p2 x y := by
      intro x y hxy
      have : x = y := by
        fin_cases x <;> fin_cases y <;> simp_all [l0]
      subst this; exact Relation.EqvGen.refl _
    have hs7 := glueStep_sound p1 p2 l6 hl6
      (glueStep_sound p1 p2 l5 hl5
        (glueStep_sound p1 p2 l4 hl4
          (glueStep_sound p1 p2 l3 hl3
            (glueStep_sound p1 p2 l2 hl2
              (glueStep_sound p1 p2 l1 hl1
                (glueStep_sound p1 p2 l0 hl0 hs0))))))
    exact hs7 3 tgt heq
  · intro hrel
    have hclosed : ∀ i j : Fin 5,
        (p1.getD i.val 0 = p1.getD j.val 0 → l7.getD i.val 0 = l7.getD j.val 0) ∧
        (p2.getD i.val 0 = p2.getD j.val 0 → l7.getD (glueMap2 i.val) 0 = l7.getD (glueMap2 j.val) 0) := by
      have lift : ∀ (l : List ℕ) (hl : l.length = 7),
          (∀ i j : Fin 5,
            (p1.getD i.val 0 = p1.getD j.val 0 → l.getD i.val 0 = l.getD j.val 0) ∧
            (p2.getD i.val 0 = p2.getD j.val 0 → l.getD (glueMap2 i.val) 0 = l.getD (glueMap2 j.val) 0)) →
          ∀ i j : Fin 5,
            (p1.getD i.val 0 = p1.getD j.val 0 → (glueStep p1 p2 l).getD i.val 0 = (glueStep p1 p2 l).getD j.val 0) ∧
            (p2.getD i.val 0 = p2.getD j.val 0 →
              (glueStep p1 p2 l).getD (glueMap2 i.val) 0 = (glueStep p1 p2 l).getD (glueMap2 j.val) 0) := by
        intro l hl h i j
        exact ⟨fun hp1 => glueStep_mono p1 p2 l i.val j.val (by omega) (by omega) ((h i j).1 hp1),
               fun hp2 => glueStep_mono p1 p2 l (glueMap2 i.val) (glueMap2 j.val)
                 (by rw [hl]; exact glueMap2_lt_seven i.val i.isLt)
                 (by rw [hl]; exact glueMap2_lt_seven j.val j.isLt) ((h i j).2 hp2)⟩
      rcases glueStep_eq_or_card_lt p1 p2 l0 hl0 with h0 | hlt0
      · exact lift l6 hl6 (lift l5 hl5 (lift l4 hl4 (lift l3 hl3 (lift l2 hl2 (lift l1 hl1 (lift l0 hl0 h0))))))
      rcases glueStep_eq_or_card_lt p1 p2 l1 hl1 with h1 | hlt1
      · exact lift l6 hl6 (lift l5 hl5 (lift l4 hl4 (lift l3 hl3 (lift l2 hl2 (lift l1 hl1 h1)))))
      rcases glueStep_eq_or_card_lt p1 p2 l2 hl2 with h2 | hlt2
      · exact lift l6 hl6 (lift l5 hl5 (lift l4 hl4 (lift l3 hl3 (lift l2 hl2 h2))))
      rcases glueStep_eq_or_card_lt p1 p2 l3 hl3 with h3 | hlt3
      · exact lift l6 hl6 (lift l5 hl5 (lift l4 hl4 (lift l3 hl3 h3)))
      rcases glueStep_eq_or_card_lt p1 p2 l4 hl4 with h4 | hlt4
      · exact lift l6 hl6 (lift l5 hl5 (lift l4 hl4 h4))
      rcases glueStep_eq_or_card_lt p1 p2 l5 hl5 with h5 | hlt5
      · exact lift l6 hl6 (lift l5 hl5 h5)
      rcases glueStep_eq_or_card_lt p1 p2 l6 hl6 with h6 | hlt6
      · exact lift l6 hl6 h6
      exfalso
      have hcard0 : l0.toFinset.card = 7 := by decide
      have hpos : 0 < l7.toFinset.card := Finset.card_pos.mpr ⟨l7.getD 0 0, List.mem_toFinset.mpr (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < l7.length), Option.getD_some]
        exact List.getElem_mem _)⟩
      dsimp only [l1, l2, l3, l4, l5, l6, l7] at hlt0 hlt1 hlt2 hlt3 hlt4 hlt5 hlt6 hpos
      omega
    have hmain : ∀ a b : Fin 7, glueRel p1 p2 a b → l7.getD a.val 0 = l7.getD b.val 0 := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        rcases hxy with ⟨i, j, hx, hy, hp1⟩ | ⟨i, j, hx, hy, hp2⟩
        · rw [hx, hy]; exact (hclosed i j).1 hp1
        · rw [hx, hy]; exact (hclosed i j).2 hp2
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact hmain 3 tgt hrel

private def h54Posts : Finset (Fin 54) := {51, 52, 53}

private def layerEdges (S : Finset (Bool × H54.edgeSet)) (b : Bool) : Finset (Sym2 (Fin 54)) :=
  (S.filter (fun p => p.1 = b)).image (fun p => p.2.1)

private def glueVertex : Fin 7 → Fin 54 × Bool
  | 0 => (51, false)
  | 1 => (52, false)
  | 2 => (53, false)
  | 3 => (0, false)
  | 4 => (50, false)
  | 5 => (0, true)
  | 6 => (50, true)

private noncomputable def h54FixedPostGraph (S : Finset (Bool × H54.edgeSet)) :
    SimpleGraph (Fin 54 × Bool) :=
  letI := Classical.propDecidable
  SimpleGraph.fromEdgeSet
    ({e | ∃ p₀ ∈ S, ∃ (u v : Fin 54), p₀.2.1 = s(u, v) ∧ e = s((u, p₀.1), (v, p₀.1))} ∪
     {e | ∃ v ∈ h54Posts, e = s((v, false), (v, true))})

private lemma lift_layer_reachable (S : Finset (Bool × H54.edgeSet)) (b : Bool) {u v : Fin 54}
    (h : (SimpleGraph.fromEdgeSet (layerEdges S b : Set (Sym2 (Fin 54)))).Reachable u v) :
    (h54FixedPostGraph S).Reachable (u, b) (v, b) := by
  rcases h with ⟨w⟩
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy _ ih =>
    refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) ih
    rw [SimpleGraph.fromEdgeSet_adj] at hxy
    unfold h54FixedPostGraph; rw [SimpleGraph.fromEdgeSet_adj]
    rcases hxy with ⟨hmem, hne⟩
    refine ⟨Or.inl ?_, fun heq => hne (Prod.ext_iff.mp heq).1⟩
    rcases Finset.mem_image.mp hmem with ⟨p₀, hp₀, hp₀_eq⟩
    rcases Finset.mem_filter.mp hp₀ with ⟨hp₀S, hp₀b⟩
    exact ⟨p₀, hp₀S, x, y, hp₀_eq, by simp [hp₀b]⟩

private lemma post_adj (S : Finset (Bool × H54.edgeSet)) {v : Fin 54} (hv : v ∈ h54Posts) :
    (h54FixedPostGraph S).Adj (v, false) (v, true) := by
  unfold h54FixedPostGraph; rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨Or.inr ⟨v, hv, rfl⟩, by simp⟩

private lemma glueRel_imp_reachable (S : Finset (Bool × H54.edgeSet)) (a b : Fin 7)
    (h : glueRel (inducedPartition (layerEdges S false)) (inducedPartition (layerEdges S true)) a b) :
    (h54FixedPostGraph S).Reachable (glueVertex a) (glueVertex b) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with ⟨i, j, hx, hy, hp1⟩ | ⟨i, j, hx, hy, hp2⟩
    · have hreach : (SimpleGraph.fromEdgeSet (layerEdges S false : Set (Sym2 (Fin 54)))).Reachable
          (terminalIdx i) (terminalIdx j) :=
        (inducedPartition_getD_eq_iff (layerEdges S false) i j).mp hp1
      have hlift := lift_layer_reachable S false hreach
      have hgv : ∀ (z : Fin 7) (k : Fin 5), z.val = k.val → glueVertex z = (terminalIdx k, false) := by
        intro z k hzk; fin_cases k <;> fin_cases z <;> simp_all [glueVertex, terminalIdx]
      rw [hgv x i hx, hgv y j hy]
      exact hlift
    · have hreach : (SimpleGraph.fromEdgeSet (layerEdges S true : Set (Sym2 (Fin 54)))).Reachable
          (terminalIdx i) (terminalIdx j) :=
        (inducedPartition_getD_eq_iff (layerEdges S true) i j).mp hp2
      have hlift := lift_layer_reachable S true hreach
      have hgv : ∀ (z : Fin 7) (k : Fin 5), z.val = glueMap2 k.val →
          (h54FixedPostGraph S).Reachable (glueVertex z) (terminalIdx k, true) := by
        intro z k hzk
        fin_cases k <;> fin_cases z <;> simp_all [glueMap2, glueVertex, terminalIdx] <;>
          first | exact (post_adj S (by simp [h54Posts])).reachable | exact SimpleGraph.Reachable.refl _
      exact (hgv x i hx).trans (hlift.trans (hgv y j hy).symm)
  | refl _ => exact SimpleGraph.Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma reachable_imp_glueRel (S : Finset (Bool × H54.edgeSet)) (targetIsPlus : Bool)
    (h : (h54FixedPostGraph S).Reachable (0, false) (50, if targetIsPlus then false else true)) :
    glueRel (inducedPartition (layerEdges S false)) (inducedPartition (layerEdges S true))
      3 ⟨if targetIsPlus then 4 else 6, by cases targetIsPlus <;> decide⟩ := by
  set p1 := inducedPartition (layerEdges S false)
  set p2 := inducedPartition (layerEdges S true)
  have hinv : ∀ v : Fin 54 × Bool, (h54FixedPostGraph S).Reachable (0, false) v →
      (v.2 = false → ∃ k : Fin 5, glueRel p1 p2 3 ⟨k.val, by omega⟩ ∧
        (SimpleGraph.fromEdgeSet (layerEdges S false : Set (Sym2 (Fin 54)))).Reachable (terminalIdx k) v.1) ∧
      (v.2 = true → ∃ k : Fin 5, glueRel p1 p2 3 ⟨glueMap2 k.val, glueMap2_lt_seven k.val k.isLt⟩ ∧
        (SimpleGraph.fromEdgeSet (layerEdges S true : Set (Sym2 (Fin 54)))).Reachable (terminalIdx k) v.1) := by
    intro v hv
    rw [SimpleGraph.reachable_iff_reflTransGen] at hv
    induction hv using Relation.ReflTransGen.rec with
    | refl =>
      constructor
      · intro _; exact ⟨3, Relation.EqvGen.refl _, SimpleGraph.Reachable.refl _⟩
      · intro hfalse; simp at hfalse
    | @tail b c _ hbc ih =>
      unfold h54FixedPostGraph at hbc
      rw [SimpleGraph.fromEdgeSet_adj] at hbc
      rcases hbc with ⟨hmem, _⟩
      rcases hmem with ⟨p₀, hp₀S, u, w, hp₀_eq, h_edge⟩ | ⟨t, ht, h_edge⟩
      · -- Horizontal edge on layer p₀.1
        have hlayer : (b = (u, p₀.1) ∧ c = (w, p₀.1)) ∨ (b = (w, p₀.1) ∧ c = (u, p₀.1)) := by
          simpa [Sym2.eq_iff] using h_edge
        have hadj : ∀ x y : Fin 54, s(x, y) = p₀.2.1 → x ≠ y →
            (SimpleGraph.fromEdgeSet (layerEdges S p₀.1 : Set (Sym2 (Fin 54)))).Adj x y := by
          intro x y hxy hne
          rw [SimpleGraph.fromEdgeSet_adj]
          refine ⟨Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀S, rfl⟩, hxy.symm⟩, hne⟩
        have hne_uw : u ≠ w := by
          intro heq; subst heq
          have := p₀.2.2; rw [hp₀_eq] at this; exact H54.loopless.irrefl u this
        rcases hlayer with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hadj_uw := hadj u w hp₀_eq.symm hne_uw
          cases hp0b : p₀.1
          · simp only [hp0b] at ih hadj_uw ⊢
            constructor
            · intro _
              rcases ih.1 trivial with ⟨k, hk, hreach⟩
              exact ⟨k, hk, hreach.trans hadj_uw.reachable⟩
            · intro hfalse; simp at hfalse
          · simp only [hp0b] at ih hadj_uw ⊢
            constructor
            · intro hfalse; simp at hfalse
            · intro _
              rcases ih.2 trivial with ⟨k, hk, hreach⟩
              exact ⟨k, hk, hreach.trans hadj_uw.reachable⟩
        · have hadj_wu := hadj w u (Sym2.eq_swap.trans hp₀_eq.symm) hne_uw.symm
          cases hp0b : p₀.1
          · simp only [hp0b] at ih hadj_wu ⊢
            constructor
            · intro _
              rcases ih.1 trivial with ⟨k, hk, hreach⟩
              exact ⟨k, hk, hreach.trans hadj_wu.reachable⟩
            · intro hfalse; simp at hfalse
          · simp only [hp0b] at ih hadj_wu ⊢
            constructor
            · intro hfalse; simp at hfalse
            · intro _
              rcases ih.2 trivial with ⟨k, hk, hreach⟩
              exact ⟨k, hk, hreach.trans hadj_wu.reachable⟩
      · -- Post edge between (t, false) and (t, true) for t ∈ {51, 52, 53}
        have ht_idx : ∃ k' : Fin 5, k'.val < 3 ∧ terminalIdx k' = t := by
          simp only [h54Posts, Finset.mem_insert, Finset.mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          · exact ⟨0, by decide, rfl⟩
          · exact ⟨1, by decide, rfl⟩
          · exact ⟨2, by decide, rfl⟩
        rcases ht_idx with ⟨k', hk'3, rfl⟩
        have hpost : (b = (terminalIdx k', false) ∧ c = (terminalIdx k', true)) ∨
            (b = (terminalIdx k', true) ∧ c = (terminalIdx k', false)) := by
          simpa [Sym2.eq_iff] using h_edge
        have hgm : glueMap2 k'.val = k'.val := by
          rcases (by omega : k'.val = 0 ∨ k'.val = 1 ∨ k'.val = 2) with h | h | h <;>
            simp [glueMap2, h]
        have hfin : (⟨glueMap2 k'.val, glueMap2_lt_seven k'.val k'.isLt⟩ : Fin 7) =
            ⟨k'.val, by omega⟩ := Fin.ext hgm
        rcases hpost with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · constructor
          · intro hfalse; simp at hfalse
          · intro _
            rcases ih.1 rfl with ⟨k, hk, hreach⟩
            have hp1_eq : p1.getD k.val 0 = p1.getD k'.val 0 :=
              (inducedPartition_getD_eq_iff (layerEdges S false) k k').mpr hreach
            have hstep : glueRel p1 p2 ⟨k.val, by omega⟩ ⟨k'.val, by omega⟩ :=
              Relation.EqvGen.rel _ _ (Or.inl ⟨k, k', rfl, rfl, hp1_eq⟩)
            refine ⟨k', ?_, SimpleGraph.Reachable.refl _⟩
            rw [hfin]
            exact Relation.EqvGen.trans _ _ _ hk hstep
        · constructor
          · intro _
            rcases ih.2 rfl with ⟨k, hk, hreach⟩
            have hp2_eq : p2.getD k.val 0 = p2.getD k'.val 0 :=
              (inducedPartition_getD_eq_iff (layerEdges S true) k k').mpr hreach
            have hstep : glueRel p1 p2 ⟨glueMap2 k.val, glueMap2_lt_seven k.val k.isLt⟩
                ⟨glueMap2 k'.val, glueMap2_lt_seven k'.val k'.isLt⟩ :=
              Relation.EqvGen.rel _ _ (Or.inr ⟨k, k', rfl, rfl, hp2_eq⟩)
            refine ⟨k', ?_, SimpleGraph.Reachable.refl _⟩
            rw [← hfin]
            exact Relation.EqvGen.trans _ _ _ hk hstep
          · intro hfalse; simp at hfalse
  rcases hinv _ h with ⟨hf, ht⟩
  cases targetIsPlus
  · rcases ht rfl with ⟨k, hk, hreach⟩
    have hp2_eq : p2.getD k.val 0 = p2.getD 4 0 :=
      (inducedPartition_getD_eq_iff (layerEdges S true) k 4).mpr hreach
    have hstep : glueRel p1 p2 ⟨glueMap2 k.val, glueMap2_lt_seven k.val k.isLt⟩
        ⟨6, by decide⟩ :=
      Relation.EqvGen.rel _ _ (Or.inr ⟨k, 4, rfl, rfl, hp2_eq⟩)
    exact Relation.EqvGen.trans _ _ _ hk hstep
  · rcases hf rfl with ⟨k, hk, hreach⟩
    have hp1_eq : p1.getD k.val 0 = p1.getD 4 0 :=
      (inducedPartition_getD_eq_iff (layerEdges S false) k 4).mpr hreach
    have hstep : glueRel p1 p2 ⟨k.val, by omega⟩ ⟨4, by decide⟩ :=
      Relation.EqvGen.rel _ _ (Or.inl ⟨k, 4, rfl, rfl, hp1_eq⟩)
    exact Relation.EqvGen.trans _ _ _ hk hstep

/-- Two-layer reachability in `h54FixedPostGraph S` between `(0, false)` and `(50, ±)`
is equivalent to `glueConnected` on the induced layer partitions. -/
theorem h54FixedPostGraph_reachable_iff_glueConnected (S : Finset (Bool × H54.edgeSet))
    (targetIsPlus : Bool) :
    (h54FixedPostGraph S).Reachable (0, false) (50, if targetIsPlus then false else true) ↔
      glueConnected (inducedPartition (layerEdges S false))
        (inducedPartition (layerEdges S true)) targetIsPlus = true := by
  constructor
  · intro h
    exact (glueConnected_eq_true_iff _ _ targetIsPlus).mpr (reachable_imp_glueRel S targetIsPlus h)
  · intro h
    have hrel := (glueConnected_eq_true_iff _ _ targetIsPlus).mp h
    have hreach := glueRel_imp_reachable S 3
      ⟨if targetIsPlus then 4 else 6, by cases targetIsPlus <;> decide⟩ hrel
    cases targetIsPlus
    · simpa [glueVertex] using hreach
    · simpa [glueVertex] using hreach

private lemma h54_card_edgeSet : Fintype.card H54.edgeSet = 130 := by
  rw [← Set.toFinset_card H54.edgeSet]
  exact h54_graph_edge_count

private lemma layerEdges_mem_powerset (S : Finset (Bool × H54.edgeSet)) (b : Bool) :
    layerEdges S b ∈ (prefixEdges 50).powerset := by
  rw [Finset.mem_powerset, prefixEdges_50]
  intro e he
  rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩
  exact H54.mem_edgeFinset.mpr p.2.2

private def genLayerEdges {G : SimpleGraph (Fin 54)} (S : Finset (Bool × G.edgeSet)) (b : Bool) :
    Finset (Sym2 (Fin 54)) :=
  (S.filter (fun p => p.1 = b)).image (fun p => p.2.1)

private noncomputable def genLayerEdgesEquiv (G : SimpleGraph (Fin 54)) [DecidableRel G.Adj] :
    Finset (Bool × G.edgeSet) ≃
      { p : Finset (Sym2 (Fin 54)) × Finset (Sym2 (Fin 54)) //
        p.1 ⊆ G.edgeFinset ∧ p.2 ⊆ G.edgeFinset } where
  toFun S := ⟨(genLayerEdges S false, genLayerEdges S true),
    fun _ he => by rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩; exact G.mem_edgeFinset.mpr p.2.2,
    fun _ he => by rcases Finset.mem_image.mp he with ⟨p, _, rfl⟩; exact G.mem_edgeFinset.mpr p.2.2⟩
  invFun p :=
    (Finset.univ.filter (fun x : G.edgeSet => x.1 ∈ p.1.1)).image (fun x => (false, x)) ∪
    (Finset.univ.filter (fun x : G.edgeSet => x.1 ∈ p.1.2)).image (fun x => (true, x))
  left_inv S := by
    ext ⟨b, x⟩
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.mk.injEq]
    constructor
    · rintro (⟨y, hyS, rfl, rfl⟩ | ⟨y, hyS, rfl, rfl⟩)
      · rcases Finset.mem_image.mp hyS with ⟨⟨b', z⟩, hflt, hz⟩
        rcases Finset.mem_filter.mp hflt with ⟨hS, rfl⟩
        exact (Subtype.ext hz : z = y) ▸ hS
      · rcases Finset.mem_image.mp hyS with ⟨⟨b', z⟩, hflt, hz⟩
        rcases Finset.mem_filter.mp hflt with ⟨hS, rfl⟩
        exact (Subtype.ext hz : z = y) ▸ hS
    · intro hS
      cases b
      · left; exact ⟨x, Finset.mem_image.mpr ⟨(false, x), Finset.mem_filter.mpr ⟨hS, rfl⟩, rfl⟩, rfl, rfl⟩
      · right; exact ⟨x, Finset.mem_image.mpr ⟨(true, x), Finset.mem_filter.mpr ⟨hS, rfl⟩, rfl⟩, rfl, rfl⟩
  right_inv := fun ⟨⟨S₁, S₂⟩, hS₁, hS₂⟩ => by
    ext1
    refine Prod.ext ?_ ?_
    · ext x; constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨⟨b, x'⟩, hflt, rfl⟩
        rcases Finset.mem_filter.mp hflt with ⟨hun, rfl⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Prod.mk.injEq] at hun
        rcases hun with ⟨y, hy, _, rfl⟩ | ⟨_, _, hfalse, _⟩
        · exact hy
        · exact absurd hfalse (by simp)
      · intro hx
        refine Finset.mem_image.mpr ⟨(false, ⟨x, G.mem_edgeFinset.mp (hS₁ hx)⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_, rfl⟩, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨x, G.mem_edgeFinset.mp (hS₁ hx)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
    · ext x; constructor
      · intro hx
        rcases Finset.mem_image.mp hx with ⟨⟨b, x'⟩, hflt, rfl⟩
        rcases Finset.mem_filter.mp hflt with ⟨hun, rfl⟩
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and, Prod.mk.injEq] at hun
        rcases hun with ⟨_, _, hfalse, _⟩ | ⟨y, hy, _, rfl⟩
        · exact absurd hfalse (by simp)
        · exact hy
      · intro hx
        refine Finset.mem_image.mpr ⟨(true, ⟨x, G.mem_edgeFinset.mp (hS₂ hx)⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, rfl⟩, rfl⟩
        exact Finset.mem_image.mpr ⟨⟨x, G.mem_edgeFinset.mp (hS₂ hx)⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

private lemma gen_sum_bool_edgeSet_eq_sum_product (G : SimpleGraph (Fin 54)) [DecidableRel G.Adj]
    (f : Finset (Sym2 (Fin 54)) → Finset (Sym2 (Fin 54)) → ℕ) :
    (∑ S : Finset (Bool × G.edgeSet), f (genLayerEdges S false) (genLayerEdges S true)) =
      ∑ p ∈ G.edgeFinset.powerset ×ˢ G.edgeFinset.powerset, f p.1 p.2 := by
  have h1 : (∑ S : Finset (Bool × G.edgeSet), f (genLayerEdges S false) (genLayerEdges S true)) =
      ∑ p : { p : Finset (Sym2 (Fin 54)) × Finset (Sym2 (Fin 54)) //
          p.1 ⊆ G.edgeFinset ∧ p.2 ⊆ G.edgeFinset }, f p.1.1 p.1.2 :=
    Fintype.sum_equiv (genLayerEdgesEquiv G) _ (fun p => f p.1.1 p.1.2) (fun _ => rfl)
  let e2 : { p : Finset (Sym2 (Fin 54)) × Finset (Sym2 (Fin 54)) //
        p.1 ⊆ G.edgeFinset ∧ p.2 ⊆ G.edgeFinset } ≃
      ↥(G.edgeFinset.powerset ×ˢ G.edgeFinset.powerset) :=
    { toFun := fun p => ⟨p.1, Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr p.2.1, Finset.mem_powerset.mpr p.2.2⟩⟩
      invFun := fun p => ⟨p.1, Finset.mem_powerset.mp (Finset.mem_product.mp p.2).1,
        Finset.mem_powerset.mp (Finset.mem_product.mp p.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [h1, ← Finset.sum_attach (G.edgeFinset.powerset ×ˢ G.edgeFinset.powerset) (fun p => f p.1 p.2)]
  exact Fintype.sum_equiv e2 _ (fun p => f p.1.1 p.1.2) (fun _ => rfl)

private lemma sum_bool_edgeSet_eq_sum_product (f : Finset (Sym2 (Fin 54)) → Finset (Sym2 (Fin 54)) → ℕ) :
    (∑ S : Finset (Bool × H54.edgeSet), f (layerEdges S false) (layerEdges S true)) =
      ∑ p ∈ (prefixEdges 50).powerset ×ˢ (prefixEdges 50).powerset, f p.1 p.2 := by
  rw [prefixEdges_50]
  exact gen_sum_bool_edgeSet_eq_sum_product H54 f

set_option maxRecDepth 2000 in
private lemma h54GapCounts_eq_sum_aux (d : List ℕ) (hd : d.length = 52) :
    (let indexed := (List.range 52).zip (allPartitions.zip d)
     indexed.foldl (fun (np, nm) (_, p1, wi) =>
       if wi == 0 then (np, nm)
       else
         indexed.foldl (fun (np, nm) (_, p2, wj) =>
           if wj == 0 then (np, nm)
           else
             let w := wi * wj
             (if glueConnected p1 p2 true then np + w else np,
              if glueConnected p1 p2 false then nm + w else nm)) (np, nm)) (0, 0)) =
      (∑ i ∈ Finset.range 52, ∑ j ∈ Finset.range 52,
        if glueConnected (allPartitions.getD i []) (allPartitions.getD j []) true = true
        then d.getD i 0 * d.getD j 0 else 0,
       ∑ i ∈ Finset.range 52, ∑ j ∈ Finset.range 52,
        if glueConnected (allPartitions.getD i []) (allPartitions.getD j []) false = true
        then d.getD i 0 * d.getD j 0 else 0) := by
  dsimp only
  have hall : allPartitions.length = 52 := by decide
  have hzip_len : ((List.range 52).zip (allPartitions.zip d)).length = 52 := by
    simp [hd, hall]
  have hfold : ∀ (ys xs : List (ℕ × RGS × ℕ)) (acc : ℕ × ℕ),
      xs.foldl (fun (np, nm) (_, p1, wi) =>
        if wi == 0 then (np, nm)
        else
          ys.foldl (fun (np, nm) (_, p2, wj) =>
            if wj == 0 then (np, nm)
            else
              let w := wi * wj
              (if glueConnected p1 p2 true then np + w else np,
               if glueConnected p1 p2 false then nm + w else nm)) (np, nm)) acc =
      (acc.1 + (xs.map (fun (_, p1, wi) =>
        (ys.map (fun (_, p2, wj) =>
          if glueConnected p1 p2 true = true then wi * wj else 0)).sum)).sum,
       acc.2 + (xs.map (fun (_, p1, wi) =>
        (ys.map (fun (_, p2, wj) =>
          if glueConnected p1 p2 false = true then wi * wj else 0)).sum)).sum) := by
    intro ys
    have h_in : ∀ (p1 : RGS) (wi : ℕ) (acc : ℕ × ℕ),
        ys.foldl (fun (np, nm) (_, p2, wj) =>
          if wj == 0 then (np, nm)
          else
            let w := wi * wj
            (if glueConnected p1 p2 true then np + w else np,
             if glueConnected p1 p2 false then nm + w else nm)) acc =
        (acc.1 + (ys.map (fun (_, p2, wj) => if glueConnected p1 p2 true = true then wi * wj else 0)).sum,
         acc.2 + (ys.map (fun (_, p2, wj) => if glueConnected p1 p2 false = true then wi * wj else 0)).sum) := by
      intro p1 wi; induction ys with
      | nil => intro acc; simp
      | cons y zs ih =>
        intro acc; rcases y with ⟨_, p2, wj⟩
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        by_cases hwj : wj = 0
        · subst hwj; simp only [beq_self_eq_true, ↓reduceIte, mul_zero, ite_self, zero_add]
          exact ih acc
        · have hwj' : (wj == 0) = false := beq_false_of_ne hwj
          simp only [hwj', Bool.false_eq_true, ↓reduceIte]
          rw [ih]
          ext <;> dsimp only <;> split_ifs <;> omega
    intro xs; induction xs with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; rcases x with ⟨_, p1, wi⟩
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hwi : wi = 0
      · subst hwi
        have hz : ∀ (zs : List (ℕ × RGS × ℕ)) (b : Bool),
            (zs.map (fun (_, p2, wj) => if glueConnected p1 p2 b = true then 0 * wj else 0)).sum = 0 := by
          intro zs b; induction zs with
          | nil => simp
          | cons y zs ihy => simp
        simp only [beq_self_eq_true, ↓reduceIte, hz, zero_add]
        exact ih acc
      · have hwi' : (wi == 0) = false := beq_false_of_ne hwi
        simp only [hwi', Bool.false_eq_true, ↓reduceIte, h_in]
        simp only [h_in] at ih
        rw [ih]
        ext <;> dsimp only <;> ac_rfl
  rw [hfold _ _ (0, 0), zero_add, zero_add]
  have hmap_eq : ∀ (f : RGS → ℕ → ℕ),
      (((List.range 52).zip (allPartitions.zip d)).map (fun (_, p, w) => f p w)).sum =
        ∑ i ∈ Finset.range 52, f (allPartitions.getD i []) (d.getD i 0) := by
    intro f
    rw [← sum_map_range]
    refine congrArg List.sum (List.ext_getElem (by simp [hzip_len]) fun i hi1 hi2 => ?_)
    have hi52 : i < 52 := by simpa [hzip_len] using hi1
    simp [List.getElem_zip, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < allPartitions.length),
      List.getElem?_eq_getElem (by omega : i < d.length)]
  ext
  · dsimp only
    rw [hmap_eq (fun p1 wi => (((List.range 52).zip (allPartitions.zip d)).map
      (fun (_, p2, wj) => if glueConnected p1 p2 true = true then wi * wj else 0)).sum)]
    refine Finset.sum_congr rfl fun i _ =>
      hmap_eq (fun p2 wj => if glueConnected (allPartitions.getD i []) p2 true = true then d.getD i 0 * wj else 0)
  · dsimp only
    rw [hmap_eq (fun p1 wi => (((List.range 52).zip (allPartitions.zip d)).map
      (fun (_, p2, wj) => if glueConnected p1 p2 false = true then wi * wj else 0)).sum)]
    refine Finset.sum_congr rfl fun i _ =>
      hmap_eq (fun p2 wj => if glueConnected (allPartitions.getD i []) p2 false = true then d.getD i 0 * wj else 0)

private lemma h54GapCounts_eq_sum :
    h54GapCounts =
      (∑ i ∈ Finset.range 52, ∑ j ∈ Finset.range 52,
        if glueConnected (allPartitions.getD i []) (allPartitions.getD j []) true = true
        then runAlg2.getD i 0 * runAlg2.getD j 0 else 0,
       ∑ i ∈ Finset.range 52, ∑ j ∈ Finset.range 52,
        if glueConnected (allPartitions.getD i []) (allPartitions.getD j []) false = true
        then runAlg2.getD i 0 * runAlg2.getD j 0 else 0) :=
  h54GapCounts_eq_sum_aux runAlg2 runAlg2_length

private lemma sum_powerset_inducedPartition (targetIsPlus : Bool) :
    (∑ p ∈ (prefixEdges 50).powerset ×ˢ (prefixEdges 50).powerset,
      if glueConnected (inducedPartition p.1) (inducedPartition p.2) targetIsPlus = true
      then (1 : ℕ) else 0) =
      if targetIsPlus then h54GapCounts.1 else h54GapCounts.2 := by
  rw [Finset.sum_product]
  have hfib1 : ∀ (g : RGS → ℕ),
      (∑ S₁ ∈ (prefixEdges 50).powerset, g (inducedPartition S₁)) =
        ∑ i ∈ Finset.range 52, runAlg2.getD i 0 * g (allPartitions.getD i []) := by
    intro g
    rw [← Finset.sum_fiberwise_of_maps_to (fun S _ =>
      List.mem_toFinset.mpr (inducedPartition_mem_allPartitions S)) (fun S => g (inducedPartition S))]
    rw [sum_allPartitions_toFinset]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi52 : i < 52 := Finset.mem_range.mp hi
    have hcongr : (∑ S₁ ∈ (prefixEdges 50).powerset with inducedPartition S₁ = allPartitions.getD i [],
          g (inducedPartition S₁)) =
        ∑ _S₁ ∈ (prefixEdges 50).powerset with inducedPartition _S₁ = allPartitions.getD i [],
          g (allPartitions.getD i []) :=
      Finset.sum_congr rfl fun S₁ hS₁ => by rw [(Finset.mem_filter.mp hS₁).2]
    rw [hcongr, Finset.sum_const, smul_eq_mul, runAlg2_eq_mathD i hi52]
    simp only [mathD, beq_iff_eq]
  rw [hfib1 (fun p1 => ∑ S₂ ∈ (prefixEdges 50).powerset,
    if glueConnected p1 (inducedPartition S₂) targetIsPlus = true then 1 else 0)]
  have hinner : ∀ i ∈ Finset.range 52,
      runAlg2.getD i 0 * (∑ S₂ ∈ (prefixEdges 50).powerset,
        if glueConnected (allPartitions.getD i []) (inducedPartition S₂) targetIsPlus = true
        then 1 else 0) =
      ∑ j ∈ Finset.range 52,
        if glueConnected (allPartitions.getD i []) (allPartitions.getD j []) targetIsPlus = true
        then runAlg2.getD i 0 * runAlg2.getD j 0 else 0 := by
    intro i _
    rw [hfib1 (fun p2 => if glueConnected (allPartitions.getD i []) p2 targetIsPlus = true then 1 else 0),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hinner, h54GapCounts_eq_sum]
  cases targetIsPlus <;> rfl

private lemma connProbFixedPosts_aux (G : SimpleGraph (Fin 54)) [DecidableRel G.Adj]
    (hcard : Fintype.card G.edgeSet = 130) (T : Finset (Fin 54)) (x y : Fin 54 × Bool)
    (P : Finset (Bool × G.edgeSet) → Prop) [DecidablePred P]
    (hP : ∀ S : Finset (Bool × G.edgeSet),
      (letI := Classical.propDecidable
       (SimpleGraph.fromEdgeSet ({e | ∃ p₀ ∈ S, ∃ (u v : Fin 54), p₀.2.1 = s(u, v) ∧
          e = s((u, p₀.1), (v, p₀.1))} ∪
        {e | ∃ v ∈ T, e = s((v, false), (v, true))})).Reachable x y) ↔ P S) :
    connProbFixedPosts G T (1 / 2 : ℝ) x y =
      ((∑ S : Finset (Bool × G.edgeSet), if P S then (1 : ℕ) else 0 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ 260 := by
  unfold connProbFixedPosts
  have hcard_prod : Fintype.card (Bool × G.edgeSet) = 260 := by
    rw [Fintype.card_prod, Fintype.card_bool, hcard]
  have hw : ∀ S : Finset (Bool × G.edgeSet),
      (1 / 2 : ℝ) ^ S.card * (1 - (1 / 2 : ℝ)) ^ (2 * Fintype.card G.edgeSet - S.card) =
        (1 / 2 : ℝ) ^ 260 := by
    intro S
    have hle : S.card ≤ 260 := hcard_prod ▸ Finset.card_le_univ S
    have h2e : 2 * Fintype.card G.edgeSet = 260 := by rw [hcard]
    rw [h2e, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← pow_add, Nat.add_sub_of_le hle]
  have hterm :
      (Finset.univ.sum fun S : Finset (Bool × G.edgeSet) =>
        (by
          letI := Classical.propDecidable
          exact if (SimpleGraph.fromEdgeSet ({e | ∃ p₀ ∈ S, ∃ (u v : Fin 54), p₀.2.1 = s(u, v) ∧
              e = s((u, p₀.1), (v, p₀.1))} ∪
            {e | ∃ v ∈ T, e = s((v, false), (v, true))})).Reachable x y
          then (1 : ℝ) else 0) *
          (1 / 2 : ℝ) ^ S.card * (1 - (1 / 2 : ℝ)) ^ (2 * Fintype.card G.edgeSet - S.card)) =
      (Finset.univ.sum fun S : Finset (Bool × G.edgeSet) =>
        (if P S then (1 : ℝ) else 0) * (1 / 2 : ℝ) ^ 260) := by
    refine Fintype.sum_congr _ _ fun S => ?_
    rw [mul_assoc, hw S]
    congr 1
    by_cases hPS : P S
    · rw [ite_eq_left hPS, ite_eq_left ((hP S).mpr hPS)]
    · rw [ite_eq_right hPS, ite_eq_right (mt (hP S).mp hPS)]
  refine Eq.trans ?_ (hterm.trans ?_)
  · convert rfl
  · rw [← Finset.sum_mul, Nat.cast_sum]
    congr 1
    refine Fintype.sum_congr _ _ fun S => ?_
    split_ifs <;> simp

/-- Exact formula for `connProbFixedPosts` on `H54` at `p = 1/2` and `u = 0, v = 50`. -/
theorem connProbFixedPosts_h54_eq (targetIsPlus : Bool) :
    connProbFixedPosts H54 h54Posts (1 / 2 : ℝ) (0, false)
        (50, if targetIsPlus then false else true) =
      ((if targetIsPlus then h54GapCounts.1 else h54GapCounts.2 : ℕ) : ℝ) / 2 ^ 260 := by
  have haux := connProbFixedPosts_aux H54 h54_card_edgeSet h54Posts (0, false)
    (50, if targetIsPlus then false else true)
    (fun S => glueConnected (inducedPartition (layerEdges S false))
      (inducedPartition (layerEdges S true)) targetIsPlus = true)
    (fun S => h54FixedPostGraph_reachable_iff_glueConnected S targetIsPlus)
  rw [haux, sum_bool_edgeSet_eq_sum_product (fun S₁ S₂ =>
    if glueConnected (inducedPartition S₁) (inducedPartition S₂) targetIsPlus = true then 1 else 0),
    sum_powerset_inducedPartition targetIsPlus]
  rw [one_div, inv_pow, div_eq_mul_inv]

set_option maxRecDepth 10000 in
/-- `H54` refutes `BunkbedConjectureFixedPosts` once `h54GapCounts.1 < h54GapCounts.2`. -/
theorem h54_refutes_fixed_posts (hgap : h54GapCounts.1 < h54GapCounts.2) :
    ¬ BunkbedConjectureFixedPosts := by
  intro hconj
  have h := hconj (Fin 54) H54 h54Posts (1 / 2 : ℝ) (by norm_num) (by norm_num) 0 50
  have htrue := connProbFixedPosts_h54_eq true
  have hfalse := connProbFixedPosts_h54_eq false
  simp only [↓reduceIte, Bool.false_eq_true] at htrue hfalse
  rw [htrue, hfalse] at h
  have hlt : ((h54GapCounts.1 : ℝ) / 2 ^ 260) < ((h54GapCounts.2 : ℝ) / 2 ^ 260) :=
    div_lt_div_of_pos_right (Nat.cast_lt.mpr hgap) (by positivity)
  linarith

end GapBridge

end PostMillenniumProblems.Combinatorics.H54Correctness
