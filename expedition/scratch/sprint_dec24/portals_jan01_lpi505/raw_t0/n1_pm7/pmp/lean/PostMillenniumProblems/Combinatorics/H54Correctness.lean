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
    · exact hsound a b (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb] using hab)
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
            [rw [h1]; rw [h2]] <;> simp <;> omega
        · rw [heq] at hu
          rcases (by simpa using hu : u = ⟨k.1, by omega⟩ ∨ u = ⟨51, by omega⟩) with h1 | h2 <;>
            [rw [h1]; rw [h2]] <;> simp <;> omega
        · rw [heq] at hu
          rcases (by simpa using hu : u = ⟨k.1, by omega⟩ ∨ u = ⟨52, by omega⟩) with h1 | h2 <;>
            [rw [h1]; rw [h2]] <;> simp <;> omega
        · rw [heq] at hu
          rcases (by simpa using hu : u = ⟨k.1, by omega⟩ ∨ u = ⟨53, by omega⟩) with h1 | h2 <;>
            [rw [h1]; rw [h2]] <;> simp <;> omega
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

end Recurrence

end PostMillenniumProblems.Combinatorics.H54Correctness
