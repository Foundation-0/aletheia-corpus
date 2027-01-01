/-
Copyright (c) 2026 Stratum Research Group. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicholas Charles Mynhardt
-/
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Hadwiger's Conjecture (Problem 16)

Formalizes graph minors (`IsMinor`), `HadwigerConjecture`, and proves (`sorry`-free):
1. `hadwiger_two`: every graph not 1-colorable contains a `K_2` minor.
-/

namespace PostMillenniumProblems.Combinatorics

open SimpleGraph

/-- `H` is a minor of `G` if there is a family of pairwise disjoint nonempty subsets
`branch v ⊆ W` (each connected in `G`, represented here by a single witness or edge-lifting)
such that whenever `H.Adj u v`, there is an edge in `G` between `branch u` and `branch v`. -/
structure MinorEmbedding {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) where
  /-- Branch set in `W` for each vertex `v : V`. -/
  branch : V → Set W
  /-- Each branch set is nonempty. -/
  nonempty : ∀ v : V, (branch v).Nonempty
  /-- Branch sets of distinct vertices are disjoint. -/
  disjoint : ∀ u v : V, u ≠ v → Disjoint (branch u) (branch v)
  /-- Each branch set is connected in `G` (every two vertices in `branch v` are joined by a walk inside `branch v`). -/
  connected : ∀ v : V, ∀ x ∈ branch v, ∀ y ∈ branch v,
    ∃ w : G.Walk x y, ∀ z ∈ w.support, z ∈ branch v
  /-- Adjacency in `H` lifts to an edge in `G` between the corresponding branch sets. -/
  adj_lift : ∀ u v : V, H.Adj u v →
    ∃ x ∈ branch u, ∃ y ∈ branch v, G.Adj x y

/-- `H` is a minor of `G`. -/
def IsMinor {V W : Type*} (H : SimpleGraph V) (G : SimpleGraph W) : Prop :=
  Nonempty (MinorEmbedding H G)

/-- `G` is `k`-colorable if there is a proper coloring `W → Fin k`. -/
def IsColorable {W : Type*} (G : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ c : W → Fin k, ∀ u v : W, G.Adj u v → c u ≠ c v

/-- **Hadwiger's Conjecture** for `k`: every graph that is not `(k - 1)`-colorable
contains `K_k` as a minor. -/
def HadwigerConjecture (k : ℕ) : Prop :=
  ∀ (W : Type*) (G : SimpleGraph W),
    ¬ IsColorable G (k - 1) → IsMinor (⊤ : SimpleGraph (Fin k)) G

/-- **Hadwiger's conjecture for `k = 2`:** every graph that is not 1-colorable
contains `K_2` as a minor. -/
theorem hadwiger_two : HadwigerConjecture 2 := by
  intro W G hcol
  have hedge : ∃ u v : W, G.Adj u v := by
    by_contra hno
    push Not at hno
    apply hcol
    exact ⟨fun _ => 0, fun u v h => absurd h (hno u v)⟩
  obtain ⟨u, v, huv⟩ := hedge
  have hne : u ≠ v := G.ne_of_adj huv
  refine ⟨{
    branch := fun i => if i = 0 then {u} else {v}
    nonempty := fun i => by fin_cases i <;> simp
    disjoint := fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · simp [hne]
      · simp [hne.symm]
      · exact absurd rfl hij
    connected := fun i x hx y hy => by
      fin_cases i <;> simp at hx hy <;> subst hx <;> subst hy <;>
        exact ⟨Walk.nil, by simp⟩
    adj_lift := fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact ⟨u, by simp, v, by simp, huv⟩
      · exact ⟨v, by simp, u, by simp, huv.symm⟩
      · exact absurd rfl hij
  }⟩

/-- A `K_3` minor from an odd cycle `f : Fin (2 * n + 1) → W` (`1 ≤ n`). -/
theorem minor_k3_of_odd_cycle {W : Type*} {G : SimpleGraph W} {n : ℕ} (hn : 1 ≤ n)
    (f : Fin (2 * n + 1) → W) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : Fin (2 * n + 1), G.Adj (f i) (f (i + 1))) :
    IsMinor (⊤ : SimpleGraph (Fin 3)) G := by
  let b2 : Set W := {w | ∃ k : Fin (2 * n + 1), 2 ≤ k.1 ∧ f k = w}
  have hwalk : ∀ a b : Fin (2 * n + 1), 2 ≤ a.1 → 2 ≤ b.1 → a.1 ≤ b.1 →
      ∃ w : G.Walk (f a) (f b), ∀ z ∈ w.support, z ∈ b2 := by
    intro a b ha hb hab
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    induction d generalizing a with
    | zero =>
      have hab_eq : a = b := Fin.ext (by omega)
      subst hab_eq
      exact ⟨Walk.nil, fun z hz => by
        simp only [Walk.support_nil, List.mem_singleton] at hz
        exact ⟨a, ha, hz.symm⟩⟩
    | succ d ih =>
      have ha1_lt : a.1 + 1 < 2 * n + 1 := by omega
      let a1 : Fin (2 * n + 1) := ⟨a.1 + 1, ha1_lt⟩
      have ha1_eq : a + 1 = a1 := Fin.ext (by
        simp [Fin.val_add, a1, Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1),
          Nat.mod_eq_of_lt ha1_lt])
      have hadj : G.Adj (f a) (f a1) := by convert hf_adj a using 2; exact ha1_eq.symm
      obtain ⟨w, hw⟩ := ih a1 (by simp [a1]; omega) (by simp [a1]; omega) (by simp [a1]; omega)
      refine ⟨Walk.cons hadj w, fun z hz => ?_⟩
      simp only [Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ⟨a, ha, rfl⟩
      · exact hw z hz
  refine ⟨{
    branch := fun i => match i with
      | 0 => {f 0}
      | 1 => {f 1}
      | 2 => b2
    nonempty := fun i => by
      fin_cases i
      · exact ⟨f 0, rfl⟩
      · exact ⟨f 1, rfl⟩
      · exact ⟨f ⟨2, by omega⟩, ⟨⟨2, by omega⟩, le_rfl, rfl⟩⟩
    disjoint := fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all only [ne_eq, not_true_eq_false]
      · rw [Set.disjoint_singleton]
        intro h
        have h' := congrArg Fin.val (hf_inj h)
        simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)] at h'
      · rw [Set.disjoint_singleton_left]
        rintro ⟨k, hk, hfk⟩
        have h' := congrArg Fin.val (hf_inj hfk)
        rw [Fin.val_zero] at h'; omega
      · rw [Set.disjoint_singleton]
        intro h
        have h' := congrArg Fin.val (hf_inj h)
        simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)] at h'
      · rw [Set.disjoint_singleton_left]
        rintro ⟨k, hk, hfk⟩
        have h' := congrArg Fin.val (hf_inj hfk)
        have h1 : (1 : Fin (2 * n + 1)).val = 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)]
        simp only [h1] at h'; omega
      · rw [Set.disjoint_singleton_right]
        rintro ⟨k, hk, hfk⟩
        have h' := congrArg Fin.val (hf_inj hfk)
        have h0 : (0 : Fin (2 * n + 1)).val = 0 := rfl
        rw [Fin.val_zero] at h'; omega
      · rw [Set.disjoint_singleton_right]
        rintro ⟨k, hk, hfk⟩
        have h' := congrArg Fin.val (hf_inj hfk)
        have h1 : (1 : Fin (2 * n + 1)).val = 1 := by
          simp [Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)]
        simp only [h1] at h'; omega
    connected := fun i x hx y hy => by
      fin_cases i
      · simp at hx hy; subst hx; subst hy; exact ⟨Walk.nil, by simp⟩
      · simp at hx hy; subst hx; subst hy; exact ⟨Walk.nil, by simp⟩
      · rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        rcases le_or_gt a.1 b.1 with hab | hba
        · exact hwalk a b ha hb hab
        · obtain ⟨w, hw⟩ := hwalk b a hb ha (by omega)
          exact ⟨w.reverse, fun z hz => hw z (by simpa [Walk.support_reverse] using hz)⟩
    adj_lift := fun i j hij => by
      have h01 : (0 : Fin 3) + 1 = 1 := rfl
      have h12 : (1 : Fin 3) + 1 = 2 := rfl
      let last : Fin (2 * n + 1) := ⟨2 * n, by omega⟩
      have hlast : last + 1 = 0 := Fin.ext (by
        simp [last, Fin.val_add])
      have hlast_adj : G.Adj (f last) (f 0) := hlast ▸ hf_adj last
      fin_cases i <;> fin_cases j <;> simp_all only [top_adj, ne_eq, not_true_eq_false]
      · exact ⟨f 0, rfl, f 1, rfl, by simpa using hf_adj 0⟩
      · exact ⟨f 0, rfl, f last, ⟨last, by simp [last]; omega, rfl⟩, hlast_adj.symm⟩
      · exact ⟨f 1, rfl, f 0, rfl, by simpa using (hf_adj 0).symm⟩
      · refine ⟨f 1, rfl, f ⟨2, by omega⟩, ⟨⟨2, by omega⟩, le_rfl, rfl⟩, ?_⟩
        have h12' : (1 : Fin (2 * n + 1)) + 1 = ⟨2, by omega⟩ := Fin.ext (by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1),
            Nat.mod_eq_of_lt (by omega : 2 < 2 * n + 1)])
        convert hf_adj 1 using 2; exact h12'.symm
      · exact ⟨f last, ⟨last, by simp [last]; omega, rfl⟩, f 0, rfl, hlast_adj⟩
      · refine ⟨f ⟨2, by omega⟩, ⟨⟨2, by omega⟩, le_rfl, rfl⟩, f 1, rfl, ?_⟩
        have h12' : (1 : Fin (2 * n + 1)) + 1 = ⟨2, by omega⟩ := Fin.ext (by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1),
            Nat.mod_eq_of_lt (by omega : 2 < 2 * n + 1)])
        convert (hf_adj 1).symm using 2; exact h12'.symm
  }⟩

/-- If `G` is not 2-colorable, then `G` contains an odd closed walk. -/
theorem odd_closed_walk_of_not_two_colorable {W : Type*} {G : SimpleGraph W}
    (hcol : ¬ IsColorable G 2) :
    ∃ v : W, ∃ w : G.Walk v v, Odd w.length := by
  by_contra h_no_odd
  push Not at h_no_odd
  have h_even : ∀ (v : W) (w : G.Walk v v), w.length % 2 = 0 := fun v w =>
    Nat.even_iff.mp (h_no_odd v w)
  apply hcol
  let root : W → W := fun v => (G.connectedComponentMk v).out
  have hreach : ∀ v : W, Nonempty (G.Walk (root v) v) := fun v =>
    ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
  let walk : ∀ v : W, G.Walk (root v) v := fun v => Classical.choice (hreach v)
  refine ⟨fun v => ⟨(walk v).length % 2, by omega⟩, fun u v huv h_eq => ?_⟩
  have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.sound (Adj.reachable huv)
  have hroot : root u = root v := by simp [root, hcomp]
  let w_u : G.Walk (root u) u := walk u
  let w_v : G.Walk (root u) v := (walk v).copy hroot.symm rfl
  let w_closed : G.Walk (root u) (root u) :=
    (w_u.append (Walk.cons huv Walk.nil)).append w_v.reverse
  have h_ev := h_even (root u) w_closed
  have h_len : w_closed.length = w_u.length + 1 + w_v.length := by
    simp [w_closed, Walk.length_append, Walk.length_reverse]
  have h_wv : w_v.length = (walk v).length := Walk.length_copy _ _ _
  have h_mod : (walk u).length % 2 = (walk v).length % 2 := by
    have := congrArg Fin.val h_eq
    simpa using this
  rw [h_len, h_wv] at h_ev
  dsimp only [w_u] at h_ev
  omega

private def walk_split_at {W : Type*} {G : SimpleGraph W} :
    ∀ {u v : W} (w : G.Walk u v) (k : ℕ), k ≤ w.length →
      Σ (w₁ : G.Walk u (w.getVert k)) (w₂ : G.Walk (w.getVert k) v),
        PLift (w₁.length = k ∧ w₂.length = w.length - k)
  | _, _, w, 0, _ =>
    ⟨Walk.nil.copy rfl (Walk.getVert_zero w).symm,
     w.copy (Walk.getVert_zero w).symm rfl,
     ⟨by simp, by simp⟩⟩
  | _, _, Walk.nil, k + 1, hk => by simp at hk
  | _, _, Walk.cons hadj w', k + 1, hk =>
    let ⟨w₁, w₂, ⟨h1, h2⟩⟩ := walk_split_at w' k (by simp at hk; omega)
    ⟨Walk.cons hadj w₁, w₂, ⟨by simp [h1], by simp [h2]⟩⟩

private def walk_split_two {W : Type*} {G : SimpleGraph W} :
    ∀ {u v : W} (w : G.Walk u v) (i j : ℕ), i ≤ j → j ≤ w.length →
      Σ (w₁ : G.Walk u (w.getVert i))
        (w₂ : G.Walk (w.getVert i) (w.getVert j))
        (w₃ : G.Walk (w.getVert j) v),
        PLift (w₁.length = i ∧ w₂.length = j - i ∧ w₃.length = w.length - j)
  | _, _, w, 0, j, _, hj =>
    let ⟨w₂, w₃, ⟨h2, h3⟩⟩ := walk_split_at w j hj
    ⟨Walk.nil.copy rfl (Walk.getVert_zero w).symm,
     w₂.copy (Walk.getVert_zero w).symm rfl,
     w₃, ⟨by simp, by simp [h2], h3⟩⟩
  | _, _, Walk.nil, i + 1, j, hij, hj => by simp at hj; omega
  | _, _, Walk.cons hadj w', i + 1, 0, hij, _ => by omega
  | _, _, Walk.cons hadj w', i + 1, j + 1, hij, hj =>
    let ⟨w₁, w₂, w₃, ⟨h1, h2, h3⟩⟩ := walk_split_two w' i j (Nat.le_of_succ_le_succ hij)
      (by simp only [Walk.length_cons] at hj; omega)
    ⟨Walk.cons hadj w₁, w₂, w₃, ⟨by simp [h1], by simp [h2], by simp [h3]⟩⟩

/-- A shortest odd closed walk in `G` yields an injective odd cycle of length `2 * n + 1 ≥ 3`. -/
theorem odd_cycle_of_odd_closed_walk {W : Type*} {G : SimpleGraph W}
    (h_walk : ∃ v : W, ∃ w : G.Walk v v, Odd w.length) :
    ∃ n : ℕ, 1 ≤ n ∧ ∃ f : Fin (2 * n + 1) → W,
      Function.Injective f ∧ ∀ i : Fin (2 * n + 1), G.Adj (f i) (f (i + 1)) := by
  classical
  have hP : ∃ m : ℕ, Odd m ∧ ∃ v : W, ∃ w : G.Walk v v, w.length = m := by
    obtain ⟨v, w, hw⟩ := h_walk
    exact ⟨w.length, hw, v, w, rfl⟩
  let m := Nat.find hP
  obtain ⟨hm_odd, v, w, hw_len⟩ := Nat.find_spec hP
  have hm_min : ∀ k < m, ¬ (Odd k ∧ ∃ v' : W, ∃ w' : G.Walk v' v', w'.length = k) :=
    fun k hk => Nat.find_min hP hk
  have hm_ne0 : m ≠ 0 := by
    intro hm0
    have h0 : Odd 0 := hm0 ▸ hm_odd
    exact absurd h0 (by decide)
  have hm_ne1 : m ≠ 1 := by
    intro hm1
    have hw1 : w.length = 1 := hw_len.trans hm1
    cases w with
    | nil => simp at hw1
    | cons hadj w' =>
      cases w' with
      | nil => exact hadj.ne rfl
      | cons _ _ => simp at hw1
  have hm_ge3 : 3 ≤ m := by
    rcases hm_odd with ⟨k, hk⟩
    omega
  obtain ⟨n, hn_eq⟩ : ∃ n : ℕ, m = 2 * n + 1 := by
    rcases hm_odd with ⟨n, hn⟩
    exact ⟨n, hn⟩
  have hn1 : 1 ≤ n := by omega
  refine ⟨n, hn1, fun i => w.getVert i.1, ?_, ?_⟩
  · have h_inj : ∀ a b : Fin (2 * n + 1), a.1 < b.1 → w.getVert a.1 = w.getVert b.1 → False := by
      intro a b hlt hab
      obtain ⟨w₁, w₂, w₃, ⟨h1, h2, h3⟩⟩ := walk_split_two w a.1 b.1 (by omega) (by omega)
      let w_mid : G.Walk (w.getVert a.1) (w.getVert a.1) := w₂.copy rfl hab.symm
      let w_rest : G.Walk v v := w₁.append (w₃.copy hab.symm rfl)
      have h_mid_len : w_mid.length = b.1 - a.1 := by
        dsimp only [w_mid]; rw [Walk.length_copy, h2]
      have h_rest_len : w_rest.length = m - (b.1 - a.1) := by
        dsimp only [w_rest]; rw [Walk.length_append, Walk.length_copy, h1, h3]
        omega
      have h_lt1 : b.1 - a.1 < m := by omega
      have h_lt2 : m - (b.1 - a.1) < m := by omega
      rcases Nat.even_or_odd (b.1 - a.1) with h_ev | h_od
      · have h_od2 : Odd (m - (b.1 - a.1)) := by
          rcases hm_odd with ⟨p, hp⟩
          rcases h_ev with ⟨q, hq⟩
          exact ⟨p - q, by omega⟩
        exact hm_min (m - (b.1 - a.1)) h_lt2 ⟨h_od2, v, w_rest, h_rest_len⟩
      · exact hm_min (b.1 - a.1) h_lt1 ⟨h_od, w.getVert a.1, w_mid, h_mid_len⟩
    intro i j hij
    rcases Nat.lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim (h_inj i j hlt hij)
    · exact Fin.ext heq
    · exact False.elim (h_inj j i hgt hij.symm)
  · intro i
    by_cases hi : i.1 + 1 < 2 * n + 1
    · have h_eq : (i + 1).1 = i.1 + 1 := by
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1),
          Nat.mod_eq_of_lt hi]
      convert w.adj_getVert_succ (by omega : i.1 < w.length) using 2
    · have hi_last : i.1 = 2 * n := by omega
      have h_eq : (i + 1).1 = 0 := by
        simp [Fin.val_add, hi_last, Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)]
      have h_end : w.getVert (2 * n + 1) = w.getVert 0 := by
        have h_len_eq : 2 * n + 1 = w.length := hn_eq.symm.trans hw_len.symm
        rw [h_len_eq, Walk.getVert_length, Walk.getVert_zero]
      have h_adj : G.Adj (w.getVert (2 * n)) (w.getVert (2 * n + 1)) :=
        w.adj_getVert_succ (by omega : 2 * n < w.length)
      simpa [h_end, h_eq, hi_last] using h_adj

/-- **Hadwiger's conjecture for `k = 3`:** every graph that is not 2-colorable
contains `K_3` as a minor. -/
theorem hadwiger_three : HadwigerConjecture 3 := by
  intro W G hcol
  obtain ⟨n, hn, f, hf_inj, hf_adj⟩ :=
    odd_cycle_of_odd_closed_walk (odd_closed_walk_of_not_two_colorable hcol)
  exact minor_k3_of_odd_cycle hn f hf_inj hf_adj

/-- A 2-colorable graph contains no odd cycle. -/
theorem no_odd_cycle_of_two_colorable {W : Type*} {G : SimpleGraph W}
    (hcol : IsColorable G 2) :
    ¬ ∃ n : ℕ, 1 ≤ n ∧ ∃ f : Fin (2 * n + 1) → W,
      Function.Injective f ∧ ∀ i : Fin (2 * n + 1), G.Adj (f i) (f (i + 1)) := by
  rintro ⟨n, hn, f, _, hf_adj⟩
  obtain ⟨c, hc⟩ := hcol
  have h_parity : ∀ k : ℕ, (hk : k < 2 * n + 1) →
      (c (f ⟨k, hk⟩)).1 = ((c (f 0)).1 + k) % 2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h0_lt : (c (f 0)).1 < 2 := (c (f 0)).2
      simp [Nat.mod_eq_of_lt h0_lt]
    | succ k ih =>
      intro hk
      have hk' : k < 2 * n + 1 := by omega
      have ihk := ih hk'
      have hadj : G.Adj (f ⟨k, hk'⟩) (f ⟨k + 1, hk⟩) := by
        have h_eq : (⟨k, hk'⟩ : Fin (2 * n + 1)) + 1 = ⟨k + 1, hk⟩ := Fin.ext (by
          simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1),
            Nat.mod_eq_of_lt hk])
        rw [← h_eq]
        exact hf_adj ⟨k, hk'⟩
      have hne := hc _ _ hadj
      have hne_val : (c (f ⟨k, hk'⟩)).1 ≠ (c (f ⟨k + 1, hk⟩)).1 := fun h => hne (Fin.ext h)
      have hk1_lt : (c (f ⟨k + 1, hk⟩)).1 < 2 := (c _).2
      have hk0_lt : (c (f ⟨k, hk'⟩)).1 < 2 := (c _).2
      omega
  have h_last := h_parity (2 * n) (by omega)
  have h_adj_last : G.Adj (f ⟨2 * n, by omega⟩) (f 0) := by
    have h_eq : (⟨2 * n, by omega⟩ : Fin (2 * n + 1)) + 1 = 0 := Fin.ext (by
      simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * n + 1)])
    rw [← h_eq]
    exact hf_adj ⟨2 * n, by omega⟩
  have hne := hc _ _ h_adj_last
  have hne_val : (c (f ⟨2 * n, by omega⟩)).1 ≠ (c (f 0)).1 := fun h => hne (Fin.ext h)
  have h0_lt : (c (f 0)).1 < 2 := (c (f 0)).2
  omega

/-- **Bipartite characterization:** a graph is 2-colorable iff it contains no odd cycle. -/
theorem two_colorable_iff_no_odd_cycle {W : Type*} {G : SimpleGraph W} :
    IsColorable G 2 ↔
      ¬ ∃ n : ℕ, 1 ≤ n ∧ ∃ f : Fin (2 * n + 1) → W,
        Function.Injective f ∧ ∀ i : Fin (2 * n + 1), G.Adj (f i) (f (i + 1)) :=
  ⟨no_odd_cycle_of_two_colorable, fun h => by
    by_contra hcol
    exact h (odd_cycle_of_odd_closed_walk (odd_closed_walk_of_not_two_colorable hcol))⟩

/-- **Mathlib vocabulary translation:** `G.IsBipartite` iff `G` is `(cycleGraph (2 * n + 1)).Free`
for all `n ≥ 1`. -/
theorem isBipartite_iff_odd_cycle_free {W : Type*} (G : SimpleGraph W) :
    G.IsBipartite ↔ ∀ n : ℕ, 1 ≤ n → (cycleGraph (2 * n + 1)).Free G := by
  have h_bip : G.IsBipartite ↔ IsColorable G 2 := by
    constructor
    · rintro ⟨c⟩
      exact ⟨c, fun u v huv => c.valid huv⟩
    · rintro ⟨c, hc⟩
      exact ⟨⟨c, fun {u v} huv => hc u v huv⟩⟩
  rw [h_bip, two_colorable_iff_no_odd_cycle]
  constructor
  · intro h_no n hn ⟨cp⟩
    cases n with
    | zero => omega
    | succ m =>
      apply h_no
      refine ⟨m + 1, by omega, cp, cp.injective, fun i => ?_⟩
      apply cp.toHom.map_adj
      simp only [cycleGraph]
      right
      simp [add_sub_cancel_left]
  · intro h_free ⟨n, hn, f, hf_inj, hf_adj⟩
    cases n with
    | zero => omega
    | succ m =>
      apply h_free (m + 1) (by omega)
      refine ⟨{
        toHom := ⟨f, fun {i j} hij => ?_⟩
        injective' := hf_inj
      }⟩
      simp only [cycleGraph] at hij
      rcases hij with h1 | h1
      · have : i = j + 1 := by rw [← h1]; simp
        subst this; exact (hf_adj j).symm
      · have : j = i + 1 := by rw [← h1]; simp
        subst this; exact hf_adj i

end PostMillenniumProblems.Combinatorics
