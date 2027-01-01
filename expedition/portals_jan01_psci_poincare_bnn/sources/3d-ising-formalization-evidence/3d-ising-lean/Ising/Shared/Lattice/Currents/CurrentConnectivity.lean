import Ising.Shared.Lattice.Currents.CurrentParity

/-!
# Sources and connectivity

Each connected component of the graph traced by a current contains an even number of sources;
a set of bonds has a subset with sources `{c, d}` exactly when `c` and `d` are connected.
-/

open Filter Topology Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

open Classical in
/-- Every connected component of the traced graph contains an even number of sources. -/
theorem even_card_sources_reachable (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (n : E → ℕ) (S : Finset V) (hS : currentSources E n = (S : Set V)) (x : V) :
    Even #{v ∈ S | (currentGraph E n).Reachable x v} := by
  set Γ := currentGraph E n with hΓ
  set W : Finset V := S ∪ E.biUnion (fun e ↦ e.toFinset) with hW
  set T : Finset V := W.filter (fun v ↦ Γ.Reachable x v) with hT
  set deg : V → ℕ := fun v ↦ ∑ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e with hdeg
  have hmem : ∀ v, v ∈ S ↔ Odd (deg v) := by
    intro v
    rw [← Finset.mem_coe, ← hS]
    rfl
  have hsum : ∑ v ∈ T, deg v = ∑ e : E, n e * #(T.filter (· ∈ (e : Sym2 V))) := by
    simp only [hdeg]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
      mul_comm]
  have heven : Even (∑ v ∈ T, deg v) := by
    rw [hsum]
    refine Finset.even_sum _ fun e _ ↦ ?_
    rcases Nat.eq_zero_or_pos (n e) with h0 | hpos
    · rw [h0, zero_mul]
      exact Even.zero
    refine Even.mul_left ?_ _
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := fun h ↦ hE _ he (by simp [h])
      have hadj : Γ.Adj a b := by
        rw [hΓ, currentGraph, SimpleGraph.fromEdgeSet_adj]
        exact ⟨⟨he, hpos⟩, hab⟩
      have hW' : ∀ v, v = a ∨ v = b → v ∈ W := by
        intro v hv
        rw [hW, Finset.mem_union, Finset.mem_biUnion]
        exact Or.inr ⟨s(a, b), he, by simpa [Sym2.mem_toFinset] using hv⟩
      have hfil : T.filter (· ∈ s(a, b)) = ({a, b} : Finset V).filter (Γ.Reachable x ·) := by
        ext v
        simp only [hT, Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨⟨_, h1⟩, h2⟩
          exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩
          exact ⟨⟨hW' v h2, h1⟩, h2⟩
      simp only
      rw [hfil, Finset.filter_insert, Finset.filter_singleton]
      by_cases hra : Γ.Reachable x a
      · have hrb : Γ.Reachable x b := hra.trans hadj.reachable
        rw [ite_eq_left hra, ite_eq_left hrb, Finset.card_pair hab]
        exact even_two
      · have hrb : ¬ Γ.Reachable x b := fun h ↦ hra (h.trans hadj.symm.reachable)
        rw [ite_eq_right hra, ite_eq_right hrb, Finset.card_empty]
        exact Even.zero
  rw [Finset.even_sum_iff_even_card_odd] at heven
  convert heven using 2
  ext v
  simp only [hT, Finset.mem_filter, ← hmem]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨Finset.mem_union_left _ h1, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩
    exact ⟨h1, h2⟩

/-- Sources of `0/1` currents are additive under symmetric difference of bond sets. -/
theorem currentSources_indCurrent_symmDiff (E : Finset (Sym2 V)) (H K : Finset E) :
    currentSources E (indCurrent E (symmDiff H K)) =
      symmDiff (currentSources E (indCurrent E H)) (currentSources E (indCurrent E K)) := by
  rw [← currentSources_add, currentSources_eq_indCurrent E (indCurrent E H + indCurrent E K)]
  congr 2
  ext e
  rw [Finset.mem_filter]
  simp only [Finset.mem_symmDiff, Finset.mem_univ, true_and, Pi.add_apply, indCurrent]
  by_cases h1 : e ∈ H <;> by_cases h2 : e ∈ K <;> simp [h1, h2]

/-- The traced graph of a `0/1` current is monotone in its bond set. -/
theorem currentGraph_indCurrent_mono (E : Finset (Sym2 V)) {H G : Finset E} (h : H ⊆ G) :
    currentGraph E (indCurrent E H) ≤ currentGraph E (indCurrent E G) := by
  apply SimpleGraph.fromEdgeSet_mono
  rintro e ⟨he, hpos⟩
  refine ⟨he, ?_⟩
  simp only [indCurrent] at hpos ⊢
  split_ifs at hpos with hH
  · rw [ite_eq_left (h hH)]
    exact one_pos
  · exact absurd hpos (lt_irrefl 0)

/-- A single bond `s(u, v)` has sources `{u, v}` (each endpoint is counted once). -/
theorem currentSources_single (E : Finset (Sym2 V)) {u v : V} (hE : s(u, v) ∈ E) :
    currentSources E (fun e : E ↦ if s(u, v) = (e : Sym2 V) then 1 else 0) = {u, v} := by
  ext w
  simp only [currentSources, Set.mem_ofPred_eq, Set.indicator_apply]
  rw [Finset.sum_eq_single ⟨s(u, v), hE⟩]
  · simp only [Sym2.mem_iff, ite_true, Set.mem_insert_iff, Set.mem_singleton_iff]
    split_ifs with h
    · simp [h]
    · simp [h]
  · intro b _ hb
    have : s(u, v) ≠ (b : Sym2 V) := fun h ↦ hb (Subtype.ext h.symm)
    simp [this]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The current counting the passages of a walk through each bond has sources the two
endpoints of the walk (none if it is closed). -/
theorem currentSources_walk (E : Finset (Sym2 V)) (m : E → ℕ) {u w : V}
    (p : (currentGraph E m).Walk u w) :
    currentSources E (fun e : E ↦ p.edges.count (e : Sym2 V)) =
      if u = w then ∅ else {u, w} := by
  induction p with
  | nil =>
    simp only [SimpleGraph.Walk.edges_nil, List.count_nil, ite_true]
    exact currentSources_zero E
  | @cons a b c h q ih =>
    have hadj := h
    rw [currentGraph, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hadj
    obtain ⟨⟨hE, -⟩, hab⟩ := hadj
    have hfun : (fun e : E ↦ (SimpleGraph.Walk.cons h q).edges.count (e : Sym2 V)) =
        (fun e : E ↦ if s(a, b) = (e : Sym2 V) then 1 else 0) +
          fun e : E ↦ q.edges.count (e : Sym2 V) := by
      funext e
      simp only [SimpleGraph.Walk.edges_cons, List.count_cons, beq_iff_eq, Pi.add_apply]
      exact add_comm _ _
    rw [hfun, currentSources_add, currentSources_single E hE, ih]
    ext x
    split_ifs with h1 h2 h2 <;> subst_vars <;>
      simp only [Set.mem_symmDiff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_empty_iff_false] <;> grind

open Classical in
/-- Switching at the level of bond sets: the subsets of `G` with sources `{c, d}` are as many
as those without sources if `c` and `d` are connected in `G`, and there are none otherwise. -/
theorem card_filter_sources_pair (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (G : Finset E) (c d : V) (hcd : c ≠ d) :
    #{H ∈ G.powerset | currentSources E (indCurrent E H) = {c, d}} =
      if (currentGraph E (indCurrent E G)).Reachable c d then
        #{H ∈ G.powerset | currentSources E (indCurrent E H) = ∅}
      else 0 := by
  split_ifs with hr
  · obtain ⟨p⟩ := hr
    set K : Finset E := univ.filter fun e ↦ Odd (p.edges.count (e : Sym2 V)) with hKdef
    have hK : currentSources E (indCurrent E K) = {c, d} := by
      rw [hKdef, ← currentSources_eq_indCurrent, currentSources_walk, ite_eq_right hcd]
    have hKG : K ⊆ G := by
      intro e he
      rw [hKdef, Finset.mem_filter] at he
      have hp : (e : Sym2 V) ∈ p.edges := List.count_pos_iff.mp he.2.pos
      have hset := p.edges_subset_edgeSet hp
      rw [currentGraph, SimpleGraph.edgeSet_fromEdgeSet] at hset
      obtain ⟨⟨_, hpos⟩, _⟩ := hset
      simp only [indCurrent] at hpos
      by_contra hn
      rw [ite_eq_right hn] at hpos
      exact lt_irrefl 0 hpos
    refine Finset.card_nbij' (fun H ↦ symmDiff H K) (fun H ↦ symmDiff H K) ?_ ?_ ?_ ?_
    · intro H hH
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hH ⊢
      refine ⟨?_, ?_⟩
      · intro e he
        rw [Finset.mem_symmDiff] at he
        rcases he with ⟨he, -⟩ | ⟨he, -⟩
        · exact hH.1 he
        · exact hKG he
      · rw [currentSources_indCurrent_symmDiff, hH.2, hK, symmDiff_self, Set.bot_eq_empty]
    · intro H hH
      simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hH ⊢
      refine ⟨?_, ?_⟩
      · intro e he
        rw [Finset.mem_symmDiff] at he
        rcases he with ⟨he, -⟩ | ⟨he, -⟩
        · exact hH.1 he
        · exact hKG he
      · rw [currentSources_indCurrent_symmDiff, hH.2, hK, ← Set.bot_eq_empty, bot_symmDiff]
    · intro H _
      exact symmDiff_symmDiff_cancel_right K H
    · intro H _
      exact symmDiff_symmDiff_cancel_right K H
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro H hH hsrc
    rw [Finset.mem_powerset] at hH
    have h1 := even_card_sources_reachable E hE (indCurrent E H) {c, d}
      (by rw [hsrc, Finset.coe_pair]) c
    have hreach : (currentGraph E (indCurrent E H)).Reachable c d := by
      by_contra hn
      rw [Finset.filter_insert, ite_eq_left (SimpleGraph.Reachable.refl c),
        Finset.filter_singleton, ite_eq_right hn] at h1
      simp at h1
    exact hr (hreach.mono (currentGraph_indCurrent_mono E hH))

end Ising3D
