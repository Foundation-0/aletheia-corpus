import Ising.Shared.Lattice.Currents.SwitchingLemma
import Ising.Shared.Criticality.BubbleDivergence.CurrentDefs

/-!
# Bubble divergence, stage S5 (L4): combinatorial core of the reflected switching lemma

Generic tools for `bubble_reflected_switch` (`BubbleReflSwitch.lean`), on a finite graph with
bond set `E`:

* `bubble_sum_choose_odd_eq`: the binomial splitting `sum_choose_sources_eq` with an arbitrary
  condition on the set of bonds of odd multiplicity (in place of "sources `= B`");
* `bubble_card_filter_sources_left`: the switching involution on bond subsets when the sources
  are only watched on a vertex set `L` (generalising `card_filter_sources_pair`): if `x ∈ L` is
  connected to a point outside `L`, the subsets without sources in `L` are as many as those
  whose only source in `L` is `x`;
* `bubbleReflSwitch_sum_choose_left`: the same splitting for the sub-currents supported on a
  set `M` of bonds;
* `bubbleReflSwitch_tsum_reindex`: for an involution `σ` of the bonds and a set `M` of bonds
  disjoint from `σ M`, every current is uniquely `(m - k) + k ∘ σ` with `k ≤ m`, `m = 0` on
  `σ M` and `k = 0` off `M`; sums over currents become sums over such pairs `(m, k)`.
-/

open Filter Topology Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- Binomial splitting with a condition on the set of bonds of odd multiplicity: the number of
ways (with multiplicity `∏ C(m_e, n_e)`) of choosing a sub-current `n ≤ m` whose set of odd
bonds satisfies `Q` is `2^{Σ (m_e - 1)}` times the number of subsets of the support of `m`
satisfying `Q`. -/
theorem bubble_sum_choose_odd_eq (E : Finset (Sym2 V)) (m : E → ℕ) (Q : Finset E → Prop)
    [DecidablePred Q] :
    ∑ n ∈ (Fintype.piFinset fun e : E ↦ range (m e + 1)) with
          Q (univ.filter fun e ↦ Odd (n e)),
        ∏ e, (m e).choose (n e) =
      2 ^ (∑ e, (m e - 1)) *
        #{K ∈ (univ.filter fun e : E ↦ 0 < m e).powerset | Q K} := by
  set P := Fintype.piFinset fun e : E ↦ range (m e + 1) with hP
  set T := {K ∈ (univ.filter fun e : E ↦ 0 < m e).powerset | Q K} with hT
  set g : (E → ℕ) → Finset E := fun n ↦ univ.filter fun e ↦ Odd (n e) with hg
  have hmaps : ∀ n ∈ {n ∈ P | Q (g n)}, g n ∈ T := by
    intro n hn
    rw [mem_filter, hP, Fintype.mem_piFinset] at hn
    rw [hT, mem_filter, mem_powerset]
    refine ⟨fun e he ↦ ?_, hn.2⟩
    simp only [hg, mem_filter, mem_univ, true_and] at he ⊢
    have h1 := mem_range.1 (hn.1 e)
    have h2 := he.pos
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rw [hT, mem_filter, mem_powerset] at hK
  have hfib : {n ∈ {n ∈ P | Q (g n)} | g n = K} =
      Fintype.piFinset fun e ↦ (range (m e + 1)).filter fun k ↦ (Odd k ↔ e ∈ K) := by
    ext n
    rw [mem_filter, mem_filter, hP, Fintype.mem_piFinset, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩ e
      rw [mem_filter]
      refine ⟨h1 e, ?_⟩
      rw [← h2]
      simp [hg]
    · intro h
      have hgK : g n = K := by
        ext e
        have := (mem_filter.1 (h e)).2
        simp [hg, this]
      exact ⟨⟨fun e ↦ (mem_filter.1 (h e)).1, hgK ▸ hK.2⟩, hgK⟩
  rw [hfib, ← Finset.prod_univ_sum, mul_one, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  refine sum_choose_filter_odd_iff (m e) (e ∈ K) fun he ↦ ?_
  simpa using hK.1 he

open Classical in
/-- Switching at the level of bond sets, with the sources watched on a vertex set `L` only: if
`x ∈ L` is connected in `G` to a point `h ∉ L`, the subsets of `G` without sources in `L` are
as many as those whose only source in `L` is `x`. -/
theorem bubble_card_filter_sources_left (E : Finset (Sym2 V)) (G : Finset E) (L : Finset V)
    (x h : V) (hx : x ∈ L) (hh : h ∉ L)
    (hr : (currentGraph E (indCurrent E G)).Reachable x h) :
    #{K ∈ G.powerset | ∀ u ∈ L, u ∉ currentSources E (indCurrent E K)} =
      #{K ∈ G.powerset | ∀ u ∈ L, (u ∈ currentSources E (indCurrent E K) ↔ u = x)} := by
  obtain ⟨p⟩ := hr
  have hxh : x ≠ h := fun h' ↦ hh (h' ▸ hx)
  set K₀ : Finset E := univ.filter fun e ↦ Odd (p.edges.count (e : Sym2 V)) with hKdef
  have hK : currentSources E (indCurrent E K₀) = {x, h} := by
    rw [hKdef, ← currentSources_eq_indCurrent, currentSources_walk, ite_eq_right hxh]
  have hKG : K₀ ⊆ G := by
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
  have hmem : ∀ (K : Finset E) (u : V), u ∈ L →
      (u ∈ currentSources E (indCurrent E (symmDiff K K₀)) ↔
        ¬ (u ∈ currentSources E (indCurrent E K) ↔ u = x)) := by
    intro K u hu
    have huh : u ≠ h := fun h' ↦ hh (h' ▸ hu)
    rw [currentSources_indCurrent_symmDiff, hK, Set.mem_symmDiff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, huh, or_false]
    tauto
  have hsub : ∀ K : Finset E, K ⊆ G → symmDiff K K₀ ⊆ G := by
    intro K hKsub e he
    rw [Finset.mem_symmDiff] at he
    rcases he with ⟨he, -⟩ | ⟨he, -⟩
    · exact hKsub he
    · exact hKG he
  refine Finset.card_nbij' (fun K ↦ symmDiff K K₀) (fun K ↦ symmDiff K K₀) ?_ ?_ ?_ ?_
  · intro K hKm
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hKm ⊢
    refine ⟨hsub K hKm.1, fun u hu ↦ ?_⟩
    rw [hmem K u hu]
    have := hKm.2 u hu
    tauto
  · intro K hKm
    simp only [Finset.coe_filter, Finset.mem_powerset, Set.mem_ofPred_eq] at hKm ⊢
    refine ⟨hsub K hKm.1, fun u hu ↦ ?_⟩
    rw [hmem K u hu]
    have := hKm.2 u hu
    tauto
  · intro K _
    exact symmDiff_symmDiff_cancel_right K₀ K
  · intro K _
    exact symmDiff_symmDiff_cancel_right K₀ K

open Classical in
/-- Binomial splitting for sub-currents supported on a set `M` of bonds, with a condition on
the set of bonds of odd multiplicity. -/
theorem bubbleReflSwitch_sum_choose_left (E : Finset (Sym2 V)) (M : Set E) (m : E → ℕ)
    (Q : Finset E → Prop) [DecidablePred Q] :
    ∑ k ∈ (Fintype.piFinset fun e : E ↦ range (m e + 1)) with
          (∀ e, e ∉ M → k e = 0) ∧ Q (univ.filter fun e ↦ Odd (k e)),
        ∏ e, (m e).choose (k e) =
      2 ^ (∑ e, (M.indicator m e - 1)) *
        #{K ∈ (univ.filter fun e : E ↦ 0 < M.indicator m e).powerset | Q K} := by
  rw [← bubble_sum_choose_odd_eq E (M.indicator m) Q]
  have hmem : ∀ k : E → ℕ, (k ∈ Fintype.piFinset fun e : E ↦ range (M.indicator m e + 1)) ↔
      (k ∈ Fintype.piFinset fun e : E ↦ range (m e + 1)) ∧ ∀ e, e ∉ M → k e = 0 := by
    intro k
    simp only [Fintype.mem_piFinset, mem_range]
    constructor
    · intro h
      refine ⟨fun e ↦ ?_, fun e he ↦ ?_⟩
      · have h1 := h e
        by_cases he : e ∈ M
        · rwa [Set.indicator_of_mem he] at h1
        · rw [Set.indicator_of_notMem he] at h1
          omega
      · have h1 := h e
        rw [Set.indicator_of_notMem he] at h1
        omega
    · rintro ⟨h1, h2⟩ e
      by_cases he : e ∈ M
      · rw [Set.indicator_of_mem he]
        exact h1 e
      · rw [Set.indicator_of_notMem he, h2 e he]
        exact Nat.one_pos
  refine Finset.sum_congr ?_ ?_
  · ext k
    rw [mem_filter, mem_filter, hmem]
    tauto
  · intro k hk
    rw [mem_filter, hmem] at hk
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ M
    · rw [Set.indicator_of_mem he]
    · rw [Set.indicator_of_notMem he, hk.1.2 e he, Nat.choose_zero_right, Nat.choose_zero_right]

open Classical in
/-- Reindexing a sum over currents by the pairs `(m, k)`, `k ≤ m`: given an involution `σ` of
the bonds and a set `M` of bonds disjoint from its image, a current `n` is written uniquely as
`(m - k) + k ∘ σ` with `m` vanishing on `σ M` and `k` vanishing off `M`. -/
theorem bubbleReflSwitch_tsum_reindex (E : Finset (Sym2 V)) (σ : E → E)
    (hσ : Function.Involutive σ) (M : Set E) (hM : ∀ e ∈ M, σ e ∉ M) (f : (E → ℕ) → ℝ)
    (hf : Summable f) :
    ∑' n, f n = ∑' m : E → ℕ, ∑ k ∈ Fintype.piFinset fun e : E ↦ range (m e + 1),
      if (∀ e, σ e ∈ M → m e = 0) ∧ (∀ e, e ∉ M → k e = 0) then f (m - k + k ∘ σ) else 0 := by
  set C : Set ((E → ℕ) × (E → ℕ)) :=
    {p | (∀ e, σ e ∈ M → p.1 e = 0) ∧ (∀ e, e ∉ M → p.2 e = 0)} with hC
  set split : (E → ℕ) → (E → ℕ) × (E → ℕ) := fun n ↦
    (fun e ↦ if σ e ∈ M then 0 else n e, fun e ↦ if e ∈ M then n (σ e) else 0) with hsplit
  set F : (E → ℕ) × (E → ℕ) → ℝ := C.indicator fun p ↦ f (p.1 + p.2 ∘ σ) with hF
  have hjs : ∀ n, (split n).1 + (split n).2 ∘ σ = n := by
    intro n
    funext e
    simp only [hsplit, Pi.add_apply, Function.comp_apply, hσ e]
    split_ifs <;> simp
  have hsC : ∀ n, split n ∈ C := by
    intro n
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · simp [hsplit, he]
    · simp [hsplit, he]
  have hsj : ∀ p ∈ C, split (p.1 + p.2 ∘ σ) = p := by
    rintro ⟨a, b⟩ ⟨h1, h2⟩
    refine Prod.ext (funext fun e ↦ ?_) (funext fun e ↦ ?_)
    · simp only [hsplit, Pi.add_apply, Function.comp_apply]
      split_ifs with h
      · exact (h1 e h).symm
      · have h3 : b (σ e) = 0 := h2 _ h
        rw [h3, add_zero]
    · simp only [hsplit, Pi.add_apply, Function.comp_apply, hσ e]
      split_ifs with h
      · have h3 : a (σ e) = 0 := h1 (σ e) (by rwa [hσ e])
        rw [h3, zero_add]
      · exact (h2 e h).symm
  have hinj : Function.Injective split := fun a b hab ↦ by
    rw [← hjs a, ← hjs b, hab]
  have hFs : ∀ n, F (split n) = f n := fun n ↦ by
    rw [hF, Set.indicator_of_mem (hsC n), hjs]
  have hsupp : Function.support F ⊆ Set.range split := by
    intro p hp
    have hpC : p ∈ C := by
      by_contra h
      exact hp (Set.indicator_of_notMem h _)
    exact ⟨_, hsj p hpC⟩
  have hFsum : Summable F := by
    refine (hinj.summable_iff fun p hp ↦ ?_).1 (hf.congr fun n ↦ (hFs n).symm)
    by_contra h
    exact hp (hsupp h)
  rw [← tsum_congr hFs, hinj.tsum_eq hsupp]
  have hs : Summable fun s ↦ F (currentPairEquiv E s) :=
    (currentPairEquiv E).summable_iff.2 hFsum
  rw [← (currentPairEquiv E).tsum_eq, hs.tsum_sigma]
  refine tsum_congr fun m ↦ ?_
  change ∑' k : ↥(Fintype.piFinset fun e : E ↦ range (m e + 1)), F (m - k, k) = _
  rw [Finset.tsum_subtype (Fintype.piFinset fun e : E ↦ range (m e + 1)) fun k ↦ F (m - k, k)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ m := le_of_mem_piFinset_range hk
  rw [hF, Set.indicator_apply]
  refine if_congr ?_ rfl rfl
  simp only [hC, Set.mem_ofPred_eq, Pi.sub_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e he ↦ ?_, h2⟩
    have h3 := h1 e he
    have h4 : k e = 0 := h2 e fun h ↦ hM e h he
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨fun e he ↦ by rw [h1 e he, Nat.zero_sub], h2⟩

end Ising3D
