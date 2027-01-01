import Ising.Shared.Lattice.Currents.CurrentDefs

/-!
# Sources of currents: parity, binomial splitting
-/

open Filter Topology Finset

namespace Ising3D

variable {V : Type*} [DecidableEq V]

/-- The `0/1` current supported on a set `H` of bonds. -/
def indCurrent (E : Finset (Sym2 V)) (H : Finset E) : E → ℕ := fun e ↦ if e ∈ H then 1 else 0

omit [DecidableEq V] in
/-- Sources are additive modulo 2: `∂(n₁ + n₂) = ∂n₁ Δ ∂n₂`. -/
theorem currentSources_add (E : Finset (Sym2 V)) (n₁ n₂ : E → ℕ) :
    currentSources E (n₁ + n₂) = symmDiff (currentSources E n₁) (currentSources E n₂) := by
  ext v
  simp only [currentSources, Set.mem_ofPred_eq, Set.mem_symmDiff, Set.indicator_add',
    Pi.add_apply, Finset.sum_add_distrib, Nat.odd_add, ← Nat.not_odd_iff_even]
  tauto

omit [DecidableEq V] in
/-- The zero current has no sources. -/
theorem currentSources_zero (E : Finset (Sym2 V)) : currentSources E (0 : E → ℕ) = ∅ := by
  ext v
  simp [currentSources]

/-- Sources only depend on the set of bonds of odd multiplicity. -/
theorem currentSources_eq_indCurrent (E : Finset (Sym2 V)) (n : E → ℕ) :
    currentSources E n = currentSources E (indCurrent E (univ.filter fun e ↦ Odd (n e))) := by
  ext v
  simp only [currentSources, Set.mem_ofPred_eq]
  rw [Nat.odd_iff, Nat.odd_iff]
  have key : ∀ e : E, Set.indicator {e : E | v ∈ (e : Sym2 V)} n e % 2 =
      Set.indicator {e : E | v ∈ (e : Sym2 V)}
        (indCurrent E (univ.filter fun e ↦ Odd (n e))) e % 2 := by
    intro e
    simp only [Set.indicator, Set.mem_ofPred_eq, indCurrent, mem_filter, mem_univ, true_and,
      Nat.odd_iff]
    split_ifs <;> omega
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl (fun e _ ↦ key e), ← Finset.sum_nat_mod]

/-- The traced graph only depends on the support. -/
theorem currentGraph_eq_indCurrent (E : Finset (Sym2 V)) (n : E → ℕ) :
    currentGraph E n = currentGraph E (indCurrent E (univ.filter fun e ↦ 0 < n e)) := by
  unfold currentGraph
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, indCurrent, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, hpos⟩
    exact ⟨h, by simp [hpos]⟩
  · rintro ⟨h, hpos⟩
    refine ⟨h, ?_⟩
    by_contra hn
    simp [hn] at hpos

/-- Binomial half-sums: the sum of `C(m, k)` over `k ≤ m` of a prescribed parity is
`2 ^ (m - 1)`, provided the parity is even or `m ≥ 1`. -/
theorem sum_choose_filter_odd_iff (m : ℕ) (P : Prop) [Decidable P] (hP : P → 0 < m) :
    ∑ k ∈ (range (m + 1)).filter (fun k ↦ (Odd k ↔ P)), m.choose k = 2 ^ (m - 1) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hnP : ¬P := fun h ↦ (hP h).false
    simp [hnP, Finset.filter_singleton]
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have h1 := Nat.sum_range_choose (m + 1)
    have h2 := Int.alternating_sum_range_choose_of_ne (n := m + 1) (by omega)
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun k ↦ Odd k)] at h1 h2
    have ho : ∑ k ∈ (range (m + 1 + 1)).filter (fun k ↦ Odd k),
        ((-1 : ℤ) ^ k * ((m + 1).choose k : ℤ)) =
        -((∑ k ∈ (range (m + 1 + 1)).filter (fun k ↦ Odd k), (m + 1).choose k : ℕ) : ℤ) := by
      rw [Nat.cast_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(mem_filter.1 hk).2.neg_one_pow]
      ring
    have he : ∑ k ∈ (range (m + 1 + 1)).filter (fun k ↦ ¬Odd k),
        ((-1 : ℤ) ^ k * ((m + 1).choose k : ℤ)) =
        ((∑ k ∈ (range (m + 1 + 1)).filter (fun k ↦ ¬Odd k), (m + 1).choose k : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [(Nat.not_odd_iff_even.1 (mem_filter.1 hk).2).neg_one_pow, one_mul]
    rw [ho, he] at h2
    rw [pow_succ] at h1
    simp only [add_tsub_cancel_right]
    by_cases hp : P
    · simp only [hp, iff_true]
      omega
    · simp only [hp, iff_false]
      omega

open Classical in
/-- Binomial splitting: the number of ways (with multiplicity `∏ C(m_e, n_e)`) of choosing a
sub-current `n ≤ m` with sources `B` is `2^{Σ (m_e - 1)}` times the number of subsets of the
support of `m` with sources `B`. -/
theorem sum_choose_sources_eq (E : Finset (Sym2 V)) (m : E → ℕ) (B : Set V) :
    ∑ n ∈ (Fintype.piFinset fun e : E ↦ range (m e + 1)) with currentSources E n = B,
        ∏ e, (m e).choose (n e) =
      2 ^ (∑ e, (m e - 1)) *
        #{H ∈ (univ.filter fun e : E ↦ 0 < m e).powerset |
          currentSources E (indCurrent E H) = B} := by
  set P := Fintype.piFinset fun e : E ↦ range (m e + 1) with hP
  set T := {H ∈ (univ.filter fun e : E ↦ 0 < m e).powerset |
    currentSources E (indCurrent E H) = B} with hT
  set g : (E → ℕ) → Finset E := fun n ↦ univ.filter fun e ↦ Odd (n e) with hg
  have hmaps : ∀ n ∈ {n ∈ P | currentSources E n = B}, g n ∈ T := by
    intro n hn
    rw [mem_filter, hP, Fintype.mem_piFinset] at hn
    rw [hT, mem_filter, mem_powerset]
    refine ⟨fun e he ↦ ?_, ?_⟩
    · simp only [hg, mem_filter, mem_univ, true_and] at he ⊢
      have h1 := mem_range.1 (hn.1 e)
      have h2 := he.pos
      omega
    · rw [← currentSources_eq_indCurrent]
      exact hn.2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.card_eq_sum_ones, Finset.mul_sum]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  rw [hT, mem_filter, mem_powerset] at hH
  have hfib : {n ∈ {n ∈ P | currentSources E n = B} | g n = H} =
      Fintype.piFinset fun e ↦ (range (m e + 1)).filter fun k ↦ (Odd k ↔ e ∈ H) := by
    ext n
    simp only [mem_filter, hP, Fintype.mem_piFinset, Finset.ext_iff, hg, mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩ e
      exact ⟨h1 e, h2 e⟩
    · intro h
      refine ⟨⟨fun e ↦ (h e).1, ?_⟩, fun e ↦ (h e).2⟩
      rw [currentSources_eq_indCurrent, ← hH.2]
      congr 2
      ext e
      simp [(h e).2]
  rw [hfib, ← Finset.prod_univ_sum, mul_one, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  refine sum_choose_filter_odd_iff (m e) (e ∈ H) fun he ↦ ?_
  simpa using hH.1 he

end Ising3D
