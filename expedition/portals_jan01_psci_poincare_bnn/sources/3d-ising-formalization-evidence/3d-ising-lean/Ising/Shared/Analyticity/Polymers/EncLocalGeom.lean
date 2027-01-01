import Ising.Shared.Analyticity.Polymers.EncCluster

/-!
# Stage F of the Ott route: geometry and combinatorics behind the locality statement F1

Helper lemmas for `OttEncLocal` that do not involve the dynamics.

* Floor-division geometry of the coarse lattice: `ottEnc_own_mem` (the **owner lemma**: for
  `L ≥ 3 l + 1`, a centre within sup-distance `2 L + 3 l + 2` of the centre of a block `j ∈ LL`
  is owned by a block of `LL` within sup-distance `1` of `j`), `ottEnc_index_mem_coarse`,
  `ottEnc_mem_ball_centre_index`, `ottEnc_index_mem_ball`, `ottEnc_index_centre`.
* Combinatorics of `Bad(Δ)` for arbitrary sets of non-good boxes: `ottEnc_badOf_closed`
  (`Bad(Δ)` absorbs its ∗-adjacent boxes of `bad`), `ottEnc_badOf_congr` (**locality of
  `Bad(Δ)`**: it is determined by the statuses of the boxes equal or ∗-adjacent to its boxes),
  `ottEnc_clusterOf_congr`, and the description of a non-giant cluster.
-/

namespace Ising3D

/-- All the entries of the vector `![a, a, a]` are `a`. -/
theorem ottEnc_vec_const (a : ℕ) (i : Fin 3) : ![a, a, a] i = a := by
  fin_cases i <;> rfl

/-- Membership in the coarse lattice `LL = [0, N)³`. -/
theorem ottEnc_mem_coarse {N : ℕ} {j : Site} :
    j ∈ ottBox_coarse N ↔ ∀ i, 0 ≤ j i ∧ j i < N := by
  simp only [ottBox_coarse, box, Fintype.mem_piFinset, Finset.mem_Ico, ottEnc_vec_const]

/-- Membership in the cube `Λ_N = [0, N (2 L + 1))³`. -/
theorem ottEnc_mem_region {L N : ℕ} {x : Site} :
    x ∈ ottBox_region L N ↔ ∀ i, 0 ≤ x i ∧ x i < (N : ℤ) * (2 * L + 1) := by
  simp only [ottBox_region, box, Fintype.mem_piFinset, Finset.mem_Ico, ottEnc_vec_const]
  push_cast
  rfl

/-- **Owner lemma.** If `L ≥ 3 l + 1`, every centre `w` within sup-distance `2 L + 3 l + 2` of
the centre of a coarse block `j ∈ LL` is owned by a block of `LL` within sup-distance `1` of `j`
(the clamp to `Λ_N` is `1`-Lipschitz and fixes the centre of `j`). -/
theorem ottEnc_own_mem {l L N : ℕ} (hL : 3 * l + 1 ≤ L) {j w : Site} (hj : j ∈ ottBox_coarse N)
    (hw : w ∈ ottBlock_ball (ottBox_centre L j) (2 * L + 3 * l + 2)) :
    ottEnc_own L N w ∈ ottBox_coarse N ∧ ottEnc_own L N w ∈ ottBlock_ball j 1 := by
  have hpos : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  have key : ∀ i, (0 ≤ ottEnc_own L N w i ∧ ottEnc_own L N w i < N) ∧
      |ottEnc_own L N w i - j i| ≤ 1 := by
    intro i
    obtain ⟨hj0, hjN⟩ := ottEnc_mem_coarse.1 hj i
    have hwi := abs_le.1 (ottBlock_mem_ball.1 hw i)
    simp only [ottBox_centre] at hwi
    push_cast at hwi
    have hL' : (3 * l + 1 : ℤ) ≤ L := by exact_mod_cast hL
    have hl0 : (0 : ℤ) ≤ l := by positivity
    have hNd : (j i + 1) * (2 * (L : ℤ) + 1) ≤ (N : ℤ) * (2 * L + 1) :=
      mul_le_mul_of_nonneg_right (by omega) hpos.le
    have hjd : 0 ≤ j i * (2 * (L : ℤ) + 1) := mul_nonneg hj0 hpos.le
    have hc0 : (0 : ℤ) ≤ max 0 (min (w i) ((N : ℤ) * (2 * L + 1) - 1)) := le_max_left _ _
    have hcN : max 0 (min (w i) ((N : ℤ) * (2 * L + 1) - 1)) < (N : ℤ) * (2 * L + 1) := by
      refine max_lt (by linarith) ?_
      have := min_le_right (w i) ((N : ℤ) * (2 * L + 1) - 1)
      linarith
    have hc1 : (j i - 1) * (2 * (L : ℤ) + 1) ≤
        max 0 (min (w i) ((N : ℤ) * (2 * L + 1) - 1)) := by
      refine le_trans (le_min ?_ ?_) (le_max_right _ _) <;> linarith
    have hc2 : max 0 (min (w i) ((N : ℤ) * (2 * L + 1) - 1)) <
        (j i + 2) * (2 * (L : ℤ) + 1) := by
      refine max_lt (by linarith) ?_
      have := min_le_left (w i) ((N : ℤ) * (2 * L + 1) - 1)
      linarith
    have hown : ottEnc_own L N w i =
        max 0 (min (w i) ((N : ℤ) * (2 * L + 1) - 1)) / (2 * (L : ℤ) + 1) := rfl
    rw [hown]
    generalize max 0 (min (w i) ((N : ℤ) * (2 * L + 1) - 1)) = c at hc0 hcN hc1 hc2
    have h1 : j i - 1 ≤ c / (2 * (L : ℤ) + 1) := (Int.le_ediv_iff_mul_le hpos).2 hc1
    have h2 : c / (2 * (L : ℤ) + 1) < j i + 2 := (Int.ediv_lt_iff_lt_mul hpos).2 hc2
    refine ⟨⟨Int.ediv_nonneg hc0 hpos.le, Int.ediv_lt_of_lt_mul hpos hcN⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;>
      linarith
  exact ⟨ottEnc_mem_coarse.2 fun i ↦ (key i).1,
    ottBlock_mem_ball.2 fun i ↦ by exact_mod_cast (key i).2⟩

/-- The block index of a site of `Λ_N` belongs to the coarse lattice. -/
theorem ottEnc_index_mem_coarse {L N : ℕ} {x : Site} (hx : x ∈ ottBox_region L N) :
    ottBox_index L x ∈ ottBox_coarse N := by
  have hpos : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  refine ottEnc_mem_coarse.2 fun i ↦ ?_
  obtain ⟨h1, h2⟩ := ottEnc_mem_region.1 hx i
  exact ⟨Int.ediv_nonneg h1 hpos.le, Int.ediv_lt_of_lt_mul hpos h2⟩

/-- Every site lies within sup-distance `L` of the centre of its coarse block. -/
theorem ottEnc_mem_ball_centre_index (L : ℕ) (x : Site) :
    x ∈ ottBlock_ball (ottBox_centre L (ottBox_index L x)) L := by
  have hpos : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  refine ottBlock_mem_ball.2 fun i ↦ ?_
  have h1 := Int.ediv_mul_le (x i) hpos.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (x i) hpos
  simp only [ottBox_centre, ottBox_index]
  rw [abs_le]
  constructor <;> linarith

/-- Two sites within sup-distance `2 L + 1` have block indices within sup-distance `1`. -/
theorem ottEnc_index_mem_ball {L r : ℕ} (hr : r ≤ 2 * L + 1) {x y : Site}
    (h : y ∈ ottBlock_ball x r) : ottBox_index L y ∈ ottBlock_ball (ottBox_index L x) 1 := by
  have hpos : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  refine ottBlock_mem_ball.2 fun i ↦ ?_
  have hi := abs_le.1 (ottBlock_mem_ball.1 h i)
  have hr' : (r : ℤ) ≤ 2 * L + 1 := by exact_mod_cast hr
  have h1 := Int.ediv_mul_le (x i) hpos.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (x i) hpos
  have h3 : x i / (2 * (L : ℤ) + 1) - 1 ≤ y i / (2 * (L : ℤ) + 1) :=
    (Int.le_ediv_iff_mul_le hpos).2 (by linarith)
  have h4 : y i / (2 * (L : ℤ) + 1) < x i / (2 * (L : ℤ) + 1) + 2 :=
    (Int.ediv_lt_iff_lt_mul hpos).2 (by linarith)
  simp only [ottBox_index]
  rw [abs_le]
  push_cast
  constructor <;> linarith

/-- The centre of the coarse block `j` has block index `j`. -/
theorem ottEnc_index_centre (L : ℕ) (j : Site) : ottBox_index L (ottBox_centre L j) = j := by
  have hpos : (0 : ℤ) < 2 * (L : ℤ) + 1 := by positivity
  funext i
  simp only [ottBox_index, ottBox_centre]
  rw [add_comm, Int.add_mul_ediv_left _ _ hpos.ne',
    Int.ediv_eq_zero_of_lt (by positivity) (by linarith), zero_add]

/-- Two space-time boxes are equal or ∗-adjacent iff their block indices are within sup-distance
`1` and their slab indices differ by at most `1`. -/
theorem ottEnc_eq_or_adj_iff {a b : Site × ℕ} :
    (a = b ∨ ottBox_stGraph.Adj a b) ↔
      b.1 ∈ ottBlock_ball a.1 1 ∧ a.2 ≤ b.2 + 1 ∧ b.2 ≤ a.2 + 1 := by
  rw [ottBlock_mem_ball]
  constructor
  · rintro (rfl | h)
    · exact ⟨fun i ↦ by simp, by omega, by omega⟩
    · exact ⟨fun i ↦ by rw [abs_sub_comm]; exact_mod_cast h.2.1 i, h.2.2.1, h.2.2.2⟩
  · rintro ⟨h1, h2, h3⟩
    by_cases hab : a = b
    · exact Or.inl hab
    · exact Or.inr ⟨hab, fun i ↦ by rw [abs_sub_comm]; exact_mod_cast h1 i, h2, h3⟩

/-- The seeds belong to `Bad(Δ)`. -/
theorem ottEnc_seeds_subset_badOf (M : ℕ) (bad : Finset (Site × ℕ)) (Δ : Finset Site) :
    ottEnc_seeds M Δ ⊆ ottEnc_badOf M bad Δ :=
  Finset.subset_union_left

/-- `Bad(Δ)` absorbs its neighbours in `bad`: a box of `bad` that is ∗-adjacent to a box of
`Bad(Δ)` belongs to `Bad(Δ)`. -/
theorem ottEnc_badOf_closed {M : ℕ} {bad : Finset (Site × ℕ)} {Δ : Finset Site}
    {b c : Site × ℕ} (hb : b ∈ ottEnc_badOf M bad Δ) (hbc : ottBox_stGraph.Adj b c)
    (hc : c ∈ bad) : c ∈ ottEnc_badOf M bad Δ := by
  rcases ottEnc_mem_badOf.1 hb with hs | ⟨b₀, hb₀, hs, hr⟩
  · exact ottEnc_mem_badOf.2 (Or.inr ⟨c, hc, ⟨b, hs, Or.inr hbc⟩, Relation.ReflTransGen.refl⟩)
  · exact ottEnc_mem_badOf.2 (Or.inr ⟨b₀, hb₀, hs, hr.tail ⟨hbc, hc⟩⟩)

/-- **Locality of `Bad(Δ)`.** If every box equal or ∗-adjacent to a box of `Bad(Δ)` (computed
from `bad`) has the same status in `bad` and in `bad'`, then `Bad(Δ)` computed from `bad'` is the
same set. -/
theorem ottEnc_badOf_congr {M : ℕ} {bad bad' : Finset (Site × ℕ)} {Δ : Finset Site}
    (h : ∀ b ∈ ottEnc_badOf M bad Δ, ∀ c, (b = c ∨ ottBox_stGraph.Adj b c) →
      (c ∈ bad ↔ c ∈ bad')) :
    ottEnc_badOf M bad' Δ = ottEnc_badOf M bad Δ := by
  apply Finset.Subset.antisymm
  · intro c hc
    rcases ottEnc_mem_badOf.1 hc with hs | ⟨b₀, hb₀, ⟨s, hs, hsb⟩, hr⟩
    · exact ottEnc_seeds_subset_badOf M bad Δ hs
    · have hsB : s ∈ ottEnc_badOf M bad Δ := ottEnc_seeds_subset_badOf M bad Δ hs
      have hb₀' : b₀ ∈ bad := (h s hsB b₀ hsb).2 hb₀
      have h0 : b₀ ∈ ottEnc_badOf M bad Δ :=
        ottEnc_mem_badOf.2 (Or.inr ⟨b₀, hb₀', ⟨s, hs, hsb⟩, Relation.ReflTransGen.refl⟩)
      clear hc
      induction hr with
      | refl => exact h0
      | tail _ hst ih =>
        exact ottEnc_badOf_closed ih hst.1 ((h _ ih _ (Or.inr hst.1)).2 hst.2)
  · intro c hc
    rcases ottEnc_mem_badOf.1 hc with hs | ⟨b₀, hb₀, ⟨s, hs, hsb⟩, hr⟩
    · exact ottEnc_seeds_subset_badOf M bad' Δ hs
    · have hsB : s ∈ ottEnc_badOf M bad Δ := ottEnc_seeds_subset_badOf M bad Δ hs
      have hb₀' : b₀ ∈ bad' := (h s hsB b₀ hsb).1 hb₀
      refine ottEnc_mem_badOf.2 (Or.inr ⟨b₀, hb₀', ⟨s, hs, hsb⟩, ?_⟩)
      clear hc
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail hr' hst ih =>
        refine ih.tail ⟨hst.1, (h _ ?_ _ (Or.inr hst.1)).1 hst.2⟩
        exact ottEnc_mem_badOf.2 (Or.inr ⟨b₀, hb₀, ⟨s, hs, hsb⟩, hr'⟩)

/-- The cluster only depends on `bad` through `Bad(Δ)`. -/
theorem ottEnc_clusterOf_congr (N : ℕ) {M : ℕ} {bad bad' : Finset (Site × ℕ)} {Δ : Finset Site}
    (h : ottEnc_badOf M bad' Δ = ottEnc_badOf M bad Δ) :
    ottEnc_clusterOf N M bad' Δ = ottEnc_clusterOf N M bad Δ := by
  have hg : ottEnc_giantOf M bad' Δ ↔ ottEnc_giantOf M bad Δ := by
    unfold ottEnc_giantOf
    rw [h]
  by_cases hg' : ottEnc_giantOf M bad Δ
  · simp only [ottEnc_clusterOf, hg', hg.2 hg', ↓reduceIte]
  · have hg'' : ¬ottEnc_giantOf M bad' Δ := fun h' ↦ hg' (hg.1 h')
    simp only [ottEnc_clusterOf, hg', hg'', ↓reduceIte, h]

/-- A cluster different from the whole coarse lattice is not giant. -/
theorem ottEnc_not_giantOf_of_ne {N M : ℕ} {bad : Finset (Site × ℕ)} {Δ : Finset Site}
    (h : ottEnc_clusterOf N M bad Δ ≠ ottBox_coarse N) : ¬ottEnc_giantOf M bad Δ := fun hg ↦
  h (by simp only [ottEnc_clusterOf, hg, ↓reduceIte])

/-- Membership in a non-giant cluster: the blocks of `LL` within sup-distance `2` of the block
of a box of `Bad(Δ)`. -/
theorem ottEnc_mem_clusterOf_of_not_giantOf {N M : ℕ} {bad : Finset (Site × ℕ)}
    {Δ : Finset Site} (hg : ¬ottEnc_giantOf M bad Δ) {j : Site} :
    j ∈ ottEnc_clusterOf N M bad Δ ↔
      j ∈ ottBox_coarse N ∧ ∃ b ∈ ottEnc_badOf M bad Δ, j ∈ ottBlock_ball b.1 2 := by
  simp only [ottEnc_clusterOf, hg, ↓reduceIte, Finset.mem_filter]

end Ising3D
