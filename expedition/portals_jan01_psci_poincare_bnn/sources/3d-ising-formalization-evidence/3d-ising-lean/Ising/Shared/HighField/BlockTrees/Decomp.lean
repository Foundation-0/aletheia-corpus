import Ising.Shared.HighField.BlockTrees.DecompDom

/-!
# The block-tree identity: the block of the root and its pendants (stage K3, step B, pointwise)

A connected graph on the labels `ι` whose root `r` is not a cut vertex decomposes uniquely into
the block containing the root, with vertex set `M ∪ {r}` (`M` = the labels `v ≠ r` that are not
separated from `r` by any single other vertex), and, for every `v ∈ M`, a connected graph on the
set `a⁻¹(v)` of the labels attached at `v` (the labels all of whose paths to the root pass
through `v`, together with `v`).  The attachment map `a : ι → ι` is a retraction onto `M` away
from the root.  Edge sets are disjoint unions, so edge products multiply:
`nc_r(ι) = Σ_{M ≠ ∅, r ∉ M} block(M ∪ {r}) · Σ_a Π_{v ∈ M} conn(a⁻¹(v))`
(`blockEq_bt_nc_expansion`).

The proof: for a fixed pair `(M, a)` the right-hand summand is the sum over the edge sets
decomposing along `(M, a)` (`blockEq_btdec_fibre_sum` in `BlockEqBtDecompSum.lean`); an edge
set decomposes along exactly one pair if it is connected with the root not a cut vertex
(`blockEq_btdec_exists` in `BlockEqBtDecompDom.lean`, `blockEq_btdec_dec_unique`), and along
no pair otherwise (`blockEq_btdec_dec_ncOn`); this is `blockEq_btdec_sum_dec`.
-/

namespace Ising3D

noncomputable section

open Classical

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Counting the decompositions.** For an edge set `E` inside the pairs of the label type,
the sum of a constant `c` over the index pairs `(M, a)` along which `E` decomposes is `c` when
`E` is connected with the root not a cut vertex, and `0` otherwise. -/
theorem blockEq_btdec_sum_dec (r : ι) {E : Finset (Sym2 ι)}
    (hE : E ⊆ blockEq_expf_pairs Finset.univ) (c : ℝ) :
    ∑ M : Finset ι with r ∉ M ∧ M.Nonempty,
        ∑ a : ι → ι with (a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M),
          (if blockEq_btdec_dec r M a E then c else 0) =
      if blockEq_bt_ncOn r Finset.univ E then c else 0 := by
  by_cases hnc : blockEq_bt_ncOn r Finset.univ E
  · obtain ⟨M₀, a₀, hr₀, hne₀, ha₀, hdec₀⟩ := blockEq_btdec_exists hE hnc
    rw [Finset.sum_eq_single M₀, Finset.sum_eq_single a₀]
    · simp only [hdec₀, hnc, ↓reduceIte]
    · intro a ha hne
      have ha' := (Finset.mem_filter.mp ha).2
      by_cases hdec : blockEq_btdec_dec r M₀ a E
      · exact absurd (blockEq_btdec_dec_unique hr₀ hr₀ ha' ha₀ hdec hdec₀).2 hne
      · simp only [hdec, ↓reduceIte]
    · intro h
      exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha₀⟩)).elim
    · intro M hM hne
      have hM' := (Finset.mem_filter.mp hM).2
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha' := (Finset.mem_filter.mp ha).2
      by_cases hdec : blockEq_btdec_dec r M a E
      · exact absurd (blockEq_btdec_dec_unique hM'.1 hr₀ ha' ha₀ hdec hdec₀).1 hne
      · simp only [hdec, ↓reduceIte]
    · intro h
      exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀, hne₀⟩)).elim
  · simp only [hnc, ↓reduceIte]
    refine Finset.sum_eq_zero fun M hM ↦ Finset.sum_eq_zero fun a ha ↦ ?_
    have hM' := (Finset.mem_filter.mp hM).2
    have ha' := (Finset.mem_filter.mp ha).2
    by_cases hdec : blockEq_btdec_dec r M a E
    · exact absurd (blockEq_btdec_dec_ncOn hM'.1 hM'.2 ha' hdec) hnc
    · simp only [hdec, ↓reduceIte]

/-- **Step B, pointwise.** For edge weights `t` and a root `r`:
`nc_r(ι) = Σ_{M ≠ ∅, r ∉ M} block(M ∪ {r}) · Σ_a Π_{v ∈ M} conn(a⁻¹(v))`, the inner sum over
the maps `a : ι → ι` with `a r = r`, `a v = v` for `v ∈ M` and `a i ∈ M` for `i ≠ r`. -/
theorem blockEq_bt_nc_expansion (t : Sym2 ι → ℝ) (r : ι) :
    blockEq_bt_ncSum t r Finset.univ =
      ∑ M : Finset ι with r ∉ M ∧ M.Nonempty,
        blockEq_bt_blockSum t (insert r M) *
          ∑ a : ι → ι with (a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M),
            ∏ v ∈ M, blockEq_bt_connSum t (Finset.univ.filter fun i ↦ a i = v) := by
  have h1 : ∀ M ∈ (Finset.univ.filter fun M : Finset ι ↦ r ∉ M ∧ M.Nonempty),
      blockEq_bt_blockSum t (insert r M) *
          ∑ a : ι → ι with (a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M),
            ∏ v ∈ M, blockEq_bt_connSum t (Finset.univ.filter fun i ↦ a i = v) =
        ∑ E ∈ (blockEq_expf_pairs (Finset.univ : Finset ι)).powerset,
          ∑ a : ι → ι with (a r = r ∧ (∀ v ∈ M, a v = v) ∧ ∀ i, i ≠ r → a i ∈ M),
            (if blockEq_btdec_dec r M a E then ∏ e ∈ E, t e else 0) := by
    intro M _
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [← blockEq_btdec_fibre_sum t (Finset.mem_filter.mp ha).2, Finset.sum_filter]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, blockEq_bt_ncSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  exact (blockEq_btdec_sum_dec r (Finset.mem_powerset.mp hE) _).symm

end Main

end

end Ising3D
