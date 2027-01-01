import Ising.Shared.Analyticity.BlockDynamics.DynProb
import Ising.Shared.Analyticity.Polymers.PolymerSmall

/-!
# Stage E of the Ott route: the coarse lattice and good space-time boxes (definitions)

* `ottBox_region L N`: the cube `Λ_N = [0, N (2 L + 1))³`, tiled by `N³` blocks of side `2 L + 1`.
* `ottBox_coarse N`: the coarse lattice `LL = [0, N)³` of block indices; `ottBox_centre L j` is
  the centre `v_j = (2 L + 1) j + (L, L, L)` of the block `j`, and `ottBox_index L x` the index of
  the block containing `x`.
* `ottBox_starGraph`: the ∗-adjacency (sup-distance `1`) of `ℤ³`, the graph of the polymer model
  on the coarse lattice (at most `26` neighbours, `ottBox_starGraph_degree_le`).
* Space-time boxes are pairs `(j, k) : Site × ℕ` with `j` a block index and `k ∈ [1, M]` the index
  of the time slab `((k - 1) K, k K]`; `ottBox_boxes N M` is their set and `ottBox_stGraph` their
  ∗-adjacency (at most `80` neighbours).
* `ottBox_good Λ l S L K ν j k`: the box `(j, k)` is good: `k ≥ 3` and the two local chains on
  `R_j = B_{2L}(v_j) ∩ Λ` started at time `(k - 2) K` from all plus and all minus agree on the
  core `B_{⌊3L/2⌋}(v_j) ∩ Λ` at every time of the slab `((k - 1) K, k K]`.
-/

namespace Ising3D

/-- The cube `Λ_N = [0, N (2 L + 1))³`. -/
def ottBox_region (L N : ℕ) : Finset Site :=
  box ![N * (2 * L + 1), N * (2 * L + 1), N * (2 * L + 1)]

/-- The coarse lattice `LL = [0, N)³` of block indices. -/
def ottBox_coarse (N : ℕ) : Finset Site := box ![N, N, N]

/-- The centre `v_j = (2 L + 1) j + (L, L, L)` of the coarse block `j`. -/
def ottBox_centre (L : ℕ) (j : Site) : Site := fun i ↦ (2 * (L : ℤ) + 1) * j i + L

/-- The index of the coarse block containing the site `x` (coordinatewise floor division by
`2 L + 1`). -/
def ottBox_index (L : ℕ) (x : Site) : Site := fun i ↦ x i / (2 * (L : ℤ) + 1)

/-- The ∗-adjacency of `ℤ³`: distinct sites at sup-distance `1`. -/
def ottBox_starGraph : SimpleGraph Site where
  Adj x y := x ≠ y ∧ ∀ i, |x i - y i| ≤ 1
  symm := ⟨fun x y h ↦ ⟨h.1.symm, fun i ↦ by rw [abs_sub_comm]; exact h.2 i⟩⟩
  loopless := ⟨fun x h ↦ h.1 rfl⟩

instance ottBox_starGraphDecidable : DecidableRel ottBox_starGraph.Adj := fun x y ↦ by
  unfold ottBox_starGraph
  infer_instance

/-- The space-time boxes `(j, k)`, `j ∈ LL`, `1 ≤ k ≤ M`. -/
def ottBox_boxes (N M : ℕ) : Finset (Site × ℕ) := ottBox_coarse N ×ˢ Finset.Icc 1 M

/-- The ∗-adjacency of space-time boxes: distinct boxes whose block indices are at sup-distance at
most `1` and whose slab indices differ by at most `1`. -/
def ottBox_stGraph : SimpleGraph (Site × ℕ) where
  Adj a b := a ≠ b ∧ (∀ i, |a.1 i - b.1 i| ≤ 1) ∧ a.2 ≤ b.2 + 1 ∧ b.2 ≤ a.2 + 1
  symm := ⟨fun a b h ↦ ⟨h.1.symm, fun i ↦ by rw [abs_sub_comm]; exact h.2.1 i, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun a h ↦ h.1 rfl⟩

instance ottBox_stGraphDecidable : DecidableRel ottBox_stGraph.Adj := fun a b ↦ by
  unfold ottBox_stGraph
  infer_instance

/-- The domain `R_j = B_{2L}(v_j) ∩ Λ` of the local chains of the block `j`. -/
def ottBox_dom (Λ : Finset Site) (L : ℕ) (j : Site) : Finset Site :=
  Λ ∩ ottBlock_ball (ottBox_centre L j) (2 * L)

/-- The core `B_{⌊3L/2⌋}(v_j) ∩ Λ` of the block `j`. -/
def ottBox_core (Λ : Finset Site) (L : ℕ) (j : Site) : Finset Site :=
  Λ ∩ ottBlock_ball (ottBox_centre L j) (3 * L / 2)

/-- The space-time box `(j, k)` is good for the noise `ν`: `k ≥ 3`, and the local chains on `R_j`
started at time `(k - 2) K` from all plus and from all minus agree on the core of `j` at every
time `t ∈ ((k - 1) K, k K]`. Boxes with `k ≤ 2` are bad by definition. -/
def ottBox_good (Λ : Finset Site) (l S L K : ℕ) (ν : OttNoise) (j : Site) (k : ℕ) : Prop :=
  3 ≤ k ∧ ∀ t ∈ Finset.Ioc ((k - 1) * K) (k * K), ∀ x ∈ ottBox_core Λ L j,
    (x ∈ ottDyn_plus Λ (ottBox_dom Λ L j) l S ν ((k - 2) * K) t ↔
      x ∈ ottDyn_minus Λ (ottBox_dom Λ L j) l S ν ((k - 2) * K) t)

instance ottBox_goodDecidable (Λ : Finset Site) (l S L K : ℕ) (ν : OttNoise) (j : Site) (k : ℕ) :
    Decidable (ottBox_good Λ l S L K ν j k) := by
  unfold ottBox_good
  infer_instance

/-- Every site has at most `26` ∗-neighbours in any finite region. -/
theorem ottBox_starGraph_degree_le (Λ : Finset Site) (v : Site) :
    (Λ.filter (ottBox_starGraph.Adj v)).card ≤ 26 := by
  have hsub : Λ.filter (ottBox_starGraph.Adj v) ⊆ (ottBlock_ball v 1).erase v := by
    intro y hy
    obtain ⟨-, hne, hy⟩ := Finset.mem_filter.1 hy
    refine Finset.mem_erase.2 ⟨hne.symm, ottBlock_mem_ball.2 fun i ↦ ?_⟩
    rw [abs_sub_comm]
    exact_mod_cast hy i
  calc (Λ.filter (ottBox_starGraph.Adj v)).card ≤ ((ottBlock_ball v 1).erase v).card :=
        Finset.card_le_card hsub
    _ = 26 := by
        rw [Finset.card_erase_of_mem (ottBlock_self_mem_ball v 1), ottBlock_card_ball]
        norm_num

/-- The domain of a block lies in `Λ`. -/
theorem ottBox_dom_subset (Λ : Finset Site) (L : ℕ) (j : Site) : ottBox_dom Λ L j ⊆ Λ :=
  Finset.inter_subset_left

/-- The core of a block lies in its domain. -/
theorem ottBox_core_subset_dom (Λ : Finset Site) (L : ℕ) (j : Site) :
    ottBox_core Λ L j ⊆ ottBox_dom Λ L j :=
  Finset.inter_subset_inter_left (ottBlock_ball_mono _ (by omega))

end Ising3D
