import Ising.Shared.Analyticity.BlockDynamics.BoxDefs

/-!
# Stage F of the Ott route: the dependency encoding (definitions)

For a set `Δ` of coarse blocks read at the final time `T = M K`:

* `ottEnc_seeds M Δ = Δ × {M}`: the seeds;
* `ottEnc_badOf M bad Δ`: `Bad(Δ)`, the seeds together with all ∗-connected components of the set
  `bad` of non-good boxes that contain a box equal or ∗-adjacent to a seed (computed by
  `|bad|` rounds of `ottEnc_grow`);
* `ottEnc_giantOf M bad Δ`: `Bad(Δ)` contains a box with slab index `k ≤ 2`;
* `ottEnc_clusterOf N M bad Δ`: the cluster `C_Δ`: the whole coarse lattice `LL` in the giant
  case, and otherwise the spatial projection of the `2`-neighbourhood of `Bad(Δ)`.

These are functions of an arbitrary finite set `bad` of boxes; for the dynamics,
`ottEnc_notGood l S L K N M ν` is the set of non-good boxes of the noise `ν` and
`ottEnc_cluster l S L K N M ν Δ` the resulting cluster. On the sample space
`ottEnc_sample l S L K N M` (the probability space of the dynamics on `Λ_N` up to time `M K`,
with coin parameter `ottConst_q l`), `ottEnc_final` is the final configuration `s_T` and
`ottEnc_clusterAt` the cluster.

Coordinates: `ottEnc_own L N w` is the coarse block owning the centre `w` (the block of the
nearest point of `Λ_N`), `ottEnc_agree L N D ν ν'` says that two noises have the same coins and
codes at all centres owned by `D` (nothing is required of the initial configurations), and
`ottEnc_coords l S T L N D` is the corresponding set `I(D)` of coordinates of the sample space.
`ottEnc_plusRegion L N Δ` is `Δ⁺`, the union of the blocks of `Δ` enlarged by `1`.
-/

namespace Ising3D

/-- The coarse block owning the centre `w`: the block of the point of `Λ_N` nearest to `w`
(coordinatewise clamp to `[0, N (2 L + 1) - 1]`, then floor division by `2 L + 1`). -/
def ottEnc_own (L N : ℕ) (w : Site) : Site := fun i ↦
  max 0 (min (w i) ((N : ℤ) * (2 * L + 1) - 1)) / (2 * (L : ℤ) + 1)

/-- Two noises agree on the coordinates owned by `D`: same coins and same codes at every centre
`w` with `ottEnc_own L N w ∈ D`, at all times. The initial configurations are unconstrained. -/
def ottEnc_agree (L N : ℕ) (D : Finset Site) (ν ν' : OttNoise) : Prop :=
  ∀ (t : ℕ) (w : Site), ottEnc_own L N w ∈ D →
    ν.coin t w = ν'.coin t w ∧ ∀ (s : ℕ) (x : Site), ν.code t w s x = ν'.code t w s x

/-- The block centre of a coordinate of the sample space (`none` for the initial
configuration). -/
def ottEnc_centreOf (Λ : Finset Site) (l S T : ℕ) : ottProb_idx Λ l S T → Option Site
  | Sum.inl _ => none
  | Sum.inr (Sum.inl c) => some c.2.1
  | Sum.inr (Sum.inr c) => some c.2.1.1

open Classical in
/-- The set `I(D)` of the coordinates of the sample space of the dynamics on `Λ_N` owned by `D`:
the coins and codes whose centre `w` satisfies `ottEnc_own L N w ∈ D`. -/
noncomputable def ottEnc_coords (l S T L N : ℕ) (D : Finset Site) :
    Finset (ottProb_idx (ottBox_region L N) l S T) :=
  Finset.univ.filter fun i ↦
    ∃ w, ottEnc_centreOf (ottBox_region L N) l S T i = some w ∧ ottEnc_own L N w ∈ D

/-- Membership in `I(D)`. -/
theorem ottEnc_mem_coords {l S T L N : ℕ} {D : Finset Site}
    {i : ottProb_idx (ottBox_region L N) l S T} :
    i ∈ ottEnc_coords l S T L N D ↔
      ∃ w, ottEnc_centreOf (ottBox_region L N) l S T i = some w ∧ ottEnc_own L N w ∈ D := by
  simp only [ottEnc_coords, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The seeds `Δ × {M}`: the boxes of the blocks of `Δ` in the last slab. -/
def ottEnc_seeds (M : ℕ) (Δ : Finset Site) : Finset (Site × ℕ) := Δ ×ˢ {M}

/-- One round of growth: add to `A` the boxes of `bad` that are ∗-adjacent to a box of `A`. -/
def ottEnc_grow (bad A : Finset (Site × ℕ)) : Finset (Site × ℕ) :=
  A ∪ bad.filter fun b ↦ ∃ a ∈ A, ottBox_stGraph.Adj a b

/-- `Bad(Δ)` for a set `bad` of non-good boxes: the seeds, together with every box of `bad` joined
by a ∗-path inside `bad` to a box of `bad` that is a seed or ∗-adjacent to a seed. -/
def ottEnc_badOf (M : ℕ) (bad : Finset (Site × ℕ)) (Δ : Finset Site) : Finset (Site × ℕ) :=
  ottEnc_seeds M Δ ∪ (ottEnc_grow bad)^[bad.card]
    (bad.filter fun b ↦ ∃ s ∈ ottEnc_seeds M Δ, s = b ∨ ottBox_stGraph.Adj s b)

/-- The giant event: `Bad(Δ)` reaches the slabs `k ≤ 2`. -/
def ottEnc_giantOf (M : ℕ) (bad : Finset (Site × ℕ)) (Δ : Finset Site) : Prop :=
  ∃ b ∈ ottEnc_badOf M bad Δ, b.2 ≤ 2

instance ottEnc_giantOfDecidable (M : ℕ) (bad : Finset (Site × ℕ)) (Δ : Finset Site) :
    Decidable (ottEnc_giantOf M bad Δ) := by
  unfold ottEnc_giantOf
  infer_instance

/-- The cluster `C_Δ` for a set `bad` of non-good boxes: the whole coarse lattice in the giant
case, and otherwise the block indices within sup-distance `2` of the block of a box of
`Bad(Δ)` (the spatial projection of the `2`-neighbourhood of `Bad(Δ)`). -/
def ottEnc_clusterOf (N M : ℕ) (bad : Finset (Site × ℕ)) (Δ : Finset Site) : Finset Site :=
  if ottEnc_giantOf M bad Δ then ottBox_coarse N
  else (ottBox_coarse N).filter fun j ↦ ∃ b ∈ ottEnc_badOf M bad Δ, j ∈ ottBlock_ball b.1 2

/-- The set of non-good space-time boxes of the dynamics on `Λ_N` driven by the noise `ν`. -/
def ottEnc_notGood (l S L K N M : ℕ) (ν : OttNoise) : Finset (Site × ℕ) :=
  (ottBox_boxes N M).filter fun b ↦ ¬ottBox_good (ottBox_region L N) l S L K ν b.1 b.2

/-- The cluster `C_Δ` of the dynamics on `Λ_N` driven by the noise `ν`. -/
def ottEnc_cluster (l S L K N M : ℕ) (ν : OttNoise) (Δ : Finset Site) : Finset Site :=
  ottEnc_clusterOf N M (ottEnc_notGood l S L K N M ν) Δ

/-- `Δ⁺`: the sites of `Λ_N` within sup-distance `L + 1` of the centre of a block of `Δ`. -/
def ottEnc_plusRegion (L N : ℕ) (Δ : Finset Site) : Finset Site :=
  (ottBox_region L N).filter fun x ↦ ∃ j ∈ Δ, x ∈ ottBlock_ball (ottBox_centre L j) (L + 1)

/-- The sample space of the dynamics on `Λ_N` up to the final time `T = M K`. -/
abbrev ottEnc_sample (l S L K N M : ℕ) : Type :=
  ottProb_space (ottBox_region L N) l S (M * K)

/-- The final configuration `s_T`, `T = M K`, of the global chain on `Λ_N`, as a random
variable. -/
def ottEnc_final (l S L K N M : ℕ) (ω : ottEnc_sample l S L K N M) : Finset Site :=
  ottDyn_global (ottBox_region L N) l S (ottProb_noise (ottBox_region L N) l S (M * K) ω) (M * K)

/-- The cluster `C_Δ` as a random variable. -/
def ottEnc_clusterAt (l S L K N M : ℕ) (ω : ottEnc_sample l S L K N M) (Δ : Finset Site) :
    Finset Site :=
  ottEnc_cluster l S L K N M (ottProb_noise (ottBox_region L N) l S (M * K) ω) Δ

end Ising3D
