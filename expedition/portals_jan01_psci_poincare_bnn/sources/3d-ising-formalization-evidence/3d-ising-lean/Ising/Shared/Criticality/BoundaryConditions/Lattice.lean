import Ising.Shared.Criticality.BoundaryConditions.Definitions
import Ising.Shared.Criticality.BubbleDivergence.LatticeDefs
import Ising.Shared.Criticality.Susceptibility.MeanField

/-!
# FV-ADCS, lattice layer: the ghost graph, the plus state, the pair average

Let `Λ ⊆ ℤ³` be finite and `g ∉ Λ` a **ghost** site (any site outside `Λ`; no `Option` type
is needed).

* `adcsNExt Λ x` is the number of the six nearest neighbours of `x` outside `Λ`;
  `adcsBdry Λ = {x ∈ Λ | 0 < adcsNExt Λ x}` is the inner boundary.
* The **ghost graph** has vertex set `insert g Λ` and bond set
  `adcsEdges Λ g = latticeEdges Λ ∪ {s(x, g) | x ∈ adcsBdry Λ}`, with the coupling
  `adcsCoupling β Λ g`: `β` on the bonds that do not contain `g` and `β · adcsNExt Λ x` on
  `s(x, g)`.
* `adcsPlus β Λ g A = graphGibbs (insert g Λ) (adcsEdges Λ g) (adcsCoupling β Λ g) A`; the
  **plus state** of `Λ` is `⟨σ_A⟩⁺_Λ = adcsPlus β Λ g (σ_A σ_g^{|A|})`: summing out the ghost
  spin gives the nearest-neighbour model on `Λ` in the boundary field
  `adcsPlusField β Λ x = β · adcsNExt Λ x`, that is, all spins outside `Λ` frozen to `+`
  (`AdcsPlus.adcsPlus_eq_siteField_mag`).
* For the box `cube M`: the ghost `adcsGhost M = (M+1, M+1, M+1)`, `adcsBoxEdges M`,
  `adcsBoxJ β M`, the trace law `adcsBoxProb β M` of the pair (sourceless current on
  `latticeEdges (cube M)`, sourceless current on `adcsBoxEdges M`), and the
  **plus magnetization** `adcsPlusMag β M = ⟨σ_0 σ_g⟩` of the ghost graph of `cube M`.
* `adcsPairAvg β n = |cube n|⁻² Σ_{u, v ∈ cube n} twoPoint β (v - u)`, the average of the
  infinite-volume free two-point function over the pairs of sites of `cube n`.
* `adcsCore n a = cube n + (2n+1) a`, the disjoint translates of `cube n`; `adcsTol β n`, the
  insertion-tolerance constant of a core; `adcsL1 d`, `adcsSup d`, the norms of `d ∈ ℤ³`.

Proved here: the structural facts (S1)–(S4) of the referee's report on the ghost graph.
-/

open Finset

namespace Ising3D

/-! ### Definitions -/

/-- The number of nearest neighbours of `x` outside `Λ`. -/
def adcsNExt (Λ : Finset Site) (x : Site) : ℕ := (bubbleNbrs x \ Λ).card

/-- The inner boundary of `Λ`: the sites of `Λ` with a nearest neighbour outside `Λ`. -/
def adcsBdry (Λ : Finset Site) : Finset Site := Λ.filter fun x ↦ 0 < adcsNExt Λ x

/-- The ghost bonds `s(x, g)`, `x` in the inner boundary of `Λ`. -/
def adcsGhostEdges (Λ : Finset Site) (g : Site) : Finset (Sym2 Site) :=
  (adcsBdry Λ).image fun x ↦ s(x, g)

/-- The bonds of the ghost graph of `Λ`: the lattice bonds of `Λ` and the ghost bonds. -/
def adcsEdges (Λ : Finset Site) (g : Site) : Finset (Sym2 Site) :=
  latticeEdges Λ ∪ adcsGhostEdges Λ g

/-- The coupling of the ghost graph: `β · adcsNExt Λ x` on the bond `s(x, g)` and `β` on the
bonds that do not contain the ghost `g`. -/
def adcsCoupling (β : ℝ) (Λ : Finset Site) (g : Site) : Sym2 Site → ℝ :=
  Sym2.lift ⟨fun x y ↦ if x = g then β * adcsNExt Λ y else if y = g then β * adcsNExt Λ x else β,
    fun x y ↦ by
      by_cases hx : x = g <;> by_cases hy : y = g <;> simp [hx, hy]⟩

/-- The boundary field `β · adcsNExt Λ x` of the plus boundary condition on `Λ`. -/
def adcsPlusField (β : ℝ) (Λ : Finset Site) : Site → ℝ := fun x ↦ β * adcsNExt Λ x

/-- The Ising expectation on the ghost graph of `Λ`. -/
noncomputable def adcsPlus (β : ℝ) (Λ : Finset Site) (g : Site) (A : Finset Site → ℝ) : ℝ :=
  graphGibbs (insert g Λ) (adcsEdges Λ g) (adcsCoupling β Λ g) A

/-- The ghost site of the box `cube M`: the site `(M+1, M+1, M+1)`. -/
def adcsGhost (M : ℕ) : Site := fun _ ↦ (M : ℤ) + 1

/-- The bonds of the ghost graph of the box `cube M`. -/
def adcsBoxEdges (M : ℕ) : Finset (Sym2 Site) := adcsEdges (cube M) (adcsGhost M)

/-- The coupling of the ghost graph of the box `cube M`. -/
def adcsBoxJ (β : ℝ) (M : ℕ) : Sym2 Site → ℝ := adcsCoupling β (cube M) (adcsGhost M)

/-- The trace law `μ` of the box `cube M`: the law of the trace of `n₁ + n₂`, with `n₁` a
sourceless current on the lattice bonds of the box and `n₂` a sourceless current on the ghost
graph. -/
noncomputable def adcsBoxProb (β : ℝ) (M : ℕ) (Q : Finset (Sym2 Site) → Prop) : ℝ :=
  adcsProb (latticeEdges (cube M)) (adcsBoxEdges M) (adcsBoxJ β M) Q

/-- **The plus-boundary magnetization** `⟨σ_0⟩⁺` at the origin of the box `cube M`: the
correlation `⟨σ_0 σ_g⟩` of the origin with the ghost in the ghost graph of `cube M`. -/
noncomputable def adcsPlusMag (β : ℝ) (M : ℕ) : ℝ :=
  adcsPlus β (cube M) (adcsGhost M) fun S ↦ spin S 0 * spin S (adcsGhost M)

/-- **The pair average** `ε_n = |cube n|⁻² Σ_{u, v ∈ cube n} twoPoint β (v - u)` of the
infinite-volume free two-point function over the ordered pairs of sites of `cube n` (the
diagonal `u = v` is included). -/
noncomputable def adcsPairAvg (β : ℝ) (n : ℕ) : ℝ :=
  (∑ u ∈ cube n, ∑ v ∈ cube n, twoPoint β (v - u)) / ((cube n).card : ℝ) ^ 2

/-- The core `cube n + (2n+1) a`: the translates over `a ∈ ℤ³` tile `ℤ³`. -/
def adcsCore (n : ℕ) (a : Site) : Finset Site :=
  (cube n).image fun c ↦ c + (2 * (n : ℤ) + 1) • a

/-- The insertion-tolerance constant `(min(1, β²/2)/2)^{3 (2n+1)³}` of a core of side `2n+1`
(a core has at most `3 (2n+1)³` lattice bonds). -/
noncomputable def adcsTol (β : ℝ) (n : ℕ) : ℝ := (min 1 (β ^ 2 / 2) / 2) ^ (3 * (2 * n + 1) ^ 3)

/-- The `ℓ¹` norm of a lattice vector. -/
def adcsL1 (d : Site) : ℕ := ∑ i, (d i).natAbs

/-- The `ℓ^∞` norm of a lattice vector. -/
def adcsSup (d : Site) : ℕ := Finset.univ.sup fun i ↦ (d i).natAbs

/-! ### The ghost graph: structural facts -/

/-- (S1) The lattice bonds are bonds of the ghost graph. -/
theorem adcsEdges_latticeEdges_subset (Λ : Finset Site) (g : Site) :
    latticeEdges Λ ⊆ adcsEdges Λ g :=
  Finset.subset_union_left

/-- Membership in the inner boundary. -/
theorem adcsBdry_mem_iff {Λ : Finset Site} {x : Site} :
    x ∈ adcsBdry Λ ↔ x ∈ Λ ∧ 0 < adcsNExt Λ x := by
  simp only [adcsBdry, Finset.mem_filter]

/-- The inner boundary is a subset of the region. -/
theorem adcsBdry_subset (Λ : Finset Site) : adcsBdry Λ ⊆ Λ := Finset.filter_subset _ _

/-- Membership in the set of ghost bonds. -/
theorem adcsGhostEdges_mem_iff {Λ : Finset Site} {g : Site} {e : Sym2 Site} :
    e ∈ adcsGhostEdges Λ g ↔ ∃ x ∈ adcsBdry Λ, s(x, g) = e := by
  simp only [adcsGhostEdges, Finset.mem_image]

/-- (S1) The bonds of the ghost graph are non-diagonal and have both ends in `insert g Λ`. -/
theorem adcsEdges_valid {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) :
    ∀ e ∈ adcsEdges Λ g, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ insert g Λ := by
  intro e he
  rcases Finset.mem_union.1 he with he | he
  · exact ⟨(latticeEdges_valid Λ e he).1,
      fun v hv ↦ Finset.mem_insert_of_mem ((latticeEdges_valid Λ e he).2 v hv)⟩
  · obtain ⟨x, hx, rfl⟩ := adcsGhostEdges_mem_iff.1 he
    have hxΛ : x ∈ Λ := adcsBdry_subset Λ hx
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [Sym2.mk_isDiag_iff]
      rintro rfl
      exact hg hxΛ
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Finset.mem_insert_of_mem hxΛ
      · exact Finset.mem_insert_self _ _

/-- (S2) Every bond of the ghost graph that is not a lattice bond contains the ghost. -/
theorem adcs_ghost_mem_of_notMem {Λ : Finset Site} {g : Site} {e : Sym2 Site}
    (he : e ∈ adcsEdges Λ g) (hn : e ∉ latticeEdges Λ) : g ∈ e := by
  rcases Finset.mem_union.1 he with he | he
  · exact absurd he hn
  · obtain ⟨x, -, rfl⟩ := adcsGhostEdges_mem_iff.1 he
    exact Sym2.mem_mk_right x g

/-- (S3) A bond `s(x, g)` of the ghost graph has `x` in the inner boundary. -/
theorem adcs_mem_bdry_of_mk_mem {Λ : Finset Site} {g : Site} (hg : g ∉ Λ) {x : Site}
    (h : s(x, g) ∈ adcsEdges Λ g) : x ∈ adcsBdry Λ := by
  rcases Finset.mem_union.1 h with h | h
  · exact absurd ((latticeEdges_valid Λ _ h).2 g (Sym2.mem_mk_right x g)) hg
  · obtain ⟨x', hx', he⟩ := adcsGhostEdges_mem_iff.1 h
    rcases Sym2.eq_iff.1 he with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact h1 ▸ hx'
    · exact absurd (h1 ▸ adcsBdry_subset Λ hx') hg

/-- (S3) The ghost bonds are exactly the bonds `s(x, g)` with `x` in the inner boundary. -/
theorem adcsEdges_mk_ghost_mem {Λ : Finset Site} {g : Site} {x : Site} (hx : x ∈ adcsBdry Λ) :
    s(x, g) ∈ adcsEdges Λ g :=
  Finset.mem_union_right _ (adcsGhostEdges_mem_iff.2 ⟨x, hx, rfl⟩)

/-- The coupling of the ghost graph on a pair of sites. -/
theorem adcsCoupling_mk (β : ℝ) (Λ : Finset Site) (g x y : Site) :
    adcsCoupling β Λ g s(x, y) =
      if x = g then β * adcsNExt Λ y else if y = g then β * adcsNExt Λ x else β :=
  rfl

/-- The coupling of a ghost bond `s(x, g)` is `β · adcsNExt Λ x`. -/
theorem adcsCoupling_mk_ghost (β : ℝ) (Λ : Finset Site) {g x : Site} (hx : x ≠ g) :
    adcsCoupling β Λ g s(x, g) = β * adcsNExt Λ x := by
  simp [adcsCoupling_mk, hx]

/-- The coupling of a bond that does not contain the ghost is `β`. -/
theorem adcsCoupling_of_notMem (β : ℝ) (Λ : Finset Site) {g : Site} {e : Sym2 Site}
    (h : g ∉ e) : adcsCoupling β Λ g e = β := by
  induction e using Sym2.ind with
  | h x y =>
    have hx : x ≠ g := fun h' ↦ h (h' ▸ Sym2.mem_mk_left x y)
    have hy : y ≠ g := fun h' ↦ h (h' ▸ Sym2.mem_mk_right x y)
    simp [adcsCoupling_mk, hx, hy]

/-- The coupling of a lattice bond of `Λ` is `β`. -/
theorem adcsCoupling_of_mem_latticeEdges (β : ℝ) {Λ : Finset Site} {g : Site} (hg : g ∉ Λ)
    {e : Sym2 Site} (he : e ∈ latticeEdges Λ) : adcsCoupling β Λ g e = β :=
  adcsCoupling_of_notMem β Λ fun h ↦ hg ((latticeEdges_valid Λ e he).2 g h)

/-- (S4) The coupling of the ghost graph is nonnegative for `β ≥ 0`. -/
theorem adcsCoupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset Site) (g : Site) (e : Sym2 Site) :
    0 ≤ adcsCoupling β Λ g e := by
  induction e using Sym2.ind with
  | h x y =>
    rw [adcsCoupling_mk]
    split_ifs
    · exact mul_nonneg hβ (Nat.cast_nonneg _)
    · exact mul_nonneg hβ (Nat.cast_nonneg _)
    · exact hβ

/-- The ghost of the box `cube M` lies outside the box. -/
theorem adcsGhost_notMem_cube (M : ℕ) : adcsGhost M ∉ cube M := by
  rw [mem_cube_iff_abs_le]
  intro h
  have h0 := h 0
  rw [adcsGhost, abs_le] at h0
  linarith [h0.2]

/-- The lattice bonds of the box are bonds of its ghost graph. -/
theorem adcsBoxEdges_latticeEdges_subset (M : ℕ) : latticeEdges (cube M) ⊆ adcsBoxEdges M :=
  adcsEdges_latticeEdges_subset _ _

/-- The bonds of the ghost graph of the box are non-diagonal. -/
theorem adcsBoxEdges_not_isDiag (M : ℕ) : ∀ e ∈ adcsBoxEdges M, ¬ e.IsDiag :=
  fun e he ↦ (adcsEdges_valid (adcsGhost_notMem_cube M) e he).1

/-- The coupling of the ghost graph of the box is nonnegative on its bonds. -/
theorem adcsBoxJ_nonneg {β : ℝ} (hβ : 0 ≤ β) (M : ℕ) : ∀ e ∈ adcsBoxEdges M, 0 ≤ adcsBoxJ β M e :=
  fun e _ ↦ adcsCoupling_nonneg hβ _ _ e

/-- The coupling of the ghost graph of the box is `β` on the lattice bonds. -/
theorem adcsBoxJ_of_mem_latticeEdges (β : ℝ) (M : ℕ) {e : Sym2 Site}
    (he : e ∈ latticeEdges (cube M)) : adcsBoxJ β M e = β :=
  adcsCoupling_of_mem_latticeEdges β (adcsGhost_notMem_cube M) he

/-! ### The pair average and the tolerance constant -/

/-- The pair average is nonnegative. -/
theorem adcsPairAvg_nonneg {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) : 0 ≤ adcsPairAvg β n :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ twoPoint_nonneg β hβ _)
    (sq_nonneg _)

/-- The tolerance constant is positive for `β > 0`. -/
theorem adcsTol_pos {β : ℝ} (hβ : 0 < β) (n : ℕ) : 0 < adcsTol β n := by
  have h : 0 < min 1 (β ^ 2 / 2) / 2 := by positivity
  exact pow_pos h _

end Ising3D
