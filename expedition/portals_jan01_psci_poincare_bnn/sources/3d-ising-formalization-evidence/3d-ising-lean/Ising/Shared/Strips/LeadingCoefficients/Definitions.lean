import Ising.Shared.Strips.PathIdentity.Definitions
import Ising.Shared.Anisotropic.Poles.TreeAmp

/-!
# Hop histories in the plane: definitions for the leading coefficient of the slices

The plane `x 0 = 0` of `Site = Fin 3 → ℤ` is identified with `ℤ × ℤ` by `hopLead_lift`,
`p ↦ ![0, p.1, p.2]`: bonds of direction `1` are horizontal (`east`/`west`), bonds of
direction `2` vertical (`north`/`south`). States of the hop model are finite sets
`A : Finset (ℤ × ℤ)`; the set of sites of the plane with these coordinates is
`A.map hopLead_lift`.

* `hopLead_trees A`: the all-odd spanning trees of `A.map hopLead_lift`;
  `hopLead_treePoly z A = Σ_J a_J(z) t^{n₂(J)}`, the tree amplitudes graded by the number of
  vertical bonds.
* `hopLead_visited A ms`: all sites occupied at some time along the move sequence `ms` from `A`.
* `hopLead_pathPoly z A ms = treePoly(A) · t^{#vertical moves} · treePoly(end)`: the weight of
  the hard-core path `ms` from `A`, graded by the number of vertical bonds.
* `hopLead_rect W W'`: the rectangle `[0, W) × [0, W')`; `hopLead_seeds r`: the canonical
  representatives of the translation classes of `2r`-sets, those inside `[0, 2r)²` that meet
  both lines `p.1 = 0` and `p.2 = 0`.

Basic facts on `hopHardPaths` are proved here under `hopLead_…` names (this development only
imports the definitions of the hop model).
-/

open Finset

namespace Ising3D

/-! ### The plane `x 0 = 0` -/

/-- The site of the plane `x 0 = 0` with transverse coordinates `p = (x 1, x 2)`. -/
def hopLead_lift : ℤ × ℤ ↪ Site :=
  ⟨fun p ↦ ![0, p.1, p.2], fun p q h ↦
    Prod.ext (by simpa using congrFun h 1) (by simpa using congrFun h 2)⟩

/-- The coordinate `0` of a lifted point. -/
theorem hopLead_lift_zero (p : ℤ × ℤ) : hopLead_lift p 0 = 0 :=
  rfl

/-- The coordinate `1` of a lifted point. -/
theorem hopLead_lift_one (p : ℤ × ℤ) : hopLead_lift p 1 = p.1 :=
  rfl

/-- The coordinate `2` of a lifted point. -/
theorem hopLead_lift_two (p : ℤ × ℤ) : hopLead_lift p 2 = p.2 :=
  rfl

/-- The lift is additive. -/
theorem hopLead_lift_add (p q : ℤ × ℤ) :
    hopLead_lift (p + q) = hopLead_lift p + hopLead_lift q := by
  ext i
  fin_cases i
  · exact (add_zero (0 : ℤ)).symm
  · rfl
  · rfl

/-- A site of the plane `x 0 = 0` is the lift of its transverse coordinates. -/
theorem hopLead_eq_lift {x : Site} (hx : x 0 = 0) : x = hopLead_lift (x 1, x 2) := by
  ext i
  fin_cases i
  · exact hx
  · rfl
  · rfl

/-- The sites of a lifted state lie in the plane `x 0 = 0`. -/
theorem hopLead_plane_of_mem_map {A : Finset (ℤ × ℤ)} {x : Site}
    (hx : x ∈ A.map hopLead_lift) : x 0 = 0 := by
  obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp hx
  rfl

/-! ### Trees -/

open Classical in
/-- The all-odd spanning trees of the planar set of sites with transverse coordinates `A`. -/
noncomputable def hopLead_trees (A : Finset (ℤ × ℤ)) : Finset (Finset Bond) :=
  (bonds (A.map hopLead_lift)).powerset.filter fun J ↦ IsOddSpanTree J (A.map hopLead_lift)

/-- Membership in `hopLead_trees`. -/
theorem hopLead_mem_trees {A : Finset (ℤ × ℤ)} {J : Finset Bond} :
    J ∈ hopLead_trees A ↔ IsOddSpanTree J (A.map hopLead_lift) := by
  classical
  rw [hopLead_trees, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨And.right, fun h ↦ ⟨subset_bonds_of_isOddSpanTree h, h⟩⟩

/-- The tree amplitudes of the state `A`, graded by the number of vertical bonds:
`Σ_J a_J(z) t^{n₂(J)}` over the all-odd spanning trees `J` of `A`. -/
noncomputable def hopLead_treePoly (z : ℂ) (A : Finset (ℤ × ℤ)) : Polynomial ℂ :=
  ∑ J ∈ hopLead_trees A, Polynomial.C (ratEval z (bondAmp J)) * Polynomial.X ^ dirCount J 2

/-! ### Hard-core paths -/

/-- The allowed moves: an occupied site and a direction with an empty target. -/
theorem hopLead_mem_moves {A : Finset (ℤ × ℤ)} {m : (ℤ × ℤ) × HopDir} :
    m ∈ hopHardMoves A ↔ m.1 ∈ A ∧ m.1 + hopDirVec m.2 ∉ A := by
  simp [hopHardMoves]

/-- `hopHardPaths L A` is the set of the hard-core move sequences of length `L` from `A`. -/
theorem hopLead_mem_paths {L : ℕ} {A : Finset (ℤ × ℤ)} {ms : List ((ℤ × ℤ) × HopDir)} :
    ms ∈ hopHardPaths L A ↔ ms.length = L ∧ hopHardOK A ms := by
  induction L generalizing A ms with
  | zero => cases ms <;> simp [hopHardPaths, hopHardOK]
  | succ L ih =>
    cases ms with
    | nil => simp [hopHardPaths]
    | cons m ms =>
      simp only [hopHardPaths, Finset.mem_disjiUnion, Finset.mem_map, hopLead_mem_moves,
        Function.Embedding.coeFn_mk, List.cons.injEq, ih, hopHardOK, List.length_cons,
        Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨m', ⟨h1, h2⟩, ms', ⟨h3, h4⟩, rfl, rfl⟩
        exact ⟨h3, h1, h2, h4⟩
      · rintro ⟨h3, h1, h2, h4⟩
        exact ⟨m, ⟨h1, h2⟩, ms, ⟨h3, h4⟩, rfl, rfl⟩

/-- A sum over the hard-core paths of length `L + 1`, split by the first move. -/
theorem hopLead_sum_paths_succ {M : Type*} [AddCommMonoid M] (L : ℕ) (A : Finset (ℤ × ℤ))
    (f : List ((ℤ × ℤ) × HopDir) → M) :
    ∑ ms ∈ hopHardPaths (L + 1) A, f ms =
      ∑ m ∈ hopHardMoves A, ∑ ms ∈ hopHardPaths L (hopHardStep A m), f (m :: ms) := by
  simp only [hopHardPaths, Finset.sum_disjiUnion, Finset.sum_map, Function.Embedding.coeFn_mk]

/-- The final state of a move sequence, first move split off. -/
theorem hopLead_end_cons (A : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) × HopDir)
    (ms : List ((ℤ × ℤ) × HopDir)) :
    hopHardEnd A (m :: ms) = hopHardEnd (hopHardStep A m) ms :=
  rfl

/-- An allowed move preserves the number of particles. -/
theorem hopLead_card_step {A : Finset (ℤ × ℤ)} {m : (ℤ × ℤ) × HopDir} (hp : m.1 ∈ A)
    (hq : m.1 + hopDirVec m.2 ∉ A) : (hopHardStep A m).card = A.card := by
  have hq' : m.1 + hopDirVec m.2 ∉ A.erase m.1 := fun h ↦ hq (Finset.mem_of_mem_erase h)
  rw [hopHardStep, Finset.card_insert_of_notMem hq', Finset.card_erase_of_mem hp]
  have : 0 < A.card := Finset.card_pos.mpr ⟨m.1, hp⟩
  omega

/-- A hard-core path preserves the number of particles. -/
theorem hopLead_card_end {A : Finset (ℤ × ℤ)} {ms : List ((ℤ × ℤ) × HopDir)}
    (h : hopHardOK A ms) : (hopHardEnd A ms).card = A.card := by
  induction ms generalizing A with
  | nil => rfl
  | cons m ms ih =>
    obtain ⟨h1, h2, h3⟩ := h
    rw [hopLead_end_cons, ih h3, hopLead_card_step h1 h2]

/-- The sites occupied at some time along the move sequence `ms` started at `A`: the union of
all states of the path. -/
def hopLead_visited : Finset (ℤ × ℤ) → List ((ℤ × ℤ) × HopDir) → Finset (ℤ × ℤ)
  | A, [] => A
  | A, m :: ms => A ∪ hopLead_visited (hopHardStep A m) ms

/-- The initial state is visited. -/
theorem hopLead_subset_visited (A : Finset (ℤ × ℤ)) (ms : List ((ℤ × ℤ) × HopDir)) :
    A ⊆ hopLead_visited A ms := by
  cases ms with
  | nil => exact Finset.Subset.refl A
  | cons m ms => exact Finset.subset_union_left

/-- The final state is visited. -/
theorem hopLead_end_subset_visited (A : Finset (ℤ × ℤ)) (ms : List ((ℤ × ℤ) × HopDir)) :
    hopHardEnd A ms ⊆ hopLead_visited A ms := by
  induction ms generalizing A with
  | nil => exact Finset.Subset.refl A
  | cons m ms ih => exact (ih (hopHardStep A m)).trans Finset.subset_union_right

/-- The weight of the hard-core path `ms` from `A`, graded by the number of vertical bonds:
the tree amplitudes of the initial state, `t` for every vertical move, and the tree amplitudes
of the final state. -/
noncomputable def hopLead_pathPoly (z : ℂ) (A : Finset (ℤ × ℤ))
    (ms : List ((ℤ × ℤ) × HopDir)) : Polynomial ℂ :=
  hopLead_treePoly z A * Polynomial.X ^ hopVNum (ms.map Prod.snd) *
    hopLead_treePoly z (hopHardEnd A ms)

/-! ### Rectangles and canonical seeds -/

/-- The rectangle `[0, W) × [0, W')` of `ℤ²`. -/
def hopLead_rect (W W' : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) W ×ˢ Finset.Ico (0 : ℤ) W'

/-- Membership in a rectangle. -/
theorem hopLead_mem_rect {W W' : ℕ} {p : ℤ × ℤ} :
    p ∈ hopLead_rect W W' ↔ (0 ≤ p.1 ∧ p.1 < W) ∧ (0 ≤ p.2 ∧ p.2 < W') := by
  rw [hopLead_rect, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]

/-- The cross-section `W × W'` is the lift of the rectangle `[0, W) × [0, W')`. -/
theorem hopLead_map_rect (W W' : ℕ) :
    (hopLead_rect W W').map hopLead_lift = crossSection W W' := by
  ext x
  rw [Finset.mem_map, crossSection, mem_box_three_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hopLead_mem_rect] at hp
    exact ⟨⟨le_refl _, by rw [hopLead_lift_zero]; norm_num⟩, hp.1, hp.2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨(x 1, x 2), hopLead_mem_rect.mpr ⟨h1, h2⟩, (hopLead_eq_lift (by omega)).symm⟩

/-- The canonical seeds: the sets of `2r` points of `[0, 2r)²` that meet both lines `p.1 = 0`
and `p.2 = 0`. Every finite non-empty subset of `ℤ²` has exactly one translate whose least
coordinates are `0`; a `2r`-set with a spanning tree has extent `< 2r`, so its canonical
translate is a seed. -/
def hopLead_seeds (r : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  ((hopLead_rect (2 * r) (2 * r)).powersetCard (2 * r)).filter
    fun A ↦ (∃ p ∈ A, p.1 = 0) ∧ ∃ p ∈ A, p.2 = 0

/-- Membership in `hopLead_seeds`. -/
theorem hopLead_mem_seeds {r : ℕ} {A : Finset (ℤ × ℤ)} :
    A ∈ hopLead_seeds r ↔ A ⊆ hopLead_rect (2 * r) (2 * r) ∧ A.card = 2 * r ∧
      (∃ p ∈ A, p.1 = 0) ∧ ∃ p ∈ A, p.2 = 0 := by
  rw [hopLead_seeds, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

end Ising3D
