import Ising.Shared.Foundations.Prelude

/-!
# Hard-core hop paths and labelled free paths on `ℤ²`: definitions

Particles sit on the sites of `ℤ × ℤ`; the first coordinate of a site is the position inside
its row and the second coordinate is the row. A hop moves one particle by one of the four unit
vectors (`HopDir`); `east`/`west` are horizontal, `north`/`south` vertical.

* **Hard-core side.** A state is a `Finset (ℤ × ℤ)`. A move `(p, d)` is allowed in the state
  `A` when `p ∈ A` and `p + hopDirVec d ∉ A`; it leads to `hopHardStep A (p, d)`.
  `hopHardPaths L A` is the finite set of the allowed move sequences of length `L` from `A`,
  `hopHardCount h v A B` counts those with `h` horizontal and `v` vertical moves that end in
  `B`, and `hopHardWt F L A B` weights a path by any function `F` of its direction word.
* **Free side.** A labelled configuration is a map `c : Fin n → ℤ × ℤ` (collisions allowed), a
  step is a pair `(i, d)` (label `i` moves in direction `d`), a path is a list of steps.
  `hopLabEnd c w` is the final configuration and `hopLabSign c w` the product of the
  Jordan–Wigner signs `hopJW` of its vertical steps. `hopFreeSum h v c e` is the signed number
  of paths from `c` to `e` with `h` horizontal and `v` vertical steps, `hopFreeWt F L c e` the
  version weighted by a function `F` of the direction word.
* `hopCanon A hA` is the row-major labelling of an `n`-element set `A` (by row, then by position
  in the row); `hopKey` is the row-major key.
* `hopHardGF`, `hopFreeGF` are the generating functions with weight `y` per horizontal and `z`
  per vertical hop.

The identity between the two sides (`hopInv_count`, `hopInv_gf`, `hopInv_weighted`) is in
`HopInvMain.lean`; recursions and elementary properties are in `HopInvWords.lean`,
`HopInvFree.lean`, `HopInvHard.lean`, translation invariance in `HopInvTranslate.lean`.
-/

open Finset

namespace Ising3D

/-! ### Directions and words -/

/-- The four hop directions on `ℤ²`. -/
inductive HopDir : Type
  | east
  | west
  | north
  | south
  deriving DecidableEq, Fintype, Repr

/-- The lattice vector of a hop direction. Sites are pairs `(x, ρ)`: position in the row, row.
`east = (1, 0)`, `west = (-1, 0)`, `north = (0, 1)`, `south = (0, -1)`. -/
def hopDirVec : HopDir → ℤ × ℤ
  | .east => (1, 0)
  | .west => (-1, 0)
  | .north => (0, 1)
  | .south => (0, -1)

/-- `true` for the vertical directions `north` and `south`. -/
def hopDirVert : HopDir → Bool
  | .east => false
  | .west => false
  | .north => true
  | .south => true

/-- The number of horizontal letters of a direction word. -/
def hopHNum (ds : List HopDir) : ℕ :=
  ds.countP fun d ↦ !hopDirVert d

/-- The number of vertical letters of a direction word. -/
def hopVNum (ds : List HopDir) : ℕ :=
  ds.countP hopDirVert

/-- The weight of one hop in the generating functions: `y` for a horizontal direction, `z` for
a vertical one. -/
def hopDirWt {R : Type*} (y z : R) (d : HopDir) : R :=
  if hopDirVert d then z else y

/-- All words of length `L` over a finite alphabet, as a finite set of lists. -/
def hopWords (α : Type*) [Fintype α] : ℕ → Finset (List α)
  | 0 => {[]}
  | L + 1 => (Finset.univ ×ˢ hopWords α L).map
      ⟨fun p ↦ p.1 :: p.2, fun _ _ h ↦ Prod.ext (List.cons.inj h).1 (List.cons.inj h).2⟩

/-- The row-major key of a site `(x, ρ)`: the pair `(ρ, x)` in the lexicographic order, so
that sites are compared by row first and by the position inside the row second. -/
def hopKey : ℤ × ℤ ≃ ℤ ×ₗ ℤ :=
  (Equiv.prodComm ℤ ℤ).trans toLex

/-! ### The free side: labelled paths -/

variable {n : ℕ}

/-- One step of a labelled path: the label `s.1` moves by the unit vector of `s.2`. Nothing
prevents it from landing on another label. -/
def hopLabStep (c : Fin n → ℤ × ℤ) (s : Fin n × HopDir) : Fin n → ℤ × ℤ :=
  Function.update c s.1 (c s.1 + hopDirVec s.2)

/-- The final configuration of the labelled path `w` started at `c`. -/
def hopLabEnd (c : Fin n → ℤ × ℤ) (w : List (Fin n × HopDir)) : Fin n → ℤ × ℤ :=
  w.foldl hopLabStep c

/-- The Jordan–Wigner sign of the step `s = (i, d)` in the configuration `c` (the configuration
before the step). Horizontal steps have sign `1`. For a step up from `(x, ρ)` the sign is
`(-1) ^ (#{j : row_j = ρ, x_j > x} + #{j : row_j = ρ + 1, x_j < x})`, for a step down it is
`(-1) ^ (#{j : row_j = ρ, x_j < x} + #{j : row_j = ρ - 1, x_j > x})`. The label `i` itself
satisfies none of the four conditions, so the counts are over the other labels. -/
def hopJW (c : Fin n → ℤ × ℤ) (s : Fin n × HopDir) : ℤ :=
  match s.2 with
  | .east => 1
  | .west => 1
  | .north =>
    (-1) ^ ((univ.filter fun j ↦ (c j).2 = (c s.1).2 ∧ (c s.1).1 < (c j).1).card +
      (univ.filter fun j ↦ (c j).2 = (c s.1).2 + 1 ∧ (c j).1 < (c s.1).1).card)
  | .south =>
    (-1) ^ ((univ.filter fun j ↦ (c j).2 = (c s.1).2 ∧ (c j).1 < (c s.1).1).card +
      (univ.filter fun j ↦ (c j).2 = (c s.1).2 - 1 ∧ (c s.1).1 < (c j).1).card)

/-- The sign weight of a labelled path: the product of the Jordan–Wigner signs of its steps,
each computed in the configuration just before the step. -/
def hopLabSign : (Fin n → ℤ × ℤ) → List (Fin n × HopDir) → ℤ
  | _, [] => 1
  | c, s :: w => hopJW c s * hopLabSign (hopLabStep c s) w

/-- The free sum weighted by a function `F` of the direction word: the sum over the labelled
paths `w` of length `L` from `c` to `e` of `F (directions of w) * hopLabSign c w`. -/
def hopFreeWt {R : Type*} [CommRing R] (F : List HopDir → R) (L : ℕ)
    (c e : Fin n → ℤ × ℤ) : R :=
  ∑ w ∈ hopWords (Fin n × HopDir) L,
    if hopLabEnd c w = e then F (w.map Prod.snd) * (hopLabSign c w : R) else 0

/-- The signed number of labelled free paths from `c` to `e` with `h` horizontal and `v`
vertical steps: each path counts with its sign weight `hopLabSign`. -/
def hopFreeSum (h v : ℕ) (c e : Fin n → ℤ × ℤ) : ℤ :=
  ∑ w ∈ hopWords (Fin n × HopDir) (h + v),
    if hopHNum (w.map Prod.snd) = h ∧ hopVNum (w.map Prod.snd) = v ∧ hopLabEnd c w = e
    then hopLabSign c w else 0

/-- The free generating function of the paths of length `L` from `c` to `e`: weight `y` per
horizontal step, `z` per vertical step, times the sign weight. -/
def hopFreeGF {R : Type*} [CommRing R] (y z : R) (L : ℕ) (c e : Fin n → ℤ × ℤ) : R :=
  hopFreeWt (fun ds ↦ y ^ hopHNum ds * z ^ hopVNum ds) L c e

/-! ### The hard-core side -/

/-- The state after the move `m = (p, d)`: the particle at `p` goes to `p + hopDirVec d`. -/
def hopHardStep (A : Finset (ℤ × ℤ)) (m : (ℤ × ℤ) × HopDir) : Finset (ℤ × ℤ) :=
  insert (m.1 + hopDirVec m.2) (A.erase m.1)

/-- The moves allowed in the state `A`: an occupied site and a direction whose target site is
empty. -/
def hopHardMoves (A : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × HopDir) :=
  (A ×ˢ Finset.univ).filter fun m ↦ m.1 + hopDirVec m.2 ∉ A

/-- A sequence of moves is a hard-core path from `A`: every move starts at an occupied site and
ends at an empty one. -/
def hopHardOK : Finset (ℤ × ℤ) → List ((ℤ × ℤ) × HopDir) → Prop
  | _, [] => True
  | A, m :: ms => m.1 ∈ A ∧ m.1 + hopDirVec m.2 ∉ A ∧ hopHardOK (hopHardStep A m) ms

/-- The final state of a sequence of moves started at `A`. -/
def hopHardEnd (A : Finset (ℤ × ℤ)) (ms : List ((ℤ × ℤ) × HopDir)) : Finset (ℤ × ℤ) :=
  ms.foldl hopHardStep A

/-- Lists with distinct heads are distinct: the families `m :: t m` are pairwise disjoint. -/
theorem hopCons_pairwiseDisjoint {β : Type*} (s : Set β) (t : β → Finset (List β)) :
    s.PairwiseDisjoint fun m ↦ (t m).map ⟨fun ms ↦ m :: ms, List.cons_injective⟩ := by
  intro a _ b _ hab
  refine Finset.disjoint_left.mpr fun l ha hb ↦ hab ?_
  obtain ⟨l₁, -, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨l₂, -, h⟩ := Finset.mem_map.mp hb
  exact ((List.cons.inj h).1).symm

/-- The hard-core paths of length `L` from `A`, as a finite set of move sequences (see
`mem_hopHardPaths`). -/
def hopHardPaths : ℕ → Finset (ℤ × ℤ) → Finset (List ((ℤ × ℤ) × HopDir))
  | 0, _ => {[]}
  | L + 1, A => (hopHardMoves A).disjiUnion
      (fun m ↦ (hopHardPaths L (hopHardStep A m)).map ⟨fun ms ↦ m :: ms, List.cons_injective⟩)
      (hopCons_pairwiseDisjoint _ _)

/-- The hard-core sum weighted by a function `F` of the direction word: the sum of
`F (directions of the path)` over the hard-core paths of length `L` from `A` to `B`. -/
def hopHardWt {R : Type*} [CommRing R] (F : List HopDir → R) (L : ℕ)
    (A B : Finset (ℤ × ℤ)) : R :=
  ∑ ms ∈ hopHardPaths L A, if hopHardEnd A ms = B then F (ms.map Prod.snd) else 0

/-- The number of hard-core paths from `A` to `B` with `h` horizontal and `v` vertical moves. -/
def hopHardCount (h v : ℕ) (A B : Finset (ℤ × ℤ)) : ℕ :=
  ((hopHardPaths (h + v) A).filter fun ms ↦
    hopHNum (ms.map Prod.snd) = h ∧ hopVNum (ms.map Prod.snd) = v ∧ hopHardEnd A ms = B).card

/-- The hard-core generating function of the paths of length `L` from `A` to `B`: weight `y`
per horizontal move and `z` per vertical move. -/
def hopHardGF {R : Type*} [CommRing R] (y z : R) (L : ℕ) (A B : Finset (ℤ × ℤ)) : R :=
  hopHardWt (fun ds ↦ y ^ hopHNum ds * z ^ hopVNum ds) L A B

/-! ### The canonical labelling -/

/-- The canonical (row-major) labelling of an `n`-element set of sites: label `0` is the first
site of the lowest row, labels increase along each row and then from row to row. -/
def hopCanon (A : Finset (ℤ × ℤ)) (hA : A.card = n) : Fin n → ℤ × ℤ := fun i ↦
  hopKey.symm ((A.map hopKey.toEmbedding).orderEmbOfFin ((Finset.card_map _).trans hA) i)

end Ising3D
