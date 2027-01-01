import Ising.Shared.Strips.PathIdentity.Core

/-!
# The hop identity: hard-core hop paths as signed sums of labelled free paths

For `n`-element sets `A`, `B` of sites of `ℤ²` (definitions in `HopInvDefs.lean`):

* `hopInv_count`: the number of hard-core paths from `A` to `B` with `h` horizontal and `v`
  vertical moves is `Σ_π sgn π ·` (signed number of labelled free paths from the row-major
  labelling of `A` to the row-major labelling of `B` composed with `π`, with `h` horizontal and
  `v` vertical steps, each weighted by the product of its Jordan–Wigner signs).
* `hopInv_gf`: the same for the generating functions with weight `y` per horizontal and `z` per
  vertical step, in any commutative ring.
* `hopInv_weighted`: the same with an arbitrary weight `F` of the direction word, in any
  commutative ring; `hopInv_weighted_int` is the integer case.
* `hopCanon_strictMono`, `image_hopCanon`, `hopCanon_injective`, `hopCanon_unique`: the
  row-major labelling.

The proof (`HopInvCore.lean`) is a signed Lindström–Gessel–Viennot argument: labelled paths with
a collision cancel in pairs (exchange the two colliding labels on the rest of the path), and
along a collision-free path the sign of the labelling relative to the row-major one changes
exactly by the Jordan–Wigner sign of each step.
-/

open Finset

namespace Ising3D

variable {n : ℕ}

/-! ### The row-major labelling -/

/-- The row-major keys of the canonical labelling are strictly increasing. -/
theorem hopCanon_strictMono (A : Finset (ℤ × ℤ)) (hA : A.card = n) :
    StrictMono (hopKey ∘ hopCanon A hA) := by
  intro i j hij
  simp only [Function.comp_apply, hopCanon, Equiv.apply_symm_apply]
  exact (OrderEmbedding.strictMono _) hij

/-- The canonical labelling is injective. -/
theorem hopCanon_injective (A : Finset (ℤ × ℤ)) (hA : A.card = n) :
    Function.Injective (hopCanon A hA) := fun _ _ h ↦
  (hopCanon_strictMono A hA).injective (congrArg hopKey h)

/-- The canonical labelling of `A` takes its values in `A`. -/
theorem hopCanon_mem (A : Finset (ℤ × ℤ)) (hA : A.card = n) (i : Fin n) :
    hopCanon A hA i ∈ A := by
  have h := Finset.orderEmbOfFin_mem (A.map hopKey.toEmbedding) ((Finset.card_map _).trans hA) i
  obtain ⟨p, hp, hpe⟩ := Finset.mem_map.mp h
  have hpe' : hopKey p = (A.map hopKey.toEmbedding).orderEmbOfFin
      ((Finset.card_map _).trans hA) i := hpe
  rw [hopCanon, ← hpe', Equiv.symm_apply_apply]
  exact hp

/-- The sites of the canonical labelling of `A` are the elements of `A`. -/
theorem image_hopCanon (A : Finset (ℤ × ℤ)) (hA : A.card = n) :
    univ.image (hopCanon A hA) = A := by
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hopCanon_mem A hA i
  · rw [Finset.card_image_of_injective _ (hopCanon_injective A hA), Finset.card_univ,
      Fintype.card_fin, hA]

/-- The canonical labelling has inversion sign `1`. -/
theorem hopInvSign_hopCanon (A : Finset (ℤ × ℤ)) (hA : A.card = n) :
    hopInvSign (hopKey ∘ hopCanon A hA) = 1 := by
  have h := hopInvSign_comp_perm (hopKey ∘ hopCanon A hA) (hopCanon_strictMono A hA) 1
  simpa using h

/-- The row-major labelling is the only labelling of `A` with strictly increasing keys. -/
theorem hopCanon_unique (A : Finset (ℤ × ℤ)) (hA : A.card = n) (b : Fin n → ℤ × ℤ)
    (hb : StrictMono (hopKey ∘ b)) (hmem : ∀ i, b i ∈ A) : b = hopCanon A hA := by
  have h := Finset.orderEmbOfFin_unique (s := A.map hopKey.toEmbedding)
    ((Finset.card_map _).trans hA) (f := hopKey ∘ b)
    (fun i ↦ Finset.mem_map_of_mem _ (hmem i)) hb
  funext i
  rw [hopCanon, ← h, Function.comp_apply, Equiv.symm_apply_apply]

/-! ### The identity -/

/-- **Hop identity, integer weights.** The hard-core sum from `A` to `B`, weighted by a
function `F` of the direction word, is the signed sum over the permutations `π` of the free
sums from the row-major labelling of `A` to the row-major labelling of `B` composed with `π`. -/
theorem hopInv_weighted_int (F : List HopDir → ℤ) (L : ℕ) (A B : Finset (ℤ × ℤ))
    (hA : A.card = n) (hB : B.card = n) :
    hopHardWt F L A B = ∑ π : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign π : ℤˣ) : ℤ) * hopFreeWt F L (hopCanon A hA) (hopCanon B hB ∘ π) := by
  rw [sum_sign_mul_hopFreeWt_eq _ (hopCanon_strictMono B hB) F L _ (hopCanon_injective A hA),
    image_hopCanon, image_hopCanon, hopInvSign_hopCanon, one_mul]

/-- **Hop identity, weighted form.** In any commutative ring and for any weight `F` of the
direction word: the weighted sum over the hard-core paths of length `L` from `A` to `B` is the
signed sum over the permutations `π` of the weighted sums over the labelled free paths from the
row-major labelling of `A` to the row-major labelling of `B` composed with `π`, each free path
carrying the product of its Jordan–Wigner signs. -/
theorem hopInv_weighted {R : Type*} [CommRing R] (F : List HopDir → R) (L : ℕ)
    (A B : Finset (ℤ × ℤ)) (hA : A.card = n) (hB : B.card = n) :
    hopHardWt F L A B = ∑ π : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : R) *
        hopFreeWt F L (hopCanon A hA) (hopCanon B hB ∘ π) := by
  rw [hopHardWt_eq_sum_words]
  simp_rw [hopFreeWt_eq_sum_words F, hopInv_weighted_int _ L A B hA hB, Int.cast_sum,
    Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun π _ ↦ Finset.sum_congr rfl fun ds _ ↦ ?_
  ring

/-- **Hop identity, counting form.** For `n`-element sets `A`, `B` of sites of `ℤ²`, the number
of hard-core hop paths from `A` to `B` with `h` horizontal and `v` vertical moves equals
`Σ_π sgn π · hopFreeSum h v (canon A) (canon B ∘ π)`: the signed number of labelled free paths
(collisions allowed) from the row-major labelling of `A` to the permuted row-major labelling of
`B`, each weighted by the product of the Jordan–Wigner signs of its vertical steps. -/
theorem hopInv_count (h v : ℕ) (A B : Finset (ℤ × ℤ)) (hA : A.card = n) (hB : B.card = n) :
    (hopHardCount h v A B : ℤ) = ∑ π : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign π : ℤˣ) : ℤ) * hopFreeSum h v (hopCanon A hA) (hopCanon B hB ∘ π) := by
  rw [hopHardCount_eq_hopHardWt, hopInv_weighted_int _ _ A B hA hB]
  simp_rw [hopFreeSum_eq_hopFreeWt]

/-- **Hop identity, generating functions.** With weight `y` per horizontal and `z` per
vertical step, in any commutative ring: the generating function of the hard-core paths of
length `L` from `A` to `B` is the signed sum over `π` of the free generating functions from the
row-major labelling of `A` to the permuted row-major labelling of `B`. -/
theorem hopInv_gf {R : Type*} [CommRing R] (y z : R) (L : ℕ) (A B : Finset (ℤ × ℤ))
    (hA : A.card = n) (hB : B.card = n) :
    hopHardGF y z L A B = ∑ π : Equiv.Perm (Fin n),
      (((Equiv.Perm.sign π : ℤˣ) : ℤ) : R) *
        hopFreeGF y z L (hopCanon A hA) (hopCanon B hB ∘ π) :=
  hopInv_weighted _ L A B hA hB

/-! ### Degenerate cases -/

/-- No particles: the only path is the empty one. -/
theorem hopHardCount_empty (h v : ℕ) :
    hopHardCount h v ∅ ∅ = if h = 0 ∧ v = 0 then 1 else 0 := by
  have hpaths : ∀ L, hopHardPaths (L + 1) ∅ = ∅ := fun L ↦ by
    simp [hopHardPaths, hopHardMoves]
  unfold hopHardCount
  rcases Nat.eq_zero_or_pos (h + v) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : h = 0 ∧ v = 0 := by omega
    decide
  · obtain ⟨L, hL⟩ : ∃ L, h + v = L + 1 := ⟨h + v - 1, by omega⟩
    have hne : ¬ (h = 0 ∧ v = 0) := by omega
    rw [hL, hpaths]
    simp [hne]

/-- Two particles side by side cannot hop into each other: the only path of length `1` from
`{(0, 0), (1, 0)}` to itself would need a hop into an occupied site. -/
example : hopHardCount 1 0 {(0, 0), (1, 0)} {(0, 0), (1, 0)} = 0 := by decide +kernel

/-- One particle, one hop east. -/
example : hopHardCount 1 0 {(0, 0)} {(1, 0)} = 1 := by decide +kernel

/-- Two particles on a diagonal of a `2 × 2` block: `88` hard-core paths with two horizontal
and two vertical hops lead back to the same diagonal (in some of them the two particles
exchange their places around the block). -/
example : hopHardCount 2 2 {(0, 0), (1, 1)} {(0, 0), (1, 1)} = 88 := by decide +kernel

set_option maxRecDepth 100000 in
/-- The free side of the previous example: the identity `hopInv_count` for `n = 2`, with the
row-major labelling `0 ↦ (0, 0)`, `1 ↦ (1, 1)` and the two permutations of the end labelling. -/
example : hopFreeSum 2 2 ![(0, 0), (1, 1)] ![(0, 0), (1, 1)] -
    hopFreeSum 2 2 ![(0, 0), (1, 1)] ![(1, 1), (0, 0)] = 88 := by decide +kernel

/-- A free labelled step may land on an occupied site: with the labelling `0 ↦ (0, 0)`,
`1 ↦ (1, 0)` the step `(0, east)` leads to the configuration with both labels at `(1, 0)`. -/
example : hopFreeSum 1 0 ![(0, 0), (1, 0)] ![(1, 0), (1, 0)] = 1 := by decide +kernel

/-- The Jordan–Wigner sign of a step up past a label to the right in the same row is `-1`. -/
example : hopJW ![(0, 0), (1, 0)] (0, HopDir.north) = -1 := by decide +kernel

end Ising3D
