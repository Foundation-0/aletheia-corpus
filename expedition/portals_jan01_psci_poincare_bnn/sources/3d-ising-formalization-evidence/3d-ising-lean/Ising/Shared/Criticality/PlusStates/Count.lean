import Ising.Shared.Criticality.BoundaryConditions.Lattice
import Ising.Shared.Pressure.Convergence.PressureBetaDeriv

/-!
# Plus magnetization, stage 3: the boundary layer of a box

Geometry and counting for the boxes `box L = [0, L 0) × [0, L 1) × [0, L 2)` over which the
pressure is defined.

* `plusMagInterior L R`: the sites of `box L` whose translate of `cube R` stays inside
  `box L`; it has `∏ i, (L i - 2R)` elements (`plusMagInterior_card`), so its complement in
  `box L` is a vanishing fraction of the box as all the sides tend to infinity.
* `plusMag_sum_adcsNExt_box_le`: the number of bonds leaving `box L` is at most `6` times the
  number of sites outside `plusMagInterior L 1`: every site has at most `6` neighbours
  (`plusMag_adcsNExt_le_six`), and the sites of `plusMagInterior L 1` have no neighbour outside
  the box (`plusMag_adcsNExt_box_eq_zero`).
* `plusMag_box_subset_cube_image`: seen from any of its sites `x`, the box `box L` lies in the
  translate `x + cube (L 0 + L 1 + L 2)`.
* `plusMag_eventually_card_pos`: the normalisation `L 0 * L 1 * L 2` of the pressure is
  eventually positive.
-/

open Finset Filter Topology

namespace Ising3D

/-- A site of `ℤ³` has at most `6` nearest neighbours outside a region `Λ`:
`adcsNExt Λ x ≤ 6`. -/
theorem plusMag_adcsNExt_le_six (Λ : Finset Site) (x : Site) : adcsNExt Λ x ≤ 6 := by
  unfold adcsNExt
  refine (Finset.card_le_card Finset.sdiff_subset).trans ?_
  unfold bubbleNbrs
  refine (Finset.card_union_le _ _).trans ?_
  have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
    (f := fun d : Fin 3 ↦ x + unitVec d)
  have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin 3)))
    (f := fun d : Fin 3 ↦ x - unitVec d)
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  omega

/-- The interior of `box L` at depth `R`: the sites `x` with `R ≤ x i < L i - R` for every
coordinate `i`. These are the sites `x` whose translate `x + cube R` of the centred cube of
radius `R` lies in `box L` (`cube_image_add_subset_box`). -/
def plusMagInterior (L : Fin 3 → ℕ) (R : ℕ) : Finset Site :=
  Fintype.piFinset fun i ↦ Finset.Ico (R : ℤ) (L i - R)

/-- The interior of `box L` at depth `R` has `∏ i, (L i - 2R)` sites (truncated
subtraction). -/
theorem plusMagInterior_card (L : Fin 3 → ℕ) (R : ℕ) :
    (plusMagInterior L R).card = ∏ i, (L i - 2 * R) := by
  rw [plusMagInterior, Fintype.card_piFinset]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Int.card_Ico]
  omega

/-- The interior of `box L` at depth `R` is contained in `box L`. -/
theorem plusMagInterior_subset_box (L : Fin 3 → ℕ) (R : ℕ) : plusMagInterior L R ⊆ box L := by
  intro x hx
  have h := cube_image_add_subset_box hx
  simpa using h (Finset.mem_image_of_mem (· + x) (lebowitzProd_zero_mem_cube R))

/-- The nearest neighbours of `x` lie in the translate `x + cube 1`. -/
theorem plusMag_bubbleNbrs_subset_image (x : Site) :
    bubbleNbrs x ⊆ (cube 1).image (· + x) := by
  intro y hy
  rw [mem_bubbleNbrs] at hy
  obtain ⟨d, hd | hd⟩ := hy
  · refine Finset.mem_image.2 ⟨unitVec d, ?_, by rw [hd, add_comm]⟩
    rw [mem_cube_iff_abs_le]
    intro i
    by_cases hi : i = d
    · subst hi; simp [unitVec]
    · simp [unitVec, hi]
  · refine Finset.mem_image.2 ⟨-unitVec d, ?_, by rw [hd]; abel⟩
    rw [mem_cube_iff_abs_le]
    intro i
    by_cases hi : i = d
    · subst hi; simp [unitVec]
    · simp [unitVec, hi]

/-- A site of the interior of `box L` at depth `1` has no nearest neighbour outside `box L`:
`adcsNExt (box L) x = 0`. -/
theorem plusMag_adcsNExt_box_eq_zero {L : Fin 3 → ℕ} {x : Site} (hx : x ∈ plusMagInterior L 1) :
    adcsNExt (box L) x = 0 := by
  unfold adcsNExt
  rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  exact (plusMag_bubbleNbrs_subset_image x).trans (cube_image_add_subset_box hx)

/-- **The boundary of a box.** The number of pairs (site of `box L`, nearest neighbour outside
`box L`) is at most `6 (L 0 · L 1 · L 2 - ∏ i, (L i - 2))`, i.e. `6` times the number of sites
of the box outside its interior at depth `1` (the factors `L i - 2` are truncated
subtractions in `ℕ`). -/
theorem plusMag_sum_adcsNExt_box_le (L : Fin 3 → ℕ) :
    ∑ x ∈ box L, (adcsNExt (box L) x : ℝ) ≤
      6 * (((L 0 * L 1 * L 2 : ℕ) : ℝ) - ((∏ i, (L i - 2) : ℕ) : ℝ)) := by
  have hsub := plusMagInterior_subset_box L 1
  rw [← Finset.sum_sdiff hsub, Finset.sum_eq_zero (s := plusMagInterior L 1) (fun x hx ↦ by
    rw [plusMag_adcsNExt_box_eq_zero hx, Nat.cast_zero]), add_zero]
  calc ∑ x ∈ box L \ plusMagInterior L 1, (adcsNExt (box L) x : ℝ)
      ≤ ∑ _x ∈ box L \ plusMagInterior L 1, (6 : ℝ) :=
        Finset.sum_le_sum fun x _ ↦ by exact_mod_cast plusMag_adcsNExt_le_six _ x
    _ = 6 * (((L 0 * L 1 * L 2 : ℕ) : ℝ) - ((∏ i, (L i - 2) : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_sdiff_of_subset hsub, nsmul_eq_mul, card_box,
          plusMagInterior_card, Nat.cast_sub (by
            have := Finset.card_le_card hsub
            rwa [card_box, plusMagInterior_card] at this)]
        ring_nf

/-- Seen from any of its sites `x`, the box `box L` lies in the translate by `x` of the centred
cube of radius `L 0 + L 1 + L 2`. -/
theorem plusMag_box_subset_cube_image {L : Fin 3 → ℕ} {x : Site} (hx : x ∈ box L) :
    box L ⊆ (cube (L 0 + L 1 + L 2)).image (· + x) := by
  intro z hz
  refine Finset.mem_image.2 ⟨z - x, ?_, sub_add_cancel z x⟩
  rw [mem_cube_iff_abs_le]
  intro i
  simp only [box, Fintype.mem_piFinset, Finset.mem_Ico] at hx hz
  have h1 := hx i
  have h2 := hz i
  have hi : (L i : ℤ) ≤ ((L 0 + L 1 + L 2 : ℕ) : ℤ) := by
    have : L i ≤ L 0 + L 1 + L 2 := by fin_cases i <;> simp <;> omega
    exact_mod_cast this
  rw [Pi.sub_apply, abs_le]
  constructor <;> omega

/-- The number of sites `L 0 · L 1 · L 2` of `box L`, by which the pressure is normalised, is
positive as soon as all the sides are positive, in particular eventually along `atTop`. -/
theorem plusMag_eventually_card_pos :
    ∀ᶠ L : Fin 3 → ℕ in atTop, (0 : ℝ) < ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
  filter_upwards [eventually_ge_atTop (1 : Fin 3 → ℕ)] with L hL
  have h0 : 1 ≤ L 0 := hL 0
  have h1 : 1 ≤ L 1 := hL 1
  have h2 : 1 ≤ L 2 := hL 2
  exact_mod_cast Nat.mul_pos (Nat.mul_pos h0 h1) h2

end Ising3D
