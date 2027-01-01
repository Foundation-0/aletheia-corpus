/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Complex.SpikeTieLadder
import Gtz.Complex.TrinePrimitive

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

/-!
# The trine rung: the complex hinge fails at `(7, 4)`

`Gtz.not_complexHingeHoldsAtSize_succ_of_attained` steps one cell along the
diagonal, from an attained value below one at `(size, rank)` to a parallel-free
complex tie at `(size + 1, rank + 1)`.  The Hesse seed at `(9, 3)` reaches the
threshold cell `(10, 4)`.  The shared-axis trine at `(6, 3)` reaches `(7, 4)`,
and this module builds that rung.

The ladder wants NO triple positive definite AT the margin.  The trine carries
the neighbouring fact, that no triple is positive semidefinite ABOVE it, and the
two do not follow from each other by any landed route.  The gap closes without a
perturbation argument and without an eigenvalue, because the trine has a
determinant certificate: the margin is a root of the mixed characteristic
polynomial, so every mixed triple has determinant zero there, and a matrix of
determinant zero is not positive definite.  The two coplanar triples need no
determinant at all, since they carry a negative diagonal entry at every positive
shift.

`(7, 4)` sits in the sub-threshold band at rank four.  The value refutation
`Gtz.not_complexGtzWeighted_four_of_six_le` covers that band but refutes a VALUE,
not the hinge, so it says nothing about this statement.
-/

namespace Gtz

open Matrix Finset

open scoped ComplexOrder

/-! ## Part 1 — the spike weight -/

/-- The spike weight that puts the trine ladder at its attained level.  Its value
is `sqrt 5 - 2`. -/
noncomputable def trineSpikeWeight : ℝ := 1 - trineMarginRankThree

theorem trineSpikeWeight_pos : 0 < trineSpikeWeight := by
  rw [trineSpikeWeight]
  linarith [trineMargin_window.2]

theorem trineSpikeWeight_lt_one : trineSpikeWeight < 1 := by
  rw [trineSpikeWeight]
  linarith [trineMargin_pos]

theorem one_sub_trineSpikeWeight : (1 : ℝ) - trineSpikeWeight = trineMarginRankThree := by
  rw [trineSpikeWeight]
  ring

/-! ## Part 2 — the trine is parallel-free -/

/-- **THE SHARED-AXIS TRINE CARRIES NO COMPLEX PARALLEL PAIR.**  The ladder needs
this in the packaged form, and `Gtz.trineDesign_isPrimitive` supplies the atom
inequality it unfolds to. -/
theorem not_complexHasParallelPair_trineDesign : ¬ ComplexHasParallelPair trineDesign := by
  rintro ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩
  exact trineDesign_isPrimitive keptLabel dropLabel ratio hdistinct hparallel

/-- The binding triple has three members. -/
theorem trineBindingTriple_card : ({0, 1, 3} : Finset (Fin 6)).card = 3 := by decide

/-! ## Part 3 — the margin kills the mixed determinant -/

/-- The margin is a root of the quadratic factor of the mixed characteristic
polynomial.  Over the reals first, because the square of the root is rational
there. -/
theorem trineMargin_quadratic_eq_zero :
    trineMarginRankThree ^ 2 - 6 * trineMarginRankThree + 4 = 0 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [trineMarginRankThree]
  nlinarith [hsq]

/-- **THE MIXED RIGHT PAIR HAS DETERMINANT ZERO AT THE MARGIN.**  The left pair
version is `Gtz.trineMargin_isRoot`, and the two shapes share a characteristic
polynomial. -/
theorem trineMixedRightPair_det_eq_zero_at_margin (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : secondPhase ≠ thirdPhase) :
    (complexAtom (trineLeft firstPhase)
        + (complexAtom (trineRight secondPhase) + complexAtom (trineRight thirdPhase))
        - ((trineMarginRankThree : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det = 0 := by
  rw [trineMixedRightPair_charpoly hne]
  have hreal : trineMarginRankThree ^ 2 - 6 * trineMarginRankThree + 4 = 0 :=
    trineMargin_quadratic_eq_zero
  have hcast : (((trineMarginRankThree : ℝ) : ℂ) ^ 2
      - 6 * ((trineMarginRankThree : ℝ) : ℂ) + 4)
      = (((trineMarginRankThree ^ 2 - 6 * trineMarginRankThree + 4 : ℝ)) : ℂ) := by
    push_cast
    ring
  rw [hcast, hreal]
  simp

/-- A mixed left triple is not positive definite at the margin, because its
determinant vanishes there. -/
theorem trineMixedLeftPair_not_posDef_at_margin (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : firstPhase ≠ secondPhase) :
    ¬ (complexAtom (trineLeft firstPhase)
        + (complexAtom (trineLeft secondPhase) + complexAtom (trineRight thirdPhase))
        - ((trineMarginRankThree : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef := by
  refine not_posDef_of_det_eq_ofReal_nonpos (value := 0) ?_ le_rfl
  rw [trineMargin_isRoot hne, Complex.ofReal_zero]

/-- A mixed right triple is not positive definite at the margin. -/
theorem trineMixedRightPair_not_posDef_at_margin (firstPhase secondPhase thirdPhase : Fin 3)
    (hne : secondPhase ≠ thirdPhase) :
    ¬ (complexAtom (trineLeft firstPhase)
        + (complexAtom (trineRight secondPhase) + complexAtom (trineRight thirdPhase))
        - ((trineMarginRankThree : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef := by
  refine not_posDef_of_det_eq_ofReal_nonpos (value := 0) ?_ le_rfl
  rw [trineMixedRightPair_det_eq_zero_at_margin firstPhase secondPhase thirdPhase hne,
    Complex.ofReal_zero]

/-! ## Part 4 — no triple is strict at the margin -/

set_option maxHeartbeats 4000000 in
/-- **NO TRIPLE OF THE TRINE IS POSITIVE DEFINITE AT THE MARGIN.**  All twenty
cases.  The two coplanar triples carry a negative diagonal entry at every
positive shift, so they are not even positive semidefinite.  The eighteen mixed
triples have determinant zero at the margin. -/
theorem trine_no_triple_posDef_at_margin (subset : Finset (Fin 6)) (hcard : subset.card = 3) :
    ¬ ((∑ c ∈ subset, complexAtom (trineDesign.atom c))
        - ((trineMarginRankThree : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef := by
  intro hposDefRaw
  have hexpand := tripleAtomSum_expand
  rw [trineDesign_atom] at hposDefRaw
  have hposDef := hposDefRaw
  rcases tripleSubset_enumeration subset hcard with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h, hexpand 0 1 2 (by decide) (by decide), trineAtom_zero, trineAtom_one,
      trineAtom_two] at hposDef
    exact trinePureLeft_not_psd_above _ trineMargin_pos hposDef.posSemidef
  · rw [h, hexpand 0 1 3 (by decide) (by decide), trineAtom_zero, trineAtom_one,
      trineAtom_three] at hposDef
    exact trineMixedLeftPair_not_posDef_at_margin 0 1 0 (by decide) hposDef
  · rw [h, hexpand 0 1 4 (by decide) (by decide), trineAtom_zero, trineAtom_one,
      trineAtom_four] at hposDef
    exact trineMixedLeftPair_not_posDef_at_margin 0 1 1 (by decide) hposDef
  · rw [h, hexpand 0 1 5 (by decide) (by decide), trineAtom_zero, trineAtom_one,
      trineAtom_five] at hposDef
    exact trineMixedLeftPair_not_posDef_at_margin 0 1 2 (by decide) hposDef
  · rw [h, hexpand 0 2 3 (by decide) (by decide), trineAtom_zero, trineAtom_two,
      trineAtom_three] at hposDef
    exact trineMixedLeftPair_not_posDef_at_margin 0 2 0 (by decide) hposDef
  · rw [h, hexpand 0 2 4 (by decide) (by decide), trineAtom_zero, trineAtom_two,
      trineAtom_four] at hposDef
    exact trineMixedLeftPair_not_posDef_at_margin 0 2 1 (by decide) hposDef
  · rw [h, hexpand 0 2 5 (by decide) (by decide), trineAtom_zero, trineAtom_two,
      trineAtom_five] at hposDef
    exact trineMixedLeftPair_not_posDef_at_margin 0 2 2 (by decide) hposDef
  · rw [h, hexpand 1 2 3 (by decide) (by decide), trineAtom_one, trineAtom_two,
      trineAtom_three] at hposDef
    exact trineMixedLeftPair_not_posDef_at_margin 1 2 0 (by decide) hposDef
  · rw [h, hexpand 1 2 4 (by decide) (by decide), trineAtom_one, trineAtom_two,
      trineAtom_four] at hposDef
    exact trineMixedLeftPair_not_posDef_at_margin 1 2 1 (by decide) hposDef
  · rw [h, hexpand 1 2 5 (by decide) (by decide), trineAtom_one, trineAtom_two,
      trineAtom_five] at hposDef
    exact trineMixedLeftPair_not_posDef_at_margin 1 2 2 (by decide) hposDef
  · rw [h, hexpand 0 3 4 (by decide) (by decide), trineAtom_zero, trineAtom_three,
      trineAtom_four] at hposDef
    exact trineMixedRightPair_not_posDef_at_margin 0 0 1 (by decide) hposDef
  · rw [h, hexpand 0 3 5 (by decide) (by decide), trineAtom_zero, trineAtom_three,
      trineAtom_five] at hposDef
    exact trineMixedRightPair_not_posDef_at_margin 0 0 2 (by decide) hposDef
  · rw [h, hexpand 0 4 5 (by decide) (by decide), trineAtom_zero, trineAtom_four,
      trineAtom_five] at hposDef
    exact trineMixedRightPair_not_posDef_at_margin 0 1 2 (by decide) hposDef
  · rw [h, hexpand 1 3 4 (by decide) (by decide), trineAtom_one, trineAtom_three,
      trineAtom_four] at hposDef
    exact trineMixedRightPair_not_posDef_at_margin 1 0 1 (by decide) hposDef
  · rw [h, hexpand 1 3 5 (by decide) (by decide), trineAtom_one, trineAtom_three,
      trineAtom_five] at hposDef
    exact trineMixedRightPair_not_posDef_at_margin 1 0 2 (by decide) hposDef
  · rw [h, hexpand 1 4 5 (by decide) (by decide), trineAtom_one, trineAtom_four,
      trineAtom_five] at hposDef
    exact trineMixedRightPair_not_posDef_at_margin 1 1 2 (by decide) hposDef
  · rw [h, hexpand 2 3 4 (by decide) (by decide), trineAtom_two, trineAtom_three,
      trineAtom_four] at hposDef
    exact trineMixedRightPair_not_posDef_at_margin 2 0 1 (by decide) hposDef
  · rw [h, hexpand 2 3 5 (by decide) (by decide), trineAtom_two, trineAtom_three,
      trineAtom_five] at hposDef
    exact trineMixedRightPair_not_posDef_at_margin 2 0 2 (by decide) hposDef
  · rw [h, hexpand 2 4 5 (by decide) (by decide), trineAtom_two, trineAtom_four,
      trineAtom_five] at hposDef
    exact trineMixedRightPair_not_posDef_at_margin 2 1 2 (by decide) hposDef
  · rw [h, hexpand 3 4 5 (by decide) (by decide), trineAtom_three, trineAtom_four,
      trineAtom_five] at hposDef
    exact trinePureRight_not_psd_above _ trineMargin_pos hposDef.posSemidef

/-! ## Part 5 — the rung -/

/-- **THE COMPLEX HINGE IS FALSE AT `(7, 4)`.**  The trine attains its value at
the triple `{0, 1, 3}`, no triple is strict there, and the design carries no
parallel pair.  The spike padding at the complementary weight then supplies a
parallel-free complex tie one cell along the diagonal. -/
theorem not_complexHingeHoldsAtSize_seven_four : ¬ ComplexHingeHoldsAtSize 7 4 := by
  refine not_complexHingeHoldsAtSize_succ_of_attained trineDesign trineSpikeWeight_pos
    trineSpikeWeight_lt_one (by norm_num) trineBindingTriple_card ?_ ?_
    not_complexHasParallelPair_trineDesign
  · rw [one_sub_trineSpikeWeight]
    exact trine_bindingTriple_psd_at_margin
  · intro oldSelected hcard
    rw [one_sub_trineSpikeWeight]
    exact trine_no_triple_posDef_at_margin oldSelected hcard

/-- **THE COMPLEX HINGE FAILS AT THREE RANK-FOUR CELLS AT ONCE**, counting the
threshold cell that the Hesse seed reaches. -/
theorem not_complexHingeHoldsAtSize_seven_four_and_ten_four :
    ¬ ComplexHingeHoldsAtSize 7 4 ∧ ¬ ComplexHingeHoldsAtSize 10 4 :=
  ⟨not_complexHingeHoldsAtSize_seven_four, not_complexHingeHoldsAtSize_ten_four⟩

end Gtz
