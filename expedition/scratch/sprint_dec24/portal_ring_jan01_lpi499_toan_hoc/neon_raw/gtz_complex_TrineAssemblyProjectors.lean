/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import Gtz.Complex.TrineStationaryData

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 4000000

/-!
# The trine assembly is the uniform sum of its eighteen tight projectors

## Why this module exists

`Gtz/Complex/TrineStationaryData.lean` lands the complex shared-axis trine as
chart-stationarity data.  Its header section "MEASURED, NOT MECHANIZED" names
ONE open clause of that system:

> `trineAssembly` equals the uniform assembly `∑ (1/18) • Θ_C` over the eighteen
> active tight projectors, to floating-point residual `5.6e-17`.

This module closes that clause.  `Gtz.trineAssembly_eq_sum_liftedProjector` is
the identity, and no numeric input enters it.

The clause was open because `Gtz.trineTightProjector` lands in
`Matrix (Fin 3) (Fin 3) ℂ` and `Gtz.trineAssembly` lands in
`Matrix (Fin 6) (Fin 6) ℂ`.  The tree carries no map between the two over `ℂ`.
`Gtz.selectionInjection` is the real construction, and it is hard-wired to `ℝ`.

## The lift

`trineHollowLift` puts the reduced block of a triple back into the six ambient
coordinates.  It is NOT a congruence through a rectangular frame.  It is the
entrywise mask

    (lift C) c d = if c ∈ C and d ∈ C and c ≠ d then 6 P c d else 0

and that shape buys one thing that a frame does not: the lift MULTIPLIES like
the block, because a product of two masked matrices never reads a coordinate
outside `C`.  So the square of the lift is the lift of the square, and no
isometry lemma is necessary.

## The two sum laws

Every step below runs on these two identities.  Both are exact.

* `sum_trineHollowLift` — `∑_C (lift C) = 18 P − 9 I + Cross`
* `sum_trineHollowLift_sq` — `∑_C (lift C)² = 27 I + 3 Phase`

The first counts, for each pair of atoms, the active triples that contain it.
That count is THREE inside one block and FOUR across the two blocks, and the
two numbers are `trinePairCount`.  The second counts triples the same way
through `trineTripleCount`.  The two counting steps are the whole combinatorial
content, and `Gtz.trinePairCount_eq` and `Gtz.trineTripleCount_eq` decide them.

## The arithmetic

`∑_C (1/18) • Θ_C = (1/180) • (∑_C (lift C)² − sqrt 5 • ∑_C (lift C))`, and the
two sum laws turn the right side into a combination of the identity and the
three blocks.  That combination is `trineAssembly` term for term.  The identity
is LINEAR in the square root of five, so `rootFiveC_sq` never enters.

## The assembly rank

Section L6 adds the rank.  The four blocks close under multiplication, so the
assembly sits in a commutative four-dimensional algebra, and the inverse sits
there too.  `Gtz.finrank_range_trineAssembly` is the number SIX, and it is the
calibration point of the real rank-six lane.  `TrineStationaryData` carries that
number as measured.  It is a theorem here.

## What this does NOT claim

The module proves two clauses of the complexified first-order system.  It does
not claim that the trine is a counterexample to anything, and it does not claim
that the complex bundle exists as a structure.  Two facts of
`TrineStationaryData` stay measured: the six eigenvalues of the assembly, and
the Bargmann invariant at the two inactive triples.  Only the RANK is closed
here, not the spectrum.

## A correction

The docstring of `Gtz.trineAssembly` says "Section L7 proves that this matrix is
exactly `∑ (1/18) • Θ_C` over the eighteen active triples".  Section L7 does not
prove that.  The module header of `TrineStationaryData` and its section L12 both
say the opposite, and they are correct.  This module supplies the proof.
-/

namespace Gtz

open Matrix

/-! ## L0: the lift of a reduced block to the six ambient coordinates -/

/-- **THE LIFT.**  The reduced block of a triple, put back into the six ambient
coordinates.  Entry `(c, d)` is six times the chart entry when the two atoms are
different members of the triple, and zero otherwise.

The diagonal vanishes on the triple as well, because the chart has the constant
diagonal one half and six times one half minus the shift two is zero.  So the
lift is the ambient form of `Gtz.trineHollowBlock`. -/
noncomputable def trineHollowLift (subset : Finset (Fin 6)) : Matrix (Fin 6) (Fin 6) ℂ :=
  Matrix.of fun rowIndex colIndex =>
    if rowIndex ∈ subset ∧ colIndex ∈ subset ∧ rowIndex ≠ colIndex then
      6 * trineChart rowIndex colIndex else 0

@[simp] theorem trineHollowLift_apply (subset : Finset (Fin 6)) (rowIndex colIndex : Fin 6) :
    trineHollowLift subset rowIndex colIndex
      = if rowIndex ∈ subset ∧ colIndex ∈ subset ∧ rowIndex ≠ colIndex then
          6 * trineChart rowIndex colIndex else 0 := rfl

/-- The lift vanishes on a row outside the triple. -/
theorem trineHollowLift_row_eq_zero {subset : Finset (Fin 6)} {rowIndex colIndex : Fin 6}
    (hmiss : rowIndex ∉ subset) : trineHollowLift subset rowIndex colIndex = 0 := by
  rw [trineHollowLift_apply, ite_eq_right_iff]
  rintro ⟨hrow, -, -⟩
  exact absurd hrow hmiss

/-- The lift vanishes on a column outside the triple. -/
theorem trineHollowLift_col_eq_zero {subset : Finset (Fin 6)} {rowIndex colIndex : Fin 6}
    (hmiss : colIndex ∉ subset) : trineHollowLift subset rowIndex colIndex = 0 := by
  rw [trineHollowLift_apply, ite_eq_right_iff]
  rintro ⟨-, hcol, -⟩
  exact absurd hcol hmiss

/-- **THE LIFT RESTRICTS TO THE REDUCED BLOCK.**  On the three coordinates of
its own triple the lift reads exactly `Gtz.trineHollowBlock`. -/
theorem trineHollowLift_submatrix (firstAtom secondAtom thirdAtom : Fin 6)
    (hfirstSecond : firstAtom ≠ secondAtom) (hfirstThird : firstAtom ≠ thirdAtom)
    (hsecondThird : secondAtom ≠ thirdAtom) :
    (trineHollowLift {firstAtom, secondAtom, thirdAtom}).submatrix
        ![firstAtom, secondAtom, thirdAtom] ![firstAtom, secondAtom, thirdAtom]
      = trineHollowBlock firstAtom secondAtom thirdAtom := by
  have hsecondFirst : secondAtom ≠ firstAtom := hfirstSecond.symm
  have hthirdFirst : thirdAtom ≠ firstAtom := hfirstThird.symm
  have hthirdSecond : thirdAtom ≠ secondAtom := hsecondThird.symm
  ext blockRow blockCol
  fin_cases blockRow <;> fin_cases blockCol <;>
    simp [trineHollowBlock, hollowShape, hfirstSecond, hfirstThird, hsecondThird,
      hsecondFirst, hthirdFirst, hthirdSecond]

/-! ## L1: the lift multiplies like the block

A product of two lifted matrices never reads a coordinate outside the triple, so
the middle sum over the six ambient coordinates collapses to three terms. -/

/-- The product of two lifts, with the middle sum collapsed to the three atoms
of the triple. -/
theorem trineHollowLift_mul_apply (firstAtom secondAtom thirdAtom rowIndex colIndex : Fin 6)
    (hfirstSecond : firstAtom ≠ secondAtom) (hfirstThird : firstAtom ≠ thirdAtom)
    (hsecondThird : secondAtom ≠ thirdAtom) :
    (trineHollowLift {firstAtom, secondAtom, thirdAtom}
        * trineHollowLift {firstAtom, secondAtom, thirdAtom}) rowIndex colIndex
      = trineHollowLift {firstAtom, secondAtom, thirdAtom} rowIndex firstAtom
          * trineHollowLift {firstAtom, secondAtom, thirdAtom} firstAtom colIndex
        + trineHollowLift {firstAtom, secondAtom, thirdAtom} rowIndex secondAtom
          * trineHollowLift {firstAtom, secondAtom, thirdAtom} secondAtom colIndex
        + trineHollowLift {firstAtom, secondAtom, thirdAtom} rowIndex thirdAtom
          * trineHollowLift {firstAtom, secondAtom, thirdAtom} thirdAtom colIndex := by
  rw [Matrix.mul_apply,
    ← Finset.sum_subset
      (Finset.subset_univ ({firstAtom, secondAtom, thirdAtom} : Finset (Fin 6)))
      (fun middleIndex _ hmiss => by
        rw [trineHollowLift_col_eq_zero hmiss, zero_mul])]
  rw [Finset.sum_insert (by simp [hfirstSecond, hfirstThird]),
    Finset.sum_insert (by simp [hsecondThird]), Finset.sum_singleton]
  ring

/-- **THE SQUARE OF THE LIFT RESTRICTS TO THE SQUARE OF THE BLOCK.** -/
theorem trineHollowLift_mul_submatrix (firstAtom secondAtom thirdAtom : Fin 6)
    (hfirstSecond : firstAtom ≠ secondAtom) (hfirstThird : firstAtom ≠ thirdAtom)
    (hsecondThird : secondAtom ≠ thirdAtom) :
    (trineHollowLift {firstAtom, secondAtom, thirdAtom}
        * trineHollowLift {firstAtom, secondAtom, thirdAtom}).submatrix
        ![firstAtom, secondAtom, thirdAtom] ![firstAtom, secondAtom, thirdAtom]
      = trineHollowBlock firstAtom secondAtom thirdAtom
        * trineHollowBlock firstAtom secondAtom thirdAtom := by
  have hblock := trineHollowLift_submatrix firstAtom secondAtom thirdAtom
    hfirstSecond hfirstThird hsecondThird
  have hentry : ∀ blockRow blockCol : Fin 3,
      trineHollowBlock firstAtom secondAtom thirdAtom blockRow blockCol
        = trineHollowLift {firstAtom, secondAtom, thirdAtom}
            (![firstAtom, secondAtom, thirdAtom] blockRow)
            (![firstAtom, secondAtom, thirdAtom] blockCol) := by
    intro blockRow blockCol
    rw [← hblock]
    rfl
  ext blockRow blockCol
  rw [Matrix.submatrix_apply, trineHollowLift_mul_apply _ _ _ _ _
    hfirstSecond hfirstThird hsecondThird, Matrix.mul_apply, Fin.sum_univ_three,
    hentry blockRow 0, hentry 0 blockCol, hentry blockRow 1, hentry 1 blockCol,
    hentry blockRow 2, hentry 2 blockCol]
  simp

/-! ## L2: the lifted tight projector -/

/-- **THE LIFTED TIGHT PROJECTOR.**  The spectral projector of the lifted block
onto its eigenvalue `-sqrt 5`, read in the six ambient coordinates.  It is the
same polynomial that `Gtz.cubeLawProjector` uses. -/
noncomputable def trineLiftedProjector (subset : Finset (Fin 6)) : Matrix (Fin 6) (Fin 6) ℂ :=
  (1 / 10 : ℂ) • (trineHollowLift subset * trineHollowLift subset
    - rootFiveC • trineHollowLift subset)

/-- **THE LIFTED PROJECTOR RESTRICTS TO THE TIGHT PROJECTOR.**  This is the
clause that makes the main identity a statement about the eighteen TIGHT
directions, and not about eighteen arbitrary matrices. -/
theorem trineLiftedProjector_submatrix (firstAtom secondAtom thirdAtom : Fin 6)
    (hfirstSecond : firstAtom ≠ secondAtom) (hfirstThird : firstAtom ≠ thirdAtom)
    (hsecondThird : secondAtom ≠ thirdAtom) :
    (trineLiftedProjector {firstAtom, secondAtom, thirdAtom}).submatrix
        ![firstAtom, secondAtom, thirdAtom] ![firstAtom, secondAtom, thirdAtom]
      = trineTightProjector firstAtom secondAtom thirdAtom := by
  have hsquare := trineHollowLift_mul_submatrix _ _ _ hfirstSecond hfirstThird hsecondThird
  have hlinear := trineHollowLift_submatrix _ _ _ hfirstSecond hfirstThird hsecondThird
  ext blockRow blockCol
  have hsquareEntry : (trineHollowLift {firstAtom, secondAtom, thirdAtom}
        * trineHollowLift {firstAtom, secondAtom, thirdAtom})
        (![firstAtom, secondAtom, thirdAtom] blockRow)
        (![firstAtom, secondAtom, thirdAtom] blockCol)
      = (trineHollowBlock firstAtom secondAtom thirdAtom
          * trineHollowBlock firstAtom secondAtom thirdAtom) blockRow blockCol := by
    rw [← hsquare]
    rfl
  have hlinearEntry : trineHollowLift {firstAtom, secondAtom, thirdAtom}
        (![firstAtom, secondAtom, thirdAtom] blockRow)
        (![firstAtom, secondAtom, thirdAtom] blockCol)
      = trineHollowBlock firstAtom secondAtom thirdAtom blockRow blockCol := by
    rw [← hlinear]
    rfl
  simp only [trineLiftedProjector, trineTightProjector, cubeLawProjector,
    Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    hsquareEntry, hlinearEntry]

/-- The lifted projector vanishes on a row outside its triple. -/
theorem trineLiftedProjector_row_eq_zero {subset : Finset (Fin 6)} {rowIndex colIndex : Fin 6}
    (hmiss : rowIndex ∉ subset) : trineLiftedProjector subset rowIndex colIndex = 0 := by
  simp only [trineLiftedProjector, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
    smul_eq_mul]
  rw [trineHollowLift_row_eq_zero hmiss]
  simp only [trineHollowLift_row_eq_zero hmiss, zero_mul, Finset.sum_const_zero, mul_zero,
    sub_self]

/-! ## L3: the two counting laws

For each pair of atoms, the number of active triples that contain it.  And for
each ordered triple of atoms with the two consecutive pairs distinct, the number
of active triples that contain all three. -/

/-- The number of active triples that contain the two given atoms. -/
def trinePairCount (rowIndex colIndex : Fin 6) : ℕ :=
  (trineActiveFamily.filter
    (fun subset => rowIndex ∈ subset ∧ colIndex ∈ subset ∧ rowIndex ≠ colIndex)).card

/-- The number of active triples that contain the three given atoms, with the
two consecutive pairs distinct. -/
def trineTripleCount (rowIndex midIndex colIndex : Fin 6) : ℕ :=
  (trineActiveFamily.filter (fun subset =>
    rowIndex ∈ subset ∧ midIndex ∈ subset ∧ colIndex ∈ subset
      ∧ rowIndex ≠ midIndex ∧ midIndex ≠ colIndex)).card

/-- **THE PAIR COUNT.**  A pair inside one block lies in THREE active triples,
because the triple that completes the block is inactive.  A pair across the two
blocks lies in FOUR, because every completion keeps both blocks occupied. -/
theorem trinePairCount_eq (rowIndex colIndex : Fin 6) :
    trinePairCount rowIndex colIndex
      = (!![0, 3, 3, 4, 4, 4; 3, 0, 3, 4, 4, 4; 3, 3, 0, 4, 4, 4;
            4, 4, 4, 0, 3, 3; 4, 4, 4, 3, 0, 3; 4, 4, 4, 3, 3, 0] :
          Matrix (Fin 6) (Fin 6) ℕ) rowIndex colIndex := by
  fin_cases rowIndex <;> fin_cases colIndex <;> decide

/-- **THE TRIPLE COUNT.**  Three distinct atoms lie in one triple, and that
triple is active unless it is one of the two blocks.  When the first and the
last atom agree the count falls back to the pair count. -/
theorem trineTripleCount_eq (rowIndex midIndex colIndex : Fin 6) :
    trineTripleCount rowIndex midIndex colIndex
      = if rowIndex = midIndex ∨ midIndex = colIndex then 0
        else if rowIndex = colIndex then trinePairCount rowIndex midIndex
        else if ({rowIndex, midIndex, colIndex} : Finset (Fin 6)) = {0, 1, 2}
              ∨ ({rowIndex, midIndex, colIndex} : Finset (Fin 6)) = {3, 4, 5} then 0
        else 1 := by
  fin_cases rowIndex <;> fin_cases midIndex <;> fin_cases colIndex <;> decide

/-! ## L4: the two sum laws -/

/-- The sum of the lifts, entry by entry: the pair count times the chart entry. -/
theorem sum_trineHollowLift_apply (rowIndex colIndex : Fin 6) :
    (∑ subset ∈ trineActiveFamily, trineHollowLift subset) rowIndex colIndex
      = (trinePairCount rowIndex colIndex : ℂ) * (6 * trineChart rowIndex colIndex) := by
  rw [Matrix.sum_apply]
  simp only [trineHollowLift_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, trinePairCount]

/-- The pair count against the chart, entry by entry. -/
theorem trinePairCount_chart_identity (rowIndex colIndex : Fin 6) :
    (trinePairCount rowIndex colIndex : ℂ) * (6 * trineChart rowIndex colIndex)
      = 18 * trineChart rowIndex colIndex
        - 9 * (1 : Matrix (Fin 6) (Fin 6) ℂ) rowIndex colIndex
        + trineCrossBlock rowIndex colIndex := by
  rw [trinePairCount_eq]
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [trineChart_eq_blocks, trineMaskBlock, trinePhaseBlock, trineCrossBlock, hermOuter,
      trineLeftMask, trineRightMask, trineLeftPhase, trineRightPhase,
      Matrix.vecHead, Matrix.vecTail, Pi.smul_apply,
      trineOmega_star_mul, trineOmegaSq_star_mul] <;>
    ring

/-- **THE FIRST SUM LAW.**  The eighteen lifted blocks add to `18 P − 9 I` plus
the cross block.  The cross block is the correction that separates the pair
count four from the pair count three. -/
theorem sum_trineHollowLift :
    (∑ subset ∈ trineActiveFamily, trineHollowLift subset)
      = (18 : ℂ) • trineChart - (9 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ)
        + trineCrossBlock := by
  ext rowIndex colIndex
  rw [sum_trineHollowLift_apply, trinePairCount_chart_identity]
  simp

/-- The sum of the squared lifts, entry by entry: the triple count against two
chart entries. -/
theorem sum_trineHollowLift_sq_apply (rowIndex colIndex : Fin 6) :
    (∑ subset ∈ trineActiveFamily, trineHollowLift subset * trineHollowLift subset)
        rowIndex colIndex
      = ∑ midIndex : Fin 6, (trineTripleCount rowIndex midIndex colIndex : ℂ)
          * ((6 * trineChart rowIndex midIndex) * (6 * trineChart midIndex colIndex)) := by
  rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, trineHollowLift_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun midIndex _ => ?_
  simp only [ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, trineTripleCount]
  congr 3
  ext subset
  simp only [Finset.mem_filter]
  constructor <;> (intro hmem; tauto)

/-- **THE SECOND SUM LAW.**  The eighteen squared lifts add to `27 I` plus three
times the phase block.  The mask block and the cross block both cancel. -/
theorem sum_trineHollowLift_sq :
    (∑ subset ∈ trineActiveFamily, trineHollowLift subset * trineHollowLift subset)
      = (27 : ℂ) • (1 : Matrix (Fin 6) (Fin 6) ℂ) + (3 : ℂ) • trinePhaseBlock := by
  have e2 : omegaRoot ^ 2 = -1 - omegaRoot := by linear_combination omegaRoot_sum
  have e3 : omegaRoot ^ 3 = 1 := by
    have hstep : omegaRoot ^ 3 = omegaRoot ^ 2 * omegaRoot := by ring
    rw [hstep, e2]
    linear_combination -omegaRoot_sum
  have e4 : omegaRoot ^ 4 = omegaRoot := by
    have hstep : omegaRoot ^ 4 = omegaRoot ^ 3 * omegaRoot := by ring
    rw [hstep, e3]
    ring
  have e5 : omegaRoot ^ 5 = -1 - omegaRoot := by
    have hstep : omegaRoot ^ 5 = omegaRoot ^ 4 * omegaRoot := by ring
    rw [hstep, e4]
    linear_combination omegaRoot_sum
  have e6 : omegaRoot ^ 6 = 1 := by
    have hstep : omegaRoot ^ 6 = omegaRoot ^ 5 * omegaRoot := by ring
    rw [hstep, e5]
    linear_combination -omegaRoot_sum
  have e7 : omegaRoot ^ 7 = omegaRoot := by
    have hstep : omegaRoot ^ 7 = omegaRoot ^ 6 * omegaRoot := by ring
    rw [hstep, e6]
    ring
  have e8 : omegaRoot ^ 8 = -1 - omegaRoot := by
    have hstep : omegaRoot ^ 8 = omegaRoot ^ 7 * omegaRoot := by ring
    rw [hstep, e7]
    linear_combination omegaRoot_sum
  have e9 : omegaRoot ^ 9 = 1 := by
    have hstep : omegaRoot ^ 9 = omegaRoot ^ 8 * omegaRoot := by ring
    rw [hstep, e8]
    linear_combination -omegaRoot_sum
  have e10 : omegaRoot ^ 10 = omegaRoot := by
    have hstep : omegaRoot ^ 10 = omegaRoot ^ 9 * omegaRoot := by ring
    rw [hstep, e9]
    ring
  have e11 : omegaRoot ^ 11 = -1 - omegaRoot := by
    have hstep : omegaRoot ^ 11 = omegaRoot ^ 10 * omegaRoot := by ring
    rw [hstep, e10]
    linear_combination omegaRoot_sum
  have e12 : omegaRoot ^ 12 = 1 := by
    have hstep : omegaRoot ^ 12 = omegaRoot ^ 11 * omegaRoot := by ring
    rw [hstep, e11]
    linear_combination -omegaRoot_sum
  ext rowIndex colIndex
  rw [sum_trineHollowLift_sq_apply]
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp +decide [Fin.sum_univ_six, trineTripleCount_eq, trinePairCount_eq, trineChart_eq_blocks,
      trineMaskBlock, trinePhaseBlock, trineCrossBlock, hermOuter, trineLeftMask,
      trineRightMask, trineLeftPhase, trineRightPhase, Matrix.vecHead, Matrix.vecTail,
      Pi.smul_apply, omegaRoot_conj_eq, map_pow] <;>
    ring_nf <;>
    simp only [e12, e11, e10, e9, e8, e7, e6, e5, e4, e3, e2] <;>
    ring

/-! ## L5: the identity

The clause that `Gtz/Complex/TrineStationaryData.lean` names as measured. -/

/-- **THE ASSEMBLY IS THE UNIFORM SUM OF ITS EIGHTEEN TIGHT PROJECTORS.**

This closes the one open clause of the complexified first-order system at the
trine.  The left side is the closed form of `Gtz.trineAssembly`.  The right side
is the uniform combination of the eighteen lifted tight projectors, each with
the multiplier `Gtz.trineMultiplier = 1/18`.

The proof is the two sum laws and one linear identity in the square root of
five.  `Gtz.rootFiveC_sq` is not used, because the identity is linear. -/
theorem trineAssembly_eq_sum_liftedProjector :
    trineAssembly
      = ∑ subset ∈ trineActiveFamily,
          ((trineMultiplier subset : ℝ) : ℂ) • trineLiftedProjector subset := by
  have hmul : ∀ subset : Finset (Fin 6),
      ((trineMultiplier subset : ℝ) : ℂ) • trineLiftedProjector subset
        = (1 / 180 : ℂ) • (trineHollowLift subset * trineHollowLift subset)
          - ((rootFiveC / 180) • trineHollowLift subset) := by
    intro subset
    have hcast : ((trineMultiplier subset : ℝ) : ℂ) = (1 / 18 : ℂ) := by
      simp only [trineMultiplier]
      push_cast
      ring
    rw [hcast, trineLiftedProjector, smul_smul, smul_sub, smul_smul]
    congr 1 <;> · congr 1; ring
  simp only [hmul, Finset.sum_sub_distrib, ← Finset.smul_sum, sum_trineHollowLift,
    sum_trineHollowLift_sq, trineChart_eq_blocks, trineAssembly]
  module

/-! ## L6: the assembly rank of the trine is six

`Gtz/Complex/TrineStationaryData.lean` also names the assembly rank as measured.
It is not measured here.  The four blocks `1`, `Mask`, `Phase` and `Cross` close
under multiplication, so the assembly sits in a commutative four-dimensional
algebra and its inverse sits there too.  The inverse below is exact, and it
makes the rank a theorem.

This is the calibration point of the whole rank-six lane.  The REAL rung
`Gtz.IsSixThreeAssemblyRankExcluded 6` must fail at this datum, and this section
is the part of that failure that no longer reads a number. -/

/-- **THE INVERSE OF THE TRINE ASSEMBLY**, in the same four-block algebra. -/
noncomputable def trineAssemblyInverse : Matrix (Fin 6) (Fin 6) ℂ :=
  (15 - 5 * rootFiveC) • (1 : Matrix (Fin 6) (Fin 6) ℂ)
    + (-5 / 4 + 5 * rootFiveC / 3) • trinePhaseBlock
    + (10 * rootFiveC / 3) • trineMaskBlock
    + (5 * rootFiveC / 4) • trineCrossBlock

/-- **THE ASSEMBLY IS INVERTIBLE ON THE RIGHT.**  Only the coefficient of the
identity consumes `Gtz.rootFiveC_sq`.  The three block coefficients cancel as
polynomials. -/
theorem trineAssembly_mul_inverse : trineAssembly * trineAssemblyInverse = 1 := by
  simp only [trineAssembly, trineAssemblyInverse, Matrix.add_mul, Matrix.mul_add,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one,
    trineMaskBlock_mul_self, trineMaskBlock_mul_phaseBlock, trineMaskBlock_mul_crossBlock,
    trinePhaseBlock_mul_maskBlock, trineCrossBlock_mul_maskBlock,
    trinePhaseBlock_mul_self, trinePhaseBlock_mul_crossBlock,
    trineCrossBlock_mul_phaseBlock, trineCrossBlock_mul_self,
    smul_zero, smul_smul]
  match_scalars
  all_goals try ring
  all_goals linear_combination (-1 / 4 : ℂ) * rootFiveC_sq

/-- **THE ASSEMBLY IS INVERTIBLE ON THE LEFT.** -/
theorem trineAssemblyInverse_mul : trineAssemblyInverse * trineAssembly = 1 := by
  simp only [trineAssembly, trineAssemblyInverse, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one,
    trineMaskBlock_mul_self, trineMaskBlock_mul_phaseBlock, trineMaskBlock_mul_crossBlock,
    trinePhaseBlock_mul_maskBlock, trineCrossBlock_mul_maskBlock,
    trinePhaseBlock_mul_self, trinePhaseBlock_mul_crossBlock,
    trineCrossBlock_mul_phaseBlock, trineCrossBlock_mul_self,
    smul_zero, smul_smul]
  match_scalars
  all_goals try ring
  all_goals linear_combination (-1 / 4 : ℂ) * rootFiveC_sq

/-- The assembly is a unit of the matrix ring. -/
theorem isUnit_trineAssembly : IsUnit trineAssembly :=
  ⟨⟨trineAssembly, trineAssemblyInverse, trineAssembly_mul_inverse,
    trineAssemblyInverse_mul⟩, rfl⟩

/-- The assembly has full range. -/
theorem range_toLin'_trineAssembly :
    LinearMap.range (Matrix.toLin' trineAssembly) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro target
  refine ⟨Matrix.toLin' trineAssemblyInverse target, ?_⟩
  rw [← Matrix.toLin'_mul_apply, trineAssembly_mul_inverse, Matrix.toLin'_one,
    LinearMap.id_apply]

/-- **THE ASSEMBLY RANK OF THE TRINE IS SIX.**  This is the calibration number
of the rank-six lane, and it is no longer a measured one. -/
theorem finrank_range_trineAssembly :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' trineAssembly)) = 6 := by
  rw [range_toLin'_trineAssembly, finrank_top, Module.finrank_fin_fun]

/-! ## L7: the completed ledger

`Gtz.trineChartStationaryLedger` carries nine clauses of the complexified
first-order system.  This ledger adds the tenth, which was the open one. -/

/-- **THE COMPLETED TRINE LEDGER.**  The nine clauses of
`Gtz.trineChartStationaryLedger`, with the assembly identity added.  Every
clause is now a theorem, and none of them reads a measured number. -/
theorem trineChartStationaryLedger_completed :
    trineChartᴴ = trineChart
      ∧ trineChart * trineChart = trineChart
      ∧ Matrix.trace trineChart = ((3 : ℝ) : ℂ)
      ∧ (∀ atomIndex : Fin 6, 0 < trineFieldDesign.weight atomIndex)
      ∧ ∑ atomIndex, trineFieldDesign.weight atomIndex = 1
      ∧ (∀ atomIndex : Fin 6, trineAssembly atomIndex atomIndex = (1 / 6 : ℂ))
      ∧ Matrix.trace trineAssembly = 1
      ∧ trineChart * trineAssembly = trineAssembly * trineChart
      ∧ (∀ scalar : ℂ, trineAssembly ≠ scalar • (1 : Matrix (Fin 6) (Fin 6) ℂ))
      ∧ trineActiveFamily.card = 18
      ∧ ∑ subset ∈ trineActiveFamily, trineMultiplier subset = 1
      ∧ trineAssembly = ∑ subset ∈ trineActiveFamily,
          ((trineMultiplier subset : ℝ) : ℂ) • trineLiftedProjector subset :=
  ⟨trineChart_conjTranspose, trineChart_mul_self, trace_trineChart, trineWeight_pos,
    trineWeight_sum_one, trineAssembly_diagonal, trace_trineAssembly, trineAssembly_commutes,
    trineAssembly_ne_smul_one, trineActiveFamily_card, trineMultiplier_sum_one,
    trineAssembly_eq_sum_liftedProjector⟩

end Gtz
