/-
Copyright (c) 2026 Grigory Evko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Gtz.Complex.ComplexHingeRefutation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 800000

/-!
# The five-set of the complex witness refuses

Over the reals every five-set of a primitive `(6,3)` tie dominates strictly, by
`Gtz.totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree`.  That clause
is the per-atom form, and twenty-one hypothesis sites consume it.  The spectral
floor package rides on it: `Gtz.posDef_subsetSum_univ_sub_two` and
`Gtz.sq_rank_add_rank_lt_sum_leverage` both take it, and the trace form
`Gtz.trace_totalGap_inv_lt_one` is DERIVED from it, one way.

This module records that the clause is REAL.  The complex `(6,3)` witness of
`Gtz.complexHingeSixDesign` is a tie with no parallel pair, and its five-set
away from the spike does not even dominate weakly.  So no proof of the per-atom
clause can be blind to the field.

The mechanism is one coordinate.  Five of the six atoms are `Gtz.liftPlane`
images, which read zero on the third axis, and only the spike reads that axis.
The five-atom sum therefore reads zero there, and its excess reads `-1`.

WHAT THIS DOES NOT SAY.  The other half of the doctrine, that the trace form
holds at the same witness, is not statable in this tree.  `Gtz/Complex/` carries
no analogue of `Gtz.totalGap`, so `tr G⁻¹` has no complex meaning here.  The
statement below lives in `Gtz.ComplexDominates` for that reason, and it is
stronger than a reading bound: over the reals `Gtz.posSemidef_gap_erase_iff`
turns a refusal of the weak five-set into a co-reading STRICTLY above one.
-/

namespace Gtz

open Matrix Finset

/-- **AWAY FROM THE SPIKE EVERY ATOM READS ZERO ON THE SPIKE AXIS.**  Each such
atom is a `Gtz.liftPlane` image, whose third row and third column vanish. -/
theorem complexAtom_complexHingeSixAtom_apply_two_two (atomLabel : Fin 6)
    (hlabel : atomLabel ≠ 5) :
    complexAtom (complexHingeSixAtom atomLabel) 2 2 = 0 := by
  rw [complexHingeSixAtom_eq_liftPlane atomLabel hlabel, complexAtom_liftPlane]
  rfl

/-- **THE FIVE-SET OF THE COMPLEX WITNESS DOES NOT DOMINATE.**  The five atoms
that remain after the spike all read zero on the spike axis, so their sum reads
zero there and the excess reads `-1`.

Over the reals the mirror statement is false at every primitive tie, by
`Gtz.totalGapReading_lt_one_of_isPrimitiveDesign_of_isTie_sixThree`.  The
per-atom five-set clause is therefore a real-only ingredient, and every chain
through it consumes the field. -/
theorem not_complexDominates_complexHingeSixDesign_erase_spike :
    ¬ ComplexDominates complexHingeSixDesign ((Finset.univ : Finset (Fin 6)).erase 5) := by
  intro hdom
  refine not_posSemidef_of_diag_re_neg (2 : Fin 3) ?_ hdom
  have hsum : (∑ atomLabel ∈ (Finset.univ : Finset (Fin 6)).erase 5,
      complexAtom (complexHingeSixDesign.atom atomLabel)) 2 2 = 0 := by
    rw [Matrix.sum_apply]
    refine Finset.sum_eq_zero ?_
    intro atomLabel hmem
    exact complexAtom_complexHingeSixAtom_apply_two_two atomLabel
      (Finset.ne_of_mem_erase hmem)
  rw [Matrix.sub_apply, hsum, Matrix.one_apply_eq]
  norm_num

/-- **THE WITNESS IS STILL A TIE.**  A five-set refusal says nothing about the
triples, and `Gtz.ComplexIsTie` quantifies over triples alone.  The two facts
stand together, and together they say that the complex witness inhabits a
stratum the real per-atom clause forbids. -/
theorem complexHingeSixDesign_isTie_and_five_set_refuses :
    ComplexIsTie complexHingeSixDesign
      ∧ ¬ ComplexDominates complexHingeSixDesign ((Finset.univ : Finset (Fin 6)).erase 5) :=
  ⟨complexHingeSixDesign_isTie, not_complexDominates_complexHingeSixDesign_erase_spike⟩

end Gtz
