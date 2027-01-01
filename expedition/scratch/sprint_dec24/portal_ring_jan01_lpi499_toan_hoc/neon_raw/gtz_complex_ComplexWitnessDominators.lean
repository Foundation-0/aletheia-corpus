/-
# The complex witness has NO GENERIC DOMINATOR, and the selector carries the realness

`Gtz.gtzWeighted_six_three_of_generic_of_selector` reduces the target cell to two
propositions: `Gtz.GenericDominatorSelectorSixThree`, which says that a primitive
all-heavy `(6,3)` tie carries a dominating triple with three strictly positive
inside pair minors, and `Gtz.GenericStratumClosedSixThree`, which says that such a
triple is absurd.  The second one is a KILL.  The first one is a SELECTION.

This module fences the split.  It computes, in the kernel, every dominating triple
of `Gtz.complexHingeSixDesign`, and it shows that the selector is FALSE over `ℂ`.

## The census

The witness has six atoms.  Five lie in the plane `ℂ² × {0}` and the sixth is the
spike `(0,0,5)`, orthogonal to the other five.  Of the twenty triples EXACTLY
THREE dominate:

    {2,3,5}   inside pair minors  0, 24, 24
    {2,4,5}   inside pair minors  0, 24, 36
    {3,4,5}   inside pair minors  0, 24, 36

`Gtz.complexHingeSix_dominates_iff` is that sentence.  Every dominating triple
contains the spike, and the vanishing minor always sits on the PLANAR pair.

The seventeen refusals split by reason.  Ten triples miss the spike, so their gap
carries `-1` on the third diagonal entry.  Seven triples contain the spike and a
planar pair of strictly negative minor, so their gap has a negative determinant.

## Why the count of three is not the point

The point is the ADJECTIVE.  `Gtz.HasGenericDominator` asks for three strictly
positive inside minors.  Every dominating triple of this witness is anchored, and
the reason is stronger than domination:

  **no triple of this design is generic at all.**

`Gtz.complexHingeSix_planeMinor_nonpos` says that the ten planar pair minors are
each at most zero.  A triple of three distinct labels of `Fin 6` contains at least
two planar labels.  So one inside minor is always at most zero, and
`Gtz.not_complexHingeSix_hasGenericDominator` follows without a domination test.

## What this fences

`Gtz.not_complexGenericDominatorSelectorSixThree` refutes the transport of the
selector.  The consequence for the campaign is a division of labour:

* The generic KILL is VACUOUS over `ℂ`.  It has no complex counterexample to
  answer, because the complex witness supplies no generic dominator to kill.
* The SELECTOR carries one hundred percent of the realness.  Any selector proof
  every ingredient of which survives the passage to `ℂ` admits this design as a
  feasible point.

So a field-blind selector argument cannot exist, and a field-blind generic-stratum
argument is not yet excluded by this witness.  That is the fence a candidate
selector proof must be tested against, in the way the weight lane tests against
`Gtz.cornerFloor_obstruction`.

## The scope of the census

Every theorem here is about ONE design.  The census says that
`Gtz.complexHingeSixDesign` carries three dominating triples and that each one is
anchored.  It does NOT say that every complex `(6,3)` tie behaves that way, and the
campaign has measured a primitive all-heavy complex tie that carries a CORNER
dominator.  That stratum is thin, and an unconstrained search does not reach it.

A fence needs one object, so the scope costs the fence nothing.  Do not read the
census as a classification of complex ties.

`Gtz.not_complexForallPairGapMinorNeZeroSixThree` sharpens the fence to the exact
shape the tree already reduces the selector to.
`Gtz.genericDominatorSelectorSixThree_of_forall_pairGapMinor_ne_zero` derives the
selector from one sentence: no pair of a primitive all-heavy `(6,3)` tie has a
vanishing pair gap minor.  That sentence is FALSE over `ℂ`, at the pair `{2,3}`.

## Which real theorem excludes this design

The five planar atoms and the spike make a TWO-PLANE COVER.  Over `ℝ` the theorem
that forbids that shape at a primitive tie is
`Gtz.sixThree_hasParallelPair_of_isTie_of_twoPlaneCover`.  Its weaker child
`Gtz.card_coplanar_le_three_of_isPrimitiveDesign_of_isTie` caps one plane at three
atoms.  The cap alone already forbids the real analogue of this design, because one
plane here holds five atoms.

The cap does NOT forbid the real analogue of the complex shared-axis trine, which
puts three atoms in each of two planes and sits exactly at the cap.  A lane that
wants to fence both complex witnesses must cite the two-plane theorem, not the cap.

## What was already landed, and what is new

`Gtz/Wave/KOneComplexFeasibility.lean` already proved that every dominating triple
of this design is `K1`: `Gtz.complexHingeSix_every_dominator_isKOne`.  That result
carries the negative half of the census, and this module consumes it.

New here: the exact fifteen-entry minor table, the two remaining dominating
triples, the biconditional census, the generic vocabulary over `ℂ`, and the
refutation of the transported selector.

## Which real-only structure this witness violates

Three real-only structures are landed, and this design violates all three.

* The off-conic clause.  Six atoms of `ℝ³` span `Sym₃(ℝ)` because `6 = 6`, and six
  atoms of `ℂ³` can never span `Herm₃(ℂ)` because `6 < 9`.  The common quadric of
  this design has real dimension FOUR.
* The Bargmann triangle invariant `T = ⟨a,b⟩⟨b,c⟩⟨c,a⟩` of
  `Gtz/Quantitative/RealnessEngine.lean`.  Nine of the twenty triangles carry a
  non-real `T`.  All nine are planar.  Each of the three DOMINATING triples has
  `T = 0`, because the spike is orthogonal to every planar atom, so the certificate
  does not act through the dominators of this design.
* The per-atom five-set clause, refuted in kernel by
  `Gtz.not_complexDominates_complexHingeSixDesign_erase_spike`.

The equiangular line count `6` in `ℝ³` against `9` in `ℂ³` is NOT one of them.
Section 1 of `Gtz/Quantitative/RealnessEngine.lean` refutes that reading with the
icosahedron.  The two counts share their numerals and nothing else.

A CAVEAT ON THE SECOND STRUCTURE.  "Every triangle invariant is real" is the
classical gauge criterion for a Gram matrix to be diagonally equivalent to a real
one.  That classical input is not mechanized, so the certificate is a candidate
minimal realness axiom and not a step toward the cell.  Part 8 uses it to LOCATE
the defect at this witness, and it claims nothing more.

[VERIFIED by exact symbolic arithmetic over `ℚ(ω, √2, √5)`, not by floating point.
Parseval residual exactly zero.  Leverages `2, 2, 2, 2, 5/2, 25`.  Fifteen pair
minors: three vanish at `{2,3}`, `{2,4}` and `{3,4}`, five are positive at the
spike pairs, and seven are strictly negative.  Of the twenty triples exactly three
dominate, each with gap eigenvalues `0, 2, 24` or `0, 5/2, 24`.
CAUTION: the triple `{0,1,4}` has determinant `17/50 > 0` and smallest eigenvalue
`-1`.  A determinant-only test accepts it.  The spike-free refusal must read the
DIAGONAL, and `Gtz.complexHingeSix_spike_mem_of_dominates` does.]
-/
import Gtz.Wave.KOneComplexFeasibility
import Gtz.Quantitative.RealnessEngine

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1600000

namespace Gtz

open Matrix Complex
open scoped ComplexOrder

variable {m : ℕ}

/-! ## Part 1 — the six leverages, exactly -/

theorem complexHingeSix_leverage_zero : complexLeverage complexHingeSixDesign 0 = 2 := by
  show star (complexHingeSixAtom 0) ⬝ᵥ complexHingeSixAtom 0 = 2
  rw [complexHingeSixAtom_zero, starDot_liftPlane, complexHingeNorm 0]

theorem complexHingeSix_leverage_one : complexLeverage complexHingeSixDesign 1 = 2 := by
  show star (complexHingeSixAtom 1) ⬝ᵥ complexHingeSixAtom 1 = 2
  rw [complexHingeSixAtom_one, starDot_liftPlane, complexHingeNorm 1]

theorem complexHingeSix_leverage_two : complexLeverage complexHingeSixDesign 2 = 2 := by
  show star (complexHingeSixAtom 2) ⬝ᵥ complexHingeSixAtom 2 = 2
  rw [complexHingeSixAtom_two, starDot_liftPlane, complexHingeNorm 2]

theorem complexHingeSix_leverage_three : complexLeverage complexHingeSixDesign 3 = 2 := by
  show star (complexHingeSixAtom 3) ⬝ᵥ complexHingeSixAtom 3 = 2
  rw [complexHingeSixAtom_three, starDot_liftPlane, complexHingeNorm 3]

theorem complexHingeSix_leverage_four : complexLeverage complexHingeSixDesign 4 = 5 / 2 := by
  show star (complexHingeSixAtom 4) ⬝ᵥ complexHingeSixAtom 4 = 5 / 2
  rw [complexHingeSixAtom_four, starDot_liftPlane, spreadAtom_norm]

/-! ## Part 2 — the ten planar pair minors

Each one is the pair excess of the rank-two witness, read through
`Gtz.complexHingeSix_minor_eq_planeExcess`.  Three vanish and seven are strictly
negative. -/

/-- The minor of the pair `{0,1}`. -/
theorem complexHingeSix_minor_zero_one :
    complexPairGapMinor complexHingeSixDesign 0 1 = -11 / 25 := by
  rw [complexHingeSix_minor_eq_planeExcess (by decide) (by decide),
    complexHingePlaneAtom_zero, complexHingePlaneAtom_one,
    complexHingeNorm 0, complexHingeNorm 1, complexHingeOv_zero_one]
  norm_num

/-- The minor of the pair `{0,2}`. -/
theorem complexHingeSix_minor_zero_two :
    complexPairGapMinor complexHingeSixDesign 0 2 = -2 / 5 := by
  rw [complexHingeSix_minor_eq_planeExcess (by decide) (by decide),
    complexHingePlaneAtom_zero, complexHingePlaneAtom_two,
    complexHingeNorm 0, complexHingeNorm 2, complexHingeOv_zero_two]
  norm_num

/-- The minor of the pair `{0,3}`. -/
theorem complexHingeSix_minor_zero_three :
    complexPairGapMinor complexHingeSixDesign 0 3 = -2 / 5 := by
  rw [complexHingeSix_minor_eq_planeExcess (by decide) (by decide),
    complexHingePlaneAtom_zero, complexHingePlaneAtom_three,
    complexHingeNorm 0, complexHingeNorm 3, complexHingeOv_zero_three]
  norm_num

/-- The minor of the pair `{0,4}`, the most negative of the ten. -/
theorem complexHingeSix_minor_zero_four :
    complexPairGapMinor complexHingeSixDesign 0 4 = -17 / 5 := by
  rw [complexHingeSix_minor_eq_planeExcess (by decide) (by decide),
    complexHingePlaneAtom_zero, complexHingePlaneAtom_four,
    complexHingeNorm 0, spreadAtom_norm, complexHingeOv_zero_four]
  norm_num

/-- The minor of the pair `{1,2}`. -/
theorem complexHingeSix_minor_one_two :
    complexPairGapMinor complexHingeSixDesign 1 2 = -2 / 5 := by
  rw [complexHingeSix_minor_eq_planeExcess (by decide) (by decide),
    complexHingePlaneAtom_one, complexHingePlaneAtom_two,
    complexHingeNorm 1, complexHingeNorm 2, complexHingeOv_one_two]
  norm_num

/-- The minor of the pair `{1,3}`. -/
theorem complexHingeSix_minor_one_three :
    complexPairGapMinor complexHingeSixDesign 1 3 = -2 / 5 := by
  rw [complexHingeSix_minor_eq_planeExcess (by decide) (by decide),
    complexHingePlaneAtom_one, complexHingePlaneAtom_three,
    complexHingeNorm 1, complexHingeNorm 3, complexHingeOv_one_three]
  norm_num

/-- The minor of the pair `{1,4}`. -/
theorem complexHingeSix_minor_one_four :
    complexPairGapMinor complexHingeSixDesign 1 4 = -1 := by
  rw [complexHingeSix_minor_eq_planeExcess (by decide) (by decide),
    complexHingePlaneAtom_one, complexHingePlaneAtom_four,
    complexHingeNorm 1, spreadAtom_norm, complexHingeOv_one_four]
  norm_num

/-- **The minor of the pair `{2,3}` VANISHES.**  This is the live pair of the
dominating triple `{2,3,5}`. -/
theorem complexHingeSix_minor_two_three :
    complexPairGapMinor complexHingeSixDesign 2 3 = 0 := by
  rw [complexHingeSix_minor_eq_planeExcess (by decide) (by decide),
    complexHingePlaneAtom_two, complexHingePlaneAtom_three,
    complexHingeNorm 2, complexHingeNorm 3, complexHingeOv_two_three]
  norm_num

/-- **The minor of the pair `{2,4}` VANISHES.**  This is the live pair of the
dominating triple `{2,4,5}`. -/
theorem complexHingeSix_minor_two_four :
    complexPairGapMinor complexHingeSixDesign 2 4 = 0 := by
  rw [complexHingeSix_minor_eq_planeExcess (by decide) (by decide),
    complexHingePlaneAtom_two, complexHingePlaneAtom_four,
    complexHingeNorm 2, spreadAtom_norm, complexHingeOv_two_four]
  norm_num

/-- **The minor of the pair `{3,4}` VANISHES.**  This is the live pair of the
dominating triple `{3,4,5}`. -/
theorem complexHingeSix_minor_three_four :
    complexPairGapMinor complexHingeSixDesign 3 4 = 0 := by
  rw [complexHingeSix_minor_eq_planeExcess (by decide) (by decide),
    complexHingePlaneAtom_three, complexHingePlaneAtom_four,
    complexHingeNorm 3, spreadAtom_norm, complexHingeOv_three_four]
  norm_num

/-! ## Part 3 — the planar minors are at most zero, and exactly three vanish -/

/-- **EVERY PLANAR PAIR MINOR IS AT MOST ZERO.**  The ten values are `-11/25`,
`-2/5` four times, `-17/5`, `-1`, and `0` three times.  The diagonal entries are
`-3` and `-4`, so the statement holds without a distinctness hypothesis. -/
theorem complexHingeSix_planeMinor_nonpos {first second : Fin 6}
    (hfirst : first ≠ 5) (hsecond : second ≠ 5) :
    ∃ value : ℝ, value ≤ 0
      ∧ complexPairGapMinor complexHingeSixDesign first second = ((value : ℝ) : ℂ) := by
  obtain ⟨value, hle, hexcess⟩ := complexHingePlaneExcess_nonpos first second hfirst hsecond
  exact ⟨value, hle, by rw [complexHingeSix_minor_eq_planeExcess hfirst hsecond, hexcess]⟩

/-- **NO PLANAR PAIR MINOR IS STRICTLY POSITIVE.** -/
theorem complexHingeSix_planeMinor_not_pos {first second : Fin 6}
    (hfirst : first ≠ 5) (hsecond : second ≠ 5) :
    ¬ (0 : ℂ) < complexPairGapMinor complexHingeSixDesign first second := by
  intro hpos
  obtain ⟨value, hle, hvalue⟩ := complexHingeSix_planeMinor_nonpos hfirst hsecond
  rw [hvalue] at hpos
  have hreal : (0 : ℝ) < value := by
    have := Complex.lt_def.mp hpos
    simpa using this.1
  linarith

/-! ## Part 4 — a vanishing planar minor names one of three pairs

The seven strictly negative planar pairs refuse.  The three vanishing ones are
`{2,3}`, `{2,4}` and `{3,4}`, and each of them completes to a dominating triple
with the spike. -/

/-- **A VANISHING PLANAR MINOR NAMES ONE OF THREE PAIRS.**  The other seven planar
pairs of distinct labels carry a strictly negative minor. -/
theorem complexHingeSix_livePair_cases {first second : Fin 6}
    (hfirst : first ≠ 5) (hsecond : second ≠ 5) (hdistinct : first ≠ second)
    (hzero : complexPairGapMinor complexHingeSixDesign first second = 0) :
    ({first, second, 5} : Finset (Fin 6)) = {2, 3, 5}
      ∨ ({first, second, 5} : Finset (Fin 6)) = {2, 4, 5}
      ∨ ({first, second, 5} : Finset (Fin 6)) = {3, 4, 5} := by
  fin_cases first <;> fin_cases second
  · exact absurd rfl hdistinct
  ·
    rw [show ((⟨0, by omega⟩ : Fin 6)) = 0 from rfl,
      show ((⟨1, by omega⟩ : Fin 6)) = 1 from rfl] at hzero
    rw [complexHingeSix_minor_zero_one] at hzero
    norm_num at hzero
  ·
    rw [show ((⟨0, by omega⟩ : Fin 6)) = 0 from rfl,
      show ((⟨2, by omega⟩ : Fin 6)) = 2 from rfl] at hzero
    rw [complexHingeSix_minor_zero_two] at hzero
    norm_num at hzero
  ·
    rw [show ((⟨0, by omega⟩ : Fin 6)) = 0 from rfl,
      show ((⟨3, by omega⟩ : Fin 6)) = 3 from rfl] at hzero
    rw [complexHingeSix_minor_zero_three] at hzero
    norm_num at hzero
  ·
    rw [show ((⟨0, by omega⟩ : Fin 6)) = 0 from rfl,
      show ((⟨4, by omega⟩ : Fin 6)) = 4 from rfl] at hzero
    rw [complexHingeSix_minor_zero_four] at hzero
    norm_num at hzero
  · exact absurd rfl hsecond
  ·
    rw [show ((⟨1, by omega⟩ : Fin 6)) = 1 from rfl,
      show ((⟨0, by omega⟩ : Fin 6)) = 0 from rfl] at hzero
    rw [complexPairGapMinor_comm, complexHingeSix_minor_zero_one] at hzero
    norm_num at hzero
  · exact absurd rfl hdistinct
  ·
    rw [show ((⟨1, by omega⟩ : Fin 6)) = 1 from rfl,
      show ((⟨2, by omega⟩ : Fin 6)) = 2 from rfl] at hzero
    rw [complexHingeSix_minor_one_two] at hzero
    norm_num at hzero
  ·
    rw [show ((⟨1, by omega⟩ : Fin 6)) = 1 from rfl,
      show ((⟨3, by omega⟩ : Fin 6)) = 3 from rfl] at hzero
    rw [complexHingeSix_minor_one_three] at hzero
    norm_num at hzero
  ·
    rw [show ((⟨1, by omega⟩ : Fin 6)) = 1 from rfl,
      show ((⟨4, by omega⟩ : Fin 6)) = 4 from rfl] at hzero
    rw [complexHingeSix_minor_one_four] at hzero
    norm_num at hzero
  · exact absurd rfl hsecond
  ·
    rw [show ((⟨2, by omega⟩ : Fin 6)) = 2 from rfl,
      show ((⟨0, by omega⟩ : Fin 6)) = 0 from rfl] at hzero
    rw [complexPairGapMinor_comm, complexHingeSix_minor_zero_two] at hzero
    norm_num at hzero
  ·
    rw [show ((⟨2, by omega⟩ : Fin 6)) = 2 from rfl,
      show ((⟨1, by omega⟩ : Fin 6)) = 1 from rfl] at hzero
    rw [complexPairGapMinor_comm, complexHingeSix_minor_one_two] at hzero
    norm_num at hzero
  · exact absurd rfl hdistinct
  · decide
  · decide
  · exact absurd rfl hsecond
  ·
    rw [show ((⟨3, by omega⟩ : Fin 6)) = 3 from rfl,
      show ((⟨0, by omega⟩ : Fin 6)) = 0 from rfl] at hzero
    rw [complexPairGapMinor_comm, complexHingeSix_minor_zero_three] at hzero
    norm_num at hzero
  ·
    rw [show ((⟨3, by omega⟩ : Fin 6)) = 3 from rfl,
      show ((⟨1, by omega⟩ : Fin 6)) = 1 from rfl] at hzero
    rw [complexPairGapMinor_comm, complexHingeSix_minor_one_three] at hzero
    norm_num at hzero
  · decide
  · exact absurd rfl hdistinct
  · decide
  · exact absurd rfl hsecond
  ·
    rw [show ((⟨4, by omega⟩ : Fin 6)) = 4 from rfl,
      show ((⟨0, by omega⟩ : Fin 6)) = 0 from rfl] at hzero
    rw [complexPairGapMinor_comm, complexHingeSix_minor_zero_four] at hzero
    norm_num at hzero
  ·
    rw [show ((⟨4, by omega⟩ : Fin 6)) = 4 from rfl,
      show ((⟨1, by omega⟩ : Fin 6)) = 1 from rfl] at hzero
    rw [complexPairGapMinor_comm, complexHingeSix_minor_one_four] at hzero
    norm_num at hzero
  · decide
  · decide
  · exact absurd rfl hdistinct
  · exact absurd rfl hsecond
  · exact absurd rfl hfirst
  · exact absurd rfl hfirst
  · exact absurd rfl hfirst
  · exact absurd rfl hfirst
  · exact absurd rfl hfirst
  · exact absurd rfl hsecond

/-! ## Part 5 — the two remaining dominating triples

`Gtz.complexHingeSixDominates` already carries `{2,3,5}`.  Each of the two others
has the same shape: the planar block is a single rank-one atom, and the third axis
carries `24`. -/

/-- **THE RANK-ONE ATOM OF A THIRD-AXIS VECTOR.**  Only the corner entry survives.
The two dominating gaps below carry `√24` on that axis. -/
theorem complexAtom_thirdAxis (value : ℂ) :
    complexAtom ![0, 0, value] = !![0, 0, 0; 0, 0, 0; 0, 0, value * (starRingEnd ℂ) value] := by
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [complexAtom, Matrix.vecMulVec_apply]

/-- The gap of `{2,4,5}` is a sum of two rank-one atoms.  The planar block is
`[[2, -ω], [-ω², 1/2]]`, which is `v v*` with `v = (√2, -ω²√2/2)`. -/
theorem complexHingeSixGap_dominating_two_four :
    complexAtom (complexHingeSixAtom 2)
        + (complexAtom (complexHingeSixAtom 4) + complexAtom (complexHingeSixAtom 5)) - 1
      = complexAtom (liftPlane ![rootTwoAmp, -(omegaRoot ^ 2 * rootTwoAmp / 2)])
        + complexAtom ![0, 0, rootTwentyFourAmp] := by
  rw [complexHingeSixAtom_two, complexHingeSixAtom_four, complexHingeSixAtom_five,
    complexAtom_liftPlane, complexAtom_liftPlane, complexAtom_liftPlane, complexAtom_spike,
    complexAtom_thirdAxis]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [complexHingeAtom_two, spreadAtom,
      Complex.conj_ofNat, rootTwoAmp_conj, omegaRoot_conj_eq, omegaRoot_sq_conj,
      rootTwentyFourAmp_conj]
  · linear_combination omegaRoot_pair + ((1 + omegaRoot) / 2) * rootTwoAmp_sq
  · linear_combination omegaRoot_pair + ((1 + omegaRoot ^ 2) / 2) * rootTwoAmp_sq
  · linear_combination ((4 - rootTwoAmp * rootTwoAmp) / 4) * omegaRoot_cube
  · linear_combination -rootTwentyFourAmp_sq

/-- The gap of `{3,4,5}` is a sum of two rank-one atoms.  The planar block is
`[[2, -ω²], [-ω, 1/2]]`, which is `v v*` with `v = (√2, -ω√2/2)`. -/
theorem complexHingeSixGap_dominating_three_four :
    complexAtom (complexHingeSixAtom 3)
        + (complexAtom (complexHingeSixAtom 4) + complexAtom (complexHingeSixAtom 5)) - 1
      = complexAtom (liftPlane ![rootTwoAmp, -(omegaRoot * rootTwoAmp / 2)])
        + complexAtom ![0, 0, rootTwentyFourAmp] := by
  rw [complexHingeSixAtom_three, complexHingeSixAtom_four, complexHingeSixAtom_five,
    complexAtom_liftPlane, complexAtom_liftPlane, complexAtom_liftPlane, complexAtom_spike,
    complexAtom_thirdAxis]
  ext rowIndex colIndex
  fin_cases rowIndex <;> fin_cases colIndex <;>
    simp [complexHingeAtom_three, spreadAtom,
      Complex.conj_ofNat, rootTwoAmp_conj, omegaRoot_conj_eq, omegaRoot_sq_conj,
      rootTwentyFourAmp_conj]
  · linear_combination omegaRoot_pair + ((1 + omegaRoot ^ 2) / 2) * rootTwoAmp_sq
  · linear_combination omegaRoot_pair + ((1 + omegaRoot) / 2) * rootTwoAmp_sq
  · linear_combination ((4 - rootTwoAmp * rootTwoAmp) / 4) * omegaRoot_cube
  · linear_combination -rootTwentyFourAmp_sq

/-- **`{2,4,5}` DOMINATES.** -/
theorem complexHingeSixDominates_two_four :
    ComplexDominates complexHingeSixDesign {2, 4, 5} := by
  show ((∑ atomLabel ∈ ({2, 4, 5} : Finset (Fin 6)),
    complexAtom (complexHingeSixAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    complexHingeSixGap_dominating_two_four]
  exact (complexAtom_posSemidef _).add (complexAtom_posSemidef _)

/-- **`{3,4,5}` DOMINATES.** -/
theorem complexHingeSixDominates_three_four :
    ComplexDominates complexHingeSixDesign {3, 4, 5} := by
  show ((∑ atomLabel ∈ ({3, 4, 5} : Finset (Fin 6)),
    complexAtom (complexHingeSixAtom atomLabel)) - 1).PosSemidef
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    complexHingeSixGap_dominating_three_four]
  exact (complexAtom_posSemidef _).add (complexAtom_posSemidef _)

/-! ## Part 6 — the census -/

/-- **THE CENSUS.**  Of the twenty triples of `Fin 6`, exactly three dominate:
`{2,3,5}`, `{2,4,5}` and `{3,4,5}`.

The forward direction spends `Gtz.complexHingeSix_every_dominator_isKOne`, which
puts the spike in every dominating triple and makes the remaining pair minor
vanish, and then `Gtz.complexHingeSix_livePair_cases`, which names the pair.  The
backward direction is the three explicit rank-one decompositions. -/
theorem complexHingeSix_dominates_iff {selected : Finset (Fin 6)} (hcard : selected.card = 3) :
    ComplexDominates complexHingeSixDesign selected
      ↔ selected = {2, 3, 5} ∨ selected = {2, 4, 5} ∨ selected = {3, 4, 5} := by
  constructor
  · intro hdominates
    obtain ⟨liveLeft, liveRight, hleft, hright, hne, hsel, hzero, _, _⟩ :=
      complexHingeSix_every_dominator_isKOne hcard hdominates
    rw [hsel]
    exact complexHingeSix_livePair_cases hleft hright hne hzero
  · rintro (rfl | rfl | rfl)
    · exact complexHingeSixDominates
    · exact complexHingeSixDominates_two_four
    · exact complexHingeSixDominates_three_four

/-! ## Part 7 — the generic dominator over `ℂ`, and the selector -/

/-- **A COMPLEX GENERIC DOMINATOR.**  The word-for-word transport of
`Gtz.HasGenericDominator`: a dominating triple whose three inside pair minors are
each strictly positive. -/
def ComplexHasGenericDominator (D : ComplexWeightedDesign m 3) : Prop :=
  ∃ x y z : Fin m, x ≠ y ∧ x ≠ z ∧ y ≠ z
    ∧ ComplexDominates D ({x, y, z} : Finset (Fin m))
    ∧ 0 < complexPairGapMinor D x y
    ∧ 0 < complexPairGapMinor D x z
    ∧ 0 < complexPairGapMinor D y z

/-- **NO TRIPLE OF THE WITNESS IS GENERIC.**  This is stronger than the failure of
a generic DOMINATOR, because it needs no domination test.  Three distinct labels of
`Fin 6` contain at least two planar labels, and every planar pair minor is at most
zero. -/
theorem complexHingeSix_no_generic_triple {x y z : Fin 6}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ¬ (0 < complexPairGapMinor complexHingeSixDesign x y
        ∧ 0 < complexPairGapMinor complexHingeSixDesign x z
        ∧ 0 < complexPairGapMinor complexHingeSixDesign y z) := by
  rintro ⟨hXY, hXZ, hYZ⟩
  by_cases hx : x = 5
  · subst hx
    exact complexHingeSix_planeMinor_not_pos (Ne.symm hxy) (Ne.symm hxz) hYZ
  · by_cases hy : y = 5
    · subst hy
      exact complexHingeSix_planeMinor_not_pos hx (Ne.symm hyz) hXZ
    · exact complexHingeSix_planeMinor_not_pos hx hy hXY

/-- **THE COMPLEX WITNESS HAS NO GENERIC DOMINATOR.**  This is the fence.  The
generic stratum entry of `Gtz.gtzWeighted_six_three_of_generic_of_selector` has no
complex counterexample to answer, because the complex witness supplies no generic
dominator at all. -/
theorem not_complexHingeSix_hasGenericDominator :
    ¬ ComplexHasGenericDominator complexHingeSixDesign := by
  rintro ⟨x, y, z, hxy, hxz, hyz, _, hXY, hXZ, hYZ⟩
  exact complexHingeSix_no_generic_triple hxy hxz hyz ⟨hXY, hXZ, hYZ⟩

/-- **THE TRANSPORTED SELECTOR.**  The word-for-word transport of
`Gtz.GenericDominatorSelectorSixThree`.  Primitivity reads as the absence of a
parallel pair, and the all-heavy clause reads as a leverage strictly above one. -/
def ComplexGenericDominatorSelectorSixThree : Prop :=
  ∀ D : ComplexWeightedDesign 6 3, ComplexIsTie D → ¬ ComplexHasParallelPair D →
    (∀ atomLabel : Fin 6, (1 : ℂ) < complexLeverage D atomLabel) →
    ComplexHasGenericDominator D

/-- **THE SELECTOR IS FALSE OVER `ℂ`.**

CONSEQUENCE FOR THE CAMPAIGN.  `Gtz.gtzWeighted_six_three_of_generic_of_selector`
splits the target cell into a SELECTION and a KILL.  This theorem shows that the
two halves carry the field question in a very unequal way.  Every ingredient of a
selector proof must fail over `ℂ`, because `Gtz.complexHingeSixDesign` satisfies
every hypothesis of the transported selector and refutes its conclusion.  The
generic KILL keeps no such obligation at this witness.

So the selector carries the realness, and a candidate selector proof must be tested
against this design before it is believed. -/
theorem not_complexGenericDominatorSelectorSixThree :
    ¬ ComplexGenericDominatorSelectorSixThree :=
  fun hselect => not_complexHingeSix_hasGenericDominator
    (hselect complexHingeSixDesign complexHingeSixDesign_isTie
      not_complexHingeSixDesign_hasParallelPair complexHingeSix_allHeavy)

/-- **THE TRANSPORTED MINOR HYPOTHESIS.**  The transport of the hypothesis of
`Gtz.genericDominatorSelectorSixThree_of_forall_pairGapMinor_ne_zero`, which is the
shape the tree already reduces the selector to. -/
def ComplexForallPairGapMinorNeZeroSixThree : Prop :=
  ∀ D : ComplexWeightedDesign 6 3, ComplexIsTie D → ¬ ComplexHasParallelPair D →
    (∀ atomLabel : Fin 6, (1 : ℂ) < complexLeverage D atomLabel) →
    ∀ first second : Fin 6, first ≠ second → complexPairGapMinor D first second ≠ 0

/-- **THE MINOR HYPOTHESIS IS FALSE OVER `ℂ`, AT THE PAIR `{2,3}`.**

This is the sharpest form of the fence.  The tree derives the selector from one
sentence, that no pair of a primitive all-heavy `(6,3)` tie has a vanishing pair gap
minor.  `Gtz.complexHingeSixDesign` satisfies every hypothesis of that sentence and
refutes its conclusion, so the sentence needs a real ingredient. -/
theorem not_complexForallPairGapMinorNeZeroSixThree :
    ¬ ComplexForallPairGapMinorNeZeroSixThree := fun hne =>
  hne complexHingeSixDesign complexHingeSixDesign_isTie
    not_complexHingeSixDesign_hasParallelPair complexHingeSix_allHeavy 2 3 (by decide)
    complexHingeSix_minor_two_three

/-! ## Part 8 — where the Bargmann phase sits, and where it does not

`Gtz/Quantitative/RealnessEngine.lean` designates the Bargmann triangle invariant
`T = ⟨a,b⟩⟨b,c⟩⟨c,a⟩` as the realness separator.  This part locates it at the
witness, and the location is a NEGATIVE result for the selector lane. -/

/-- **EVERY TRIANGLE THROUGH THE SPIKE HAS A VANISHING BARGMANN INVARIANT.**  The
spike is orthogonal to every planar atom, so one factor of the product is zero. -/
theorem complexHingeSix_bargmann_spike_eq_zero {first second : Fin 6}
    (hsecond : second ≠ 5) :
    triangleBargmann (complexHingeSixAtom first) (complexHingeSixAtom second)
      (complexHingeSixAtom 5) = 0 := by
  rw [triangleBargmann, complexHingeSixOrth second hsecond]
  ring

/-- **THE THREE DOMINATING TRIPLES CARRY A REAL BARGMANN INVARIANT.**

This is the negative result.  Each dominating triple of this witness contains the
spike, so its invariant is zero and its imaginary part vanishes.  The realness
certificate of `Gtz.HasRealTriangleBargmann` does NOT act through the dominators of
this design, and a selector argument cannot read the field from them. -/
theorem complexHingeSix_bargmann_dominator_im_eq_zero {first second : Fin 6}
    (hsecond : second ≠ 5) :
    (triangleBargmann (complexHingeSixAtom first) (complexHingeSixAtom second)
      (complexHingeSixAtom 5)).im = 0 := by
  rw [complexHingeSix_bargmann_spike_eq_zero hsecond]
  simp

/-- The pairing of the atoms `2` and `3`. -/
theorem complexHingeSix_pairing_two_three :
    star (complexHingeSixAtom 2) ⬝ᵥ complexHingeSixAtom 3 = 1 + omegaRoot := by
  rw [complexHingeSixAtom_two, complexHingeSixAtom_three, starDot_liftPlane,
    complexHingeAtom_two, complexHingeAtom_three, starDot_pair]
  simp only [map_one, omegaRoot_conj_eq]
  linear_combination omegaRoot * omegaRoot_cube

/-- The pairing of the atoms `3` and `4`. -/
theorem complexHingeSix_pairing_three_four :
    star (complexHingeSixAtom 3) ⬝ᵥ complexHingeSixAtom 4
      = rootTwoAmp + omegaRoot * rootTwoAmp / 2 := by
  rw [complexHingeSixAtom_three, complexHingeSixAtom_four, starDot_liftPlane,
    complexHingeAtom_three, spreadAtom, starDot_pair]
  simp only [map_one, omegaRoot_sq_conj, map_mul, map_div₀, rootTwoAmp_conj,
    Complex.conj_ofNat]
  ring

/-- The pairing of the atoms `4` and `2`. -/
theorem complexHingeSix_pairing_four_two :
    star (complexHingeSixAtom 4) ⬝ᵥ complexHingeSixAtom 2
      = rootTwoAmp + omegaRoot * rootTwoAmp / 2 := by
  rw [complexHingeSixAtom_four, complexHingeSixAtom_two, starDot_liftPlane,
    complexHingeAtom_two, spreadAtom, starDot_pair]
  simp only [map_one, map_mul, map_div₀, rootTwoAmp_conj, Complex.conj_ofNat]
  ring

/-- **THE BARGMANN INVARIANT OF THE VANISHING-MINOR TRIANGLE.**  The three pairs of
vanishing minor are `{2,3}`, `{2,4}` and `{3,4}`, and together they make the
triangle `{2,3,4}`.  Its invariant is `(3/2)·ω`, and the two square roots cancel
exactly. -/
theorem complexHingeSix_bargmann_two_three_four :
    triangleBargmann (complexHingeSixAtom 2) (complexHingeSixAtom 3)
      (complexHingeSixAtom 4) = 3 / 2 * omegaRoot := by
  rw [triangleBargmann, complexHingeSix_pairing_two_three,
    complexHingeSix_pairing_three_four, complexHingeSix_pairing_four_two]
  linear_combination ((1 + omegaRoot) * (2 + omegaRoot) ^ 2 / 4) * rootTwoAmp_sq
    + ((1 : ℂ) / 2) * omegaRoot_cube
    + ((5 : ℂ) / 2) * omegaRoot_pair

/-- A primitive cube root of unity differs from its square. -/
theorem omegaRoot_ne_sq : omegaRoot ≠ omegaRoot ^ 2 := by
  intro heq
  have hval : omegaRoot = -(1 / 2) := by
    have hpair := omegaRoot_pair
    rw [← heq] at hpair
    linear_combination hpair / 2
  have hcube := omegaRoot_cube
  rw [hval] at hcube
  norm_num at hcube

/-- **THE VANISHING-MINOR TRIANGLE CARRIES THE PHASE.**  The invariant of `{2,3,4}`
is not real, so the witness fails `Gtz.HasRealTriangleBargmann`.

Read together with `Gtz.complexHingeSix_bargmann_dominator_im_eq_zero`, this places
the realness defect exactly.  The phase sits on the triangle made by the three
vanishing pair minors, and that triangle does NOT dominate.  The dominating triples
carry no phase at all. -/
theorem complexHingeSix_bargmann_two_three_four_im_ne_zero :
    (triangleBargmann (complexHingeSixAtom 2) (complexHingeSixAtom 3)
      (complexHingeSixAtom 4)).im ≠ 0 := by
  intro him
  have hconj := Complex.conj_eq_iff_im.mpr him
  rw [complexHingeSix_bargmann_two_three_four] at hconj
  rw [map_mul, map_div₀, Complex.conj_ofNat, Complex.conj_ofNat,
    omegaRoot_conj_eq] at hconj
  exact omegaRoot_ne_sq (by linear_combination (-2 / 3 : ℂ) * hconj)

/-- **THE WITNESS FAILS THE REALNESS CERTIFICATE.** -/
theorem not_complexHingeSix_hasRealTriangleBargmann :
    ¬ HasRealTriangleBargmann complexHingeSixAtom := fun hreal =>
  complexHingeSix_bargmann_two_three_four_im_ne_zero (hreal 2 3 4)

/-- **THE FEASIBLE POINT, PACKAGED FOR THE SELECTOR LANE.**  Every clause a
field-blind selector could read, at one design: it is an exact complex tie, it has
no parallel pair, it is all-heavy, exactly three of its twenty triples dominate,
and no triple of it is generic. -/
theorem complexHingeSix_selector_feasible_point :
    ComplexIsTie complexHingeSixDesign
      ∧ ¬ ComplexHasParallelPair complexHingeSixDesign
      ∧ (∀ atomLabel : Fin 6, (1 : ℂ) < complexLeverage complexHingeSixDesign atomLabel)
      ∧ (∀ selected : Finset (Fin 6), selected.card = 3 →
          (ComplexDominates complexHingeSixDesign selected
            ↔ selected = {2, 3, 5} ∨ selected = {2, 4, 5} ∨ selected = {3, 4, 5}))
      ∧ ¬ ComplexHasGenericDominator complexHingeSixDesign :=
  ⟨complexHingeSixDesign_isTie, not_complexHingeSixDesign_hasParallelPair,
    complexHingeSix_allHeavy, fun _ hcard => complexHingeSix_dominates_iff hcard,
    not_complexHingeSix_hasGenericDominator⟩

end Gtz
