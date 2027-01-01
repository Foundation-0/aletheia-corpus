/-
# The spike ladder carries an ATTAINED value to a tie one rank up

## What this module proves

`Gtz/Complex/HesseMarginAttained.lean` builds the one-spike padding
`Gtz.spikePaddedDesign` and carries the value bound up the ladder.  It carries
nothing else, and its own header records the gap: the matching `≥` "would need the
sub-design's ATTAINMENT, which is not carried through the ladder".

This module carries exactly that.  Let `D` be a complex `(size, rank)` design
whose best-subset value is ATTAINED: some `rank`-subset dominates at level `v`,
and none dominates above `v`.  Pad with a spike of weight `1 - v`.  Then

  **`Gtz.complexIsTie_spikePaddedDesign`** -- the padded `(size + 1, rank + 1)`
  design is an EXACT TIE, and

  **`Gtz.not_complexHasParallelPair_spikePaddedDesign`** -- it inherits the
  sub-design's parallel-freeness, because the spike is orthogonal to every
  flattened atom and no flattened atom is null.

Hence **`Gtz.not_complexHingeHoldsAtSize_succ_of_attained`**: the complex hinge is
FALSE at `(size + 1, rank + 1)`.

## Why the level is forced

The padded gap of a `(rank+1)`-subset that holds the spike is, in the quadratic
form,

    `(1/(1-w)) . [ Q_T(x) - (1-w) |x|^2 ]  +  (1/w - 1) |x_last|^2` ,

where `Q_T` is the sub-design's own form on the first `rank` coordinates.  So the
padded subset dominates exactly when the sub-design's subset dominates at level
`1 - w`, and dominates STRICTLY exactly when it dominates strictly at that level.
Setting `w = 1 - v` puts the whole ladder at the attained level: the attaining
subset gives a weak dominator, and the value bound refuses every strict one.

A `(rank+1)`-subset that MISSES the spike reads `-1` on the last diagonal entry,
because every flattened atom is zero there.  That kills it outright.

## The instance

`Gtz.hesseDesign` is a `(9,3)` complex design whose value
`3(1 - cos 2 pi / 9)` is attained at the triple `{0,1,3}`
(`Gtz.hesse_bindingTriple_dominatesAtLevel` and `Gtz.hesseDesign_valueAtMost`),
with every pair overlap `9/4` against squared lengths `3`, so no two atoms are
parallel.  Padding it gives

  **`Gtz.not_complexHingeHoldsAtSize_ten_four`** -- the complex hinge is FALSE at
  `(10,4)`, the THRESHOLD CELL of rank four.

That is the cell of `Skeleton.obligationThresholdCellHingeRankFourAndUp` at its
first rank.  The registry axiom is therefore REAL-ONLY at that cell, exactly as
`Gtz.not_complexHingeHoldsAtSize_six_three` makes the rank-three frontier
real-only.  Any proof of it must use a property of `ℝ` that fails over `ℂ`.

## What is NOT proved here

Nothing about `(8,4)` or `(9,4)`.  The ladder needs a complex `(7,3)` or `(8,3)`
design with an ATTAINED value below one, and the tree carries an attained value
only at the Hesse `(9,3)` and the trine `(6,3)`.  The trine gives `(7,4)`.
-/
import Gtz.Complex.SpikePaddingLadder
import Gtz.Complex.ComplexHingeRefutation

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3200000

namespace Gtz

open Matrix Finset
open scoped ComplexOrder

variable {size rank : ℕ}

/-! ## Part 1 -- the two readings of a padded atom -/

/-- The first `rank` coordinates of a probe of the padded space. -/
def lowerProbe {rank : ℕ} (probe : Fin (rank + 1) → ℂ) : Fin rank → ℂ :=
  fun slot => probe (Fin.castSucc slot)

/-- **A FLATTENED ATOM READS ONLY THE OLD COORDINATES**, scaled. -/
theorem starDot_flattenedAtom (spikeWeight : ℝ) (vector : Fin rank → ℂ)
    (probe : Fin (rank + 1) → ℂ) :
    star (flattenedAtom spikeWeight vector) ⬝ᵥ probe
      = (star vector ⬝ᵥ lowerProbe probe)
        / ((Real.sqrt (1 - spikeWeight) : ℝ) : ℂ) := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Pi.star_apply, flattenedAtom, Fin.snoc_castSucc, Fin.snoc_last, star_zero,
    zero_mul, add_zero, RCLike.star_def, map_div₀, Complex.conj_ofReal]
  rw [dotProduct, Finset.sum_div]
  refine Finset.sum_congr rfl fun slot _ => ?_
  rw [lowerProbe, Pi.star_apply, RCLike.star_def]
  ring

/-- **THE SPIKE READS ONLY THE NEW COORDINATE**, scaled. -/
theorem starDot_spikeAtom (spikeWeight : ℝ) (probe : Fin (rank + 1) → ℂ) :
    star (spikeAtom (rank := rank) spikeWeight) ⬝ᵥ probe
      = probe (Fin.last rank) / ((Real.sqrt spikeWeight : ℝ) : ℂ) := by
  rw [dotProduct, Fin.sum_univ_castSucc]
  simp only [Pi.star_apply, spikeAtom, Fin.snoc_castSucc, Fin.snoc_last, star_zero,
    zero_mul, RCLike.star_def, map_div₀, map_one, Complex.conj_ofReal]
  rw [Finset.sum_const_zero, zero_add]
  ring

/-! ## Part 2 -- the quadratic form of a gap

`Gtz.quadForm_complexAtom` already reads a rank-one atom.  A subset gap is the
sum of those readings against the probe's own squared length. -/

/-- **THE QUADRATIC FORM OF A SUBSET GAP AT A LEVEL.** -/
theorem quadForm_gapAtLevel {ambient count : ℕ} (atoms : Fin count → (Fin ambient → ℂ))
    (selected : Finset (Fin count)) (level : ℝ) (probe : Fin ambient → ℂ) :
    star probe ⬝ᵥ ((∑ label ∈ selected, complexAtom (atoms label)
        - ((level : ℝ) : ℂ) • (1 : Matrix (Fin ambient) (Fin ambient) ℂ)) *ᵥ probe)
      = (∑ label ∈ selected,
          ((Complex.normSq (star (atoms label) ⬝ᵥ probe) : ℝ) : ℂ))
        - ((level : ℝ) : ℂ) * (star probe ⬝ᵥ probe) := by
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  congr 1
  exact Finset.sum_congr rfl fun label _ => quadForm_complexAtom (atoms label) probe

/-- The unit-level reading, which is the shape `Gtz.ComplexDominates` uses. -/
theorem quadForm_gap {ambient count : ℕ} (atoms : Fin count → (Fin ambient → ℂ))
    (selected : Finset (Fin count)) (probe : Fin ambient → ℂ) :
    star probe ⬝ᵥ ((∑ label ∈ selected, complexAtom (atoms label)
        - (1 : Matrix (Fin ambient) (Fin ambient) ℂ)) *ᵥ probe)
      = (∑ label ∈ selected,
          ((Complex.normSq (star (atoms label) ⬝ᵥ probe) : ℝ) : ℂ))
        - star probe ⬝ᵥ probe := by
  have hstep := quadForm_gapAtLevel atoms selected 1 probe
  simpa using hstep

/-- A subset gap at a level is Hermitian. -/
theorem isHermitian_gapAtLevel {ambient count : ℕ} (atoms : Fin count → (Fin ambient → ℂ))
    (selected : Finset (Fin count)) (level : ℝ) :
    (∑ label ∈ selected, complexAtom (atoms label)
      - ((level : ℝ) : ℂ) • (1 : Matrix (Fin ambient) (Fin ambient) ℂ)).IsHermitian := by
  refine Matrix.IsHermitian.sub ?_ ?_
  · exact (Matrix.posSemidef_sum selected fun label _ =>
      complexAtom_posSemidef (atoms label)).1
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul]
    simp [Matrix.conjTranspose_one, Complex.conj_ofReal]

/-! ## Part 3 -- the padded gap, in the quadratic form

Every padded atom reads only one side of the split: a flattened atom reads the old
coordinates, the spike reads the new one.  So the padded gap's form is the old
gap's form at the level `1 - spikeWeight`, scaled, plus a positive multiple of the
last coordinate's squared modulus. -/

/-- Splitting a sum over a padded subset that holds the spike. -/
theorem sum_over_padded_subset {Target : Type*} [AddCommMonoid Target] {ambient : ℕ}
    (selected : Finset (Fin (ambient + 1))) (hmem : Fin.last ambient ∈ selected)
    (summand : Fin (ambient + 1) → Target) :
    ∑ label ∈ selected, summand label
      = (∑ slot ∈ selected.preimage Fin.castSucc
            (Fin.castSucc_injective ambient).injOn, summand (Fin.castSucc slot))
        + summand (Fin.last ambient) := by
  classical
  have himage : (selected.preimage Fin.castSucc
      (Fin.castSucc_injective ambient).injOn).image Fin.castSucc
      = selected.erase (Fin.last ambient) := by
    ext label
    simp only [Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
    constructor
    · rintro ⟨slot, hslot, rfl⟩
      exact ⟨(Fin.castSucc_lt_last slot).ne, hslot⟩
    · rintro ⟨hne, hlabel⟩
      obtain ⟨slot, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
      exact ⟨slot, hlabel, rfl⟩
  rw [← Finset.sum_erase_add selected summand hmem, ← himage,
    Finset.sum_image fun left _ right _ hlr => Fin.castSucc_injective ambient hlr]

/-- The preimage of a padded subset that holds the spike has one label fewer. -/
theorem card_preimage_of_padded_subset {ambient count : ℕ}
    (selected : Finset (Fin (ambient + 1))) (hmem : Fin.last ambient ∈ selected)
    (hcard : selected.card = count + 1) :
    (selected.preimage Fin.castSucc
      (Fin.castSucc_injective ambient).injOn).card = count := by
  classical
  have himage : (selected.preimage Fin.castSucc
      (Fin.castSucc_injective ambient).injOn).image Fin.castSucc
      = selected.erase (Fin.last ambient) := by
    ext label
    simp only [Finset.mem_image, Finset.mem_preimage, Finset.mem_erase]
    constructor
    · rintro ⟨slot, hslot, rfl⟩
      exact ⟨(Fin.castSucc_lt_last slot).ne, hslot⟩
    · rintro ⟨hne, hlabel⟩
      obtain ⟨slot, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
      exact ⟨slot, hlabel, rfl⟩
  have hcards := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ (Fin.castSucc_injective ambient),
    Finset.card_erase_of_mem hmem, hcard] at hcards
  omega

/-- **THE FLATTENED READING**, in squared modulus. -/
theorem normSq_starDot_flattenedAtom {spikeWeight : ℝ} (hhigh : spikeWeight < 1)
    (vector : Fin rank → ℂ) (probe : Fin (rank + 1) → ℂ) :
    Complex.normSq (star (flattenedAtom spikeWeight vector) ⬝ᵥ probe)
      = Complex.normSq (star vector ⬝ᵥ lowerProbe probe) / (1 - spikeWeight) := by
  have hgapPos : (0 : ℝ) < 1 - spikeWeight := by linarith
  rw [starDot_flattenedAtom, Complex.normSq_div, Complex.normSq_ofReal,
    Real.mul_self_sqrt hgapPos.le]

/-- **THE SPIKE READING**, in squared modulus. -/
theorem normSq_starDot_spikeAtom {spikeWeight : ℝ} (hlow : 0 < spikeWeight)
    (probe : Fin (rank + 1) → ℂ) :
    Complex.normSq (star (spikeAtom (rank := rank) spikeWeight) ⬝ᵥ probe)
      = Complex.normSq (probe (Fin.last rank)) / spikeWeight := by
  rw [starDot_spikeAtom, Complex.normSq_div, Complex.normSq_ofReal,
    Real.mul_self_sqrt hlow.le]

/-! ## Part 4 -- the gap in real arithmetic

Every quantity in a gap's quadratic form is a squared modulus, so the whole form
is the cast of one real expression.  Reading it there keeps the order arithmetic
in `ℝ`. -/

/-- The squared length of a probe, as a real. -/
noncomputable def probeNormSq {ambient : ℕ} (probe : Fin ambient → ℂ) : ℝ :=
  ∑ coord, Complex.normSq (probe coord)

theorem starDot_self_eq_probeNormSq {ambient : ℕ} (probe : Fin ambient → ℂ) :
    star probe ⬝ᵥ probe = ((probeNormSq probe : ℝ) : ℂ) := by
  rw [dotProduct, probeNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun coord _ => ?_
  rw [Pi.star_apply, RCLike.star_def, Complex.normSq_eq_conj_mul_self]

/-- The gap's quadratic form, as a real. -/
noncomputable def gapQuad {ambient count : ℕ} (atoms : Fin count → (Fin ambient → ℂ))
    (selected : Finset (Fin count)) (level : ℝ) (probe : Fin ambient → ℂ) : ℝ :=
  (∑ label ∈ selected, Complex.normSq (star (atoms label) ⬝ᵥ probe))
    - level * probeNormSq probe

theorem quadForm_gapAtLevel_eq_ofReal {ambient count : ℕ}
    (atoms : Fin count → (Fin ambient → ℂ)) (selected : Finset (Fin count)) (level : ℝ)
    (probe : Fin ambient → ℂ) :
    star probe ⬝ᵥ ((∑ label ∈ selected, complexAtom (atoms label)
        - ((level : ℝ) : ℂ) • (1 : Matrix (Fin ambient) (Fin ambient) ℂ)) *ᵥ probe)
      = ((gapQuad atoms selected level probe : ℝ) : ℂ) := by
  rw [quadForm_gapAtLevel, starDot_self_eq_probeNormSq, gapQuad]
  push_cast
  ring

/-- **POSITIVE SEMIDEFINITENESS IS A REAL INEQUALITY AT EVERY PROBE.** -/
theorem posSemidef_gapAtLevel_iff {ambient count : ℕ}
    (atoms : Fin count → (Fin ambient → ℂ)) (selected : Finset (Fin count)) (level : ℝ) :
    (∑ label ∈ selected, complexAtom (atoms label)
        - ((level : ℝ) : ℂ) • (1 : Matrix (Fin ambient) (Fin ambient) ℂ)).PosSemidef
      ↔ ∀ probe : Fin ambient → ℂ, 0 ≤ gapQuad atoms selected level probe := by
  constructor
  · intro hpsd probe
    have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 probe
    rw [quadForm_gapAtLevel_eq_ofReal, Complex.zero_le_real] at hquad
    exact hquad
  · intro hall
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_gapAtLevel atoms selected level, fun probe => ?_⟩
    rw [quadForm_gapAtLevel_eq_ofReal, Complex.zero_le_real]
    exact hall probe

/-- **POSITIVE DEFINITENESS IS A STRICT REAL INEQUALITY AT EVERY NONZERO PROBE.** -/
theorem posDef_gapAtLevel_iff {ambient count : ℕ}
    (atoms : Fin count → (Fin ambient → ℂ)) (selected : Finset (Fin count)) (level : ℝ) :
    (∑ label ∈ selected, complexAtom (atoms label)
        - ((level : ℝ) : ℂ) • (1 : Matrix (Fin ambient) (Fin ambient) ℂ)).PosDef
      ↔ ∀ probe : Fin ambient → ℂ, probe ≠ 0 → 0 < gapQuad atoms selected level probe := by
  constructor
  · intro hpd probe hne
    have hquad := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hne
    rw [quadForm_gapAtLevel_eq_ofReal, Complex.zero_lt_real] at hquad
    exact hquad
  · intro hall
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_gapAtLevel atoms selected level, fun probe hne => ?_⟩
    rw [quadForm_gapAtLevel_eq_ofReal, Complex.zero_lt_real]
    exact hall probe hne

/-- The unit-level gap read at level one. -/
theorem gap_eq_gapAtLevel_one {ambient count : ℕ} (atoms : Fin count → (Fin ambient → ℂ))
    (selected : Finset (Fin count)) :
    (∑ label ∈ selected, complexAtom (atoms label)
        - (1 : Matrix (Fin ambient) (Fin ambient) ℂ))
      = ∑ label ∈ selected, complexAtom (atoms label)
        - (((1 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin ambient) (Fin ambient) ℂ) := by
  norm_num


/-! ## Part 5 -- the padded gap is the old gap at the level `1 - spikeWeight`

One identity carries the whole ladder.  The old atoms read only the old
coordinates and the spike reads only the new one, so the padded form splits with
no cross term. -/

/-- A probe's squared length splits over the old coordinates and the new one. -/
theorem probeNormSq_succ (probe : Fin (rank + 1) → ℂ) :
    probeNormSq probe
      = probeNormSq (lowerProbe probe) + Complex.normSq (probe (Fin.last rank)) := by
  rw [probeNormSq, probeNormSq, Fin.sum_univ_castSucc]
  rfl

/-- **THE LADDER IDENTITY.**  The padded gap's form at unit level is the old gap's
form at level `1 - spikeWeight`, divided by `1 - spikeWeight`, plus a positive
multiple of the new coordinate's squared modulus. -/
theorem gapQuad_spikePadded (design : ComplexWeightedDesign size rank)
    {spikeWeight : ℝ} (hlow : 0 < spikeWeight) (hhigh : spikeWeight < 1)
    {selected : Finset (Fin (size + 1))} (hmem : Fin.last size ∈ selected)
    (probe : Fin (rank + 1) → ℂ) :
    gapQuad (spikePaddedAtom design spikeWeight) selected 1 probe
      = gapQuad design.atom
            (selected.preimage Fin.castSucc (Fin.castSucc_injective size).injOn)
            (1 - spikeWeight) (lowerProbe probe) / (1 - spikeWeight)
        + (1 / spikeWeight - 1) * Complex.normSq (probe (Fin.last rank)) := by
  have hgapPos : (0 : ℝ) < 1 - spikeWeight := by linarith
  have hsplit := sum_over_padded_subset selected hmem
    (fun label => Complex.normSq (star (spikePaddedAtom design spikeWeight label) ⬝ᵥ probe))
  have hold : ∀ slot : Fin size,
      Complex.normSq (star (spikePaddedAtom design spikeWeight (Fin.castSucc slot)) ⬝ᵥ probe)
        = Complex.normSq (star (design.atom slot) ⬝ᵥ lowerProbe probe) / (1 - spikeWeight) := by
    intro slot
    rw [spikePaddedAtom_castSucc, normSq_starDot_flattenedAtom hhigh]
  have hnew : Complex.normSq
      (star (spikePaddedAtom design spikeWeight (Fin.last size)) ⬝ᵥ probe)
      = Complex.normSq (probe (Fin.last rank)) / spikeWeight := by
    rw [spikePaddedAtom_last, normSq_starDot_spikeAtom hlow]
  rw [gapQuad, hsplit, Finset.sum_congr rfl (fun slot _ => hold slot), hnew,
    probeNormSq_succ probe, gapQuad, ← Finset.sum_div]
  field_simp
  ring

/-! ## Part 6 -- the two clauses of the tie -/

/-- **A PADDED SUBSET THAT MISSES THE SPIKE READS MINUS ONE.**  Every flattened atom
is zero on the new coordinate, so the gap's last diagonal entry is `-1`. -/
theorem not_posDef_gap_of_last_notMem (design : ComplexWeightedDesign size rank)
    (spikeWeight : ℝ) {selected : Finset (Fin (size + 1))}
    (hmiss : Fin.last size ∉ selected) :
    ¬ (∑ label ∈ selected, complexAtom (spikePaddedAtom design spikeWeight label)
        - (1 : Matrix (Fin (rank + 1)) (Fin (rank + 1)) ℂ)).PosDef := by
  classical
  refine not_posDef_of_diag_eq_neg_one (index := Fin.last rank) ?_
  have hterm : ∀ label ∈ selected,
      complexAtom (spikePaddedAtom design spikeWeight label) (Fin.last rank) (Fin.last rank)
        = 0 := by
    intro label hlabel
    have hne : label ≠ Fin.last size := fun heq => hmiss (heq ▸ hlabel)
    obtain ⟨slot, rfl⟩ := Fin.eq_castSucc_of_ne_last hne
    rw [spikePaddedAtom_castSucc, complexAtom_apply, flattenedAtom_last, zero_mul]
  rw [Matrix.sub_apply, Matrix.sum_apply, Finset.sum_congr rfl hterm, Finset.sum_const_zero,
    Matrix.one_apply_eq, zero_sub]

/-- **A STRICT PADDED SUBSET FORCES A STRICT OLD SUBSET.**  Probing with a vector
that is zero on the new coordinate blinds the spike, and what is left is the old
gap at level `1 - spikeWeight`. -/
theorem posDef_gapAtLevel_of_posDef_spikePadded (design : ComplexWeightedDesign size rank)
    {spikeWeight : ℝ} (hlow : 0 < spikeWeight) (hhigh : spikeWeight < 1)
    {selected : Finset (Fin (size + 1))} (hmem : Fin.last size ∈ selected)
    (hposDef : (∑ label ∈ selected, complexAtom (spikePaddedAtom design spikeWeight label)
        - (1 : Matrix (Fin (rank + 1)) (Fin (rank + 1)) ℂ)).PosDef) :
    (∑ slot ∈ selected.preimage Fin.castSucc (Fin.castSucc_injective size).injOn,
        complexAtom (design.atom slot)
      - (((1 - spikeWeight : ℝ)) : ℂ) • (1 : Matrix (Fin rank) (Fin rank) ℂ)).PosDef := by
  classical
  have hgapPos : (0 : ℝ) < 1 - spikeWeight := by linarith
  have hupstairs : ∀ probe : Fin (rank + 1) → ℂ, probe ≠ 0 →
      0 < gapQuad (spikePaddedAtom design spikeWeight) selected 1 probe := by
    have hshape : (∑ label ∈ selected, complexAtom (spikePaddedAtom design spikeWeight label)
        - (1 : Matrix (Fin (rank + 1)) (Fin (rank + 1)) ℂ))
        = ∑ label ∈ selected, complexAtom (spikePaddedAtom design spikeWeight label)
          - (((1 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (rank + 1)) (Fin (rank + 1)) ℂ) := by
      norm_num
    rw [hshape] at hposDef
    exact (posDef_gapAtLevel_iff _ selected 1).mp hposDef
  refine (posDef_gapAtLevel_iff _ _ _).mpr fun oldProbe hne => ?_
  have hprobeNe : (Fin.snoc oldProbe 0 : Fin (rank + 1) → ℂ) ≠ 0 := by
    intro hzero
    refine hne ?_
    funext slot
    have := congrFun hzero (Fin.castSucc slot)
    rwa [Fin.snoc_castSucc] at this
  have hlower : lowerProbe (Fin.snoc oldProbe 0 : Fin (rank + 1) → ℂ) = oldProbe := by
    funext slot
    rw [lowerProbe, Fin.snoc_castSucc]
  have hlast : (Fin.snoc oldProbe 0 : Fin (rank + 1) → ℂ) (Fin.last rank) = 0 := by
    rw [Fin.snoc_last]
  have hidentity := gapQuad_spikePadded design hlow hhigh hmem (Fin.snoc oldProbe 0)
  rw [hlower, hlast, Complex.normSq_zero, mul_zero, add_zero] at hidentity
  have hpos := hupstairs (Fin.snoc oldProbe 0) hprobeNe
  rw [hidentity] at hpos
  have := (div_pos_iff_of_pos_right hgapPos).mp hpos
  exact this

/-- **THE PADDED WEAK DOMINATOR.**  If an old `rank`-subset dominates at level
`1 - spikeWeight`, the padded subset that adds the spike dominates the padded
design. -/
theorem complexDominates_spikePadded (design : ComplexWeightedDesign size rank)
    {spikeWeight : ℝ} (hlow : 0 < spikeWeight) (hhigh : spikeWeight < 1)
    {oldSelected : Finset (Fin size)}
    (hdom : (∑ slot ∈ oldSelected, complexAtom (design.atom slot)
        - (((1 - spikeWeight : ℝ)) : ℂ) • (1 : Matrix (Fin rank) (Fin rank) ℂ)).PosSemidef) :
    ComplexDominates (spikePaddedDesign design hlow hhigh)
      (oldSelected.image Fin.castSucc ∪ {Fin.last size}) := by
  classical
  have hgapPos : (0 : ℝ) < 1 - spikeWeight := by linarith
  set padded : Finset (Fin (size + 1)) := oldSelected.image Fin.castSucc ∪ {Fin.last size}
    with hpadded
  have hmem : Fin.last size ∈ padded := by
    rw [hpadded, Finset.mem_union, Finset.mem_singleton]
    exact Or.inr rfl
  have hpreimage : padded.preimage Fin.castSucc (Fin.castSucc_injective size).injOn
      = oldSelected := by
    ext slot
    simp only [Finset.mem_preimage, hpadded, Finset.mem_union, Finset.mem_image,
      Finset.mem_singleton]
    constructor
    · rintro (⟨other, hother, hcast⟩ | hlast)
      · rwa [Fin.castSucc_injective size hcast] at hother
      · exact absurd hlast (Fin.castSucc_lt_last slot).ne
    · intro hslot
      exact Or.inl ⟨slot, hslot, rfl⟩
  have hlow' := (posSemidef_gapAtLevel_iff design.atom oldSelected (1 - spikeWeight)).mp hdom
  have hshape : (∑ label ∈ padded,
        complexAtom ((spikePaddedDesign design hlow hhigh).atom label)
      - (1 : Matrix (Fin (rank + 1)) (Fin (rank + 1)) ℂ))
      = ∑ label ∈ padded, complexAtom (spikePaddedAtom design spikeWeight label)
        - (((1 : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin (rank + 1)) (Fin (rank + 1)) ℂ) := by
    norm_num [spikePaddedDesign]
  rw [ComplexDominates, hshape]
  refine (posSemidef_gapAtLevel_iff _ padded 1).mpr fun probe => ?_
  rw [gapQuad_spikePadded design hlow hhigh hmem probe, hpreimage]
  have hfirst : 0 ≤ gapQuad design.atom oldSelected (1 - spikeWeight) (lowerProbe probe)
      / (1 - spikeWeight) := div_nonneg (hlow' _) hgapPos.le
  have hsecond : 0 ≤ (1 / spikeWeight - 1) * Complex.normSq (probe (Fin.last rank)) := by
    have hcoeff : 0 ≤ 1 / spikeWeight - 1 := by
      rw [sub_nonneg, le_div_iff₀ hlow]
      linarith
    exact mul_nonneg hcoeff (Complex.normSq_nonneg _)
  linarith


/-! ## Part 7 -- the ladder -/

/-- **THE SPIKE LADDER CARRIES AN ATTAINED VALUE TO A TIE.**  If some old
`rank`-subset dominates at level `1 - spikeWeight` and no old `rank`-subset
dominates strictly there, the padded `(size + 1, rank + 1)` design is an exact
tie. -/
theorem complexIsTie_spikePaddedDesign (design : ComplexWeightedDesign size rank)
    {spikeWeight : ℝ} (hlow : 0 < spikeWeight) (hhigh : spikeWeight < 1)
    {attaining : Finset (Fin size)} (hcard : attaining.card = rank)
    (hattain : (∑ slot ∈ attaining, complexAtom (design.atom slot)
        - (((1 - spikeWeight : ℝ)) : ℂ) • (1 : Matrix (Fin rank) (Fin rank) ℂ)).PosSemidef)
    (hnostrict : ∀ oldSelected : Finset (Fin size), oldSelected.card = rank →
      ¬ (∑ slot ∈ oldSelected, complexAtom (design.atom slot)
          - (((1 - spikeWeight : ℝ)) : ℂ) • (1 : Matrix (Fin rank) (Fin rank) ℂ)).PosDef) :
    ComplexIsTie (spikePaddedDesign design hlow hhigh) := by
  classical
  refine ⟨⟨attaining.image Fin.castSucc ∪ {Fin.last size}, ?_,
    complexDominates_spikePadded design hlow hhigh hattain⟩, ?_⟩
  · have hdisjoint : Disjoint (attaining.image Fin.castSucc)
        ({Fin.last size} : Finset (Fin (size + 1))) := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨slot, _, hcast⟩
      exact (Fin.castSucc_lt_last slot).ne hcast
    rw [Finset.card_union_of_disjoint hdisjoint,
      Finset.card_image_of_injective _ (Fin.castSucc_injective size), hcard,
      Finset.card_singleton]
  · intro padded hcardPadded hposDef
    by_cases hmem : Fin.last size ∈ padded
    · exact hnostrict _ (card_preimage_of_padded_subset padded hmem hcardPadded)
        (posDef_gapAtLevel_of_posDef_spikePadded design hlow hhigh hmem hposDef)
    · exact not_posDef_gap_of_last_notMem design spikeWeight hmem hposDef

/-- Two distinct labels of a parallel-free design at two atoms or more are never
zero: a zero atom is a parallel pair with every other label. -/
theorem atom_ne_zero_of_not_complexHasParallelPair (design : ComplexWeightedDesign size rank)
    (hsize : 2 ≤ size) (hnopair : ¬ ComplexHasParallelPair design) (label : Fin size) :
    design.atom label ≠ 0 := by
  intro hzero
  obtain ⟨other, hother⟩ := Fintype.exists_ne_of_one_lt_card
    (by simp only [Fintype.card_fin]; omega) label
  exact hnopair ⟨other, label, 0, hother, by rw [hzero, zero_smul]⟩

/-- **THE LADDER KEEPS PARALLEL-FREENESS.**  The spike is the only atom with a
nonzero last coordinate, and flattening is an injective rescaling. -/
theorem not_complexHasParallelPair_spikePaddedDesign (design : ComplexWeightedDesign size rank)
    {spikeWeight : ℝ} (hlow : 0 < spikeWeight) (hhigh : spikeWeight < 1) (hsize : 2 ≤ size)
    (hnopair : ¬ ComplexHasParallelPair design) :
    ¬ ComplexHasParallelPair (spikePaddedDesign design hlow hhigh) := by
  classical
  have hgapPos : (0 : ℝ) < 1 - spikeWeight := by linarith
  have hgapNe : ((Real.sqrt (1 - spikeWeight) : ℝ) : ℂ) ≠ 0 := by
    simpa using Real.sqrt_ne_zero'.mpr hgapPos
  have hspikeNe : ((Real.sqrt spikeWeight : ℝ) : ℂ) ≠ 0 := by
    simpa using Real.sqrt_ne_zero'.mpr hlow
  rintro ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩
  have hatom : ∀ label : Fin (size + 1),
      (spikePaddedDesign design hlow hhigh).atom label
        = spikePaddedAtom design spikeWeight label := fun _ => rfl
  rw [hatom, hatom] at hparallel
  induction keptLabel using Fin.lastCases with
  | last =>
    induction dropLabel using Fin.lastCases with
    | last => exact hdistinct rfl
    | cast dropSlot =>
      -- a flattened atom is a multiple of the spike, so every old coordinate dies
      have hslot : ∀ slot : Fin rank, design.atom dropSlot slot = 0 := by
        intro slot
        have hentry := congrFun hparallel (Fin.castSucc slot)
        rw [spikePaddedAtom_castSucc, spikePaddedAtom_last, flattenedAtom, spikeAtom,
          Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_castSucc, smul_zero] at hentry
        exact (div_eq_zero_iff.mp hentry).resolve_right hgapNe
      exact atom_ne_zero_of_not_complexHasParallelPair design hsize hnopair dropSlot
        (funext hslot)
  | cast keptSlot =>
    induction dropLabel using Fin.lastCases with
    | last =>
      -- the spike is a multiple of a flattened atom, so its last coordinate dies
      have hentry := congrFun hparallel (Fin.last rank)
      rw [spikePaddedAtom_last, spikePaddedAtom_castSucc, spikeAtom, flattenedAtom,
        Pi.smul_apply, Fin.snoc_last, Fin.snoc_last, smul_zero] at hentry
      rcases div_eq_zero_iff.mp hentry with hone | hzero
      · exact one_ne_zero hone
      · exact hspikeNe hzero
    | cast dropSlot =>
      refine hnopair ⟨keptSlot, dropSlot, ratio, ?_, ?_⟩
      · intro heq
        exact hdistinct (by rw [heq])
      · funext slot
        have hentry := congrFun hparallel (Fin.castSucc slot)
        rw [spikePaddedAtom_castSucc, spikePaddedAtom_castSucc, flattenedAtom, flattenedAtom,
          Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_castSucc, smul_eq_mul] at hentry
        rw [Pi.smul_apply, smul_eq_mul]
        field_simp at hentry
        exact hentry

/-- **THE COMPLEX HINGE IS FALSE ONE RANK UP FROM AN ATTAINED VALUE.** -/
theorem not_complexHingeHoldsAtSize_succ_of_attained (design : ComplexWeightedDesign size rank)
    {spikeWeight : ℝ} (hlow : 0 < spikeWeight) (hhigh : spikeWeight < 1) (hsize : 2 ≤ size)
    {attaining : Finset (Fin size)} (hcard : attaining.card = rank)
    (hattain : (∑ slot ∈ attaining, complexAtom (design.atom slot)
        - (((1 - spikeWeight : ℝ)) : ℂ) • (1 : Matrix (Fin rank) (Fin rank) ℂ)).PosSemidef)
    (hnostrict : ∀ oldSelected : Finset (Fin size), oldSelected.card = rank →
      ¬ (∑ slot ∈ oldSelected, complexAtom (design.atom slot)
          - (((1 - spikeWeight : ℝ)) : ℂ) • (1 : Matrix (Fin rank) (Fin rank) ℂ)).PosDef)
    (hnopair : ¬ ComplexHasParallelPair design) :
    ¬ ComplexHingeHoldsAtSize (size + 1) (rank + 1) := by
  intro hhinge
  exact not_complexHasParallelPair_spikePaddedDesign design hlow hhigh hsize hnopair
    (hhinge _ (complexIsTie_spikePaddedDesign design hlow hhigh hcard hattain hnostrict))


/-! ## Part 8 -- the Hesse instance: the complex hinge fails at the threshold cell
of rank four

`Gtz.hesseDesign` is the nine equiangular lines of `ℂ³` at uniform weight `1/9`.
Its best-subset value is EXACTLY `3(1 - cos 2 pi / 9)`, attained at the triple
`{0,1,3}`.  Padding at the complementary spike weight puts the whole ladder at
that level. -/

/-- The spike weight that puts the Hesse ladder at its attained level. -/
noncomputable def hesseSpikeWeight : ℝ := 1 - hesseMarginRankThree

theorem hesseSpikeWeight_pos : 0 < hesseSpikeWeight := by
  rw [hesseSpikeWeight]
  linarith [hesseMargin_window.2]

theorem hesseSpikeWeight_lt_one : hesseSpikeWeight < 1 := by
  rw [hesseSpikeWeight]
  linarith [hesseMargin_window.1]

theorem one_sub_hesseSpikeWeight : (1 : ℝ) - hesseSpikeWeight = hesseMarginRankThree := by
  rw [hesseSpikeWeight]
  ring

/-- **THE HESSE CUBIC KILLS THE SHIFTED DETERMINANT AT THE MARGIN.**  The margin is a
root of `8 s^3 - 72 s^2 + 162 s - 81`, and that polynomial is exactly `-8` times
the phase-free part of the triple's shifted determinant. -/
theorem hesseShiftedCubic_eq_zero :
    (3 - hesseMarginRankThree) ^ 3 - 27 / 4 * (3 - hesseMarginRankThree) + 27 / 8 = 0 := by
  linear_combination (-(1 : ℝ) / 8) * hesseMargin_isRoot

/-- **NO HESSE TRIPLE IS STRICT AT THE MARGIN.**  The shifted determinant is
`2 Re T - 27/8` and the triangle invariant's real part never exceeds `27/16`, so
the determinant never clears zero.  A matrix whose determinant is a nonpositive
real is not positive definite. -/
theorem hesseTriple_not_posDef_at_margin {firstIndex secondIndex thirdIndex : Fin 9}
    (hfirstSecond : firstIndex ≠ secondIndex) (hsecondThird : secondIndex ≠ thirdIndex)
    (hfirstThird : firstIndex ≠ thirdIndex) :
    ¬ (complexAtom (hesseAtom firstIndex)
        + (complexAtom (hesseAtom secondIndex) + complexAtom (hesseAtom thirdIndex))
        - ((hesseMarginRankThree : ℝ) : ℂ)
          • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef := by
  have hdet : (complexAtom (hesseAtom firstIndex)
      + (complexAtom (hesseAtom secondIndex) + complexAtom (hesseAtom thirdIndex))
      - ((hesseMarginRankThree : ℝ) : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)).det
      = ((((3 - hesseMarginRankThree) ^ 3 - 27 / 4 * (3 - hesseMarginRankThree)
          + 2 * (triangleBargmann (hesseAtom firstIndex) (hesseAtom secondIndex)
              (hesseAtom thirdIndex)).re : ℝ)) : ℂ) := by
    rw [hesseTriple_shifted_det hfirstSecond hsecondThird hfirstThird]
    push_cast
    ring
  refine not_posDef_of_det_eq_ofReal_nonpos hdet ?_
  have hphase := hesseTriple_bargmann_re_le hfirstSecond hsecondThird hfirstThird
  have hcubic := hesseShiftedCubic_eq_zero
  linarith

/-- **NO TRIPLE OF THE HESSE DESIGN IS STRICT AT THE MARGIN.**  Every three-element
subset is three distinct labels. -/
theorem hesse_no_triple_posDef_at_margin (selected : Finset (Fin 9))
    (hcard : selected.card = 3) :
    ¬ (∑ slot ∈ selected, complexAtom (hesseDesign.atom slot)
        - ((hesseMarginRankThree : ℝ) : ℂ)
          • (1 : Matrix (Fin 3) (Fin 3) ℂ)).PosDef := by
  obtain ⟨firstIndex, secondIndex, thirdIndex, hfirstSecond, hfirstThird, hsecondThird, rfl⟩ :=
    Finset.card_eq_three.mp hcard
  rw [hesseDesign_atom, hesseTripleSum_expand hfirstSecond hsecondThird hfirstThird]
  exact hesseTriple_not_posDef_at_margin hfirstSecond hsecondThird hfirstThird

/-- **THE HESSE DESIGN IS PARALLEL-FREE.**  Every squared length is `3` and every
distinct overlap product is `9/4`, and `9/4` is not `9`. -/
theorem not_complexHasParallelPair_hesseDesign : ¬ ComplexHasParallelPair hesseDesign := by
  rintro ⟨keptLabel, dropLabel, ratio, hdistinct, hparallel⟩
  have hoverlap := overlap_eq_of_parallel (leftVec := hesseAtom keptLabel)
    (rightVec := hesseAtom dropLabel) (scale := ratio) hparallel
  rw [hesseAtom_overlapModulus hdistinct, hesseAtom_leverage, hesseAtom_leverage] at hoverlap
  norm_num at hoverlap

/-- **THE COMPLEX HINGE IS FALSE AT `(10,4)`**, the THRESHOLD CELL of rank four.

The witness is the Hesse SIC of `ℂ³` padded with one spike of weight
`1 - 3(1 - cos 2 pi / 9)`.  It is an exact complex tie of ten atoms in `ℂ⁴` with
no two atoms parallel.

`Skeleton.obligationThresholdCellHingeRankFourAndUp` at its first rank is the real
statement at exactly this cell.  So that registry axiom is REAL-ONLY, in the same
sense that `Gtz.not_complexHingeHoldsAtSize_six_three` makes the rank-three
frontier real-only: any proof of it must spend a property of `ℝ` that fails over
`ℂ`. -/
theorem not_complexHingeHoldsAtSize_ten_four : ¬ ComplexHingeHoldsAtSize 10 4 := by
  refine not_complexHingeHoldsAtSize_succ_of_attained hesseDesign hesseSpikeWeight_pos
    hesseSpikeWeight_lt_one (by norm_num) hesseBindingTriple_card ?_ ?_
    not_complexHasParallelPair_hesseDesign
  · rw [one_sub_hesseSpikeWeight]
    exact hesse_bindingTriple_dominatesAtLevel
  · intro oldSelected hcard
    rw [one_sub_hesseSpikeWeight]
    exact hesse_no_triple_posDef_at_margin oldSelected hcard

/-- **THE COMPLEX HINGE FAILS AT THE THRESHOLD CELL OF RANK THREE AND OF RANK
FOUR.**  `Gtz.not_complexHingeHoldsAtSize_six_three` is the rank-three half.  Both
threshold cells are therefore real-only. -/
theorem not_complexHingeHoldsAtSize_six_three_and_ten_four :
    ¬ ComplexHingeHoldsAtSize 6 3 ∧ ¬ ComplexHingeHoldsAtSize 10 4 :=
  ⟨not_complexHingeHoldsAtSize_six_three, not_complexHingeHoldsAtSize_ten_four⟩

end Gtz
