# Honest Verification Boundaries & Limitations — `CutSplitSA3`

- Erdős Problem #142 remains OPEN; this work improves universal cut and dyadic-split telescoping inequalities and certifies exact LP/SDP hierarchy separations.
- Closing the remaining open SA_3(H_3) bracket [952/2475, 7776/20165] (with 139,306 dual rows locked) and solving AGL(1, Z_p)-reduced L_3(Z_p) SDPs up to p = 101 remain open computational frontiers.
- In SA3AndLasserre23, the 12-triple sum, gap width, and exact 23A/B rational bounds are kernel-checked; primal LP jumps and PSD verification of the (A, B) Gram matrices are external companion computations.
- Preprint status: not peer reviewed.

## AI-Assistance Disclosure
AI-assisted mathematical exploration, Lean 4 proof engineering, and AMS-LaTeX typesetting were performed under the direction and verification oversight of the author (Alexander Stephen Donahue). The original library has separate kernel and oracle records. The interval extensions use Lean 4.35.0 and pinned Mathlib. The small Python enumeration checks a finite witness and examples. It does not verify the universal bound.

## Quantifiers

The scalar lower bound concerns the recurrence model. It provides no lower bound on the best slope for interval maxima without a realizability argument. The [interval application](interval/) proves an upper bound.
