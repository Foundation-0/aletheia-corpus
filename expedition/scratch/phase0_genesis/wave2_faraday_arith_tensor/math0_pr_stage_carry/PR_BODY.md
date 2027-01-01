> Automated posting note: this pull request was prepared and submitted by an automated research workflow on behalf of the maintainer; all code, proofs, and verification logs are open for human review before merging.

This study proves the exact time by which all non-constant words of a given width reach the same cycle under the carry-word map. The proof covers every width from 3 bits onwards.

## Proof

In `CarryWordTransducerHorizon.lean`, `arithmetic_step` connects the arithmetic formula to a scan with three states. The theorem `absorption` gives the upper bound. The theorem `sharpness` supplies a starting word that takes that many steps. At 131 bits, the starting value 2 takes 135 steps.

## Verification

Lean 4.37.1 compiled all 90 theorems with warnings treated as errors. The fresh kernel check passed. Only standard axioms appeared in the audit.

The Python verifier checked every word from 3 to 16 bits and both starting values at 144 widths through 4099 bits. All three Python runs exited with code 0 and produced identical output byte for byte.

The [study README](studies/carry-word-transducer-horizon/README.md) gives the formula and commands to reproduce the checks.
