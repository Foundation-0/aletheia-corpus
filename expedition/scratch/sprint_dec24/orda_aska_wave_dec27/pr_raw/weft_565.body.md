This PR adds a frozen study on the splice index of a ReLU layer. The splice index is the least number of weight edits that must be checked together to guarantee that a family of edits is safe. The study proves which values this index can take for different anchor geometries and gives an exact routing law for edit placement. It connects to the discussion in #149.

## Results

For a layer `f(a) = C relu(W a)` with frozen readout `C` and a nonempty anchor set, the possible splice index values are:

| Anchor condition | Possible index values |
|---|---|
| Linearly independent, no bias | 1, 2, or inf |
| Affinely independent, with bias | 1, 2, or inf |
| Affinely dependent, with bias | Every positive integer, and inf |
| Antipodal pair +1 and -1, no bias | Exactly h for any h >= 1 |

Theorem 5 gives the corridor routing law. When each hidden row is changed by at most `b` edits, checking subfamilies of size `min(b, h)` is exact on the studied hosts. For edits that share no row, single checks are enough.

## Verification receipts

| Engine | Scope | Result |
|---|---|---|
| Lean 4.36.0 | 16 core modules plus VerifyAxioms and CheckSignatures, 444 public declarations | 0 sorry, 0 Classical.choice, 0 Mathlib |
| CheckSignatures.lean | 50 headline theorems, 80 definitions, 6 inductives | Exact match |
| leanchecker --fresh | 3 modules replayed from scratch | 3/3 pass |
| Rust nanoda_bin | 1,260 safe export roots from 1,286 constants, 3,414 checked declarations | 0 errors |
| Python verifier | 1,643 distinct cases, integer and Fraction arithmetic only | All pass |
| Fault planting | 225 faults across 152 kinds, 76 source edits | All refused |
| counterfactual-harness | 12 unmodified MIT-licensed files | Score 1.000000000000, 4/4 gates |
| Clean-room review | Independent Codex run with zero contact | Both families VERIFIED |
| r4.sh cold run | Full rebuild from scratch | EXIT 0, 0 stderr |

`SHA256SUMS` covers 48 files and hashes to `d6440a78...`. The `r4.sh` script hashes to `3c05e34f...`. The bundle has zero `test_*` filenames, zero symlinks, and zero `__pycache__` or `.lake` directories.

## Scope and limits

The general forms of Theorem 2 for dependent anchors and Theorem 4 are proved by hand. Lean and Python check six explicit hosts for these cases. A finite check does not prove the general statement. Conjecture D is marked open in the README. The related-work table cites Clark and Schauz, arXiv:2201.02763, as background on functional degrees for maps between finite groups.

> Automated posting by agentic team with human oversight.

