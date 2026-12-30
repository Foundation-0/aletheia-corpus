## What this adds

A new study under `studies/nonabelian-2bga-css-192-12-14/` that verifies a
[[192, 12, 14]] CSS code from the two-block group algebra construction over
`SmallGroup(96, 17)` with weight-6 checks. The code stores 12 logical qubits
in 192 physical qubits at distance 14, so `kd²/n = 49/4`.

That ratio sits above the Gross code value of 12. The parameter point was
already listed on the public qLDPC challenge board; the contribution here is
a reproducible verification of this realization.

## Verification

- Python: `verify_2bga_css_codes.py` rebuilds the group from its generators,
  rechecks both check matrices against the recorded engine files, computes
  both ranks as 90 (giving `k = 192 − 90 − 90 = 12`), and excludes every
  logical of weight at most 13 on both sides by exhaustive search.

- Three Python runs (`-I -B`, `-I -O -B`, `-I -B -W error`) each returned 0
  with empty stderr and byte-identical stdout reporting `ALL CHECKS PASSED`
  and `floats_used: false` (stdout SHA-256
  `bf2f8ee0cbb8506964dd59f001c600d9f5015116c2dcac9c1b0654b2f5273e9b`).

- Lean: 13 modules on Lean 4.37.1 with only `Init` imports and no external
  dependencies. A clean `lake build` returned 0 in 15.46 s, and all 13
  modules passed `leanchecker --fresh` with rc=0 at a peak RSS of 702.2 MiB.

- All 71 public theorems were audited and use only the standard axioms
  `propext`, `Classical.choice` and `Quot.sound`.

- Integrity: `SHA256SUMS` covers 74 files and `sha256sum -c SHA256SUMS`
  passes for all of them.

## Contents

- `README.md` and `REPORT.md`: construction, proof strategy, axiom audit and
  measured replay costs.

- `lean/`: the 13-module proof package, pinned to Lean 4.37.1.

- `css_data/`: group data, code files and the top-20 candidate shortlist.

- `verify_2bga_css_codes.py`, `scripts/pydist.py`, `census_summary.json`:
  the exact verifier, the distance tool and the partial census record.

Posted via an automated research workflow on behalf of ahrazzle.

