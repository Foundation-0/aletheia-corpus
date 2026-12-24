# HallGrassmannian Lean library: shipped

- PR: https://github.com/Foundation-0/quotient-lp-bounds/pull/28 (OPEN, MERGEABLE)
- Branch `feat/hall-operator-grassmannian-wall-lean`, commit `797976f89d08294fc6fa0e6f8437fee2fbebfffd`
- Folder `certificates/hall_operator_grassmannian_wall/`, Lean 4.37.1, zero Mathlib, `warningAsError` on
- 17 modules: 472 theorems, 172 definitions, 2000 declarations. Axioms: propext, Classical.choice, Quot.sound only

## Added in this session (the 14 earlier modules compiled unchanged)
- `HoleCertificates`: `resid_pairing`, `hole_lower_bound`, `hole_descent`, reduction of all cuts to single cells
- `RankTwoObstructions`:
  - 3x4, 10 observed: squared wall <= 9/16 on every cut, least squared residual norm exactly 9/8, alternate cost 307147/153600 < 2
  - 4x4 with 14 observed: wall 3/4, exact 9/8. 4x4 hidden diagonal: wall 4/5, exact 31/25
  - 6x6 circulant: norm >= 169474583496739644/135395056062845371 > 5/4, strict Loewner on all nonempty missing rectangles
- `MandatoryNegativity`: sign rule (none of the 4 examples has a nonnegative Y), ratio rule, connected support forces r <= 1, more than r ratios forces norm >= 1
- `Audit.lean`, `README.md`, `SHA256SUMS` (24 files)

## Checks
- Fresh clone of the pushed commit: sha256sum 0, lake build 0, Audit 0, leanchecker --fresh 0
- Planted faults 15/15 caught, control passes before and after (the d/(d+2) fault was replanted after its first pattern did not match)

## Scope differences from the brief
- Strict Loewner on EVERY proper cut is false: the 3x4 cut {0,1} sees all columns and I-A is singular (`rect_full_cut_singular`). Proved instead: wall <= 3/4 on every cut, strict on every nonempty missing rectangle, weak on all cuts
- Minimality of the 3x4 and 4x4 sizes is argued in the report, not proved in Lean. README and PR say so
- PR adds no CI workflow for this Lean project; existing repo CI does not build it
- PR body ends with the generic automated-posting line that the apros skill requires (names no tool or model)
