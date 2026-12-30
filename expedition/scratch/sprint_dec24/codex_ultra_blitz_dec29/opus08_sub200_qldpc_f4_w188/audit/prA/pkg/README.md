# Non-Abelian 2BGA CSS codes below length 200: exact verification of [[192,12,14]] and a group census

This study verifies a weight-6 CSS quantum code [[192,12,14]] built from the
non-Abelian group SmallGroup(96,17) with a two-block group algebra
construction, and reports a census of 286 small groups searched for similar
codes. Every claim is checked two independent ways: a zero-float Python
verifier with its own distance engine, and a pure-Init Lean 4.37.1 kernel
proof.

## Contents

- `verify_2bga_css_codes.py`: independent exact verifier. Python stdlib
  only, zero floats, no bare asserts. It rebuilds the group Cayley table from
  GAP-numbered permutations and rebuilds the check matrices. It re-checks CSS
  orthogonality and ranks.

  It re-proves the exact distance 14 with its own cluster enumeration
  (`scripts/pydist.py`), which uses a different branching rule from the C
  engine that produced the original record.

- `css_data/lit/`: group data copy, code files, and engine distance records.

- `css_data/shortlist/`: top-20 shortlist codes with exact distances.

- `census_summary.json`: census statistics and the best codes found.

- `lean/`: pure-Init Lean 4.37.1 package kernel-checking the code-level
  certificates (see below). Zero Mathlib, zero `sorry`, zero `axiom`, zero
  `native_decide`.

## Headline code

[[192,12,14]] over SmallGroup(96,17), construction sets a = {0,1,15},
b = {0,20,85}. It has 192 qubits, 12 logical qubits, distance 14, check
weight 6, and column weight 3. Its kd^2/n is 49/4 = 12.25, above the Gross
code value 12.

Status against the public qLDPC challenge board: the parameter point
[[192,12,14]] is already on the board, so this is not a new record parameter
point. What this study adds is an independent exact verification of the
distance (two separate engines agree) and a kernel-checked certificate package
for the code-level facts.

The specific non-Abelian realization over SmallGroup(96,17) is documented with
full reproducibility.

## Census result

286 of 525 planned groups completed, 44,593 construction pairs screened,
28,382 with exact distance computed. No census code beats [[192,12,14]]:
the best by kd^2/n is [[168,12,12]] at 72/7 = 10.29, and no sub-200 census
code with k >= 12 reaches distance 13. No new Pareto point was found. The
census is partial (286 of 525 groups); the remaining groups were not searched.

## What the Lean package certifies

- CSS orthogonality of the rebuilt check matrices, row weight 6, column
  weight 3 (kernel-checked by `decide +kernel`).

- GF(2) echelon certificates: 90 independent rows in each check row space
  (rank >= 90 on both sides), every check row in the span of the echelon
  rows, and the resulting kernel equalities.

- k >= 12: twelve X-logicals in ker(HZ) independent modulo rowspace(HX),
  and twelve Z-logicals in ker(HX) independent modulo rowspace(HZ). Each
  carries an explicit dual witness in the opposite kernel.

- d <= 14: explicit weight-14 X and Z logicals, in the opposite kernel and
  outside the own row space (witnessed via `not_in_rowspace`).

The matching upper bounds (rank <= 90, hence k <= 12 exactly, and d >= 14 by
exhaustive enumeration) are proved by the Python verifier, which recomputes
the GF(2) ranks exactly and runs the independent cluster enumeration. The
Lean module docstring states this division of labor.

## Verification receipts

- Python verifier, three run modes (`-I -B`, `-I -O -B`, `-I -B -W error`):
  all exit 0, byte-identical stdout, SHA-256
  `bf2f8ee0cbb8506964dd59f001c600d9f5015116c2dcac9c1b0654b2f5273e9b`.
  Output ends with `ALL CHECKS PASSED` and reports `floats_used: false`.

- Lean: `lake build` exit 0; `leanchecker --fresh Main` exit 0.

- `#print axioms` on the main theorems reports only `propext`,
  `Classical.choice`, `Quot.sound`.

- `sha256sum -c SHA256SUMS` passes for every file in this folder.

## Honest limitations

- [[192,12,14]] is not a new parameter point; it is already listed on the
  public challenge board. The contribution is verification and
  reproducibility, not a record.

- The census covered 286 of 525 planned groups. Unswept groups could contain
  better codes.

- The Lean package certifies k >= 12 and d <= 14 directly.

- The matching upper bounds rest on the Python verifier, as stated above.
