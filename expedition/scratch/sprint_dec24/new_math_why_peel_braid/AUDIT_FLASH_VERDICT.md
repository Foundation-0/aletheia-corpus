# Audit Flash Verdict — New Math Classification & Synthesis Deliverable

**Top-line verdict: PASS_WITH_PRE_SHIP_FIX**

All mathematical, formal-verification, checksum, and parity checks pass cleanly.
Two pre-ship hygiene items must be fixed before external release: one forbidden
string with internal sibling-file references in the report, and two `apros`
A4 prose-gate failures in the report. Neither affects any mathematical claim.

Audit type: independent, bounded, cross-family (checksums / static hygiene /
3-mode Python parity / Lean 4 + leanchecker / independent mathematical
spot-audit / external prose gate). Every shell command capped at <= 45 s.
All work done in temp copies; `deliverable/` left pristine (checksums
re-verified OK after the audit; `/tmp/audit_lpi391_lean` and the parity temp
dir deleted).

## Check table

| # | Check | Result | Detail |
|---|-------|--------|--------|
| 1 | `sha256sum -c SHA256SUMS` | PASS | 21/21 OK, 0 failed, exit 0 |
| 2 | Bare `assert` in `.py` | PASS | 0 hits (`rg -n '^\s*assert\b'`) — script uses explicit `require()` raising `Rejected` |
| 2 | Forbidden strings | FAIL (1 hit) | `WHY_PEEL` at `NEW_MATH_BEDROCK_REPORT.md:17` (inside `` `WHY_PEEL_AND_THEOREMS.md` ``); same table rows cite internal siblings `AntiPriorChartObstruction.lean`, `ANTI_PRIOR_SUB34_REPORT.md`, `PAPER2_PAPER8_SEAMS_REPORT.md` (lines 17-19). No `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, em-dashes (U+2014: 0 hits), or model/vendor/CLI names anywhere. "from scratch" (line 258) is English prose, not a path — not flagged |
| 3 | 3-mode Python parity | PASS | `python3 -I -B`, `-I -O -B`, `-I -B -W error`: all rc=0, empty stderr, byte-identical stdout, sha256 `db4a9c6c…f6a` matching `python_replay.txt` and `receipt.json`; **1,046,902** exact checks; **22/22** negative controls rejected (all 22 listed in `receipt.rejections`) |
| 4 | Lean forbidden constructs | PASS | 0 hits for `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`Float` in `NewMathWhyPeelBedrock.lean` (only hit is the grep guard inside `replay_lean.sh` itself) |
| 4 | Named theorem count | PASS | Exactly **42** named `theorem`s |
| 4 | `lake build` (temp copy, Lean v4.37.1) | PASS | Build completed successfully, exit 0 |
| 4 | `leanchecker --fresh` | PASS | Exit 0 |
| 4 | `#print axioms` on all 42 theorems (independent rerun) | PASS | 39 theorems depend only on `propext`/`Classical.choice`/`Quot.sound`; 3 depend on no axioms; **zero `sorryAx`, zero custom axioms** |
| 4 | Mathematical spot-audit (a)-(d) | PASS | 28/28 independent checks pass (fresh re-implementation, no shared code) — details below |
| 5 | Prose gate `verify_apros_gate.py --dupes --strict` | FAIL (report only) | `FINDINGS.md`: PASS (0 failures, 3 A8 warnings). `README.md`: PASS (0 failures, 3 A8 warnings). `NEW_MATH_BEDROCK_REPORT.md`: **FAIL — 2 A4 failures at lines 46 and 214** (`frame:action-frame`), plus 63 A8 paragraph-length warnings |
| 6 | Verdict file | DONE | This file |

## Mathematical spot-audit notes (independent re-implementation, 28/28 PASS)

**(a) Binary factorial zero-padded language classification — CONFIRMED.**
With horizon-free predicate edges (edge iff disjoint and union satisfies the
language predicate), only **free binary** and **Zeckendorf (gold)** achieve
peak = count at ALL 125 cutoffs n = 4..128. Equal-cutoff counts:
gold 125, binary 125, lucas 0, ternary 0, decimal 0, pell 0; sporadic hits
only for tribonacci (n = 4) and plastic (n = 7..11). At-32 peaks reproduce
exactly: [26, 36, 32, 144, 340, 77, 40, 20]. Binary satisfies
score(n) = (2^d, 2^d) with d = bitlength(n-1); gold satisfies
score(n) = (path_peak(d), path_peak(d)) for every n.
(Audit note: an initial mismatch was traced to the auditor's own 128-word
truncation, not the deliverable — the deliverable's block-generated word set
agrees with the horizon-free predicate on all 16,384 relevant unions, 0
mismatches, so its construction faithfully implements the clean definition.)

**(b) Ostrowski effective digit cap = 1 — CONFIRMED.**
For all 729 length-6 digit lists over {1,2,3}, the first cutoff where
count ≠ peak equals the predicted value `max(4, 1 + path_peak(i+2)//2)`
(i = first index with digit > 1); zero mismatches. Bucket counts exactly
{4: 702, 6: 18, 9: 6, 14: 2, None: 1} (all-ones list never fails).
Effective cap = 1 iff peak = count at n = 4, verified for m = 1..20 across
metallic / constant-CF / integer-radix families; late-digit controls
j = 2..13 all hold.

**(c) Noncentral affine involutions & line-all-even sets of size 16d − 14 — CONFIRMED.**
Independent LAE checker (union-find coset count per the report's definition:
|X_u| even for every direction u) verifies: control34 = 34 distinct points,
LAE, spanning R^3; the lift construction gives LAE, full-span sets of size
**34 (d=3), 50 (d=4), 66 (d=5), 82 (d=6), 98 (d=7), 114 (d=8)** — exactly
16d − 14, matching `receipt.geometry.sphere_sizes`. The noncentral involution
group C2×C2 (4 sign patterns, none central) maps the centered control set to
itself. The non-affine projective image p → p/(10+x) breaks LAE with exactly
**380** odd directions, first `(1,-4,-1)` — reproducing the receipt.
Layer structure confirmed: |a| = 8, |b| = 18, z=2 layer equals z=0 layer;
middle layer alone is LAE.

**(d) Vertex-gauge invariance & Reed-Muller obstruction coordinates — CONFIRMED.**
`sign_triangle` identity holds on all 64 Bool assignments (brute force);
`independent_flip` obstruction holds on all 8; `quotient_rank` identity
checkCount(k) + k + 1 = 2^k verified for k = 0..19 (checkCount(k) = 2^k − k − 1,
the RM(1,k) check-coordinate count), consistent with `checks_onto` /
`checks_unique` (syndrome map is a bijection modulo the k+1 affine degrees of
freedom).

## Itemized pre-ship fixes

1. **`NEW_MATH_BEDROCK_REPORT.md:17-19` — forbidden string + internal sibling references.**
   Remove/replace `` `WHY_PEEL_AND_THEOREMS.md` `` (contains forbidden `WHY_PEEL`)
   and the internal sibling citations `AntiPriorChartObstruction.lean`,
   `ANTI_PRIOR_SUB34_REPORT.md`, `PAPER2_PAPER8_SEAMS_REPORT.md` in the
   inputs table. Replace with self-contained descriptions of the inputs.
2. **`NEW_MATH_BEDROCK_REPORT.md:46` and `:214` — apros A4 failures**
   (`frame:action-frame`): rephrase the action-frame openings ("Here is the
   source of the factorization…", "Here is a rank criterion that separates…")
   into declarative statement form per the apros clean-writing discipline.
3. **Optional (warnings only, non-blocking):** 69 A8 paragraph-too-long
   warnings across the three Markdown files (63 in the report, 3 each in
   FINDINGS.md and README.md; limit 420 chars). Consider splitting long
   paragraphs before external release.

## Notes

- The independent spot-audit script is preserved at
  `../audit_spotcheck.py` (outside `deliverable/`) for replay:
  `python3 -I -B audit_spotcheck.py` → 28 checks, 0 failures.
- `deliverable/` was never written to; all executions ran in `/tmp` copies
  (since deleted). Post-audit `sha256sum -c SHA256SUMS` re-verified 21/21 OK.
- The Lean file imports only `Init` (no mathlib), so the entire formal
  development is kernel-checked from first principles; the only axioms used
  anywhere are the three standard ones (`propext`, `Classical.choice`,
  `Quot.sound`).
