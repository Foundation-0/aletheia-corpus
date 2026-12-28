# Local Verification Receipt: Disjoint Golomb Rulers (H(9,13) <= 134, H(2,24) = 427)

Date: 2026-12-27. Verifier: independent local verification run, CPU-only
(`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `OMP_NUM_THREADS=2`
throughout).

Source witness data:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/CLOUD10_HARVEST_SHORT.md`

Deliverable under verification:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud10_golomb_h9_13_le_134/deliverable/`

## 1. Python oracles (oracle_a.py, oracle_b.py)

- Zero shared code: oracle_a reads `witnesses.json` (json + Counter +
  nested loops), oracle_b reads `witnesses.txt` (manual parser +
  itertools + dict multisets). Different parsing, different pair
  enumeration, different report formats.
- Tokenizer scan: 0 float literals, 0 `assert` keywords in both files.
  Stdlib imports only (copy, json, os, sys, collections, itertools).
- Gate runs (all from inside `deliverable/`):

| Oracle | Flags | Exit | stderr | stdout |
| --- | --- | --- | --- | --- |
| oracle_a.py | `-I -B` | 0 | 0 B | 3669 B |
| oracle_a.py | `-I -O -B` | 0 | 0 B | byte-identical to run 1 |
| oracle_a.py | `-I -B -W error` | 0 | 0 B | byte-identical to run 1 |
| oracle_b.py | `-I -B` | 0 | 0 B | 3617 B |
| oracle_b.py | `-I -O -B` | 0 | 0 B | byte-identical to run 1 |
| oracle_b.py | `-I -B -W error` | 0 | 0 B | byte-identical to run 1 |

- Verified claims (both oracles, independently): 9 rulers R1..R9 strictly
  increasing, 13 marks each, inside [1,134]; each with 78 distinct
  positive pairwise differences and 91 distinct unordered pair sums
  including doubles; pairwise disjoint; union 117 distinct marks; 17
  unused positions, list matches the harvest exactly
  ([57,58,60,61,62,64,70,71,73,75,78,81,86,90,93,105,122]).
  Rulers B, C strictly increasing, 24 marks each, inside [1,427]; each
  with 276 distinct positive differences and 300 distinct pair sums
  including doubles; disjoint; union 48 distinct marks. Both B and C
  have span 425, consistent with the established OGR-24 value.
- Endpoint-pigeonhole chain checked by both oracles: established input
  ogr24_min_span = 425 taken from the witness files (labeled as an
  external established result, not re-derived); window arithmetic
  |[1,426]|=426, |[2,426]|=425, |[1,425]|=425; shift-by-(-1) preserves
  all 276 differences of B and of C (verified by direct computation);
  ruler C inside [1,426] contains both endpoints 1 and 426 as the
  pigeonhole argument requires; positions 427 == 425 + 2, so
  H(2,24) >= 427 (pigeonhole) and H(2,24) <= 427 (witnessed pair),
  hence H(2,24) = 427.
- Tamper rejection, built-in self-test (runs inside every gate run):
  R1 mark 15 -> 18 and B mark 11 -> 23; both oracles reject both
  perturbed copies (7 failures/problems each), verdict lines confirm.
- Tamper rejection, external: tampered copies of witnesses.json and
  witnesses.txt written to /tmp/cloud10_tamper/ (outside the
  deliverable); all four runs (`oracle_a`/`oracle_b` x R1-tamper/
  B-tamper) exited 1 with a clean REJECT list, empty stderr, no
  traceback. Detected violations include the cross-ruler collisions
  (18 in R1 and R9; 23 in B and C) and repeated differences
  (e.g. difference 15 twice within tampered R1).

## 2. Lean 4.37.1 formalization (DisjointGolomb.lean)

- `lean-toolchain` = `leanprover/lean4:v4.37.1`; `lakefile.lean` with
  `@[default_target] lean_lib DisjointGolomb`.
- `import Init` is the only import. Literal token scan of the file:
  0 occurrences of `sorry`, `admit`, `native_decide`, `unsafe`,
  `axiom`, `Mathlib`.
- Definitions: `StrictlyIncreasing`, `diffs`, `AllDistinct`,
  `IsGolomb`, `MarksIn`, `Disjoint`, `Packing`, `ExistsPacking`,
  `LeastScope`.
- Five theorems proved: `cert` (Packing 9 13 134 rows, by kernel
  reduction), `bound` (LeastScope 9 13 n -> n <= 134), `step`
  (LeastScope 8 13 128 -> LeastScope 9 13 m -> m <= 128 + 6; the
  8-ruler premise is logically redundant given `cert`, documented in
  the doc comment), `cert24` (Packing 2 24 427 pair24, by kernel
  reduction), `exact24` (hypothesis: no 24-mark Golomb ruler fits in
  [1,425]; proves LeastScope 2 24 427 via a proved endpoint lemma
  `mem_endpoints`: any 24-mark ruler in [1,426] contains both 1 and
  426, using proved shift-invariance lemmas `sub_shift_eq`,
  `map_shift_sub_eq`, `diffs_shift`, `strictlyIncreasing_shift`,
  `isGolomb_shift`).
- Verification performed in a temporary build directory
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/verify_cloud10_golomb/`, on a
  fresh copy of the exact deliverable bytes:
  - `lake build --wfail`: exit 0, no warnings (23 s).
  - `#print axioms` on all five theorems: each reports exactly
    `[propext, Classical.choice, Quot.sound]` (the permitted standard
    set; no custom axioms).
  - `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh -v
    DisjointGolomb`: exit 0. Invoked ONLY with `--fresh <Module>` per
    the RAM-bomb guard; never bare, never `--help`/`--version`.
    Observed wall time 64 s, peak RSS approx 3.1 GiB (far below the
    15+ GiB leak threshold).
- Temporary build directory DELETED after checks passed (confirmed
  absent). No `.lake/`, `__pycache__/`, `.pyc`, `.o`, or `.html`
  anywhere inside `deliverable/` (verified by find).

## 3. External prose (apros gate)

Command: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict`

| File | Result | Failures | Warnings | Exit |
| --- | --- | --- | --- | --- |
| README.md | PASS | 0 | 0 | 0 |
| FINDINGS.md | PASS | 0 | 0 | 0 |
| REPORT.md | PASS | 0 | 0 | 0 |

Additional manual sweeps: no U+2014/U+2013 anywhere; no tell phrases;
no `/home/` paths, no internal IDs (LPI-, SOP-, CLOUD10, sprint_dec24,
aletheia), no AI model/vendor/CLI names, no `.html` references in any
deliverable file (prose, code, and data scanned).

Honest scope accounting present in FINDINGS.md and REPORT.md:
H(9,13) <= 134 improves the previously reported 135 (current range
131 <= H(9,13) <= 134 with the previously reported lower bound 131;
exact optimality at 134 open); H(2,24) = 427 explicitly depends on the
established OGR-24 lower bound (optimal single-ruler span 425), taken
as an input and not re-derived; H(8,13) = 128 and the lower bound 131
are previously reported results.

## 4. Checksum manifest and final hygiene

- `SHA256SUMS` covers all 10 files in `deliverable/` (everything except
  SHA256SUMS itself); coverage check confirms the listing matches the
  directory exactly.
- `sha256sum -c SHA256SUMS`: 10/10 OK, exit 0.
- Artifact scan inside `deliverable/`: no `.lake/`, no `__pycache__/`,
  no `.pyc`, no `.o`, no `.html`.
- Collision check for target `Foundation-0/math0`,
  `studies/disjoint-golomb-rulers-h9-13/`: path absent in all five
  local checkouts of Foundation-0/math0
  (`~/Projects/expedition/publish/math0`, `~/Projects/expedition/repos/math0`,
  `~/Projects/math0`, `~/.cache/f0-continuum-mirror/math0`,
  `~/Projects/carbon-f0-work/math0`) and absent on the remote
  (GitHub connector: `studies` exists, `studies/disjoint-golomb-rulers-h9-13`
  returns not-found). No collision.

## 5. Deliverable inventory (10 files + SHA256SUMS)

DisjointGolomb.lean, lakefile.lean, lean-toolchain, oracle_a.py,
oracle_b.py, witnesses.json, witnesses.txt, README.md, FINDINGS.md,
REPORT.md, SHA256SUMS.

## Notes and limits

- The OGR-24 span-425 exclusion and the H(9,13) >= 131 / H(8,13) = 128
  values are established external inputs; they are labeled as such in
  the witness files, the Lean hypothesis of `exact24`, and the prose.
  They were not re-derived in this run.
- `step` is proved as stated; its 8-ruler premise is not needed for the
  conclusion because `cert` already places the 9-ruler packing in
  [1,134] = [1,128+6]. This is documented in the theorem's doc comment.
- No publication, push, or PR creation was performed; this receipt
  covers local verification only.

**VERDICT: PASS**
