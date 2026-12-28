# AUDIT FLASH — LOCAL18 Brouwer 23 Bound Package — INDEPENDENT VERDICT

Auditor: independent adversarial pass (zero shared code). Date: 2026-12-27.
Target: `local18_brouwer_upper_lower_records/deliverable` (+ `deliverable.tar.gz`).
SHA-256 of `deliverable/SHA256SUMS`: `643eb1eb0ee41ab21f36ef8862df1acd930cf2d1fe522c9182070409f6950d98`

## Verdict table

| # | Check | Result | Evidence |
|--|--|--|--|
| 1 | Archive & checksum integrity | PASS | `sha256sum -c` RC=0, 31/31 OK in sandbox; tarball extraction byte-identical (`diff -r` clean, 31/31 OK); 0 `.lake`/`__pycache__`/`.pyc`/`.o`/`.html` in deliverable |
| 2 | Independent zero-shared-code bounds audit | PASS | Fresh verifier: 5 codes, 14,944 words, 23,477,085 pairs — all length n, weight 7, min distance 8, zero duplicates; 18 upper bounds independently replayed from counting.json/duals.json with exact fractions; submission oracles RC=0 under `-I -B`, `-I -O -B`, `-I -B -W error`; C++ oracle RC=0; corruption rejection: 5 damaged witnesses + 2 false bounds all rejected |
| 3 | Lean 4.37.1 rebuild + fresh kernel check | PASS | `lean-toolchain` = v4.37.1; only `import Init` (no Mathlib/sorry/custom axiom); `lake build --wfail` RC=0; `leanchecker --fresh` RC=0 on Upper, Spectral, Lower; exactly 15 axiom-free + 8 standard-axiom-only (`propext, Classical.choice, Quot.sound`) named theorems = 23, matching claim |
| 4 | Honest scope & baseline | PASS | All 23 README table values match evidence/table.json (748 rows, 719 numeric uppers, distances 6/8/10/12, weights 5–12, max n=64); every claimed bound is a strict improvement; A(46,8,7) [2577,4337]→[2708,4336] verified; README states "Optimality and priority beyond that table remain open" |
| 5 | External prose & hygiene gate | PASS | `verify_apros_gate.py --dupes --strict`: 0 failures, 0 warnings; hygiene scan of pristine deliverable: 0 hits for `/home/`, `/Users/`, LOCAL18/LPI-/SOP-/Track S/EXP-Q/AUDIT-/CS-, secrets |
| 6 | Clean teardown | PASS | Sandbox `chmod -R u+w` + `rm -rf` confirmed gone; source deliverable re-verified 31/31 OK, RC=0, untouched |
| 7 | Verdict receipt | PASS | This file |

## Overall: 7/7 PASS

Exact counts: 31/31 checksums; 5 lower-bound codes (2498/2619/2708/2786/4333 words);
23,477,085 pairs verified independently; 18 upper + 5 lower = 23 bounds over 22 cells;
15 axiom-free + 8 standard-axiom Lean theorems; 0 hygiene hits; 0 gate failures/warnings.

Defects found: none. Minor observation (non-blocking): README phrase "lengths up to 80"
is immediately clarified by "The longest listed length is 64", which matches table.json.
