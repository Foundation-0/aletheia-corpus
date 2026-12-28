# AUDIT FLASH — LOCAL21 (Pulse) & LOCAL37 (vdW) Independent Blinded Verification

Auditor: independent adversarial pass, zero shared code with either submission. Env: `CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`, Lean 4.37.1 (commit 6be762c). Sandbox `$HOME/.cache/aletheia-snaps/audit_pulse_vdw8/` created, used, `chmod -R u+w` + `rm -rf` done; 0 remnants.

## Package A — Binary Pulse Timing Codes (local21_eim1_raw_binary_timing)

| # | Check | Result | Evidence |
| :--- | :--- | :--- | :--- |
| 1 | Archive & checksum integrity, junk scan | PASS | `sha256sum -c` 13/13 OK in sandbox; 0 `.lake`/`__pycache__`/`.pyc`/`.o`/`.html` |
| 2 | Independent zero-shared-code verification | PASS | Own verifier, 62/62 checks: layer counts L_0..L_29 exact (L_28=27,075,575,000,693,458,275 < 2^65 ≤ L_29=72,132,939,227,850,469,070); word ranks 0/1/159/2^65−1 recomputed lexicographically; energy regimes 7p>30s, 6p<35s, p>222s verified by exact rational cross-multiplication; bounded-gap count [z^32](1+..+z^4)^16 = 10,651,488,789 ∈ [2^33,2^34); cube rank 37/38; window tests [0,64,0,8,432] and [0,29,0,0,221] reproduced; U1/U2 witnesses XOR-verified; min weight 8 via 2D enumeration (512 words, min 4) + slice independence + 216 boxes (145 survive extra check); both 129-pulse frames match pilot@2 + 7+20t+5z/17+20t+5z; slot distance 32 = 4×8; increasing-order span 22 / correction 5 symbols → +320 detect / +220 correct slots; 1-bit/slot converse |
| 3 | Submission oracles, 3 modes, tamper rejections | PASS | register.py & dual.py identical output under `-I -B`, `-I -O -B`, `-I -B -W error`; replay.py RC=0: all 14 tamper rejections (7 mutations × 2 oracles) fail as required |
| 4 | Lean clean rebuild + fresh kernel check | PASS | `import Init` only, 0 Mathlib, 0 sorry, 0 custom axiom; `lake build --wfail` RC=0; `lake env leanchecker --fresh -v Pulse` RC=0 |
| 5 | Axiom reports | PASS | 34/34 reports: 29 standard-only (propext/Classical.choice/Quot.sound), 5 zero; 0 nonstandard |
| 6 | Honest scope | PASS | "one bit per slot" stated; "does not establish… optimality among all permutations"; "No physical link was measured"; "no… measured energy claim" |
| 7 | Hygiene | PASS | verify_apros_gate.py `--dupes --strict` on README/FINDINGS/REPORT: 0 failures, 0 warnings; secret/ID scan of all 13 files: 0 hits |

SHA-256 (A/SHA256SUMS): `4d44b2881a9459c9590afce62fc866f67cd59748c9b67b29189ff2ff9dfbfd46`

## Package B — 8 Zero-Axiom Mixed van der Waerden Lower Bounds (local37_vdw_apfree_records)

| # | Check | Result | Evidence |
| :--- | :--- | :--- | :--- |
| 1 | Archive, checksum, zip, junk scan | PASS | 24/24 OK in sandbox; `vdw-apfree-records.zip` extracts byte-identical (diff -r clean, 24/24 OK); 0 build junk |
| 2 | Independent exhaustive AP audit | PASS | Own verifier, 85/85 checks: all 8 witnesses exact length N=bound−1, valid symbols, ZERO monochromatic APs across all 1,635,969 colour-specific APs (per-word counts 44,148 / 69,088 / 33,266 / 81,015 / 44,786 / 104,005 / 181,263 / 1,078,398 all reproduced brute-force and by closed form); packed Lean base-8 digits == witness bytes; theorem statements WGe match; FINDINGS/sources.json arithmetic consistent |
| 3 | C++17 & Python oracles, 3 modes, tamper | PASS | audit.py RC=0: both Python oracles identical across 3 modes; g++ `-std=c++17 -O3 -fopenmp -Wall -Wextra -Werror` build clean; 2 byte-identical C++ replays per witness; each oracle rejected 34 forced APs + 8 truncations + 8 bad digits |
| 4 | Lean clean rebuild + fresh kernel check | PASS | `import Init` only, 0 sorry/axiom; `lake build --wfail` RC=0; `lake env leanchecker --fresh -v Bounds` RC=0 |
| 5 | Axiom reports | PASS | 11/11 `#print axioms` reports empty (8 bound theorems + 3 general); ZERO axioms |
| 6 | Honest scope | PASS | Wagner Table 3 (2612.09340v1) cited; 3 starred search rows + 5 derived rows confirmed in sources.json; "exact values and priority… remain open"; lower bounds only |
| 7 | Hygiene | PASS | verify_apros_gate.py `--dupes --strict` on 4 Markdown files: 0 failures, 0 warnings; secret/ID scan of all 24 files: 0 hits |

SHA-256 (B/SHA256SUMS): `42cc72e6a5c78ef4f035b6e4d1b3cdf76f1e9745dced4251429103af5b16222c`

## Verdict

| Package | Score | Defects |
| :--- | :--- | :--- |
| A (Pulse timing codes) | 7/7 PASS | none |
| B (vdW lower bounds) | 7/7 PASS | none |

Post-teardown: both source `deliverable/` folders re-verified untouched — A 13/13 OK, B 24/24 OK, 0 junk. No source file was modified.
