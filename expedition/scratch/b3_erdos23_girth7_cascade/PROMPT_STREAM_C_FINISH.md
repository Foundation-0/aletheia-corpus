# Stream C (Fast Finish): Write ERDOS23_SESSION_TIMELINE.md, ERDOS23_DEPENDENCY_MAP.md, ERDOS23_PALOMAR_SPEC.md, STREAM_C_SUMMARY.md

The previous worker already wrote `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/parse_erdos23_logs.py` and inspected the repo, then hit the timeout before writing the 4 markdown files. Be blazing fast (`<= 18` tool turns total!) and write ALL FOUR deliverables directly.

**Hard constraints:**
- **ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`)** anywhere.
- In `ERDOS23_DEPENDENCY_MAP.md` and `ERDOS23_PALOMAR_SPEC.md`: ZERO `/home/` paths and ZERO internal tracking IDs (`LPI-*`, `SOP-*`, `CS-*`, `EXP-*`).
- In `ERDOS23_SESSION_TIMELINE.md`: record exact `T^0` timestamps, turn counts, models/CLIs, dead ends, tool pivots, and referee findings cleanly from `parse_erdos23_logs.py` output + `PINGPONG_R1_PEER1.md` + `REFEREE_ERDOS23_ASTRA.md` + `REFEREE_ERDOS23_E2E_ASTRA.md`.

## Fast Execution Plan (batch bash calls!)
1. Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/parse_erdos23_logs.py` to get the exact parsed timeline stats of all 9 raw `.jsonl` logs.
2. In ONE bash call, get:
   - Exact `sha256sum`, `wc -l`, `wc -c`, and theorem declarations (`rg -n "^(theorem|lemma|def) "`) from commit `1b0c483` in `[REDACTED_SECRET:unix_home_path]/Projects/math0` (`git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 show 1b0c483:studies/erdos23-odd-girth-7-sharp/{Erdos23EndToEnd.lean,Erdos23Bounds.lean,verify_erdos23.py,REPORT_ERDOS23.md}` or read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/` + verify SHA-256 against `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 ls-tree -r 1b0c483 -- studies/erdos23-odd-girth-7-sharp/`).
   - Inspect `[REDACTED_SECRET:unix_home_path]/Projects/math0/results/oeis-all-r-fuss-catalan-quasimodular/{formalization.yaml,comparator.json}` and the first 35 lines of `[REDACTED_SECRET:unix_home_path]/Projects/math0/catalog.json` (do NOT read the whole `catalog.json`!).
   - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/REFEREE_ERDOS23_ASTRA.md` and `REFEREE_ERDOS23_E2E_ASTRA.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/PRIOR_ART_LOCK_SUMMARY.md`.
3. Immediately write all 4 deliverables (keep them crisp, thorough, zero bloat):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_SESSION_TIMELINE.md`: complete 9-stage `T^0` table, exact turning points, dead ends, tool pivots, Lean build errors encountered/fixed, and explicit separation of logical dependencies vs workflow interventions vs unmeasured claims.
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_DEPENDENCY_MAP.md`: exact file SHA-256 table for commit `1b0c483`, Rule #5 node-by-node dependency table (`kernel-checked Lean declaration (Pure-Init, leanchecker --fresh RC=0)` vs `exact tested Python code (3x -I)` vs `written proof`), and Rule #4 Atomic Certificate Boundary audit (explicitly noting order-6 SDP obstruction is exact Python + written proof, while Theorems A, A-sharpness, and B are 100% end-to-end kernel-checked in Pure-`Init` Lean 4).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_PALOMAR_SPEC.md`: copy-paste-ready Palomar / Registry spec matching `math0`'s `formalization.yaml` + `comparator.json` + `catalog.json` schema, verbatim Pure-`Init` Lean 4 signatures from `Erdos23EndToEnd.lean`, exact axiom profiles, exact reproduction commands, and clear boundary noting Theorem A solves Furedi-Simonovits Conj. 14.12 (`k = 3`, attributed to Erdos) while Erdos #23 (`k = 2`) remains open.
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/STREAM_C_SUMMARY.md` (`<= 24` lines).
4. Run a 1-second grep verifying ZERO `—` (`U+2014`) or `–` (`U+2013`) in all 4 outputs and ZERO `/home/` in `ERDOS23_DEPENDENCY_MAP.md` and `ERDOS23_PALOMAR_SPEC.md`.
