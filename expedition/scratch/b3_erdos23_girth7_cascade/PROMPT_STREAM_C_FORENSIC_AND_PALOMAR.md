# Stream C: Forensic Session Tomography (`T^0`), Rule #5 Dependency Map & Palomar Registry Spec

You are running **Stream C** of the `SOP-29 B3` Breakthrough Cascade for our end-to-end Lean 4 proof of Erdos's odd-girth `>= 7` bipartization conjecture (`D_2(G) <= N^2 / 49`, sharp for balanced `C_7` blow-ups) and low-`C_5` bound (`#C_5 <= N^5 / 60000 => D_2(G) <= N^2 / 25`), shipped in `Foundation-0/math0` PR #309 (`study/erdos23-odd-girth-7-sharp`, commit `1b0c483`).

**Hard constraints:**
- **ZERO em dashes (`U+2014`) and ZERO en dashes (`U+2013`)** in ALL output files.
- Ground every timestamp, turn count, failure, pivot, and declaration name directly in primary `T^0` files on disk (never guess from memory).
- For deliverables intended for public/PR reuse (`ERDOS23_DEPENDENCY_MAP.md`, `ERDOS23_PALOMAR_SPEC.md`), keep ZERO `/home/` paths and ZERO internal tracking IDs. (In the internal forensic tomography `ERDOS23_SESSION_TIMELINE.md`, model/CLI/log facts ARE required by `SOP-29 §10` so both solvers can ground their `§2` self-meta-reflections in exact `T^0` evidence!)

## Tasks

### 1. Forensic Session Tomography (`ERDOS23_SESSION_TIMELINE.md`)
Write a small Python parser in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/parse_erdos23_logs.py` (run with `python3 -I -B`) to extract exact turn counts, wall-clock start/end timestamps, tool call counts, dead ends, pivot moments, Lean compilation failures & fixes, and referee findings from ALL 9 raw `T^0` logs:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/lpi277d_erdos23_opus56.jsonl` (Initial Opus 5.6 R1 attempt)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo1_r1_astra63_erdos23.jsonl` (Astra R1: order-6 flag SDP obstruction & fractional-layer reduction)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo1_r2_opus56_erdos23.jsonl` (Opus 5.6 R2a: 3-colouring `K_5` lift closing `D_2 <= N^2/49`)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo1_r2b_opus56_erdos23.jsonl` (Opus 5.6 R2b: `Erdos23Bounds.lean` + `#C_5 <= N^5/60000`)
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/blinded_referee_erdos23_astra.jsonl` (Astra Audit 1: exact finite blow-up identity `D_2(G(t)) = t^2 D_2(G)` & `3^10` re-enumeration)
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/erdos23_end_to_end_opus56.jsonl` (Opus 5.6 E2E Lean 4 construction part 1)
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/erdos23_e2e_finish_opus56.jsonl` (Opus 5.6 E2E Lean 4 completion + `leanchecker --fresh`)
8. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/blinded_referee_erdos23_e2e_astra.jsonl` (Astra Audit 2 on `Erdos23EndToEnd.lean`, `P0 = None`, 5 P1/P2 prose catches)
9. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pkg_math0_erdos23_sonnet55.jsonl` (Sonnet 5.5 PR #309 packaging, `apros 0F/0W`, dual Lean & R4 verification)

Also cross-reference `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/PINGPONG_R1_PEER1.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/REFEREE_ERDOS23_ASTRA.md` and `REFEREE_ERDOS23_E2E_ASTRA.md`.
Clearly separate:
- Logical proof dependencies,
- Documented cross-architecture workflow interventions (e.g., how Astra's order-6 obstruction redirected Opus 5.6 away from order-6 flag SDP, and how Astra's Audit 1 & Audit 2 drove the E2E Lean proof and prose corrections),
- Unmeasured / speculative claims (explicitly mark anything not directly evidenced in logs as unmeasured).

### 2. Rule #4 & Rule #5 Dependency Map and Atomic Certificate Boundary Audit (`ERDOS23_DEPENDENCY_MAP.md`)
Inspect the exact shipped files from `Foundation-0/math0` branch `study/erdos23-odd-girth-7-sharp` (commit `1b0c483`, accessible via `git -C [REDACTED_SECRET:unix_home_path]/Projects/math0 show 1b0c483:...` or local copies in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi277_opus56_frontier/erdos23/`):
- `studies/erdos23-odd-girth-7-sharp/Erdos23EndToEnd.lean`
- `studies/erdos23-odd-girth-7-sharp/Erdos23Bounds.lean`
- `studies/erdos23-odd-girth-7-sharp/verify_erdos23.py`
- `studies/erdos23-odd-girth-7-sharp/REPORT_ERDOS23.md`
Produce:
- Exact SHA-256 hashes, byte sizes, line counts, and theorem counts of every file in `1b0c483`.
- A **complete node-by-node dependency table** mapping EVERY mathematical claim (Theorem A `erdos_odd_girth_7_bipartization`, Sharpness `c7_blowup_sharp`, Theorem B `erdos23_low_c5_bipartization` & `erdos23_low_c5_bipartization_ordered`, intermediate `K_5` / 3-colouring orbit lemmas, blow-up scaling lemmas, and the order-6 flag-SDP obstruction `3728561333/80150983996 > 93/2000`) to its EXACT verification tier:
  - `kernel-checked Lean declaration (Pure-Init, leanchecker --fresh RC=0)`,
  - `exact tested Python code (3x -I parity, Fraction/int)`, or
  - `written proof only`.
- Explicit **Atomic Certificate Boundary check (Rule #4)**: verify tuple/orbit counts (`279` / `127` / `3^10`), integer bit-width bounds, zero `sorry`, zero `native_decide`, zero custom axioms, and note explicitly that the order-6 flag-SDP obstruction is `exact tested Python code + written proof` (NOT in Lean), whereas Theorems A, A-sharpness, and B ARE 100% end-to-end kernel-checked in Pure-`Init` Lean 4!

### 3. Registry & Palomar Submission Readiness Sheet (`ERDOS23_PALOMAR_SPEC.md`)
Inspect `[REDACTED_SECRET:unix_home_path]/Projects/math0` for existing Palomar specs, `catalog.json`, and Lean workflow requirements (check `catalog.json` or any `PALOMAR*.md` / `palomar` branches/docs in `[REDACTED_SECRET:unix_home_path]/Projects/math0` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/`).
Since Theorems A, A-sharpness, and B ARE fully kernel-checked in Pure-`Init` Lean 4 (`0` external imports, `leanchecker --fresh RC=0`), build a live copy-paste-ready **Palomar / Registry Submission Sheet** containing:
- Exact problem metadata (Erdos 1986 Conjecture 14.12 `k = 3`, Furedi-Simonovits 2013 p. 84, Erdos Problem #23 subproblem),
- Exact Pure-`Init` Lean 4 theorem statements verbatim from `Erdos23EndToEnd.lean`,
- Exact axiom profiles (`[propext, Classical.choice, Quot.sound]` or subsets),
- Exact reproduction commands (Lean 4.36.0, Lean 4.37.1, `leanchecker --fresh`, 3-mode Python verifier),
- Exact `catalog.json` entry proposal for `Foundation-0/math0` if/when merged,
- Clear separation of what is kernel-checked vs what remains open (`k = 2` full Erdos #23 `D_2 <= N^2/25` without `#C_5` restriction; `k >= 4` odd girth `>= 9`).

## Deliverables (write ALL 4 files)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_SESSION_TIMELINE.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_DEPENDENCY_MAP.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/ERDOS23_PALOMAR_SPEC.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/STREAM_C_SUMMARY.md` (`<= 25` lines receipt for coordinator).
