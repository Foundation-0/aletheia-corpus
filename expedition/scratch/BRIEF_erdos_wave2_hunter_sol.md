# Pure Mathematics Scouting Task: LPI-129 Wave 2 — 12 Brand-New Genuinely Open, High-Leverage Full-Closure Erdős Targets

## Context & Strict Screening Rules (Learned from Wave 1!)
We are hunting for **GENUINELY OPEN, UNCLAIMED** Erdős problems on `teorth/erdosproblems` (`problems.yaml`) that admit a **complete YES/NO resolution** (finite counterexample/construction via SAT/ILP/C++/algebra, OR clean elementary/structural/additive/graph/number-theory proof).

**MANDATORY EXCLUSIONS (DO NOT WASTE SOLVER TIME ON ALREADY-SOLVED PROBLEMS!):**
1. Exclude EVERY row whose YAML status is NOT strictly `open`, `falsifiable`, or `verifiable` (in particular, **EXCLUDE all `open (Lean)` / `falsifiable (Lean)`** — our Wave 1b audit proved `(Lean)` means a formalized solution exists!).
2. Exclude ALL problems already solved/claimed in:
   - **`https://github.com/humanfia/math`** (NEW MANDATORY CHECK — scan its live tree via `gh api` or web! It already had a Lean proof of `#352`!).
   - **`https://github.com/1337isnot1337/solved-conjectures`** (live tree + open PRs).
   - **`0thernes`** public repos.
   - All open + recent merged PRs on `teorth/erdosproblems` and `google-deepmind/formal-conjectures`.
   - All our Wave 1 targets (`#273, #151, #461, #686, #352, #699, #1056, #677, #243, #835, #44, #642`) and our earlier partial tracker targets.
3. For EVERY finalist candidate, fetch the **live** `erdosproblems.com/<N>` page, forum thread, and proof-claims tab, PLUS search the web for `"Erdős problem <N>"` / recent 2025–2026 arXiv/GitHub solves, to confirm **`OPEN_CONFIRMED = true`** (zero surviving full-solve claims!).

## Selection Bias (Aim for ACTUALLY CLOSEABLE Problems — Not Famous Millennium-Hard Walls!)
Prioritize **under-explored, lower-profile, sharply stated** open problems where modern exact computation (SAT/SMT/ILP/C++ backtracking/lattice/finite-field/Groebner/LP-duality) OR a clever algebraic/combinatorial/graph-theoretic/elementary-number-theory proof has a **genuine shot at a COMPLETE YES/NO CLOSURE** in a single `gpt-6.3-astra ultra`, `claude-opus-5-5 high`, or `devin fusion` run:
- **Class A (5 targets — Finite Disproof / Explicit Counterexample / Explicit Construction):** Problems where finding ONE finite graph, coloring, set of integers, polynomial, covering, matrix, or small-parameter family completely settles the problem (`NO` or `YES`), and where prior searches stopped small (or nobody ran SAT/ILP/modern C++).
- **Class B (4 targets — Crisp Combinatorial / Graph / Finite-Field / Lattice / Additive Proof):** Problems closely adjacent to our verified exact-operator toolkit (Sidon/difference sets, coverings/transversals, graph cycles/colorings/Ramsey, LP/Delsarte/Hilbert-Nullstellensatz certificates, divisor/binomial/modular obstructions) with NO known abc/Ridout/RH-hard barrier.
- **Class C (3 targets — Elementary Number Theory / Recurrences / Sequences):** Cleanly stated sequence/divisibility/representation problems with concrete structural levers.

## Deliverables
1. Save ranked catalog to:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md` (with compact top summary table in lines 1–35 + detailed section per problem including exact live statement, live forum summary, closure direction, why it is realistically attackable, falsification traps, and recommended solver CLI).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.json`
2. Also save the `humanfia/math` solved-problem exclusion list to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/humanfia_solved_mask.json` so future runs never repeat that miss!
3. Write a `<=18`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_wave2_hunter_receipt.txt`:
   - `STATUS=COMPLETE`
   - `HUMANFIA_SOLVED_COUNT=<N>`
   - `CANDIDATES_AUDITED=<N>`
   - `EXCLUDED_PRIOR_CLAIMS=<N>`
   - `FINAL_TARGETS=12`
   - `TOP_6=<comma-separated #numbers with (A/B/C, direction)>`
   - `NEXT_6=<comma-separated #numbers with (A/B/C, direction)>`
   - `REPORT_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md`
