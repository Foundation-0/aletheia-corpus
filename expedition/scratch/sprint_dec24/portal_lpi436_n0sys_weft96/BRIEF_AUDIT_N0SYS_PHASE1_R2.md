# Hostile Blinded Full-Tree Audit: Epistemic Adjudication Engine (Phase 0 + Phase 1)

You are performing a completely independent, hostile, read-only adversarial audit of the repository snapshot in your current working directory.

## Scope & Objectives
Inspect EVERY code file, test file, mutation harness, R4 runner, fixture, schema, and Markdown document in the snapshot. Do not trust claims in reports or receipts; verify every mathematical, logical, algorithmic, and engineering claim directly against the source code and by carefully analyzing adversarial inputs and edge cases.

Specifically audit:
1. **Adjudication & Soundness Semantics (`adjudicate.py`, `graph.py`, `schema.py`, etc.):**
   - Are ALL counter-edge kinds handled without masking uncontested refuters or allowing circular ancestry?
   - Are rejected, numerical, conditional, or unverified premises strictly blocked from certifying downstream claims?
   - Is certificate-to-claim binding cryptographically and structurally airtight (no replay/swapping, no silent verifier retry, immutable snapshots)?
   - Are edge-case score bounds (e.g. strict `tau < 1/4`, empty/duplicate payloads, non-object JSON payloads, degenerate graphs) enforced cleanly?
2. **Independent Verification & Fixtures (`verify_phase0.py`, `verify_phase1.py`, `independent_checks.py`):**
   - Do fixtures genuinely test the claimed edge cases without tautological self-reference, vacuous assertions, or weak/unpinned scores?
   - Is the 202-tree enumeration (and any other exact combinatorial/mathematical count) independently derived and exact, with zero shared code or hardcoded shortcuts?
   - Are there any bare `assert` statements that disappear under `-O`, floating-point precision bugs, or non-deterministic orderings?
3. **Mutation Harness & R4 Gate (`mutate_phase0.py`, `mutate_phase1.py`, `run_r4.py`, `SHA256SUMS.txt`):**
   - Are all mutations genuine semantic mutations killed by real semantic failures (zero crash-as-kill cheating, zero weak/equivalent mutants)?
   - Does `run_r4.py` enforce genuine 3-mode `-I -B` / `-I -O -B` / `-I -B -W error` parity, host-path hygiene (including `/home/` and `/Users/`), prose-gate binding, and complete `SHA256SUMS.txt` coverage with no unverified files?
4. **Documentation, Scope & Hygiene (`README.md`, `PHASE1_REPORT.md`, `INTERFACE_CONTRACT.md`, `docs/*`):**
   - Do docs accurately match implementation (no overclaiming, synthetic vs discovery benchmarks clearly distinguished, exact import-independence wording, zero internal IDs or local machine paths)?

## Required Output Format (Stdout Only — Read-Only Environment)
Do NOT attempt to modify or create any files. Print your complete audit report directly in your final response, starting with this exact single header line:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (replacing verdict with `PASS`, `PASS_WITH_FIXES`, or `FAIL`, and counts with exact integers).

Then list:
- **P0 (Blocking soundness/security/cheating defects)** with `file:line`, minimal concrete counterexample, and exact fix.
- **P1 (Material correctness/coverage/rigor defects)** with `file:line`, concrete failure mode, and exact fix.
- **P2 (Minor clarity/wording/hygiene nits)** with `file:line` and concise fix.
- **Verified Strengths** (brief concrete list of invariants confirmed directly in code).
