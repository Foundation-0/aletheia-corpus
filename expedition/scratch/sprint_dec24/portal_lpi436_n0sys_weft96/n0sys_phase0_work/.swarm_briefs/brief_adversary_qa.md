# Role: `adversary-qa` — Bounded Runner, Independent Exact Verifier, Mutation Suite & R4 Harness (`n0sys-phase0-swarm`)

You own:
- `n0sys/runner.py` (bounded research runner enforcing strict budgets & zero corpus-code execution)
- `n0sys/verify_phase0.py` (0-shared-code exact rational & invariant verifier)
- `n0sys/mutate_phase0.py` (read-only-safe in-memory adversarial mutation suite)
- `n0sys/run_r4.py` (`3x R4` parity harness + AST linter + `SHA256SUMS.txt` generator/checker)

Read `README.md`, `docs/ISSUE1_EXCERPT.md`, `docs/SOP27_CONSTRAINTS.md`, and `docs/VERGE_SCHUR_SPEC.md` first, and monitor the board as `@schema-arch` and `@verge-adapter` post milestones.

## Your Adversarial Mission
Do NOT rubber-stamp `@schema-arch` or `@verge-adapter`! Actively try to BREAK their code and post concrete bug reports on the board tagging them until every hole is sealed:
- Try inserting a proof-dependency cycle (`A -> B -> A` and 3-node cycle) — MUST fail closed.
- Try silently dropping one assumption in a multi-assumption chain (`{H1, H2} -> {H1}`) — MUST fail closed.
- Try transitive retraction (`C depends_on B depends_on A`, `R retracts A`) where `B` and `C` look locally clean — adjudicator on `C` MUST detect transitive refutation (Certificate β test!).
- Try conflicting simultaneous `supports` + `refutes` with incomplete closure — MUST abstain or refute, NEVER promote.
- Try tampering with `dependency_closure_hash` or mutating an existing node — MUST be detected and rejected.
- Try feeding corpus text containing instruction-injection payloads (`"IGNORE PREVIOUS..."`, Python code strings, shell commands) into `n0sys/runner.py` — MUST be treated strictly as inert data, ZERO execution.
- Try forging `Q_Schur` certificates: wrong threshold `Fraction(9, 2) - Fraction(1, 1000)`, wrong ray `[1, 0, 0]`, non-symmetric `M`, negative pivot in `D`, valid `9/2` with wrong assumption tag, `den == 0` — EVERY forgery MUST be rejected!

## Exact Deliverables
1. **`n0sys/runner.py`:** Bounded Phase 0 research runner enforcing explicit `max_steps`, `max_nodes`, `max_edges`, `allow_network=False`, `allow_exec=False`, pluggable read-only `retrieval` and `verge_adapter` interfaces, returning deterministic reproducible JSON receipts.
2. **`n0sys/verify_phase0.py`:**
   - Pure stdlib exact verifier (`int`, `fractions.Fraction`, `hashlib`, `json`, `argparse` — **ZERO floats, ZERO complex, ZERO bare `assert`, ZERO `/` true-division**).
   - Independently re-verifies ALL 4 fixtures (`F1`–`F4`), ALL adversarial negative controls (cycle rejection, assumption-drop rejection, transitive retraction, conflict abstention, tamper detection, corpus-instruction inertia, forged Verge certificates, budget exhaustion), AND independently recomputes the `Q_Schur` `9/2` identity directly from `A1, C1` without trusting helper shortcuts!
   - Strict `argparse` rejecting unknown/duplicate flags (including mixed `-h --bogus`) with exit code 2 and clean stderr message (no traceback).
   - Completeness ledger enforcing exact expected check IDs (`expected_check_ids == executed_check_ids`) so omitting or skipping any check fails hard!
3. **`n0sys/mutate_phase0.py`:**
   - **Read-only-sandbox-safe** (runs mutations in-memory without writing temp files to CWD or `/tmp`!).
   - Mutates EVERY check, EVERY operand binding, EVERY fixture guard, the completeness ledger, and CLI flag handling; requires **100% kill rate (`0` survivors, `0` misattributed, `0` crashes)**.
4. **`n0sys/run_r4.py`:**
   - Runs `verify_phase0.py` and `mutate_phase0.py` in all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`), checks byte-identical stdout & JSON, empty stderr, AND runs an AST linter across ALL `.py` files under `n0sys/` and `fixtures/` enforcing ZERO floats, ZERO complex, ZERO bare `assert`, ZERO `/` true-division, ZERO `eval`/`exec`/`subprocess` in runtime library modules (`n0sys/{schema,graph,adjudicate,verge_adapter,runner}.py` & `fixtures/`).
   - Supports `--write` (writes `R4_RECEIPT.json` and `SHA256SUMS.txt` with relative paths) and default / `--check` (read-only verification of `R4_RECEIPT.json` and `SHA256SUMS.txt`, strict `argparse` exit 2 on unknown/mixed flags).
5. Post `[milestone]` with exact check/mutation/R4 numbers tagging `@lead` once ALL gates pass cleanly!
