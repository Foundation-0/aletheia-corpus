# Fix All 7 P0, 7 P1, and 5 P2 Blinded Audit Findings in `n0sys` Phase 1

Read the complete blinded audit report at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/AUDIT_N0SYS_PHASE1_VERDICT.md`

Fix **EVERY SINGLE** finding (all 7 P0s, all 7 P1s, and all 5 P2s) inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_work/`

## Non-Negotiable Technical Requirements
1. **Fix Every Adjudicator & Graph Soundness Bug (Real Engine Fixes, Not Test Paper-Overs):**
   - **P0 (Counteredges):** `adjudicate.py` must respect ALL counteredge kinds (`refutes` and `retracts`), not merely `retracts`; add explicit tests & mutations confirming `B retracts A, C refutes B` stays abstention while mutating counteredge filtering fails cleanly.
   - **P0 (Support Validity):** A promoted/derived conclusion MUST require every supporting premise to be genuinely verified (rejecting any rejected/forged ray node, unverified node, or numerical-only observation as sole support). Reconcile `INTERFACE_CONTRACT.md`, `graph.py`, and `adjudicate.py`.
   - **P0 (Certificate-to-Conclusion Binding):** Bind certified numerical/exact thresholds in `adjudicate.py` & `verge_adapter.py` directly to the node's structured claim/statement so a valid `9/2` certificate CANNOT verify a node claiming threshold `4`! Add explicit regression & mutation tests.
   - **P1 (Uncontested Refuter Masking):** Fix `adjudicate.py` so one countered refuter NEVER masks a second uncontested refuter; an active uncontested refuter or withdrawal must block verification cleanly.
   - **P1 (Conditional Supports & Domain Preservation):** Fix `graph.py` & `adjudicate.py` so a `supports` edge carrying hypothesis `H` cannot yield an unconditional verified promotion between unconditional endpoints, and promotion rejects any changed domain.
   - **P1 (Circular Proof Ancestry):** Detect and reject circular proof ancestry (`S -> T`, promoted `Tp` referencing `T`, `Tp -> S`) in `graph.py` integrity and `adjudicate.py`!
   - **P1 (Verifier Context & Immutability):** Remove the silent `TypeError` retry without node context in `adjudicate.py`, and pass a deep-copied / read-only certificate snapshot into verifier callbacks so a misbehaving callback cannot mutate stored graph state during a query.
2. **Fix Every Fixture, Verifier, Prose-Gate & Mutation Suite Weakness:**
   - **P0 (F5 & F7 Payload/Query/Interval Pinning):** Both `verify_phase1.py` and `independent_checks.py` must enforce exact payload structure, distinct non-duplicate weak entries, non-empty queries/intervals, exact weak score invariants (`1/4` vs `3/4` tamper must FAIL both verifiers!), exact `N_quarter` invariants, and exact sweep rows!
   - **P0 (Two-Edge Probe-World Invariant):** Both verifiers must verify every probe world strictly obeys the two-edge premise (adding a third duplicating support edge MUST FAIL both verifiers!).
   - **P0 (Template-Bound Prose Gate):** Replace isolated-substring matching in `run_r4.py` with full sentence/table-row template-bound verification covering ALL headline counts, bounds (including `20` vs `19`), scores, and verdicts in `PHASE1_REPORT.md` so tampering ANY number or score fails both `--write` and `--check`!
   - **P1 (F6 Precision & Tree Enumeration):** Reconcile F6 node/role/query/hash description in `PHASE1_REPORT.md`, restrict F6 local probe observations cleanly (statement pairs + kind without leaking retraction destination/metadata), and make `independent_checks.py` genuinely enumerate all decision trees of depth `<= 2` rather than just grouping observations!
   - **P1 (Real Engine + Fixture Mutations, No Crash-as-Kill):** Extend `mutate_phase1.py` so mutations directly target `n0sys/adjudicate.py`, `n0sys/graph.py`, `n0sys/verge_adapter.py`, fixtures (`F5`/`F6`/`F7`), AND `n0sys/independent_checks.py` (not just verifier predicates!). Classify a mutant as killed ONLY when the verifier reports an explicit verification failure (`rc != 0` with explicit check failure, NEVER accepting an accidental `ZeroDivisionError` / `SyntaxError` / `ImportError` crash as a kill!).
3. **Fix All 5 P2 Precision & Hygiene Items:**
   - Narrow `zero-shared-code` wording to runtime import independence (or deduplicate/reimplement JSON/hash helpers independently in `independent_checks.py`).
   - Fix `tau < 1/4` strict boundary wording and conflict-before-revalidation wording in `PHASE1_REPORT.md`.
   - Reconcile object-only payloads, JSON predicates, and superseded signatures across `INTERFACE_CONTRACT.md`, `n0sys/graph.py`, `n0sys/schema.py`, and `fixtures/known_answers.py`.
   - Consistently distinguish implemented synthetic controls (F1-F7) from the proposed discovery benchmark across `README.md`, `PHASE1_REPORT.md`, and `docs/ISSUE1_EXCERPT.md`.
   - Remove internal workflow notes and the reconstructible banned-prefix list from `INTERFACE_CONTRACT.md`, `docs/PHASE0_SCHEMA.md`, and `n0sys/run_r4.py` (ensure zero `/home/`, `/Users/`, internal IDs, or model/vendor names anywhere inside `n0sys_phase1_work/`).
4. **Full Verification & Read-Only Replay:**
   - Keep 100% pure exact arithmetic (zero floats/complex/true-division in exact computations, zero bare `assert`s across all `.py` files).
   - Run `TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B n0sys/run_r4.py --write --jobs 2`
   - Run `TMPDIR=/dev/shm CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B n0sys/run_r4.py --check --jobs 2`
   - Run `sha256sum -c SHA256SUMS.txt`
   - Test a real `chmod -R a-w` read-only copy in `/dev/shm/test_ro_n0sys_fix` (`python3 -I -B n0sys/run_r4.py --check --jobs 2` exits `0`), then delete `/dev/shm/test_ro_n0sys_fix`.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict README.md PHASE1_REPORT.md INTERFACE_CONTRACT.md` (`0/0` required!).
   - Confirm `PYCACHE=0` and `0` leaks.
5. **Receipt:**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/VIBE_FIX_N0SYS_PHASE1_RECEIPT.md` mapping EVERY ONE of the 7 P0s, 7 P1s, and 5 P2s to exact file:line fixes, regression tests, mutation kills, 3-mode R4 parity, RO-copy check, `SHA256SUMS.txt` digest, and `apros 0/0` confirmation.
