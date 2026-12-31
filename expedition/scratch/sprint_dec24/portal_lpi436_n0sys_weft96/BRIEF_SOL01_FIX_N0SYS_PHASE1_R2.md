# SOL-01 · Complete Hardening of n0sys Phase 0 + Phase 1 Against Blinded R2 Audit (ALL 31 Findings: P0:8, P1:18, P2:5 + Apros 0/0)

## Primary Audit Report (Read Completely Before Editing)
Read EVERY line of:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/AUDIT_ASTRA97_N0SYS_PHASE1_R2_VERDICT.md`

## Working Tree
All edits happen directly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/n0sys_phase1_work/`.

## Mission
Resolve EVERY SINGLE finding in the audit report (all 8 P0s, all 18 P1s, and all 5 P2s) cleanly, structurally, and with zero regressions or shortcuts:
1. **Close all 8 P0 blocking soundness & verification defects (`P0-01` .. `P0-08`):**
   - `P0-01` & `P0-02`: Enforce full transitive verification of every supporting/premise claim before any downstream theorem can be certified.
   - `P0-03` & `P0-04`: Ensure certificate-to-claim binding, family restrictions, and normalization checks are strictly enforced by the adjudicator/verifier (never controlled or bypassable by the proof submitter).
   - `P0-05`: Prevent conditional or incompatible non-proof edges from corrupting unconditional verdicts.
   - `P0-06`: Run full integrity verification before filtering/hiding any record so tampered records can NEVER silently disappear before adjudication.
   - `P0-07`: Reject JSON `null` or malformed/non-object receipts in R4 receipt verification (`isinstance(data, dict)` + full schema validation).
   - `P0-08`: Harden BOTH `mutate_phase0.py` and `mutate_phase1.py` so unexpected exceptions (e.g., `RuntimeError`, `TypeError`, `KeyError`, `AttributeError`, `NameError`, `SyntaxError`) are NEVER counted as semantic kills — only expected verification failure signals (`AssertionError` / explicit verification failure return / dedicated check-failure exception) count as kills! Verify by testing an injected `RuntimeError` mutant cannot be misclassified as a semantic kill.
2. **Close all 18 P1 defects (`P1-01` .. `P1-18`):**
   - Including reserved promotion metadata rejection, degenerate conflict cycles & witness duplication, memoization/dedup preventing exponential re-verification, complete record/snapshot immutability, sequence contiguity & structured errors, full target proof-closure in transfer provenance, authentic runner/child receipt binding, strict fixture pinning (Phase 0 + F5 + F6 + F7 without confounding unrelated IDs), fail-closed independent adjudicator + independent certificate checker witness/binding checks, strong semantic mutations (not expectation swaps/trivial inversions), complete Phase 1 completeness ledgers rejecting duplicate execution, complete `run_r4.py` inventory + raw-byte 3-mode parity + authentic child receipts, and full substantive claim binding in the prose gate.
3. **Close all 5 P2 defects (`P2-01` .. `P2-05`) + Legacy Apros Hygiene:**
   - Fix all 5 P2 wording/boundary/hygiene issues (`tau < 1/4`, honest import-independence wording, consistent `INTERFACE_CONTRACT.md`, cleanliness scanner coverage).
   - Also clean the 6 spaced-double-hyphens (` -- `) in `docs/PHASE0_SCHEMA.md` (and check ALL `.md` files in the tree) so that:
     `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict $(find . -maxdepth 3 -name '*.md' | sort)`
     passes `0/0` failures on EVERY `.md` file! (Note: respect `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: zero em/en dashes, zero spaced `--`, zero `/home/` or `/Users/` paths, zero internal IDs like `LPI-*`/`ASTRA-*`/`SOL-*`/`VIBE-*`/`SOP-*`).
4. **Add explicit adversarial regression tests** inside `verify_phase0.py` / `verify_phase1.py` / `independent_checks.py` reproducing EVERY ONE of the 8 P0 counterexamples and confirming each is cleanly rejected!

## Final Sealing & Verification (ALL Mandatory Under `PYTHONDONTWRITEBYTECODE=1`)
1. `python3 -I -B run_r4.py --write` -> exit 0
2. `python3 -I -B run_r4.py --check` -> exit 0
3. `python3 -I -O -B run_r4.py --check` -> exit 0
4. `python3 -I -B -W error run_r4.py --check` -> exit 0
   (Confirm byte-identical stdout across all 3 modes and empty stderr!)
5. `sha256sum -c SHA256SUMS.txt` -> 100% OK, covering EVERY file in the bundle (except `SHA256SUMS.txt`).
6. `verify_apros_gate.py --dupes --strict` across ALL `.md` files -> 0/0 failures.
7. Confirm `PYCACHE=0` (`find . -name '__pycache__' -o -name '*.pyc' | wc -l == 0`).
8. Do NOT push to GitHub or open any PR (blinded R3 cross-family audit comes next).
9. Write a concise `<= 30`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi436_n0sys_weft96/SOL01_FIX_N0SYS_R2_RECEIPT.md` mapping every P0 (8/8), P1 (18/18), and P2 (5/5) to exact `file:line`, plus test counts, mutation kill scores, 3-mode R4 parity hash, `SHA256SUMS.txt` count/digest, `apros 0/0` status, and `PYCACHE=0`.
