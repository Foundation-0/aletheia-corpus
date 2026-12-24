# Receipt: housekeeping wave, parts 1 and 2 (2026-12-24)

**Claim ledger:** `runtime_doctor.py claims` prints `status=OK` (verified=0 ungated=12 failed=0). `cartography/claim_ledger.sqlite` was 0 bytes and is now schema v1.
- Every claim is UNGATED: evidence exists and hashes match, but no decoy or perturbation gate was recorded. UNGATED is not VERIFIED.
- Local verifiers were rerun today; PR claims rest on `gh pr checks`. Transcripts: `scratch/sprint_dec24/claim_evidence/`.
- Paired-RoPE: all 3 modes exit 0 with identical output, matching the published hash `475b64722694`.
- LPI-324 and its GPU V1 are recorded as PARTIAL: in V1 the shuffled control beat the controller at every batch size.
- Two seeds were mislabelled in the brief: weft#528 is in `Moissanite-Labs`, and mpai17/ankhdjet#1 is an issue, not a PR.

**Statuses:** LPI-316..319, 322, 323, 325, 326 are DONE. LPI-320, 321, 324 stay ALIVE (weft PR, reviews and GPU V2 pending). Inbox and ideas ledger agree.

**math0#323:** part 1 had already CLOSED it at 15:59Z, with comment 8038702039. That comment cites exact-obstructions#1 (397 theorems), not #2 (429). No second comment posted. The oversight line is in the PR body.

**Engine:** https://github.com/Foundation-0/aletheia/pull/173, head `57cab96fac5ddefb3b7507669d9fc7241e5ddf45`, opened by part 1 from current `main`. OPEN, mergeable, CI at 10:13 CST: 7 PENDING, 9 SUCCESS.
- The old worktree `aletheia-s168-velocity-engine` still has its 18 dirty files, untouched. 8 already match `main`; the speedups are in #173. Part 1 ran the engine suite there (486 tests, 3 modes); part 2 did not rerun it.
- Not carried over: older `law2b_rescue_guard.py` and `sop12_guard.py` (plus tests). `main` has newer hardened versions. The local `sop12` tail-read of oversized boards exists only there.

**Corpus:** https://github.com/Foundation-0/aletheia-corpus/pull/5 (OPEN, private), commit `449d98806d4d9ad60415b7a31c84229a325968fb`, pushed without force.
- Gates: compile OK, verify 3/3, full verify OK, `sha256sum` OK, 0 live secrets. This receipt and later ledger rows are not in that commit.

**Plugin:** selector self-test passes, 14/14 test files pass, `agy plugin validate --strict` passes. Codex accepts `--effort`. SOP27 path and the vibe alias were already clean.
