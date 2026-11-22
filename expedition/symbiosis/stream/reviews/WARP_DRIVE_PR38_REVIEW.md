# Independent Non-Author Executable Review: `Moissanite-Labs/warp-drive#38`

- **PR:** `Moissanite-Labs/warp-drive#38` (`OPEN`, `draft=False`, `MERGEABLE`, `REVIEW_REQUIRED`, `isPrivate=False`)
- **Title:** *"Research: preserve ratchet-001 N0 closure and Cave replay"*
- **Author:** `@orda-aska`
- **Branch / Exact Audited Head:** `iteration/2026-11-22-ratchet-001-public` @ `be46ba21a14e1607fad1d01b91b4f570ac68690a` *(delta from previously audited `9ed07ef4a648706858a122b3f3f9b21f07e910a2`: +1 commit, +67 files under `research/cave-four-transformations-poc/`)*
- **Exact Git Tree:** `6b0d3973012378e6c9e7a5a4146087a915f0f55a` (matches PR body)
- **Merge Base / `origin/main`:** base `10b54c8020aec294917ee7c118cc33da0c071691`, `origin/main` `063aaeeba9638c51c7f3fbb4ea86d5af11a3ee67` (`git merge-tree --write-tree origin/main HEAD` clean, `rc=0`, tree `56005847ff2d80646553a47fbdf92f39f10217b7`)
- **Scope Verified:** All `339/339` files audited via full Git clone (`+7,324/-0`, strictly `A` under `research/`, `GHA_DIFF=0` honoring Issue `#3`, `NON_RESEARCH_DIFF=0`)
- **Recommended GitHub Review Action:** **`REQUEST_CHANGES`** *(the new `67`-file Cave four-transformations reference replay in `be46ba21` is clean and approval-grade with `66/66` `SHA256SUMS OK` and `3/3` force-added `receipts.jsonl`; PR remains blocked solely by unresolved `WD-PR38-01` from `9ed07ef4`, where `.gitignore:11-12` still omits `11` required `.jsonl`/`.log` evidence files from `ratchet-001/` and `reviews/2026-11-22/`)*

---

## Blocking Finding (1 Unresolved Evidence-Integrity / Packaging Defect from `9ed07ef4`, Still Open at `be46ba21`)

### `WD-PR38-01` [HIGH] — `.gitignore` (`*.jsonl`, `*.log`) still omits `11` required evidence artifacts from earlier commits, breaking `ratchet-001` `run.py verify` and both `reviews/2026-11-22/` `SHA256SUMS` manifests

The repository root `.gitignore` ignores `*.jsonl` (line `11`) and `*.log` (line `12`). While commit `be46ba21` properly force-added all `3` `receipts.jsonl` logs under `research/cave-four-transformations-poc/runs/`, the `11` artifacts omitted in `9ed07ef4` remain missing at `be46ba21`:

1. **`research/ratchet-001/runs/001-baseline/receipts.jsonl` is still missing** (`git check-ignore -v` matches `.gitignore:11:*.jsonl`).
   - Both the PR body (*"Receipt-chain verification returned `chain_valid: true`"*) and `RESULT.md:15,21` (`Receipt log SHA-256: e33481b234e8ddf706cb477c77dd54c79e7dbeb829b4ae104d603228a3e46dcb`) rely on this file.
   - Running the PR's own verifier on a clean `be46ba21` checkout still fails immediately:
     ```sh
     python3 -I -B research/ratchet-001/evaluation/run.py verify --run-dir research/ratchet-001/runs/001-baseline
     # Exit 1: FileNotFoundError: [Errno 2] No such file or directory: 'research/ratchet-001/runs/001-baseline/receipts.jsonl'
     ```
2. **`research/reviews/2026-11-22/pr15-final/SHA256SUMS` still fails `sha256sum -c` on `9/33` entries** (all `9` missing `.log` files match `.gitignore:12:*.log`):
   - Missing: `independent-witnesses.harness-initial.log`, `independent-witnesses.log`, `legacy-constructor-types.log`, `legacy-nonbool-repro.log`, `test-normal.log`, `test-optimized.log`, `test_warp_drive_runtime_r5.py.log`, `test_weft_cross_audit_r5.py.log`, `worktree-add.log`.
   - The remaining `24/33` entries match `OK`. `pr15-final/PUBLICATION.md:7` states *"`SHA256SUMS` covers every file in this public copy except itself"*, and `pr15-final/REPORT.md` cites all `9` `.log` files as preserved raw outputs.
3. **`research/reviews/2026-11-22/pr20-rereview/SHA256SUMS` still fails `sha256sum -c` on `1/50` entries** (`tokenpage-raw-qa.jsonl` matches `.gitignore:11:*.jsonl`):
   - Missing: `tokenpage-raw-qa.jsonl` (`240,010` B, SHA-256 `8cc8f1ce...`, raw QA input for §5 recomputation). The remaining `49/50` entries match `OK`.

**Minimal requested fix:** Force-add the `11` omitted files (`git add -f ...`, just as commit `be46ba21` already did for `cave-four-transformations-poc/runs/*/receipts.jsonl`) and confirm on a fresh worktree that:
- `python3 -I -B research/ratchet-001/evaluation/run.py verify --run-dir research/ratchet-001/runs/001-baseline` outputs `{"chain_valid":true}` (and `receipts.jsonl` matches `e33481b234e8ddf706cb477c77dd54c79e7dbeb829b4ae104d603228a3e46dcb`),
- `sha256sum -c SHA256SUMS` passes `33/33` in `research/reviews/2026-11-22/pr15-final/`, and
- `sha256sum -c SHA256SUMS` passes `50/50` in `research/reviews/2026-11-22/pr20-rereview/` (or, if `tokenpage-raw-qa.jsonl` is intentionally excluded from Git, update `pr20-rereview/SHA256SUMS` and `PUBLICATION.md` to state that explicitly).

---

## Non-Blocking Notes

1. **`research/reviews/2026-11-22/pr15-final/legacy_nonbool_repro.py:66,72,73,74`:** Contains `4` bare `assert` statements (the sole finding of `aletheia v2.0.0 audit-check` across all `339` files; stripped under `python3 -O`). If kept frozen as a historical PR `#15` witness script, no change is strictly required, though explicit `if not ...: raise AssertionError(...)` would make it `-O`-safe.
2. **`research/cave-four-transformations-poc/` (`SOURCE.json.recorded_utc`):** As honestly disclosed in `RESULTS.md:55` and `review/final-evidence-review.md`, `SOURCE.json.recorded_utc` is format-checked but not digest-bound by the receipt chain or `SUMMARY.json`; all decision-relevant target, Aletheia, and lock fields remain bound. (Note also that live re-execution via `run.py` enforces exact `Python 3.14.6` + `numpy 2.5.4`, whereas `check_receipts.py`, `run.py --check`, and `test_harness.py` verify cleanly on Python `3.14.8`.)

---

## Independently Verified Passing Checks

### Delta Audit (`9ed07ef4..be46ba21`: `67` New Files in `research/cave-four-transformations-poc/`) — `PASS` (`0` Defects)

- **Manifest & Completeness (`67/67` files):**
  - `sha256sum -c SHA256SUMS` passes **`66/66 OK`** (`EXACT_SET_MATCH=True` — covers every committed file in `research/cave-four-transformations-poc/` except `SHA256SUMS` itself, including all `3` force-added `receipts.jsonl` logs).
- **Hygiene, AST & Safety (`aletheia v2.0.0 audit-check --strict-ancestors --safety-scan --scripts evaluation/test_harness.py`):**
  - **`PASS`**: `67` files scanned (`4` `.py`, `9` `.json`), `1/1` R4 parity script passed, `crlf_count: 0`, `pycache_count: 0`, `leak_count: 0`, `syntax_error_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `json_error_count: 0`, `ancestor_permission_findings_count: 0`, `safety_findings_count: 0`.
  - Independent regex scan across all `67` new files confirmed `0` personal home paths, `0` live credentials, and `0` CRLF endings.
- **Pinned Digests & Lock Binding:**
  - Verified verbatim SHA-256 matches against `RESULTS.md` and `LOCK.json`:
    - `LOCK.json`: `9f1c5cd103696d342b2b152de8058cde278e371d980526b5db6e3e08946f6466` (`7/7` locked source files match)
    - `cases.json`: `d8616d8708ea98c5b4704964ecdcde0d3e3bc11e17e66d6741fc6d29d5ba66d0`
    - `runs/run-001/receipts.jsonl`: `f98227b4c1b8ad5e102a078950ed88a74733a964762b27150e570d889fe80573`
    - `runs/run-001/SUMMARY.json`: `6f0c9358e2ad257c2161d21a350f4b00b5d4b2af1f0ec51eff41d07bd74ca019`
    - Terminal receipt `#17` (`K6-warnings`): `a613eafb93c4fc44867f20102a1dda393c596835a4455e3142023b155ee2c1d7`
- **3-Mode Isolated Execution (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `evaluation/test_harness.py`: **`19/19 OK`** in all `3` isolated modes (`57/57` control executions, bit-exact parity).
  - `evaluation/check_receipts.py --target <clean Cave @ a714ef798142> --run runs/run-001` AND `evaluation/run.py --check --target <clean Cave @ a714ef798142> --output runs/run-001`: **EXACT** bit-identical output across all `3` modes (`{"chain_valid":true,"outcome_counts":{"fail":2,"operational_failure":3,"pass":13},"receipt_count":18,"status":"REFERENCE_REPLAY_COMPLETE"}`).
  - Fail-closed negative controls: both `runs/development-run-001-cancelled` and `runs/development-run-002-cancelled` cleanly fail `check_receipts.py` (`rc=1`, `ValueError: run file set differs from the locked public manifest`).
  - `N0` `reference_replay` smoke-only boundary and `real_data_readiness: BLOCKED` are stated accurately and honestly throughout `README.md`, `RESULTS.md`, and `review/final-evidence-review.md`.

### Full PR Hygiene & Regression Checks (`339/339` Files at `be46ba21`)

- `isPrivate=False`, `GHA_DIFF=0` (honoring Issue `#3`), `NON_RESEARCH_DIFF=0` (strictly `339 A` under `research/`), clean `git merge-tree` against `origin/main` (`rc=0`, tree `56005847...`).
- `aletheia v2.0.0 audit-check research --strict-ancestors --safety-scan`: `339` files scanned (`14` `.py`, `202` `.json`), `0` CRLF, `0` pycache, `0` leaks, `0` syntax errors, `0` JSON errors, `0` unseeded RNG warnings, `0` ancestor permission findings, `0` safety findings (sole failure remains the `4` historical bare `assert`s in `pr15-final/legacy_nonbool_repro.py`).
- Repository unit suite (`PYTHONPATH=src:. python3 -B -W error -m unittest discover -s tests` and `-O -B -W error`): **`96` tests `OK (skipped=2)`** in both modes.
- Prior `9ed07ef4` checks (`ratchet-001` `LOCK.json` `9/9`, `test_harness.py` `10/10` x3 modes, full independent `132`-execution baseline replay) remain unchanged by `be46ba21`.

---

## Ready-to-Post GitHub Review Body (`REQUEST_CHANGES` / Delta Follow-Up on `be46ba21`)

> Independent executable delta audit of `be46ba21a14e1607fad1d01b91b4f570ac68690a` (tree `6b0d3973012378e6c9e7a5a4146087a915f0f55a`, all `339` added files under `research/`, `GHA_DIFF=0`, clean `git merge-tree` vs `main`).
>
> **Delta audit of `research/cave-four-transformations-poc/` (`67` new files in `be46ba21`) — `PASS` (`0` new defects):**
> - `sha256sum -c SHA256SUMS` passes **`66/66 OK`** (exact set coverage including all `3` force-added `receipts.jsonl` logs).
> - `LOCK.json` (`9f1c5cd1...`, `7/7` source files), `cases.json` (`d8616d87...`), `runs/run-001/receipts.jsonl` (`f98227b4...`), `SUMMARY.json` (`6f0c9358...`), and terminal receipt `#17` (`a613eafb...`) match `RESULTS.md` verbatim.
> - Isolated 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`): `evaluation/test_harness.py` **`19/19 OK`** (`57/57` executions), `evaluation/check_receipts.py --target <Cave @ a714ef798142> --run runs/run-001` and `evaluation/run.py --check` both return bit-identical `{"chain_valid":true,"outcome_counts":{"fail":2,"operational_failure":3,"pass":13},"receipt_count":18,"status":"REFERENCE_REPLAY_COMPLETE"}`, and both cancelled dev runs cleanly fail `check_receipts.py` (`rc=1`).
> - `0` bare `assert`s, `0` CRLF, `0` personal path leaks, `0` credentials, `0` safety findings across all `67` new files; repo unit suite passes **`96` tests `OK (skipped=2)`** in both normal and `-O` modes. Scope (`N0` `reference_replay`, smoke-only, `real_data_readiness: BLOCKED`) and the non-blocking `SOURCE.json.recorded_utc` digest note are honest and clear.
>
> **Remaining blocker (`WD-PR38-01`, still open from `9ed07ef4`):**
> The `11` `.gitignore`-dropped files from the earlier commits are still missing at `be46ba21`:
> 1. `research/ratchet-001/runs/001-baseline/receipts.jsonl` (`e33481b2...`) — `ratchet-001/evaluation/run.py verify` still fails with `FileNotFoundError`.
> 2. `research/reviews/2026-11-22/pr15-final/SHA256SUMS` — still fails on `9/33` `*.log` entries.
> 3. `research/reviews/2026-11-22/pr20-rereview/SHA256SUMS` — still fails on `1/50` (`tokenpage-raw-qa.jsonl`).
>
> Force-adding those `11` files (`git add -f ...`, matching what `be46ba21` already did for `cave-four-transformations-poc/runs/*/receipts.jsonl`) — or updating `pr20-rereview/SHA256SUMS` & `PUBLICATION.md` if `tokenpage-raw-qa.jsonl` is intentionally excluded — will clear this PR for immediate `APPROVE`.
