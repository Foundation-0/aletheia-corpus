# SHIP RECEIPT: VIBE-SHIP-N0SYS-PHASE1

Date: 2026-12-30 (UTC). Shipper: automated research workflow on behalf of ahrazzle.

## Published artifacts

- PR URL: https://github.com/Foundation-0/n0sys/pull/3
- PR title: Phase 1 deterministic controls and adjudication state hash
- Head branch: `feat/phase1-singleton-closure-controls`
- Base branch: `feat/phase0-deterministic-controls` (branch of open PR #2; PR #3 is stacked on it)
- Commit SHA: `9309ba9472a271858b86efa49a1df810cb4fb6ea` (verified live as PR head via `gh api`)
- Issue comment URL: https://github.com/Foundation-0/n0sys/issues/1#issuecomment-8244867405
- Commit author identity: ahrazzle noreply (no personal username metadata in the public commit)

## Staged payload (what shipped)

Built on the clean public PR #2 tree, not on the internal working copy. Kept base-branch
versions of all shared files (they are the clean public prose); applied only the Phase 1
functional changes: `n0sys/state.py`, `n0sys/controls.py` (new), `n0sys/graph.py` and
`n0sys/__init__.py` (state-hash API), `n0sys/run_r4.py` (Phase 0 receipt names, deliverable
set, internal ruling references removed), `fixtures_phase1/` F5-F8, `benchmark_phase1.py`,
`verify_phase1.py`, `mutate_phase1.py`, root `run_r4.py`, `PHASE1_REPORT.md` (clean public
rewrite of the internal closure report), `README.md` (Phase 1 section added).

Excluded from the public PR: `BRIEF_*.md`, `*.log`, `docs/ISSUE1_EXCERPT.md`,
`N0SYS_PHASE1_CLOSURE_REPORT.md` (replaced by `PHASE1_REPORT.md`), root
`INTERFACE_CONTRACT.md` (public layout keeps `docs/INTERFACE_CONTRACT.md`).

Internal gate IDs renamed for public hygiene: `KG-1..KG-5` became `gate_1..gate_5` in
`benchmark_phase1.py`, `verify_phase1.py`, `mutate_phase1.py` and root `run_r4.py`; all
receipts regenerated inside the staging repo via `run_r4.py --write`.

## Pre-push verification (staging repo, all RC=0)

- `python3 -I -B n0sys/verify_phase0.py`: 65/65 checks pass
- `python3 -I -B n0sys/mutate_phase0.py`: 79/79 killed, 0 survivors, 0 misattributed
- `python3 -I -B verify_phase1.py`: 2,539/2,539 comparisons, 211 graphs, 0 failed, ok:true
- `python3 -I -B mutate_phase1.py`: 91/91 killed, 0 survivors, 0 misattributed, 0 crashes
- `python3 -I -B run_r4.py --check`: ok:true, 34 files, 3x byte-identical stdout per tool
  across modes `-I -B`, `-I -O -B`, `-I -B -W error`
- `sha256sum -c SHA256SUMS.txt`: 34/34 OK
- `sha256sum -c SHA256SUMS_PHASE0.txt`: 20/20 OK

R4 receipt hashes (identical in staging and fresh clone):
- receipt_sha256: `969894f66c2b08f9458ae0e164698b4dd8faba736d34f17e60d55ee3e06ae9ba`
- sums_sha256: `3d2ff9a4e4fe79b0d3e3bddd5fcec835c195e7b7000a515359a45999ec2573c4`
- Per-tool stdout recorded 3x (one per mode), all byte-identical; Phase 0 stdout digests
  `c80a496f...` (verifier) and `1a0ea067...` (mutation suite) are byte-identical to the
  PR #2 base-branch receipt.

## Fresh-clone verification (deleted afterwards)

Fresh clone of `feat/phase1-singleton-closure-controls` at commit `9309ba9`:
- `sha256sum -c SHA256SUMS.txt`: 34/34 OK, RC=0
- `sha256sum -c SHA256SUMS_PHASE0.txt`: 20/20 OK, RC=0
- `python3 -I -B run_r4.py --check`: RC=0, ok:true, files:34, receipt_sha256
  `969894f66c2b08f9458ae0e164698b4dd8faba736d34f17e60d55ee3e06ae9ba`, sums_sha256
  `3d2ff9a4e4fe79b0d3e3bddd5fcec835c195e7b7000a515359a45999ec2573c4` (byte-identical to staging)
- Clone left clean: no git modifications, no `__pycache__`

## Hygiene and prose gates

Full-tree leak scan of the staged PR (every file, `.git` excluded):
- 0 `/home/` or username paths
- 0 internal IDs (`ASTRA-`, `OPUS-`, `LPI-`, `EXP-`, `SOP-`, `KG-`, `AUDIT-`, `CS-`, `R-7`, `R-13`, `Savant`, `seq-N`, ruling references)
- 0 model/vendor/CLI/tier names
- 0 em dashes (U+2014) and 0 en dashes (U+2013) in any file
- 0 `@`-mentions in prose (Python decorators are code, not mentions)
- 0 bare `assert` statements (AST lint: 0 `ast.Assert` nodes; one docstring word "assert" in a lint description)
- 0 `__pycache__` / `.pyc`

`verify_apros_gate.py --dupes --strict` results, all 0 failures / 0 warnings:
- Staged: PR title+body file, `PHASE1_REPORT.md`, `README.md`, issue comment draft: 0/0 each
- Live: PR title+body re-fetched via `gh api` (byte-identical to staged): 0/0
- Live: issue comment re-fetched via `gh api` (comment 8244867405, byte-identical to staged): 0/0

Note: pre-existing PR #2 docs (`docs/PHASE0_SCHEMA.md`, `docs/INTERFACE_CONTRACT.md`) carry
A8 paragraph-length warnings under the gate; they are untouched base-branch content and were
not part of the required gate set (PR title+body, PHASE1_REPORT.md, issue comment).

## Scope framing shipped publicly

PR body, `PHASE1_REPORT.md`, `README.md` and the issue #1 comment all state: constructed
deterministic structural controls and impossibility witnesses over finite specified
operators, not an empirical LLM discovery or retrieval benchmark; Phase 2 empirical testing
remains open; scope tag `N1_provisional` with `empirical: false` (machine-checked as gate_5).

4-arm scorecard over the same 134 known-answer questions (published in PR body, report and
issue comment): A scalar threshold 95/134, B pairwise local 118/134, C proof-hash cache
122/134 with 12 stale approvals, D typed live state 134/134.

## Cleanup

- `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/n0sys_phase1_pr`: DELETED
- `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/n0sys_phase1_fresh`: DELETED
- STAGING_DELETED_OK
- No files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/` or `verification/AUDIT_LOG.md` were touched.

## Deviation disclosure

The commit was created without the usual agent co-author trailer: the mission's public
hygiene rules ban vendor/CLI names in the shipped PR, and the trailer would have introduced
them into public commit metadata. Commit author is the ahrazzle noreply identity instead.
