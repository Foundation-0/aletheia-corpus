# SHIP_N0SYS_PHASE0_RECEIPT

Date: 2026-12-30. Task: ship Phase 0 deterministic controls PR to Foundation-0/n0sys (Issue #1).

## Published artifacts
- PR: https://github.com/Foundation-0/n0sys/pull/2 (title: "Phase 0 deterministic controls", refs #1)
- Branch: `feat/phase0-deterministic-controls` (off `main` @ dfc3816)
- Commit: 8e75f2343f862a6720986814f185172290bb9eea
- Issue #1 comment: https://github.com/Foundation-0/n0sys/issues/1#issuecomment-8244082648
- Both carry footer: "Posted via an automated research workflow on behalf of ahrazzle."
- Code scanning default-setup state: `not-configured`; no codeql.yml added.

## Public files shipped (20 total; 18 hashed in SHA256SUMS.txt + 2 receipt files)
README.md; docs/PHASE0_SCHEMA.md; docs/INTERFACE_CONTRACT.md;
n0sys/{__init__,schema,graph,adjudicate,verge_adapter,runner,verify_phase0,mutate_phase0,run_r4}.py;
fixtures/{__init__,known_answers}.py; fixtures/F1..F4_*.json (4);
R4_RECEIPT.json; SHA256SUMS.txt.

## Excluded internal material (never copied to staging)
docs/SOP27_CONSTRAINTS.md, docs/ISSUE1_EXCERPT.md, docs/VERGE_SCHUR_SPEC.md,
PHASE0_REPORT.md, .swarm_briefs/, and the workspace R4_RECEIPT.json/SHA256SUMS.txt
(regenerated fresh in staging via `run_r4.py --write`).

## Scrubs applied (staged clone only; source workspace untouched, 21/21 original hashes re-verified intact)
- `run_r4.py` deliverable set patched: root `INTERFACE_CONTRACT.md` append removed;
  contract now ships at `docs/INTERFACE_CONTRACT.md` (covered by the docs/*.md glob).
- All em/en dashes removed from every staged file (README, docs, n0sys/*.py comments).
- All @-mentions removed from docs (Python decorators in .py are code, kept).
- Internal references removed: seq-27/28/29/32, lead/schema-arch/verge-adapter/
  adversary-qa handles, "per ruling" strings, docs/VERGE_SCHUR_SPEC.md reference
  (now points at fixtures/F4_verge_schur_9_2.json), "milestone"/"ratified" wording.
- Behavior unchanged: verify/mutate receipt hashes identical to swarm records.

## Staged verification (pre-push, all RC=0, 0 stderr)
- `sha256sum -c SHA256SUMS.txt`: 18/18 OK, relative paths only.
- `verify_phase0.py`: 65/65 PASS, ledger 65==65, receipt ddf4a693c99a6bc0..., stdout c80a496faca17c8d...
- `mutate_phase0.py`: 79/79 KILLED, 0 survivors, 0 misattributed, 0 crashes, receipt 339d3436b2ae66e7..., stdout 1a0ea0672fcf9fc2...
- `run_r4.py --check`: problems=0, 3x R4 byte-identical parity, 6/6 CLI exit-2 probes, AST lint 11 files 0 violations, 0 __pycache__.
- Mandatory leak rg scan: 0 hits. Em/en dash scan: 0 hits. @-mention scan (md/json): 0 hits.

## Fresh-clone verification (post-push, branch @ 8e75f23, all RC=0, 0 stderr)
- `sha256sum -c`: 18/18 OK. `verify_phase0.py`: 65/65 (receipt ddf4a693...).
- `mutate_phase0.py`: 79/79 killed (receipt 339d3436...).
- `run_r4.py --check`: problems=0 (receipt 4fd21b3cf3b08dac...).
- All files byte-identical to staged clone; 0 leaks; 0 __pycache__/*.pyc.
- SHA256SUMS.txt sha256: ab47be8ae012a2ae6cdbbdd09854c9e842ad730b4adc0160ff8a4b49fe673ce3
- R4_RECEIPT.json sha256: 24b28fa86aa4887cb5e4dd9361448d101ea211bf344ae4d6bdbad6847c9bf441
- R4 receipt_hash: 29c4ae95c15796c52f7766931cb640d8fb2c74a896fc343e979d882b5904087a; sums_files=18; gates_ok=true.

## apros gate (verify_apros_gate.py --dupes --strict), all 0 failure(s), 0 warning(s)
- Staged: README.md 0/0, PR body 0/0, #1 comment 0/0.
- Live (re-fetched): README.md via API 0/0 and via fresh clone 0/0, PR body 0/0, #1 comment 0/0.
- Live bodies match the gated drafts (modulo GitHub trailing newline).

## Cleanup
- `$HOME/.cache/pr_stage/n0sys_phase0_ship` and `n0sys_phase0_verify` deleted; all temp
  draft/output files deleted. STAGING_DELETED_OK
