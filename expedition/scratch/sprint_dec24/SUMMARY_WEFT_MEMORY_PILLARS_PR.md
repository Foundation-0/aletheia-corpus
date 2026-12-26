# Weft Memory Pillars PR Receipt

- PR URL: https://github.com/Moissanite-Labs/weft/pull/528
- Branch: `feat/memory-pillars-fast-weights-py-gauge`
- Commit SHA: `2be6548e95a04e35202b9f2a472678a327bb3797`
- Base: `main` (`070fdef`); 14 files changed, 1033 insertions, 0 deletions.
- CI status: ALL PASS (verify, dco, papers, telemetry-browser, plasm-macos, link-check, secret-scan, siliconcordat-bundle, CodeQL, 4 Analyze jobs).
- CI run: https://github.com/Moissanite-Labs/weft/actions/runs/51608923062

## Verification
- New CPU tests: 6/6 runs PASS (2 suites x 3 modes: `python3 -I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES=""`).
- Fast weights counts: oracle=3, prefix=8, planted faults=2, receipt cross-checks=4.
- Py gauge counts: units=17, illegal merges=52, oracle=110, faults=8, paired t=4.
- Pre-existing weft tests: all Python suites pass with pinned CI deps except one host-dependent live formal-proof synthesis test (unrelated to this diff); GitHub `verify` passed fully.
- Repo guards: lane check, test coverage (55/55 test files), link check (202 links), DCO script (15/15) PASS.
- Fresh-clone CPU replay: 6/6 PASS, both `SHA256SUMS` OK.

## Packaging hygiene
- `memory/`: 12 files, 64K total, largest file 8647 bytes (`WEIGHTS=0`).
- 0 model weights, 0 raw logs/corpora >1 MB, 0 `__pycache__`, 0 `/home/<user>` paths.
- Pure standard library Python; no trained weights or corpora shipped.
- Honest verdicts preserved: fast weights 2 of 4 documented outcomes pass (1 of 4 formal gates); py gauge 2 of 4 gates pass, overall FAIL.

## apros audit
- `verify_apros_gate.py --strict` on README.md, memory/README.md, both pillar READMEs, and PR body: 0 failures (6 pre-existing A8 warnings in base README, 1 A8 warning in PR body).
- Manual sweep: 0 em dashes, 0 internal IDs, 0 `/home/<user>` paths, 0 model/CLI/vendor names in prose.
- PR body `--dupes`: PASS (0 failures).

## Cleanup
- `/tmp/weft_memory_pillars` and `/tmp/weft_memory_pillars_replay` removed.
