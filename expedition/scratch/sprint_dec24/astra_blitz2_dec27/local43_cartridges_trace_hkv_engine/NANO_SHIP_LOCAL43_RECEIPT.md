# NANO SHIP RECEIPT: programmable cartridges + trace isolation + HKV engine

- PR: https://github.com/Moissanite-Labs/weft-loom/pull/80 (responds to issue #61)
- Branch: `feat/programmable-cartridges-trace-hkv` -> `main`
- Commit: `2367b53130c16421eb3d41f9d6b4cd240d68fbbc`
  "Add programmable cartridges, trace isolation, and HKV engine"
  Author/committer: shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By
- Path: `experiments/programmable-cartridges-trace-hkv/` (21 files: 20 checksummed + SHA256SUMS)
- SHA256SUMS: 20 entries, recomputed after md hygiene edits, `sha256sum -c` 20/20 OK
- Archive verify: `git archive HEAD:experiments/programmable-cartridges-trace-hkv` extracted,
  `sha256sum -c SHA256SUMS` exit 0, 20/20 OK (verified on both the initial and amended commit)
- Hygiene edits in copied tree only: removed `$HOME/Projects/...` interpreter paths,
  the "Local research inputs" internal-path table, and the `local43_run_site` doc function;
  `local43.hpp` / `Local43.lean` file and module names kept. Zero `__pycache__`/`.o`.
- apros gate (`verify_apros_gate.py --dupes --strict`):
  - staged tree .md files (README.md, MATHEMATICS.md, POST_PAUSE_QWEN4_DORY_RECIPE.md):
    0 failures, 0 warnings each
  - staged PR body: 0 failures, 0 warnings, footer line once
  - live PR body (read back via `gh pr view`): 0 failures, 0 warnings, footer line once
- CI (`gh pr checks 80 --watch`): all pass:
  Analyze (actions, c-cpp, javascript-typescript, python), CodeQL,
  audit-ledger-tooling, indexes, siliconcordat-cut-bundle
  Note: first CI run failed on `indexes` (experiments/README.md lacked an entry link
  for the new folder). Added the index row (status `pilot`), amended the commit,
  force-pushed; second run all green.
- Source tree `deliverable/` untouched: SHA256SUMS re-verified 20/20 OK after shipping.
- Teardown: clone at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr84_weft_loom_cartridges_hkv`
  and `/tmp/pr84_*` removed.
