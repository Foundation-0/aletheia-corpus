# NANO SHIP RECEIPT: meridian-loxo-avian-graph-block to weft-loom

- PR: https://github.com/Moissanite-Labs/weft-loom/pull/81 (responds to issue #61)
- Branch: feat/meridian-loxo-avian-graph-block -> experiments/meridian-loxo-avian-graph-block/
- Commit: cd9a5c614b9c59278cc844db08411a49e8ab899a
- Author/committer: shahid arifuddin <shahid@askaconsult.com>, no Co-Authored-By
- Commit message: Add Loxo-Rel, avian sync, and deterministic graph co-layer block

## Integrity

- Staged SHA256SUMS: 31 entries, `sha256sum -c` 31/31 OK, exit 0 (recomputed after scrub)
- `git archive HEAD:experiments/meridian-loxo-avian-graph-block` extract + `sha256sum -c`: 31/31 OK, exit 0
- Staged file list matched SHA256SUMS + SHA256SUMS exactly (32 files, git add -f)
- Full replay in staged copy (run.sh, exit 0): C++ GF2 checks, verify.py, reasoning.py (4,144 trials/task), bench.py (16 rows), Lean 4.37.1 fresh replay (28 theorems, no custom axioms), audit.py, saved sweep.csv reproduced; worst derivative error 2.2834640844848764e-09
- Build clutter cleaned (experiments/work removed); zero __pycache__/.o/.so in staged tree

## Hygiene scrub (audit point 6)

- POST_PAUSE_PYTORCH_TRAINING_PLAN.md evidence section: internal workspace paths (scratch/sprint_dec24, lpi392/lpi393/lpi401b/lpi405, qwen4_arch_genesis, weft_loom_pr61, orda_aska_wave_dec27) generalized to public references; all claims and numbers unchanged
- Local42/local42/LOCAL42 kept: Lean package/module/file names referenced by lakefile.toml, certify.sh, audit.py (carve-out)
- Also added one index row to experiments/README.md (required by CI check_index: folder link + backticked status `partial`)

## Apros gate (verify_apros_gate.py --dupes --strict)

- Staged deliverable .md files (README, THEORY, GRAPH_AND_LIMITS, POST_PAUSE plan): 0 failures, 0 warnings
- PR body draft /tmp/pr83_body.md: 0 failures, 0 warnings; footer line once
- Live PR body read back: 0 failures, 0 warnings; footer once; matches draft

## CI (PR #81, commit cd9a5c6)

- All checks pass: Analyze (actions, c-cpp, javascript-typescript, python), CodeQL, audit-ledger-tooling, indexes, siliconcordat-cut-bundle; `gh pr checks --watch` exit 0
- First run failed on `indexes` (missing index row); fixed by the experiments/README.md row, amended into the same commit, force-pushed

## Teardown

- Removed [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr83_weft_loom_meridian_graph and /tmp/pr83_*
- Original source deliverable untouched: SHA256SUMS re-verified 31/31 OK, exit 0
