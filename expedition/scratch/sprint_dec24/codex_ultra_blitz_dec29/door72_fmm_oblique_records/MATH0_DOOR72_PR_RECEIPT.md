# MATH0 Door 72 PR Receipt — Fast Matrix Multiplication Sparsity & Oblique-Record Circuits

Date: 2026-12-29 (UTC)

## Live PR

- URL: https://github.com/Foundation-0/math0/pull/484
- Repo: Foundation-0/math0
- Base: `main` / Head: `feat/fast-matrix-multiplication-sparsity-circuits`
- State: OPEN
- Title: Fast matrix multiplication sparsity and oblique-record circuits
- headRefOid: `ad761268bd429691a5366f1985203f6199e98db2` (verified live via `gh pr view`, matches local commit)
- Commit SHA: `ad761268bd429691a5366f1985203f6199e98db2`
- Files changed: 343 (+22189 / -0), all under `studies/fast-matrix-multiplication-sparsity-circuits/`
- Live PR body fetched via `gh pr view --json body`: matches staged body (only a trailing newline stripped by GitHub); ends with the automated-posting disclosure line; apros gate on the live body: PASS 0 failures / 0 warnings.

## Step 1 — Staged study inspection (pre-commit)

- `.lake` dirs: 0
- `lake-manifest.json`: 0
- `*.log`: 0
- `__pycache__`: 0
- Internal report/critique filenames: 0
- Internal IDs (`Door 72`, `META-*`, `LPI-*`, `/home/<user>`, host paths) in filenames, `README.md`, `REPORT.md`: 0 matches
- Model/vendor/CLI names (word-boundary grep) in `README.md`/`REPORT.md`: 0 matches
- `git status` before commit showed ONLY `?? studies/fast-matrix-multiplication-sparsity-circuits/`

## Step 2 — Lean 4.37.1 receipt

- Module: `studies/fast-matrix-multiplication-sparsity-circuits/lean/FastMatMulCert.lean` (imports only `Init`; toolchain `leanprover/lean4:v4.37.1`; `lakefile.toml` sets `-DwarningAsError=true`)
- Command (run ONCE, under host resource guard):
  `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh FastMatMulCert'`
- Result: `lake build` — "Build completed successfully (5 jobs)"; `lake env leanchecker --fresh FastMatMulCert` — exit 0 (guard EXIT=0)
- `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` in the .lean module: 0 (grep count 0)
- Post-build cleanup: `.lake/` and `lake-manifest.json` DELETED before commit; post-cleanup find count: 0. Neither appears in the commit (343 staged files, 0 forbidden patterns).
- Note: first guard attempt was rejected with POOL_FULL (another concurrent session held the single lean slot); retried after the slot freed and succeeded.

## Step 3 — 3-mode R4 parity receipt

Verifier: `run_r4_all.py` (staged). Modes:

1. `python3 -I -B run_r4_all.py` — exit 0
2. `python3 -I -O -B run_r4_all.py` — exit 0
3. `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B -W error run_r4_all.py` — exit 0

- All three stdout receipts byte-identical to staged `R4.txt` (`cmp` clean; md5 `162b936c57f009d6a32bbb22eb412a57` for all three outputs and R4.txt)
- Receipt content: 196 schemes, 4,303,356 coordinates, total_rejected 2,619,812, accepted_mutations 0, scheme_set_sha256 `0d4bcb6c092713f3920cc865a0746f3978e3d36d93475cee83ca0ee8c56c9221`
- Bare `assert`s across staged `.py` files: 0
- `__pycache__` / `*.pyc` created by the runs: 0

## Step 4 — apros prose gate receipt

- Skill `apros` loaded before drafting/posting.
- `README.md`: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` → PASS, 0 failures / 0 warnings (zero em dashes, zero @-mentions, zero internal IDs, zero host paths, zero model/vendor/CLI names)
- PR body `$HOME/.cache/pr_stage/door72_PR_BODY.md` (outside the repo): same gate → PASS, 0/0; ends with `> Automated posting by agentic team with human oversight.`
- Live PR body re-fetched and re-gated: PASS, 0/0

## Step 5 — Commit / push / PR

- Branch `feat/fast-matrix-multiplication-sparsity-circuits` was at origin/main tip (`e416252`) before commit; 0 ahead / 0 behind
- Commit `ad76126` "Add fast matrix multiplication sparsity and oblique-record circuits study" (343 files, +22189/-0), pushed standalone to origin
- PR opened via standalone `gh pr create -R Foundation-0/math0 --base main --head feat/fast-matrix-multiplication-sparsity-circuits --body-file ...` → PR #484

## Step 6 — Cleanup confirmation

- `$HOME/.cache/pr_stage/math0-door72` deleted after live verification: YES (see below)
- `$HOME/.cache/pr_stage/door72_PR_BODY.md` deleted after live verification: YES (see below)
- Scratch working copies in `/tmp` (r4_m*.out/err, lean_build.out/err, live_pr_body.md) are temporary and outside the repo.
