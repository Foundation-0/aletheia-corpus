# PR Shipper Brief — Exact Order-184 Weighing Matrices (4 N1), Maximal Determinants, Legendre Pairs, Butson Hadamard, LABS & OrthogonalDesigns.lean -> Foundation-0/math0

You are a meticulous, zero-slop release engineer shipping a verified combinatorial-design & formal-verification package to `Foundation-0/math0` via a clean pull request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door66_maxdet_legendre_weighing_labs`
- Key report: `DOOR66_MAXDET_LEGENDRE_WEIGHING_LABS_REPORT.md` (`14 KiB`)
- Lean 4.37.1 source: `OrthogonalDesigns.lean` (`18 KiB`, pure-`Init`)
- Verifiers & directories: `verify_door66_exact.py` (RENAME cleanly to `verify_orthogonal_designs_exact.py` inside the staged repo and update references cleanly!), `run_r4.py`, `index_results.py`, `designs/`, `labs/`, `legendre/`, `maxdet/`, `results/`, `R4.txt`, `SHA256SUMS`

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/math0-door66/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/math0-door66` completely after verifying the live PR!
2. **NO `.log`, `.zip`, or compiled ELF binaries in git:** Exclude `astra_ultra_door66.log`, any compiled executables/binaries inside `designs/`, `labs/`, `legendre/`, `maxdet/`, and any `__pycache__`/`.pyc`! Keep only clean source code (`.py`, `.c`, `.cpp`, `.md`, `.txt`, `.csv`, `.json`, `.lean`, `SHA256SUMS`, `R4.txt`). Check `du -sh` of `results/` to ensure repo size stays clean and lightweight; regenerate a clean `SHA256SUMS` covering every tracked file in the staged study directory.
3. **Inspect `Foundation-0/math0` layout first:** Clone `https://github.com/Foundation-0/math0.git`, match PRs `#467/#468/#469` (`studies/<slug>/`), and place the package under `studies/weighing-maxdet-legendre-labs/` (with `OrthogonalDesigns.lean` in `lean/` with `lean-toolchain` `leanprover/lean4:v4.37.1` and standalone `lakefile.toml`, matching PRs `#468/#469`).
4. **Compile & Kernel-Check `OrthogonalDesigns.lean` under `--pool lean`:**
   - First check `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap the Lean build + `leanchecker --fresh` in:
     `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Run `lake build` AND `"$HOME/.local/bin/leanchecker" --fresh OrthogonalDesigns` (`RC=0`), auditing `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`.
   - Fix any minor Lean `4.37.1` syntax/elaboration hiccups cleanly without weakening any theorem statement. Update `README.md` from `uncompiled_source` to verified Lean `4.37.1` + `leanchecker --fresh RC=0` (with exact theorem count). Delete `.lake/` and `lake-manifest.json` before committing!
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Rename `verify_door66_exact.py` -> `verify_orthogonal_designs_exact.py` (updating `run_r4.py` and docs cleanly so zero `door66` references remain!).
   - Run `CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -I -B run_r4.py` (confirming `-I -B`, `-I -O -B`, `-I -B -W error` all pass with byte-identical receipts, `615` mutations rejected, and `0` bare `assert`s).
   - Regenerate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes `RC=0`.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Scrub ALL internal IDs (IMPORTANT: replace `# Door 66 · ...`, `verify_door66_exact.py`, and any `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), ALL `/home/<user>` paths, ALL model/CLI/vendor names, ALL em dashes (`—`), and ALL `@`-mentions from every committed file, PR title, and PR body!
   - Run `verify_apros_gate.py --dupes --strict` and confirm `0` failures on `README.md`, `maxdet/BLOCKS.md`, PR title, and PR body.
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push a clean branch (e.g., `feat/weighing-184-maxdet-legendre-labs`) and open the PR on `Foundation-0/math0` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/math0 --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/math0-door66`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door66_maxdet_legendre_weighing_labs/MATH0_DOOR66_PR_RECEIPT.md` containing: live PR URL, commit SHA, branch name, Lean build & `leanchecker --fresh` verdict + theorem count, R4 parity & `SHA256SUMS` verdicts, `apros` `0/0` verdict, and cleanup confirmation.
