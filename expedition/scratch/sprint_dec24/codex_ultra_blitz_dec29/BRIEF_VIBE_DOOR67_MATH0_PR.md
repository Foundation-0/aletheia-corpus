# PR Shipper Brief — Exact Vertex-Transitive Cayley Digraph Records, Cages, Sturm Ramanujan Expanders & MooreBounds.lean -> Foundation-0/math0

You are a meticulous, zero-slop release engineer shipping a verified graph-theory, spectral-expander & formal-verification package to `Foundation-0/math0` via a clean pull request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door67_degree_diameter_cages_ramanujan`
- Key report: `DOOR67_DEGREE_DIAMETER_CAGES_RAMANUJAN_REPORT.md` (`14 KiB`)
- Lean 4.37.1 source: `MooreBounds.lean` (`27 KiB`, pure-`Init`)
- Verifiers, C engines & notes: `run_r4.py`, `verify_door67_exact.py` (RENAME cleanly to `verify_interconnects_cages_exact.py` inside the staged repo and update references cleanly!), `bfs.c`, `bisect_proof.c`, `bisect_proof.py`, `cut_search.c`, `cages.py`, `degree.py`, `expanders.py`, `generate.py`, `graph_core.py`, `inventory.py`, `metrics.py`, `obstruction.py`, `routing.py`, `spectra.py`, `CAGES.md`, `DEGREE.md`, `cages_src/`, `degree_src/`, `results/`, `R4.txt`, `SHA256SUMS`

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/math0-door67/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/math0-door67` completely after verifying the live PR!
2. **NO `.zip`, `.log`, or compiled binaries in git:** Exclude `Door67.zip`, `astra_ultra_door67.log`, and any compiled `.o`/ELF binaries (`bfs`, `bisect_proof`, `cut_search` executables, `__pycache__`, `.pyc`)! Commit only clean source files (`.py`, `.c`, `.md`, `.json`, `.csv`, `.lean`, `SHA256SUMS`, `R4.txt`) and regenerate a clean `SHA256SUMS` covering every tracked file in the staged study directory.
3. **Inspect `Foundation-0/math0` layout first:** Clone `https://github.com/Foundation-0/math0.git`, match PRs `#467/#468/#469` (`studies/<slug>/`), and place the package under `studies/degree-diameter-cages-ramanujan/` (with `MooreBounds.lean` compiled in a clean `lean/` subfolder or the repo's Lean layout matching PRs `#468/#469`).
4. **Compile & Kernel-Check `MooreBounds.lean` under `--pool lean`:**
   - First check `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap the Lean build + `leanchecker --fresh` in:
     `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Run `lake build` AND `"$HOME/.local/bin/leanchecker" --fresh MooreBounds` (`RC=0`), auditing `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`.
   - Fix any minor Lean `4.37.1` syntax/elaboration hiccups cleanly without weakening any theorem statement. Update `README.md` from `uncompiled_source` to verified Lean `4.37.1` + `leanchecker --fresh RC=0` (with exact theorem count). Delete `.lake/` and `lake-manifest.json` before committing!
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Rename `verify_door67_exact.py` -> `verify_interconnects_cages_exact.py` (updating `run_r4.py` and docs cleanly so zero `door67` references remain!).
   - Run `CUDA_VISIBLE_DEVICES="" python3 -I -B -W error run_r4.py` (confirming `-I -B`, `-I -O -B`, `-I -B -W error` all pass with byte-identical receipts and `0` bare `assert`s). Delete any compiled C temp binary created by `run_r4.py` before committing (or verify `git status` is clean of binaries!).
   - Regenerate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes `RC=0`.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Scrub ALL internal IDs (IMPORTANT: replace `# Door 67 · Exact interconnect and cage results`, `verify_door67_exact.py`, `Door67.zip`, and any `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), ALL `/home/<user>` paths, ALL model/CLI/vendor names, ALL em dashes (`—`), and ALL `@`-mentions from every committed file, PR title, and PR body!
   - Run `verify_apros_gate.py --dupes --strict` and confirm `0` failures on `README.md`, `CAGES.md`, `DEGREE.md`, PR title, and PR body.
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push a clean branch (e.g., `feat/degree-diameter-cages-ramanujan-moore`) and open the PR on `Foundation-0/math0` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/math0 --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/math0-door67`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door67_degree_diameter_cages_ramanujan/MATH0_DOOR67_PR_RECEIPT.md` containing: live PR URL, commit SHA, branch name, Lean build & `leanchecker --fresh` verdict + theorem count, R4 parity & `SHA256SUMS` verdicts, `apros` `0/0` verdict, and cleanup confirmation.
