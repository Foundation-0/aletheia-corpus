# PR Shipper Brief — Wave 2 Infinite-Family Subspace Code Theorems (207 Strict N1 Improvements), Covering Code Lower Bounds & SubspaceCoveringBounds.lean -> Foundation-0/quotient-lp-bounds

You are a meticulous, zero-slop release engineer shipping a verified extremal coding-theory & formal-verification package to `Foundation-0/quotient-lp-bounds` via a clean pull request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door69_subspace_covering_wave2`
- Key report: `DOOR69_SUBSPACE_COVERING_WAVE2_REPORT.md` (`12 KiB`)
- Lean 4.37.1 source: `SubspaceCoveringBounds.lean` (`41 KiB`, pure-`Init`)
- Verifiers & modules: `verify_door69_exact.py` (RENAME cleanly to `verify_subspace_covering_wave2_exact.py` and update `run_r4.py` & docs so zero `door69` / `door60` references remain!), `run_r4.py`, `verify_subspace.py`, `verify_cover.py`, `verify_upper.py`, `codim.py`, `pair_bound.py`, `planes.py`, `published.py`, `symbolic.py`, `certificates/`, `results/`, `search/`, `prior_art/`, `R4.txt`, `SHA256SUMS`

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/quotient-lp-door69/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/quotient-lp-door69` completely after verifying the live PR!
2. **NO `.log`, `.zip`, copyrighted third-party PDFs, or compiled binaries in git:** Exclude `astra_ultra_door69.log`, any `.zip` or raw third-party PDFs in `prior_art/` (keep only clean original metadata/checksums/URLs — verify offline replay still passes `RC=0`!), and any `__pycache__`/`.pyc`/binaries. Regenerate a clean `SHA256SUMS` covering every tracked file in the staged study directory.
3. **Inspect `Foundation-0/quotient-lp-bounds` layout first:** Clone `https://github.com/Foundation-0/quotient-lp-bounds.git`, inspect existing folder structure (`studies/` or `certificates/` and Lean layout), and place:
   - The verification suite, certificates, results, and clean public `README.md` under an idiomatic path (e.g., `studies/subspace-covering-infinite-families/` or matching `quotient-lp-bounds` conventions).
   - `SubspaceCoveringBounds.lean` in `lean/` (with `lean-toolchain` `leanprover/lean4:v4.37.1` and standalone pure-`Init` `lakefile.toml`, or in the repo's Lean package if appropriate).
4. **Compile & Kernel-Check `SubspaceCoveringBounds.lean` under `--pool lean`:**
   - First check `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap `lake build` + `"$HOME/.local/bin/leanchecker" --fresh SubspaceCoveringBounds` in:
     `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Audit `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`. Fix any minor Lean `4.37.1` syntax/elaboration hiccups cleanly without weakening any theorem statement! Update `README.md` from `uncompiled_source` to verified Lean `4.37.1` + `leanchecker --fresh RC=0` (with exact theorem count). Delete `.lake/` and `lake-manifest.json` before committing!
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Rename `verify_door69_exact.py` -> `verify_subspace_covering_wave2_exact.py` (updating `run_r4.py` and docs cleanly).
   - Run `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4.py` across `-I -B`, `-I -O -B`, `-I -B -W error`, confirming byte-identical outputs, `51,518` mutations rejected per run, and `0` bare `assert`s.
   - Regenerate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes `RC=0`.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Scrub ALL internal IDs (IMPORTANT: replace `# Door 69 · ...`, `Door 60`, `Wave 1`, `Wave 2` where internal, `verify_door69_exact.py`, and any `Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), ALL `/home/<user>` paths, ALL model/CLI/vendor names, ALL em dashes (`—`), and ALL `@`-mentions from every committed file, PR title, and PR body!
   - Run `verify_apros_gate.py --dupes --strict` and confirm `0` failures on `README.md`, PR title, and PR body.
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push a clean branch (e.g., `feat/subspace-covering-infinite-families`) and open the PR on `Foundation-0/quotient-lp-bounds` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/quotient-lp-bounds --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/quotient-lp-door69`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door69_subspace_covering_wave2/QUOTIENT_LP_DOOR69_PR_RECEIPT.md` containing: live PR URL, commit SHA, branch name, Lean build & `leanchecker --fresh` verdict + theorem count, R4 parity & `SHA256SUMS` verdicts, `apros` `0/0` verdict, and cleanup confirmation.
