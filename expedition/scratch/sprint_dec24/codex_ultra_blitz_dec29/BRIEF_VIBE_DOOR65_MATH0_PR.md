# PR Shipper Brief — Exact Arithmetic Tensor-Complexity Lower Bounds & Shtuka Height-Rank Operator -> Foundation-0/math0

You are a meticulous, zero-slop release engineer shipping a verified pure-mathematics & exact-certificate package to `Foundation-0/math0` via a clean pull request.

## Source Package
- Directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door65_tensor_lower_bounds`
- Key report: `DOOR65_TENSOR_LOWER_BOUNDS_REPORT.md`
- Lean 4.37.1 source: `TensorLowerBounds.lean` (`20 KiB`, pure-`Init`)
- Proof notes & verifiers: `BORDER.md`, `SHTUKA.md`, `STRONG.md`, `apolar.py`, `constructions.py`, `double.py`, `minor.py`, `quartic.py`, `run_r4_all.py`, `verify_shtuka_tensor_height_exact.py`, `verify_strong_exact.py`, `verify_tensor_lower_bounds_exact.py`, `results/`, `certificates/`

## Strict Rules
1. **Stage ONLY inside `$HOME/.cache/pr_stage/math0-door65/`** (NEVER `/tmp`!). Delete `$HOME/.cache/pr_stage/math0-door65` completely after verifying the live PR!
2. **NO `.zip` or `.log` files in git:** Exclude `Door65.zip` and `astra_ultra_door65.log` completely! Also inspect `certificates/` and `results/` file sizes so the commit stays clean and lightweight (no giant binaries or redundant archives); regenerate a clean `SHA256SUMS` covering every tracked file in the new package directory.
3. **Inspect repo layout first:** Clone `https://github.com/Foundation-0/math0.git`, inspect recent PRs (`#464/#465/#466`) and Lean layout (`lakefile.toml` / `lakefile.lean`), and place:
   - The verification suite, proof notes, `results/`, `certificates/`, and clean public `README.md` under an idiomatic path (e.g., `certificates/tensor_complexity_lower_bounds/`).
   - `TensorLowerBounds.lean` in the repo's Lean package directory so `lake build` compiles it cleanly.
4. **Compile & Kernel-Check `TensorLowerBounds.lean` under `--pool lean`:**
   - First check `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --status` to confirm `heavy=0/1`.
   - Wrap the Lean build + `leanchecker --fresh` in:
     `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc '...'`
   - Run `lake build` AND `"$HOME/.local/bin/leanchecker" --fresh <ModuleName>` (`RC=0`), auditing `0 sorry`, `0 admit`, `0 axiom`, `0 native_decide`, `0 unsafe`.
   - Fix any minor Lean `4.37.1` syntax/elaboration hiccups cleanly without weakening any theorem statement. If compilation passes with `RC=0`, update the Lean status in `README.md` from `uncompiled_source` to verified Lean `4.37.1` + `leanchecker --fresh RC=0` (with exact theorem count).
5. **Run Full 3x R4 Replay inside the Staged Repo:**
   - Run `CUDA_VISIBLE_DEVICES="" python3 -I -B run_r4_all.py` (confirming `-I -B`, `-I -O -B`, `-I -B -W error` all pass with byte-identical receipts and `0` bare `assert`s).
   - Verify `sha256sum -c SHA256SUMS` passes `RC=0` inside the staged directory.
6. **Hygiene & Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` before writing `README.md`, PR title, and PR body.
   - Scrub ALL internal IDs (IMPORTANT: replace `# Door 65 · Exact tensor lower bounds` and any `Door *`, `Door65.zip`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), ALL `/home/<user>` paths, ALL model/CLI/vendor names, ALL em dashes (`—`), and ALL `@`-mentions from every committed file, PR title, and PR body!
   - Run `verify_apros_gate.py --dupes --strict` and confirm `0` failures on `README.md`, PR title, and PR body.
   - Confirm `0` secrets, `0` `__pycache__`, `0` `.pyc`.
7. **Push, Open PR & Verify Live:**
   - Push a clean branch (e.g., `feat/tensor-complexity-lower-bounds-shtuka`) and open the PR on `Foundation-0/math0` via `gh pr create`.
   - Run `gh pr view <num> --repo Foundation-0/math0 --json url,headRefOid,state,title` to verify live state and commit SHA.
   - Delete `$HOME/.cache/pr_stage/math0-door65`.
8. **Write Receipt:**
   - Save a concise receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door65_tensor_lower_bounds/MATH0_DOOR65_PR_RECEIPT.md` containing: live PR URL, commit SHA, branch name, Lean build & `leanchecker --fresh` verdict + theorem count, R4 parity & `SHA256SUMS` verdicts, `apros` `0/0` verdict, and cleanup confirmation.
