# Ship Wave-2 Degree-Diameter Cayley Interconnects & Girth-7 Cage Records -> `Foundation-0/math0` PR

You are a `vibe mistral-5-0-flash` packaging & verification shipper.

## Source Directory
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door74_degree_diameter_cages_wave2/`

## Target Repository & Path
- Repo: `Foundation-0/math0`
- Branch: `feat/cayley-degree-diameter-and-cages-wave2` (off fresh `origin/main`)
- Target study directory: `studies/cayley-degree-diameter-and-cages-wave2/`
- Stage clone ONLY inside `$HOME/.cache/pr_stage/math0-door74/` (NEVER `/tmp`!). Delete completely after verifying live PR!

## Strict Mandatory Verification Steps (Zero Shortcuts)
1. Clone `https://github.com/Foundation-0/math0` shallowly into `$HOME/.cache/pr_stage/math0-door74/` and create branch `feat/cayley-degree-diameter-and-cages-wave2`.
2. Copy ONLY clean, reproducible source files, exact witness JSONs/CSVs, verifiers, Lean files, and docs into `studies/cayley-degree-diameter-and-cages-wave2/`.
   - Rename `DOOR74_DEGREE_DIAMETER_CAGES_WAVE2_REPORT.md` to `REPORT.md` (and write a crisp `README.md` in Raz's voice per `apros`!).
   - Exclude all `.log`, `__pycache__`, `.pyc`, ELF/compiled binaries, `.lake`, `lake-manifest.json`, and scratch temp files.
   - Strip ALL internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`, `EXP-Q*`), `/home/` or `/Users/` paths, model/CLI/vendor names, `@`-mentions, and em dashes (`—`, U+2014) across every staged text/code file and PR title/body!
3. **Lean 4.37.1 Verification (if any `.lean` file exists in source):**
   - Check `lean/` (or copy `.lean` into `lean/` with standalone `lean-toolchain` `leanprover/lean4:v4.37.1` & `lakefile.toml`).
   - Run under Host Resource Guard:
     `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -c 'lake build && lake env leanchecker --fresh <ModuleName>'`
   - Verify 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`, single `import Init`. Delete `.lake/` and `lake-manifest.json` before committing!
4. **3x R4 Replay & `SHA256SUMS`:**
   - Run the study's exact verifier across ALL 3 Python modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""` and confirm byte-identical stdout, 0 bare `assert`s, and 100% mutation rejection!
   - Regenerate `SHA256SUMS` over all tracked files in the study directory (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` exits `0`.
5. **Mandatory `apros` Gate (SOP-24):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, and the exact PR title & PR body file — MUST pass with **0 failures**!
6. **Commit, Push, & Open PR:**
   - Commit cleanly, push branch, open PR via `gh pr create --repo Foundation-0/math0 ...`.
   - Re-fetch the live PR title & body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` to confirm 0 failures on live GitHub!
   - Delete `$HOME/.cache/pr_stage/math0-door74/` completely.
7. **Write Receipt:**
   - Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door74_degree_diameter_cages_wave2/MATH0_DOOR74_PR_RECEIPT.md` with Live PR URL, Commit SHA, Lean/R4/SHA256SUMS/apros receipts, and confirmation that the stage directory was deleted.
