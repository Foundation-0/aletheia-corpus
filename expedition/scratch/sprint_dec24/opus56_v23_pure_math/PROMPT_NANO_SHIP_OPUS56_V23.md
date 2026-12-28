You are shipping a verified, audited pure-math study (Open Erdős referee audit + algebraic escape beyond the two-block weight-8 `d <= 24` cofactor wall to pair-deleted `4x10` ceiling `40`) as a clean pull request to `Foundation-0/math0`.

Source deliverable directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/deliverable
Audit verdict (read Gate 1 & Gate 7 checklist before editing):
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/AUDIT_FLASH_OPUS56_V23_VERDICT.md

Target repository: `Foundation-0/math0`
Target branch: `feat/erdos-referee-and-w8-cofactor-escape`
Target subdirectory: `studies/erdos-referee-and-w8-cofactor-escape/`

### Mandatory Steps (Execute Cleanly & Verify Every Gate)
1. Clone fresh `Foundation-0/math0` into `/tmp/math0_pr96_cofactor_escape`, checkout `-b feat/erdos-referee-and-w8-cofactor-escape` from `main`.
2. Copy ONLY `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/deliverable/*` into `studies/erdos-referee-and-w8-cofactor-escape/` (NEVER copy parent-dir logs, prompts, `OPUS56_V23_PURE_MATH_FRONTIER_REPORT.md`, `SOP27_WHY_PEEL_*.md`, or `AUDIT_FLASH_*.md`!).
3. **Apply the Exact Gate-1 Internal-ID Scrubs in the PR Copy ONLY (never touch source!):**
   - Rename Lean package/module namespace `V23` -> `CofactorEscape` cleanly across `lean/lakefile.toml`, `lean/V23.lean` -> `lean/CofactorEscape.lean`, `lean/V23/Cloud17Seed.lean` -> `lean/CofactorEscape/ErdosSeed.lean`, `lean/V23/Escape.lean` -> `lean/CofactorEscape/Escape.lean` (also rename any `Cloud17` namespace inside `ErdosSeed.lean` to `ErdosSeed` so zero `CLOUD17`/`V23` identifiers remain anywhere in the PR!).
   - Scrub `CLOUD17` from `py/a1_ramsey_probe.py` docstring (neutral description: "Exact probe of the affine Ramsey quotient step").
   - Scrub `CLOUD37` from `py/qc_core.py` docstrings (neutral descriptions: "Convention:" and "Z-matrix:").
   - Scrub any `V23`/`V22`/`CLOUD17`/`CLOUD37`/`OPUS56` references from `README.md` (use neutral prose like "prior two-block `3x8` weight-8 bound" and "refereed manuscript").
4. **Re-Build Lean, Re-Run Fresh `leanchecker`, Re-Run Python Checks, Refresh Receipts & `SHA256SUMS`:**
   - Inside `studies/erdos-referee-and-w8-cofactor-escape/lean`: run `lake build --wfail` (confirm 0 warnings/errors, Init-only, zero Mathlib!), then run `lake env "$HOME/.local/bin/leanchecker" --fresh -v CofactorEscape` (and submodules `CofactorEscape.ErdosSeed`, `CofactorEscape.Escape`), capturing refreshed `results/leanchecker.txt` and `results/lean_axioms.txt` (with ZERO `/home/` paths!).
   - Remove `.lake/` cleanly after verification so ZERO build artifacts or `.olean`/`.c` files remain!
   - Verify all 4 Python scripts (`py/a1_ramsey_probe.py`, `py/b0_support_ceiling_probe.py`, `py/b2_escape_search.py 1 61 60`, `py/qc_core.py`) pass under `-I -B`, `-I -O -B`, and `-I -B -W error` with identical stdout SHA-256 (0 bare asserts, `PYTHONDONTWRITEBYTECODE=1`), refreshing `results/interpreter_modes.txt` cleanly (0 `/home/` paths).
   - Regenerate `SHA256SUMS` inside `studies/erdos-referee-and-w8-cofactor-escape/` covering every file except `SHA256SUMS` itself, and verify `sha256sum -c SHA256SUMS` is 100% OK.
5. **Strict Hygiene, Privacy & `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly to honor voice/style rules (zero em dashes, direct concise technical voice, honest scope disclaimers: cofactor ceiling `40` & `P=127` cofactor `36` are UPPER BOUNDS, true minimum distance remains open; Sec. 2.4 gap unrepaired without counterexample; Theorem B arithmetic verified, structural inputs inherited).
   - Grep every staged file in `studies/erdos-referee-and-w8-cofactor-escape/` (case-insensitive) for `/home/`, `v22`, `v23`, `cloud17`, `cloud37`, `opus56`, `local4`, `local5`, `lpi-`, `sop-`, `exp-q`, `sprint_dec`, `co-authored-by`, model/vendor/CLI names -> MUST be **0 matches**!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/erdos-referee-and-w8-cofactor-escape/README.md --dupes --strict` (`0/0`!).
   - Draft `/tmp/pr96_body.md` including once-per-thread footer `> Automated posting by agentic team with human oversight.`, verify `verify_apros_gate.py /tmp/pr96_body.md --dupes --strict` (`0/0`!).
6. **Git Archive Verification, Commit, Push, Open PR & Poll CI:**
   - Commit with author `shahid arifuddin <shahid@askaconsult.com>` and ZERO `Co-Authored-By` trailers.
   - Verify `git archive HEAD studies/erdos-referee-and-w8-cofactor-escape | tar -x -C /tmp/pr96_archive_check` -> `sha256sum -c SHA256SUMS` passes 100% (`N/N OK`) and ZERO `.lake`/`.pyc`/`__pycache__`/binaries!
   - Push `feat/erdos-referee-and-w8-cofactor-escape` to `origin` and open PR on `Foundation-0/math0` via `gh pr create --body-file /tmp/pr96_body.md`.
   - Fetch live PR body (`gh pr view <num> --json body -q .body > /tmp/pr96_live.md`) and verify `verify_apros_gate.py /tmp/pr96_live.md --dupes --strict` (`0/0`!).
   - Poll `gh pr checks <num>` (bounded up to 240s, every 20s) until all checks including CodeQL go GREEN; if anything fails, fix cleanly!
7. **Cleanup & Receipt:**
   - Remove `/tmp/math0_pr96_cofactor_escape`, `/tmp/pr96_archive_check`, `/tmp/pr96_body.md`, `/tmp/pr96_live.md`.
   - Write concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v23_pure_math/NANO_SHIP_OPUS56_V23_RECEIPT.md`
     with PR URL, commit SHA, `git archive` `SHA256SUMS` count, Lean fresh check count, live `apros` gate result, and final `gh pr checks` table.
