# Ship PR #66 to `Foundation-0/math0` — `R(C_4, C_4, C_4, K_4) >= 36` Lower Bound with Lean 4.37.1 Proof

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit. Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local15_ramsey_covering_records/deliverable` (`13/13` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/ramsey-c4-c4-c4-k4-36`
- Target path in repo: `studies/ramsey-and-covering-records/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr66_math0_ramsey_36/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`13/13 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr66_math0_ramsey_36/`, create branch `study/ramsey-c4-c4-c4-k4-36`.
3. Copy the entire `deliverable/` tree into `studies/ramsey-and-covering-records/`. Verify `sha256sum -c SHA256SUMS` (`13/13 OK`) inside the target directory.
4. Stage with `git add -f studies/ramsey-and-covering-records/` (CRITICAL: `-f` prevents `.gitignore` from dropping any verified file!). Check `git status --short`: must list exact 14 files (13 checksummed + `SHA256SUMS`), zero missing, zero extra, zero build junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/ramsey-and-covering-records` to `/tmp/pr66_tree_check` and run `sha256sum -c SHA256SUMS` (`13/13 OK`!). Delete `/tmp/pr66_tree_check`.
7. Push `study/ramsey-c4-c4-c4-k4-36` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr66_ramsey36_body.md` summarizing the `R(C_4, C_4, C_4, K_4) >= 36` result (raising DS1 rev. 18 interval `34..48` to `36..48`, 35-vertex 4-coloring, 52,360 four-sets, C++17 + 2 Python oracles in 3 modes, 11 Lean 4.37.1 `Init`-only theorems replayed under `leanchecker --fresh`, optimality open).
   - Zero `/home/` paths, zero internal IDs (`LOCAL15`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr66_ramsey36_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/ramsey-c4-c4-c4-k4-36 --title "Add R(C4, C4, C4, K4) >= 36 lower bound with Lean 4.37.1 proof" --body-file /tmp/pr66_ramsey36_body.md`.
10. Read back the live PR body into `/tmp/pr66_ramsey36_live.md` and run `verify_apros_gate.py /tmp/pr66_ramsey36_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr66_math0_ramsey_36/` (`chmod -R u+w` first) and `/tmp/pr66_*`. Re-verify source `sha256sum -c SHA256SUMS` (`13/13 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local15_ramsey_covering_records/NANO_SHIP_LOCAL15_RECEIPT.md`.
