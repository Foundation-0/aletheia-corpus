# Ship PR #67 to `Foundation-0/math0` — 14 Zero-Axiom Difference Triangle Set Records & 20 Extensions

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded adversarial verification audit (zero defects, 40/40 empty axiom reports). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local30_dts_wave2_and_ooc_records/deliverable` (`87/87` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/difference-triangle-sets-wave2`
- Target path in repo: `studies/difference-triangle-sets-wave2/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr67_math0_dts14/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`87/87 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr67_math0_dts14/`, create branch `study/difference-triangle-sets-wave2`.
3. Copy the entire `deliverable/` tree into `studies/difference-triangle-sets-wave2/`. Verify `sha256sum -c SHA256SUMS` (`87/87 OK`) inside the target directory.
4. Stage with `git add -f studies/difference-triangle-sets-wave2/`. Verify `git status --short` lists exact `88` files (`87` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/difference-triangle-sets-wave2` to `/tmp/pr67_tree_check` and run `sha256sum -c SHA256SUMS` (`87/87 OK`!). Delete `/tmp/pr67_tree_check`.
7. Push `study/difference-triangle-sets-wave2` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr67_dts14_body.md` summarizing the 14 zero-axiom DTS(n,k) upper-bound improvements (`k = 6..9`, incl. `(11,6)->270`, `(13,6)->319`, `(8,8)->392`, `(12,8)->586`, `(12,9)->745`), 20 table extensions, 34 derived OOCs, 539 rulers / 12,556 distinct positive differences, 40/40 zero-axiom Lean 4.37.1 (`Init`-only) checks replayed under `leanchecker --fresh -v Rulers`, C++17 + 3-mode Python oracles + 4,760 corruption rejections, optimality & priority open.
   - Zero `/home/` paths, zero internal IDs (`LOCAL30`, `LOCAL23`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr67_dts14_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/difference-triangle-sets-wave2 --title "Add 14 zero-axiom difference triangle set upper bounds (k=6..9) and 20 extensions" --body-file /tmp/pr67_dts14_body.md`.
10. Read back the live PR body into `/tmp/pr67_dts14_live.md` and run `verify_apros_gate.py /tmp/pr67_dts14_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr67_math0_dts14/` (`chmod -R u+w` first) and `/tmp/pr67_*`. Re-verify source `sha256sum -c SHA256SUMS` (`87/87 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local30_dts_wave2_and_ooc_records/NANO_SHIP_LOCAL30_RECEIPT.md`.
