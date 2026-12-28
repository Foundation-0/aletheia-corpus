# Ship PR #75 to `Foundation-0/math0` — 14 Break-80 Cyclic CSS qLDPC Codes (Up to [[608,156,18]] kd^2/n = 83.13)

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit (zero defects, 268 Lean theorems verified). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/deliverable` (`59/59` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/break80-cyclic-css-codes`
- Target path in repo: `studies/break80-cyclic-css-codes/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr75_math0_qldpc80/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`59/59 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr75_math0_qldpc80/`, create branch `study/break80-cyclic-css-codes`.
3. Copy the entire `deliverable/` tree into `studies/break80-cyclic-css-codes/`. Verify `sha256sum -c SHA256SUMS` (`59/59 OK`) inside the target directory.
4. Stage with `git add -f studies/break80-cyclic-css-codes/`. Verify `git status --short` lists exact `60` files (`59` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/break80-cyclic-css-codes` to `/tmp/pr75_tree_check` and run `sha256sum -c SHA256SUMS` (`59/59 OK`!). Delete `/tmp/pr75_tree_check`.
7. Push `study/break80-cyclic-css-codes` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr75_qldpc80_body.md` summarizing the 14 exact-certified cyclic CSS qLDPC codes (verifying every exact number directly against the deliverable's `README.md` and `results/comparison.csv` before posting!): `[[608,156,18]]` (w=8, `kd^2/n = 3159/38 = 83.13`), `[[616,158,18]]` (w=8, `6399/77 = 83.10`), `[[640,128,17]]` (w=7, `289/5 = 57.80`), `[[612,68,18]]` (w=6, `36.00`, 3.0x the 144-qubit Gross code score), `[[720,60,13]]` (w=5, `169/12 = 14.08`), and 9 further codes; 28 explicit minimum-weight logical witnesses, 3-mode Python exhaustive verifier + tamper rejections, C++17 `prove.cpp` exact-distance search, `Init`-only Lean 4.37.1 checks replayed under `leanchecker --fresh -v CyclicChecks` (clearly distinguishing algebraic/cyclic formal proofs from executable exhaustive distance search, bounded against the 2026-12-27 QEC Challenge snapshot, global priority open).
   - Zero `/home/` paths, zero internal IDs (`LOCAL32`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr75_qldpc80_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/break80-cyclic-css-codes --title "Add fourteen cyclic CSS qLDPC codes reaching kd^2/n = 83.13 with Lean checks" --body-file /tmp/pr75_qldpc80_body.md`.
10. Read back the live PR body into `/tmp/pr75_qldpc80_live.md` and run `verify_apros_gate.py /tmp/pr75_qldpc80_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr75_math0_qldpc80/` (`chmod -R u+w` first) and `/tmp/pr75_*`. Re-verify source `sha256sum -c SHA256SUMS` (`59/59 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local32_qldpc_break80_frontier/NANO_SHIP_LOCAL32_RECEIPT.md`.
