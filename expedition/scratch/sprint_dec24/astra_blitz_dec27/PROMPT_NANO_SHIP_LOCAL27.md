# Ship PR #73 to `Foundation-0/math0` — 15 Ultra-Frontier Cyclic CSS qLDPC Codes (n = 352..496, kd^2/n up to 66.25)

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit (zero defects, 254 Lean theorems verified). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local27_qldpc_ultra_frontier/deliverable` (`60/60` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/cyclic-css-codes-352-496`
- Target path in repo: `studies/cyclic-css-codes-352-496/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr73_math0_qldpc15/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`60/60 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr73_math0_qldpc15/`, create branch `study/cyclic-css-codes-352-496`.
3. Copy the entire `deliverable/` tree into `studies/cyclic-css-codes-352-496/`. Verify `sha256sum -c SHA256SUMS` (`60/60 OK`) inside the target directory.
4. Stage with `git add -f studies/cyclic-css-codes-352-496/`. Verify `git status --short` lists exact `61` files (`60` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/cyclic-css-codes-352-496` to `/tmp/pr73_tree_check` and run `sha256sum -c SHA256SUMS` (`60/60 OK`!). Delete `/tmp/pr73_tree_check`.
7. Push `study/cyclic-css-codes-352-496` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr73_qldpc15_body.md` summarizing the 15 exact-certified cyclic CSS qLDPC codes (`n = 352..496`, `w = 5..8`, `kd^2/n` up to `66.25`), including `[[432, 48, 16]]` (w=6, doubling capacity from 24 to 48), `[[456, 118, 16]]` (w=8, raising capacity from 90 to 118), `[[448, 56, 15]]` (w=6, +32), `[[464, 58, 15]]` (w=6, +34), `[[352, 32, 11]]` and `[[396, 36, 11]]` (w=5); 30 explicit minimum-weight logical witnesses, 3-mode Python oracle + 136/136 tamper rejections, C++17 exhaustive distance search (`179,404,673` nodes), 254 `Init`-only Lean 4.37.1 theorems replayed under `leanchecker --fresh -v CyclicChecks` (clearly distinguishing algebraic/cyclic formal proofs from executable exhaustive distance search, and keeping global priority open). Verify every exact figure against the deliverable's `README.md` / `results/comparison.csv` before posting!
   - Zero `/home/` paths, zero internal IDs (`LOCAL27`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr73_qldpc15_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/cyclic-css-codes-352-496 --title "Add fifteen cyclic CSS qLDPC codes (n=352..496, kd^2/n up to 66.25) with Lean checks" --body-file /tmp/pr73_qldpc15_body.md`.
10. Read back the live PR body into `/tmp/pr73_qldpc15_live.md` and run `verify_apros_gate.py /tmp/pr73_qldpc15_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr73_math0_qldpc15/` (`chmod -R u+w` first) and `/tmp/pr73_*`. Re-verify source `sha256sum -c SHA256SUMS` (`60/60 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local27_qldpc_ultra_frontier/NANO_SHIP_LOCAL27_RECEIPT.md`.
