# Ship PR #77 to `Foundation-0/math0` — 5 Break-100 Cyclic CSS qLDPC Codes (Up to [[800,204,20]] kd^2/n = 102 and [[792,88,19]] w=6 kd^2/n = 40.11)

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit (zero defects, 132 Lean theorems verified). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local36_qldpc_break100_frontier/deliverable` (`49/49` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/break100-cyclic-css-codes`
- Target path in repo: `studies/break100-cyclic-css-codes/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr77_math0_qldpc100/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`49/49 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr77_math0_qldpc100/`, create branch `study/break100-cyclic-css-codes`.
3. Copy the entire `deliverable/` tree into `studies/break100-cyclic-css-codes/`. Verify `sha256sum -c SHA256SUMS` (`49/49 OK`) inside the target directory.
4. Stage with `git add -f studies/break100-cyclic-css-codes/`. Verify `git status --short` lists exact `50` files (`49` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/break100-cyclic-css-codes` to `/tmp/pr77_tree_check` and run `sha256sum -c SHA256SUMS` (`49/49 OK`!). Delete `/tmp/pr77_tree_check`.
7. Push `study/break100-cyclic-css-codes` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr77_qldpc100_body.md` summarizing the 5 exact-certified cyclic CSS qLDPC codes (verifying every exact number directly against `README.md`, `LIMITS.md`, and `results/comparison.csv`!): `[[800, 204, 20]]` (w=8, `kd^2/n = 102`, +2 over 202), `[[952, 242, 20]]` (w=8, `12100/119 = 101.68`, +4 over 238), `[[792, 88, 19]]` (w=6, `361/9 = 40.11`, +48 over 40), `[[810, 162, 17]]` (w=7, `289/5 = 57.8`, +26 over 136), and `[[768, 64, 13]]` (w=5, `169/12 = 14.08`, +4 over 60); honestly noting these are fixed-budget capacity gains (while the board already lists an exact `[[912,234,22]]` code scoring 124.18), 10 explicit minimum-weight logical witnesses, 3-mode Python oracle + 111/111 tamper rejections, C++17 exhaustive exclusions, 132 `Init`-only Lean 4.37.1 theorems replayed under `leanchecker --fresh -v CyclicChecks` (clearly distinguishing algebraic/cyclic formal proofs from executable numerical exclusions).
   - Zero `/home/` paths, zero internal IDs (`LOCAL36`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr77_qldpc100_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/break100-cyclic-css-codes --title "Add five cyclic CSS qLDPC codes reaching kd^2/n = 102 (w=8) and 40.11 (w=6)" --body-file /tmp/pr77_qldpc100_body.md`.
10. Read back the live PR body into `/tmp/pr77_qldpc100_live.md` and run `verify_apros_gate.py /tmp/pr77_qldpc100_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr77_math0_qldpc100/` (`chmod -R u+w` first) and `/tmp/pr77_*`. Re-verify source `sha256sum -c SHA256SUMS` (`49/49 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local36_qldpc_break100_frontier/NANO_SHIP_LOCAL36_RECEIPT.md`.
