# Ship PR #68 to `Foundation-0/math0` — 7 Zero-Axiom DS1 Rev. 18 Ramsey Lower Bounds (+ 2 Separated 3-Colour Biclique Bounds)

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded adversarial verification audit (zero defects, 21/21 empty axiom reports). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local33_ramsey_bipartite_ds1_sweep/deliverable` (`47/47` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/ramsey-seven-lower-bounds`
- Target path in repo: `studies/ramsey-seven-lower-bounds/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr68_math0_ramsey7/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`47/47 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr68_math0_ramsey7/`, create branch `study/ramsey-seven-lower-bounds`.
3. Copy the entire `deliverable/` tree into `studies/ramsey-seven-lower-bounds/`. Verify `sha256sum -c SHA256SUMS` (`47/47 OK`) inside the target directory.
4. Stage with `git add -f studies/ramsey-seven-lower-bounds/`. Verify `git status --short` lists exact `48` files (`47` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/ramsey-seven-lower-bounds` to `/tmp/pr68_tree_check` and run `sha256sum -c SHA256SUMS` (`47/47 OK`!). Delete `/tmp/pr68_tree_check`.
7. Push `study/ramsey-seven-lower-bounds` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr68_ramsey7_body.md` summarizing the 7 zero-axiom DS1 rev. 18 Ramsey lower bounds (`R(J_5,J_8)>=67`, `R(J_6,J_7)>=67`, `R(J_5,K_8)>=71`, `R(J_5,J_9)>=71`, `R(J_5,K_9)>=76`, `R(C_4,K_4,K_4)>=53`, `R(C_4,C_4,K_4,K_4)>=88`) plus 2 separated unindexed 3-colour biclique bounds (`R_3(K_{2,3})>=20`, `R_3(K_{3,3})>=32`), 21/21 zero-axiom Lean 4.37.1 (`Init`-only) checks replayed under `leanchecker --fresh -v Ramsey`, C++17 + 3-mode Python oracles + 777 corruption rejections, priority unconfirmed.
   - Zero `/home/` paths, zero internal IDs (`LOCAL33`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr68_ramsey7_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/ramsey-seven-lower-bounds --title "Add seven zero-axiom Ramsey lower bounds and two three-colour biclique bounds" --body-file /tmp/pr68_ramsey7_body.md`.
10. Read back the live PR body into `/tmp/pr68_ramsey7_live.md` and run `verify_apros_gate.py /tmp/pr68_ramsey7_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr68_math0_ramsey7/` (`chmod -R u+w` first) and `/tmp/pr68_*`. Re-verify source `sha256sum -c SHA256SUMS` (`47/47 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local33_ramsey_bipartite_ds1_sweep/NANO_SHIP_LOCAL33_RECEIPT.md`.
