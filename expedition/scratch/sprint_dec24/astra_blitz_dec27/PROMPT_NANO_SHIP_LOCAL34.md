# Ship PR #69 to `Foundation-0/math0` — 9 Zero-Axiom Covering Design Upper Bounds (-931 Blocks vs LJCR v1.2.1)

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit (zero defects, 21/21 empty axiom reports). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local34_covering_designs_ljcr/deliverable` (`23/23` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/covering-designs-ljcr`
- Target path in repo: `studies/covering-designs-ljcr/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr69_math0_ljcr9/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`23/23 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr69_math0_ljcr9/`, create branch `study/covering-designs-ljcr`.
3. Copy the entire `deliverable/` tree into `studies/covering-designs-ljcr/`. Verify `sha256sum -c SHA256SUMS` (`23/23 OK`) inside the target directory.
4. Stage with `git add -f studies/covering-designs-ljcr/`. Verify `git status --short` lists exact `24` files (`23` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/covering-designs-ljcr` to `/tmp/pr69_tree_check` and run `sha256sum -c SHA256SUMS` (`23/23 OK`!). Delete `/tmp/pr69_tree_check`.
7. Push `study/covering-designs-ljcr` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr69_ljcr9_body.md` summarizing the 9 zero-axiom covering design upper bounds saving 931 blocks against the frozen La Jolla Covering Repository v1.2.1 (`doi:10.5281/zenodo.24119701`), including `C(20,8,6) <= 1,644` (-335), `C(21,8,6) <= 2,614` (-274), `C(44,5,3) <= 1,368` (-101), `C(45,5,3) <= 1,501` (-81), `C(43,5,3) <= 1,330` (-60), `C(19,7,5) <= 654` (-49), `C(46,5,3) <= 1,674` (-14), `C(47,5,3) <= 1,808` (-12), `C(20,7,5) <= 972` (-5); 191,326 exhaustively covered t-subsets, 21/21 zero-axiom Lean 4.37.1 (`Init`-only) checks replayed under `leanchecker --fresh -v Coverings`, C++17 + 3-mode Python oracles + 216 tamper rejections, honestly noting the March 2026 LJCR freeze and open global priority.
   - Zero `/home/` paths, zero internal IDs (`LOCAL34`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr69_ljcr9_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/covering-designs-ljcr --title "Add nine zero-axiom covering design upper bounds improving LJCR v1.2.1 by 931 blocks" --body-file /tmp/pr69_ljcr9_body.md`.
10. Read back the live PR body into `/tmp/pr69_ljcr9_live.md` and run `verify_apros_gate.py /tmp/pr69_ljcr9_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr69_math0_ljcr9/` (`chmod -R u+w` first) and `/tmp/pr69_*`. Re-verify source `sha256sum -c SHA256SUMS` (`23/23 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local34_covering_designs_ljcr/NANO_SHIP_LOCAL34_RECEIPT.md`.
