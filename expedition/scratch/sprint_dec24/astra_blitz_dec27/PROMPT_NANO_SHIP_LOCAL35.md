# Ship PR #70 to `Foundation-0/math0` — 11 Zero-Axiom Permutation Array M(n, n-1) Lower Bounds (Up to +1,038)

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit (zero defects, 31/31 empty axiom reports). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local35_permutation_arrays_records/deliverable` (`31/31` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/permutation-arrays-records`
- Target path in repo: `studies/permutation-arrays-records/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr70_math0_perm11/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`31/31 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr70_math0_perm11/`, create branch `study/permutation-arrays-records`.
3. Copy the entire `deliverable/` tree into `studies/permutation-arrays-records/`. Verify `sha256sum -c SHA256SUMS` (`31/31 OK`) inside the target directory.
4. Stage with `git add -f studies/permutation-arrays-records/`. Verify `git status --short` lists exact `32` files (`31` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/permutation-arrays-records` to `/tmp/pr70_tree_check` and run `sha256sum -c SHA256SUMS` (`31/31 OK`!). Delete `/tmp/pr70_tree_check`.
7. Push `study/permutation-arrays-records` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr70_perm11_body.md` summarizing the 11 zero-axiom permutation array lower bounds `M(n, n-1)` improving the better of the December 2026 table (`arXiv:2612.06826`) and the December 13 construction (`M(52,51)>=288`, `M(123..124)>=1,200`, `M(171..172,175)>=2,016` up to `+791`, `M(291..292,295..297)>=4,608` up to `+1,038`), 31,776 bijections and 60,646,128 pairwise distance checks, 31/31 zero-axiom Lean 4.37.1 (`Init`-only) checks replayed under `leanchecker --fresh -v Records`, C++17 replay + 3-mode Python oracles + 330 tamper rejections, optimality & priority open.
   - Zero `/home/` paths, zero internal IDs (`LOCAL35`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr70_perm11_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/permutation-arrays-records --title "Add eleven zero-axiom permutation array M(n, n-1) lower bounds with Lean proofs" --body-file /tmp/pr70_perm11_body.md`.
10. Read back the live PR body into `/tmp/pr70_perm11_live.md` and run `verify_apros_gate.py /tmp/pr70_perm11_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr70_math0_perm11/` (`chmod -R u+w` first) and `/tmp/pr70_*`. Re-verify source `sha256sum -c SHA256SUMS` (`31/31 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local35_permutation_arrays_records/NANO_SHIP_LOCAL35_RECEIPT.md`.
