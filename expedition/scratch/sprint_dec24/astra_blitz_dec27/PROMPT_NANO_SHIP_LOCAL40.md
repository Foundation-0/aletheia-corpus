# Ship PR #78 to `Foundation-0/math0` — 21 Zero-Axiom Permutation Array Lower Bounds Up to M(534,533) >= 11,621 (+5,111)

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit (zero defects, 55/55 empty axiom reports, all 21 arrays independently checked in full). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local40_permutation_arrays_wave2/deliverable` (`44/44` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/permutation-arrays-affine-shifts`
- Target path in repo: `studies/permutation-arrays-affine-shifts/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr78_math0_perm21/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`44/44 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr78_math0_perm21/`, create branch `study/permutation-arrays-affine-shifts`.
3. Copy the entire `deliverable/` tree into `studies/permutation-arrays-affine-shifts/`. Verify `sha256sum -c SHA256SUMS` (`44/44 OK`) inside the target directory.
4. Stage with `git add -f studies/permutation-arrays-affine-shifts/`. Verify `git status --short` lists exact `45` files (`44` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/permutation-arrays-affine-shifts` to `/tmp/pr78_tree_check` and run `sha256sum -c SHA256SUMS` (`44/44 OK`!). Delete `/tmp/pr78_tree_check`.
7. Push `study/permutation-arrays-affine-shifts` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr78_perm21_body.md` summarizing the 21 zero-axiom permutation array lower bounds `M(n, n-1)` from affine planes of order `q` with `r` insertions and `r` restored cyclic shifts, giving `M(q^2+r, q^2+r-1) >= (q-1)(q^2-1) + r` (verifying every exact number directly against `README.md`, `FINDINGS.md`, and `REPORT.md`!): including `M(534,533) >= 11,621` (+5,111 over 6,510), `M(533,532) >= 11,620` (+5,110), `M(363,362) >= 6,482` (+3,941), `M(364,363) >= 6,483` (+3,935), `M(366,365) >= 6,485` (+3,930), `M(261,260) >= 3,830` (+1,742), and `M(85,84) >= 644` (+49); 171,098 rows / 831,036,714 pairwise checks per pass, C++17 byte-identical replay + 3-mode Python oracles + 882 tamper rejections, 55/55 zero-axiom Lean 4.37.1 (`Init`-only) checks replayed under `leanchecker --fresh -v Records`, global priority & optimality open.
   - Zero `/home/` paths, zero internal IDs (`LOCAL40`, `LOCAL35`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr78_perm21_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/permutation-arrays-affine-shifts --title "Add 21 zero-axiom permutation array bounds via affine-plane cyclic shifts (up to +5,111)" --body-file /tmp/pr78_perm21_body.md`.
10. Read back the live PR body into `/tmp/pr78_perm21_live.md` and run `verify_apros_gate.py /tmp/pr78_perm21_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr78_math0_perm21/` (`chmod -R u+w` first) and `/tmp/pr78_*`. Re-verify source `sha256sum -c SHA256SUMS` (`44/44 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local40_permutation_arrays_wave2/NANO_SHIP_LOCAL40_RECEIPT.md`.
