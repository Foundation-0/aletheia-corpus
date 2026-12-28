# Ship PR #74 to `Foundation-0/math0` — Exact 3x3 Symmetric Matrix Multiplication Circuits (15p/47a over Z, 15p/44a over F2)

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit (zero defects, 18 Lean theorems verified). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local31_matmul_additive_wave2/deliverable` (`21/21` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/symmetric-matmul-z-f2`
- Target path in repo: `studies/symmetric-matmul-z-f2/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr74_math0_matmul_zf2/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`21/21 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr74_math0_matmul_zf2/`, create branch `study/symmetric-matmul-z-f2`.
3. Copy the entire `deliverable/` tree into `studies/symmetric-matmul-z-f2/`. Verify `sha256sum -c SHA256SUMS` (`21/21 OK`) inside the target directory.
4. Stage with `git add -f studies/symmetric-matmul-z-f2/`. Verify `git status --short` lists exact `22` files (`21` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/symmetric-matmul-z-f2` to `/tmp/pr74_tree_check` and run `sha256sum -c SHA256SUMS` (`21/21 OK`!). Delete `/tmp/pr74_tree_check`.
7. Push `study/symmetric-matmul-z-f2` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr74_matmul_body.md` summarizing the two rank-15 circuits for full 3x3 symmetric matrix multiplication (`15 products, 47 additions, 115 nonzeros` over the integers Z and `15 products, 44 additions, 122 nonzeros` over F2), verifying every exact figure against the deliverable's `README.md` / `REPORT.md` before posting (all 324 tensor coordinates, exhaustive 4,096 binary pairs, C++17 + 3-mode Python oracles + mutation rejections, `Init`-only Lean 4.37.1 proofs replayed under `leanchecker --fresh -v Symmetric`, global additive optimality open).
   - Zero `/home/` paths, zero internal IDs (`LOCAL31`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr74_matmul_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/symmetric-matmul-z-f2 --title "Add 15-product symmetric 3x3 matrix multiplication circuits over Z (47 additions) and F2 (44 additions)" --body-file /tmp/pr74_matmul_body.md`.
10. Read back the live PR body into `/tmp/pr74_matmul_live.md` and run `verify_apros_gate.py /tmp/pr74_matmul_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr74_math0_matmul_zf2/` (`chmod -R u+w` first) and `/tmp/pr74_*`. Re-verify source `sha256sum -c SHA256SUMS` (`21/21 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local31_matmul_additive_wave2/NANO_SHIP_LOCAL31_RECEIPT.md`.
