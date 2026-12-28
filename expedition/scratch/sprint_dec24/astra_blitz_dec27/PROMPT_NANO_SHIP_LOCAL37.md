# Ship PR #72 to `Foundation-0/math0` — 8 Zero-Axiom Mixed van der Waerden Lower Bounds (Up to +131)

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit (zero defects, 11/11 empty axiom reports across 1,635,969 APs). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local37_vdw_apfree_records/deliverable` (`24/24` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/mixed-van-der-waerden-bounds`
- Target path in repo: `studies/mixed-van-der-waerden-bounds/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr72_math0_vdw8/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`24/24 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr72_math0_vdw8/`, create branch `study/mixed-van-der-waerden-bounds`.
3. Copy the entire `deliverable/` tree into `studies/mixed-van-der-waerden-bounds/`. Verify `sha256sum -c SHA256SUMS` (`24/24 OK`) inside the target directory.
4. Stage with `git add -f studies/mixed-van-der-waerden-bounds/`. Verify `git status --short` lists exact `25` files (`24` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/mixed-van-der-waerden-bounds` to `/tmp/pr72_tree_check` and run `sha256sum -c SHA256SUMS` (`24/24 OK`!). Delete `/tmp/pr72_tree_check`.
7. Push `study/mixed-van-der-waerden-bounds` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr72_vdw8_body.md` summarizing the 8 zero-axiom mixed van der Waerden lower bounds improving Table 3 of `arXiv:2612.09340v1`: `W(3,3,4,4,4) >= 428` (+131), `W(4,5,5) >= 410` (+115), `W(3,3,3,4,4) >= 312` (+59), `W(3,4,4,4) >= 331` (+36), `W(3,4,4,4,4) >= 1,087` (+36), `W(3,3,4,4) >= 202` (+35), `W(4,4,5) >= 313` (+19), `W(3,3,3,3,4) >= 198` (+1) (3 search + 5 derived rows), 1,635,969 colour-specific APs exhaustively verified, 11/11 zero-axiom Lean 4.37.1 (`Init`-only) checks replayed under `leanchecker --fresh -v Bounds`, C++17 + 3-mode Python oracles + 50 tamper rejections per oracle, exact values & priority open.
   - Zero `/home/` paths, zero internal IDs (`LOCAL37`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr72_vdw8_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/mixed-van-der-waerden-bounds --title "Add eight zero-axiom mixed van der Waerden lower bounds with Lean proofs" --body-file /tmp/pr72_vdw8_body.md`.
10. Read back the live PR body into `/tmp/pr72_vdw8_live.md` and run `verify_apros_gate.py /tmp/pr72_vdw8_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr72_math0_vdw8/` (`chmod -R u+w` first) and `/tmp/pr72_*`. Re-verify source `sha256sum -c SHA256SUMS` (`24/24 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local37_vdw_apfree_records/NANO_SHIP_LOCAL37_RECEIPT.md`.
