# Ship PR #76 to `Foundation-0/math0` — 67 Brouwer Coding-Table Upper Bounds via Integer Count Inequalities (Lean 4.37.1)

You are a meticulous GitHub release engineer (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
The source deliverable ALREADY PASSED an independent blinded 7/7 adversarial verification audit (zero defects, all 7 Lean 4.37.1 modules replayed via leanchecker --fresh). Do NOT modify any file inside the source directory!

## Source & Target
- Source deliverable (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local26_brouwer_ternary_and_binary_records/deliverable` (`35/35` entries in `SHA256SUMS`)
- Target repo: `Foundation-0/math0` (base branch: `main`)
- Target branch: `study/brouwer-integer-count-upper-bounds`
- Target path in repo: `studies/brouwer-integer-count-upper-bounds/` (verify this directory does not already exist on `main`; if it does, abort and report!)
- Isolated clone directory: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr76_math0_brouwer67/` (delete completely before exiting!)

## Mandatory Exact Release Steps
1. Verify source `sha256sum -c SHA256SUMS` exits 0 (`35/35 OK`) and zero junk (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`).
2. Clone `Foundation-0/math0` (`--depth 1`) into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr76_math0_brouwer67/`, create branch `study/brouwer-integer-count-upper-bounds`.
3. Copy the entire `deliverable/` tree into `studies/brouwer-integer-count-upper-bounds/`. Verify `sha256sum -c SHA256SUMS` (`35/35 OK`) inside the target directory.
4. Stage with `git add -f studies/brouwer-integer-count-upper-bounds/`. Verify `git status --short` lists exact `36` files (`35` checksummed + `SHA256SUMS`), zero missing, zero extra, zero junk.
5. Commit with author `shahid arifuddin <shahid@askaconsult.com>` (NO `Co-Authored-By`, NO model/vendor/CLI names).
6. **Mandatory `git archive` Tree Check:** Extract `git archive HEAD:studies/brouwer-integer-count-upper-bounds` to `/tmp/pr76_tree_check` and run `sha256sum -c SHA256SUMS` (`35/35 OK`!). Delete `/tmp/pr76_tree_check`.
7. Push `study/brouwer-integer-count-upper-bounds` to `origin`.
8. **External Writing Gate (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`. Write the PR body to `/tmp/pr76_brouwer67_body.md` summarizing the 67 upper bounds below Brouwer's tables fetched 27 December 2026 (verifying every exact figure directly against `README.md` / `RESULTS.md`!): 32 binary constant-weight improvements (largest cut `A(28, 6, 11)`: 104,230 to 102,987, `-1,243`; plus `A(30, 12, 10)`: 159 to 155) and 35 unrestricted coding-table cuts (2 binary, 9 ternary, 14 quaternary, 10 quinary — transparently noting that earlier literature gives 30 stronger bounds and 5 equal ones across those 35 cells); 42 single-projection proofs, 19 linked-projection proofs, and 6 shortening proofs; C++17 GMP + 3-mode Python parity + 64 corruption rejections; 7 `Init`-only Lean 4.37.1 modules (`127` axiom reports, standard-only) replayed cleanly under `leanchecker --fresh`; priority beyond checked sources open.
   - Zero `/home/` paths, zero internal IDs (`LOCAL26`, `LPI-`, `SOP-`, `sprint_dec24`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), zero model/vendor/CLI names, zero em-dashes.
   - End with the single once-per-thread footer on its own line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr76_brouwer67_body.md --dupes --strict` (`0` failures, `0` warnings!).
9. Open the PR with `gh pr create --repo Foundation-0/math0 --base main --head study/brouwer-integer-count-upper-bounds --title "Add 67 coding-table upper bounds (32 constant-weight, 35 unrestricted) with Lean proofs" --body-file /tmp/pr76_brouwer67_body.md`.
10. Read back the live PR body into `/tmp/pr76_brouwer67_live.md` and run `verify_apros_gate.py /tmp/pr76_brouwer67_live.md --dupes --strict` (`0` failures, `0` warnings!).
11. Watch CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) until all checks pass (`CodeQL`, `Analyze (actions)`, `Analyze (python)`).
12. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr76_math0_brouwer67/` (`chmod -R u+w` first) and `/tmp/pr76_*`. Re-verify source `sha256sum -c SHA256SUMS` (`35/35 OK`).
13. Write concise receipt (`<= 35 lines`) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local26_brouwer_ternary_and_binary_records/NANO_SHIP_LOCAL26_RECEIPT.md`.
