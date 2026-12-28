Ship the verified `deliverable/` tree from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local39_covering_designs_ljcr_wave2/deliverable`
to a new PR on `Foundation-0/math0` at target path:
`studies/covering-designs-ljcr-wave2/`

Strict execution rules (zero shortcuts, fail-closed):
1. Do NOT modify any file inside the source `deliverable/` tree. Keep it strictly read-only.
2. First verify source integrity:
   - `(cd <source> && sha256sum -c SHA256SUMS)` must pass `48/48 OK`, exit 0.
   - Verify zero junk files (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`) in source.
   - Read `<source>/README.md` and `<source>/METHOD.md` so every number, later-report comparison, and scope note in the PR body matches the exact deliverable.
3. Confirm target path `studies/covering-designs-ljcr-wave2/` does NOT exist on `Foundation-0/math0` `main` (404 via `gh api repos/Foundation-0/math0/contents/studies/covering-designs-ljcr-wave2`). If it exists, abort.
4. Clone `--depth 1 https://github.com/Foundation-0/math0.git` into an isolated temp directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr80_math0_ljcr14`.
5. Create branch `study/covering-designs-ljcr-wave2` from `main`.
6. Copy the entire `deliverable/` contents into `studies/covering-designs-ljcr-wave2/`.
7. Verify `(cd studies/covering-designs-ljcr-wave2 && sha256sum -c SHA256SUMS)` passes `48/48 OK`.
8. Run `git add -f studies/covering-designs-ljcr-wave2/` and verify `git status --short` shows exactly 49 staged files (48 checksummed + `SHA256SUMS`), zero junk, zero extra files.
9. Commit with:
   - Author & Committer: `shahid arifuddin <shahid@askaconsult.com>`
   - NO `Co-Authored-By` trailer, NO model/vendor/CLI names, NO internal IDs.
   - Clean commit message: `Add 14 zero-axiom covering design upper bounds below LJCR 1.2.1`
10. Verify the committed tree via `git archive`:
    `mkdir -p /tmp/pr80_tree_check && git archive HEAD:studies/covering-designs-ljcr-wave2 | tar -x -C /tmp/pr80_tree_check && (cd /tmp/pr80_tree_check && sha256sum -c SHA256SUMS)` -> must be `48/48 OK`, then `rm -rf /tmp/pr80_tree_check`.
11. Push branch `study/covering-designs-ljcr-wave2` to `origin`.
12. Draft the PR body to `/tmp/pr80_ljcr14_body.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (clean direct prose in Raz's voice, British spelling where natural, zero em dashes, zero `/home/` paths, zero internal IDs, zero model/vendor/CLI names, zero duplicate refs):
    - Cover all 14 cells saving 69 blocks across 568,594 required t-subsets vs LJCR v1.2.1 (zero overlap with the earlier nine cells in `studies/covering-designs-ljcr/`).
    - Clearly present the honest later-report breakdown: 5 cells beating LJCR with no smaller later report found (`C(35,6,4) <= 4,390` beating both LJCR `4,413` and later report `4,404`, plus `C(55,9,3) <= 368`, `C(45,14,3) <= 58`, `C(53,15,3) <= 76`, `C(55,10,3) <= 310`), 2 ties with later reports (`C(19,9,6) <= 550`, `C(47,8,3) <= 344`), and 7 LJCR-only cuts where smaller later reports already exist (`C(31,8,4)`, `C(35,10,4)`, `C(38,10,4)`, `C(38,6,4)`, `C(38,7,4)`, `C(62,14,3)`, `C(63,8,3)`), noting that absence of a later report does not establish priority or optimality.
    - Verification stack: `Init`-only Lean 4.37.1 across 8 modules (`52/52` empty axiom reports incl. 28 design-level declarations, `leanchecker --fresh -v` on all 8), C++17 search + verify, 3-mode Python oracles, 392/392 tamper rejections, `48/48 SHA256SUMS`.
    - End with the exact footer line ONCE:
      `> Automated posting by agentic team with human oversight.`
13. Run the strict prose gate on `/tmp/pr80_ljcr14_body.md`:
    `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr80_ljcr14_body.md --dupes --strict`
    Must exit 0 with `0` failures and `0` warnings. Fix and re-run if needed.
14. Open the PR on `Foundation-0/math0` (`--base main --head study/covering-designs-ljcr-wave2 --title "Add 14 zero-axiom covering design upper bounds below LJCR 1.2.1" --body-file /tmp/pr80_ljcr14_body.md`).
15. Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr80_ljcr14_live.md` and run `verify_apros_gate.py /tmp/pr80_ljcr14_live.md --dupes --strict` -> must exit 0 with `0` failures, `0` warnings, footer once.
16. Watch CI via `gh pr checks <num> --repo Foundation-0/math0 --watch` until all checks complete and verify all pass.
17. Clean up: `chmod -R u+w [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr80_math0_ljcr14 && rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr80_math0_ljcr14 /tmp/pr80_*`.
18. Re-verify source `(cd <source> && sha256sum -c SHA256SUMS)` -> `48/48 OK`.
19. Write a concise receipt (<=35 lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local39_covering_designs_ljcr_wave2/NANO_SHIP_LOCAL39_RECEIPT.md`
    recording PR URL, commit SHA, checksum counts, `git archive` check, staged/live `apros` gate results, CI check results, and cleanup status.
