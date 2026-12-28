Ship the verified `deliverable/` tree from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local38_ramsey_ds1_final_sprint/deliverable`
to a new PR on `Foundation-0/math0` at target path:
`studies/ramsey-five-checked-bounds/`

Strict execution rules (zero shortcuts, fail-closed):
1. Do NOT modify any file inside the source `deliverable/` tree. Keep it strictly read-only.
2. First verify source integrity:
   - `(cd <source> && sha256sum -c SHA256SUMS)` must pass `19/19 OK`, exit 0.
   - Verify zero junk files (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`) in source.
   - Read `<source>/README.md` and `<source>/sources.json` (if present) so every number and scope statement in the PR body matches the exact deliverable.
3. Confirm target path `studies/ramsey-five-checked-bounds/` does NOT exist on `Foundation-0/math0` `main` (404 via `gh api repos/Foundation-0/math0/contents/studies/ramsey-five-checked-bounds`). If it exists, abort.
4. Clone `--depth 1 https://github.com/Foundation-0/math0.git` into an isolated temp directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr79_math0_ramsey5`.
5. Create branch `study/ramsey-five-checked-bounds` from `main`.
6. Copy the entire `deliverable/` contents into `studies/ramsey-five-checked-bounds/`.
7. Verify `(cd studies/ramsey-five-checked-bounds && sha256sum -c SHA256SUMS)` passes `19/19 OK`.
8. Run `git add -f studies/ramsey-five-checked-bounds/` and verify `git status --short` shows exactly 20 staged files (19 checksummed + `SHA256SUMS`), zero junk, zero extra files.
9. Commit with:
   - Author & Committer: `shahid arifuddin <shahid@askaconsult.com>`
   - NO `Co-Authored-By` trailer, NO model/vendor/CLI names, NO internal IDs.
   - Clean commit message: `Add five zero-axiom checked Ramsey lower bounds`
10. Verify the committed tree via `git archive`:
    `mkdir -p /tmp/pr79_tree_check && git archive HEAD:studies/ramsey-five-checked-bounds | tar -x -C /tmp/pr79_tree_check && (cd /tmp/pr79_tree_check && sha256sum -c SHA256SUMS)` -> must be `19/19 OK`, then `rm -rf /tmp/pr79_tree_check`.
11. Push branch `study/ramsey-five-checked-bounds` to `origin`.
12. Draft the PR body to `/tmp/pr79_ramsey5_body.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (clean direct prose in Raz's voice, British spelling where natural, zero em dashes, zero `/home/` paths, zero internal IDs, zero model/vendor/CLI names, zero duplicate refs):
    - Include exact bounds (`R(J_6, K_6) >= 59`, `R(C_4, C_4, J_6) >= 26`, `R(K_3, K_3, J_5) >= 31`, `R(C_4, C_4, K_5) >= 25`, `R(C_4, C_4, K_6) >= 31`), explicit attribution of `R(J_6, K_6) >= 59` to Exoo (`arXiv:2310.17099` / Table Ia + §3.1(b) of DS1 rev. 18) with no priority claim, clear statement that the four multiclass comparisons do not establish four new survey records, verification stack (`Init`-only Lean 4.37.1 `Bounds` module with 5/5 empty axiom reports + `leanchecker --fresh -v Bounds`, C++17 verifier/reconstructor, 3-mode Python oracles, 392/392 tamper rejections, `19/19 SHA256SUMS`).
    - End with the exact footer line ONCE:
      `> Automated posting by agentic team with human oversight.`
13. Run the strict prose gate on `/tmp/pr79_ramsey5_body.md`:
    `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr79_ramsey5_body.md --dupes --strict`
    Must exit 0 with `0` failures and `0` warnings. Fix and re-run if needed.
14. Open the PR on `Foundation-0/math0` (`--base main --head study/ramsey-five-checked-bounds --title "Add five zero-axiom checked Ramsey lower bounds" --body-file /tmp/pr79_ramsey5_body.md`).
15. Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr79_ramsey5_live.md` and run `verify_apros_gate.py /tmp/pr79_ramsey5_live.md --dupes --strict` -> must exit 0 with `0` failures, `0` warnings, footer once.
16. Watch CI via `gh pr checks <num> --repo Foundation-0/math0 --watch` until all checks complete and verify all pass.
17. Clean up: `chmod -R u+w [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr79_math0_ramsey5 && rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr79_math0_ramsey5 /tmp/pr79_*`.
18. Re-verify source `(cd <source> && sha256sum -c SHA256SUMS)` -> `19/19 OK`.
19. Write a concise receipt (<=35 lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local38_ramsey_ds1_final_sprint/NANO_SHIP_LOCAL38_RECEIPT.md`
    recording PR URL, commit SHA, checksum counts, `git archive` check, staged/live `apros` gate results, CI check results, and cleanup status.
