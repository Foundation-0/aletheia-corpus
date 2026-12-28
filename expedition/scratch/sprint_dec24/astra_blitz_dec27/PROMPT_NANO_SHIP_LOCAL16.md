Ship the verified `deliverable/` tree from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local16_qldpc_w6_gross_breaker/deliverable`
to a new PR on `Foundation-0/math0` at target path:
`studies/qldpc-weight6-and-high-efficiency-records/`

Strict execution rules (zero shortcuts, fail-closed):
1. Do NOT modify any file inside the source `deliverable/` tree. Keep it strictly read-only.
2. First verify source integrity:
   - `(cd <source> && sha256sum -c SHA256SUMS)` must pass 100% (`N/N OK`, record exact `N = wc -l < SHA256SUMS`), exit 0.
   - Verify zero junk files (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`) in source.
   - Read `<source>/README.md` so every number, code parameter, and honest scope note in the PR body matches the exact deliverable.
3. Confirm target path `studies/qldpc-weight6-and-high-efficiency-records/` does NOT exist on `Foundation-0/math0` `main` (404 via `gh api repos/Foundation-0/math0/contents/studies/qldpc-weight6-and-high-efficiency-records`). If it exists, abort.
4. Clone `--depth 1 https://github.com/Foundation-0/math0.git` into an isolated temp directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr82_math0_qldpc48`.
5. Create branch `study/qldpc-weight6-and-high-efficiency-records` from `main`.
6. Copy the entire `deliverable/` contents into `studies/qldpc-weight6-and-high-efficiency-records/`.
7. Verify `(cd studies/qldpc-weight6-and-high-efficiency-records && sha256sum -c SHA256SUMS)` passes 100% (`N/N OK`).
8. Run `git add -f studies/qldpc-weight6-and-high-efficiency-records/` and verify `git status --short` shows exactly `N+1` staged files (`N` checksummed + `SHA256SUMS`), zero junk, zero extra files.
9. Commit with:
   - Author & Committer: `shahid arifuddin <shahid@askaconsult.com>`
   - NO `Co-Authored-By` trailer, NO model/vendor/CLI names, NO internal IDs.
   - Clean commit message: `Add 48 zero-axiom CSS qLDPC codes across weights 5 to 8`
10. Verify the committed tree via `git archive`:
    `mkdir -p /tmp/pr82_tree_check && git archive HEAD:studies/qldpc-weight6-and-high-efficiency-records | tar -x -C /tmp/pr82_tree_check && (cd /tmp/pr82_tree_check && sha256sum -c SHA256SUMS)` -> must be `N/N OK`, then `rm -rf /tmp/pr82_tree_check`.
11. Push branch `study/qldpc-weight6-and-high-efficiency-records` to `origin`.
12. Draft the PR body to `/tmp/pr82_qldpc48_body.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (clean direct prose in Raz's voice, British spelling where natural, zero em dashes, zero `/home/` paths, zero internal IDs like `LOCAL16`/`LPI-`/`SOP-`, zero model/vendor/CLI names, zero duplicate refs):
    - Accurately report the 48 CSS qLDPC codes (per-code check weights `w = 5..8`, headline weight-6 records, 96 exact minimum-weight X/Z logical witnesses, exact gains vs the 2026-12-27 `qecchallenge.com` 8,910-entry snapshot, clearly stating worldwide priority and challenge acceptance remain open).
    - Verification stack: `Init`-only Lean 4.37.1 (`Frontier`, 491 declarations verified via `lake build --wfail` + `leanchecker --fresh -v Frontier`), C++17 exact branch-and-bound distance certifier, two independent 3-mode Python oracles (`oracle_a`, `oracle_b`), 126 mutations / 252 tamper rejections, `N/N SHA256SUMS`.
    - End with the exact footer line ONCE:
      `> Automated posting by agentic team with human oversight.`
13. Run the strict prose gate on `/tmp/pr82_qldpc48_body.md`:
    `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr82_qldpc48_body.md --dupes --strict`
    Must exit 0 with `0` failures and `0` warnings. Fix and re-run if needed.
14. Open the PR on `Foundation-0/math0` (`--base main --head study/qldpc-weight6-and-high-efficiency-records --title "Add 48 zero-axiom CSS qLDPC codes across weights 5 to 8" --body-file /tmp/pr82_qldpc48_body.md`).
15. Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr82_qldpc48_live.md` and run `verify_apros_gate.py /tmp/pr82_qldpc48_live.md --dupes --strict` -> must exit 0 with `0` failures, `0` warnings, footer once.
16. Watch CI via `gh pr checks <num> --repo Foundation-0/math0 --watch` until all checks complete and verify all pass.
17. Clean up: `chmod -R u+w [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr82_math0_qldpc48 && rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr82_math0_qldpc48 /tmp/pr82_*`.
18. Re-verify source `(cd <source> && sha256sum -c SHA256SUMS)` -> `N/N OK`.
19. Write a concise receipt (<=35 lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local16_qldpc_w6_gross_breaker/NANO_SHIP_LOCAL16_RECEIPT.md`
    recording PR URL, commit SHA, exact checksum count, `git archive` check, staged/live `apros` gate results, CI check results, and cleanup status.
