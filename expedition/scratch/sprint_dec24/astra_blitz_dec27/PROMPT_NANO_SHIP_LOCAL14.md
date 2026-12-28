Ship the verified `deliverable/` tree from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local14_spherical_codes_records/deliverable`
to a new PR on `Foundation-0/math0` at target path:
`studies/rational-s3-spherical-codes/`

Strict execution rules (zero shortcuts, fail-closed):
1. Do NOT modify any file inside the source `deliverable/` tree. Keep it strictly read-only.
2. First verify source integrity:
   - `(cd <source> && sha256sum -c SHA256SUMS)` must pass `14/14 OK`, exit 0.
   - Verify zero junk files (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`) in source.
   - Read `<source>/README.md` and `<source>/FINDINGS.md` so every number, rational fraction, and honest scope note in the PR body matches the exact deliverable.
3. Confirm target path `studies/rational-s3-spherical-codes/` does NOT exist on `Foundation-0/math0` `main` (404 via `gh api repos/Foundation-0/math0/contents/studies/rational-s3-spherical-codes`). If it exists, abort.
4. Clone `--depth 1 https://github.com/Foundation-0/math0.git` into an isolated temp directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr81_math0_s3sph`.
5. Create branch `study/rational-s3-spherical-codes` from `main`.
6. Copy the entire `deliverable/` contents into `studies/rational-s3-spherical-codes/`.
7. Verify `(cd studies/rational-s3-spherical-codes && sha256sum -c SHA256SUMS)` passes `14/14 OK`.
8. Run `git add -f studies/rational-s3-spherical-codes/` and verify `git status --short` shows exactly 15 staged files (14 checksummed + `SHA256SUMS`), zero junk, zero extra files.
9. Commit with:
   - Author & Committer: `shahid arifuddin <shahid@askaconsult.com>`
   - NO `Co-Authored-By` trailer, NO model/vendor/CLI names, NO internal IDs.
   - Clean commit message: `Add exact rational S3 spherical codes and Delsarte certificates`
10. Verify the committed tree via `git archive`:
    `mkdir -p /tmp/pr81_tree_check && git archive HEAD:studies/rational-s3-spherical-codes | tar -x -C /tmp/pr81_tree_check && (cd /tmp/pr81_tree_check && sha256sum -c SHA256SUMS)` -> must be `14/14 OK`, then `rm -rf /tmp/pr81_tree_check`.
11. Push branch `study/rational-s3-spherical-codes` to `origin`.
12. Draft the PR body to `/tmp/pr81_s3sph_body.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (clean direct prose in Raz's voice, British spelling where natural, zero em dashes, zero `/home/` paths, zero internal IDs, zero model/vendor/CLI names, zero duplicate refs):
    - Include exact rational S^3 configurations (`N = 16, 32, 64`, 112 exact unit-norm vectors with pairwise inner-product maxima `2288978/5832225`, `78/121`, `6953/8978`), 13 exact energy comparison gaps and Delsarte dual LP lower-bound certificates over `Q(sqrt 5)`, exact sum-of-squares factorisations on the 120-vertex 600-cell and 24-cell subset, and covering radius `5929/8978 > (3+sqrt 5)/8`.
    - State the honest scope clearly: this is a certified rational baseline and Delsarte certificate package, not an unrestricted spherical packing or design table record (`unrestricted packing and design tables remain ahead`).
    - Verification stack: `Init`-only Lean 4.37.1 (`Spherical`, 24 declarations within standard axioms, `leanchecker --fresh -v Spherical`), two independent 3-mode Python rational oracles (`oracle_a.py`, `oracle_b.py`), external tamper rejection, `14/14 SHA256SUMS`.
    - End with the exact footer line ONCE:
      `> Automated posting by agentic team with human oversight.`
13. Run the strict prose gate on `/tmp/pr81_s3sph_body.md`:
    `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr81_s3sph_body.md --dupes --strict`
    Must exit 0 with `0` failures and `0` warnings. Fix and re-run if needed.
14. Open the PR on `Foundation-0/math0` (`--base main --head study/rational-s3-spherical-codes --title "Add exact rational S3 spherical codes and Delsarte certificates" --body-file /tmp/pr81_s3sph_body.md`).
15. Read back the live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr81_s3sph_live.md` and run `verify_apros_gate.py /tmp/pr81_s3sph_live.md --dupes --strict` -> must exit 0 with `0` failures, `0` warnings, footer once.
16. Watch CI via `gh pr checks <num> --repo Foundation-0/math0 --watch` until all checks complete and verify all pass.
17. Clean up: `chmod -R u+w [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr81_math0_s3sph && rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr81_math0_s3sph /tmp/pr81_*`.
18. Re-verify source `(cd <source> && sha256sum -c SHA256SUMS)` -> `14/14 OK`.
19. Write a concise receipt (<=35 lines) to:
    `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local14_spherical_codes_records/NANO_SHIP_LOCAL14_RECEIPT.md`
    recording PR URL, commit SHA, checksum counts, `git archive` check, staged/live `apros` gate results, CI check results, and cleanup status.
