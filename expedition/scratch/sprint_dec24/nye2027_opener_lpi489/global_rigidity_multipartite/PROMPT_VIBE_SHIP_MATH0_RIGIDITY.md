# Ship 2027 Opening Trophy PR (`studies/complete-multipartite-global-rigidity/`) to `Foundation-0/math0`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow EVERY rule strictly.

## Source Folder
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nye2027_opener_lpi489/global_rigidity_multipartite/math0_pr_stage/studies/complete-multipartite-global-rigidity/`

## Steps
1. **Pre-Ship Hygiene & Checksum Audit:**
   - Confirm ONLY the 6 clean study files go into the PR commit:
     `CompleteMultipartiteGlobalRigidity.lean`, `PROOF.md`, `README.md`, `verify_rigidity_formula.py`, `verify_gale_duality.py`, `SHA256SUMS.txt`.
     (Keep `PR_BODY.md` OUTSIDE the committed study directory — use it as `--body-file` for `gh pr create`, do NOT commit `PR_BODY.md` or any `.olean`/`.log`/`STAGE_RECEIPT.md` into the repo!)
   - Run `sha256sum -c SHA256SUMS.txt` inside the study directory (must exit 0, 5/5 OK).
   - Check all 6 files + `PR_BODY.md` for ZERO `/home/` paths, ZERO secrets, ZERO internal IDs (`LPI-*`, `SOP-*`, `K-*`, `N0`/`N1`/`N2`), ZERO AI vendor/model/CLI names.
   - Verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` exits 0 (`0 failures, 0 warnings`) on `README.md`, `PROOF.md`, and `PR_BODY.md`.
2. **Clean Branch, Commit & Push to `Foundation-0/math0`:**
   - Clone a fresh shallow checkout into `./math0_ship_clone` (`rm -rf ./math0_ship_clone && gh repo clone Foundation-0/math0 ./math0_ship_clone -- --depth 1`).
   - Create branch `feat/complete-multipartite-global-rigidity` off `main`.
   - Copy ONLY the 6 clean study files into `./math0_ship_clone/studies/complete-multipartite-global-rigidity/`.
   - Re-run `sha256sum -c SHA256SUMS.txt` inside `./math0_ship_clone/studies/complete-multipartite-global-rigidity/`.
   - Confirm `git status --short` shows ONLY those 6 files under `studies/complete-multipartite-global-rigidity/`.
   - Commit cleanly (`git commit -m "Add complete multipartite generic global rigidity proof and formalization"`) and `git push -u origin feat/complete-multipartite-global-rigidity`.
3. **Open PR & Live Read-Back Verification:**
   - Open PR on `Foundation-0/math0`:
     `gh pr create --repo Foundation-0/math0 --base main --head feat/complete-multipartite-global-rigidity --title "Complete multipartite generic global rigidity in all dimensions" --body-file ./math0_pr_stage/studies/complete-multipartite-global-rigidity/PR_BODY.md`
   - Fetch the live PR body: `gh pr view <PR_URL> --json body --jq '.body' > ./MATH0_TROPHY_PR_LIVE_READBACK.md`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict ./MATH0_TROPHY_PR_LIVE_READBACK.md` (MUST exit 0, `0 failures, 0 warnings`!).
4. Write the live PR URL, branch name, commit SHA, `sha256sum -c` result, and staged + live `apros` gate receipts to `./MATH0_TROPHY_PR_RECEIPT.md`.
