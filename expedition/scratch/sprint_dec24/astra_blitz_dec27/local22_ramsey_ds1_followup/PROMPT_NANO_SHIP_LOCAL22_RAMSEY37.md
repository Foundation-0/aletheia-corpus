# Ship Audited Study to `Foundation-0/math0` — Small Ramsey World Record `37 <= R(C_4, C_4, C_4, K_4) <= 48` & Infinite Family (`studies/ramsey-three-squares-and-clique/`)

You are a clean git-and-PR shipping worker (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Ship the audited study package from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local22_ramsey_ds1_followup/deliverable`
to **`Foundation-0/math0`** under `studies/ramsey-three-squares-and-clique/` via a clean branch + PR (do NOT modify any file inside the source `deliverable/` directory!).

## Mandatory Verification & Shipping Steps
1. **Source Integrity & Clean Scan (Read-Only):**
   - Run `sha256sum -c SHA256SUMS` inside the source `deliverable/` (`16/16 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, or internal IDs (`LOCAL22`, `LOCAL15`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`).
2. **Duplicate PR Check & Clean Clone:**
   - Check `gh pr list --repo Foundation-0/math0 --state all --limit 30 --json number,title,headRefName` to ensure no duplicate PR exists for `ramsey-three-squares-and-clique`.
   - Clone `Foundation-0/math0` cleanly into `$HOME/.cache/aletheia-snaps/pr58_math0_ramsey37/`, create branch `study/ramsey-three-squares-and-clique` from `main`.
3. **Copy, Force-Add Any Gitignored Checksummed Files & Verify Committed Tree:**
   - `mkdir -p studies/ramsey-three-squares-and-clique && cp -a [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local22_ramsey_ds1_followup/deliverable/. studies/ramsey-three-squares-and-clique/`
   - Verify `sha256sum -c SHA256SUMS` inside `studies/ramsey-three-squares-and-clique/` (`16/16 OK`).
   - `git add -f studies/ramsey-three-squares-and-clique/` (so `.gitignore` never drops checksummed files!) — verify `git status --short` contains EVERY file in `SHA256SUMS` plus `SHA256SUMS` itself and ZERO junk files!
   - Commit cleanly with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`, ZERO model/vendor/CLI names, ZERO internal IDs), e.g. `"Add certified Ramsey lower bound 37 <= R(C4, C4, C4, K4) <= 48 and infinite family with Lean proofs"`.
   - Verify committed archive: `mkdir -p /tmp/pr58_tree_check && git archive HEAD:studies/ramsey-three-squares-and-clique | tar -x -C /tmp/pr58_tree_check && (cd /tmp/pr58_tree_check && sha256sum -c SHA256SUMS)` (`16/16 OK`!).
4. **Push, Draft & Gate PR Body (`apros`), Open PR & Verify Live Body:**
   - Push branch `study/ramsey-three-squares-and-clique` to `origin`.
   - Write PR body to `/tmp/pr58_ramsey37_body.md` in crisp, restrained British-English prose (summarizing the explicit 36-vertex 4-colouring raising the published Radziszowski DS1 Revision 18 §6.3.3(a) p. 64 lower bound for $R(C_4, C_4, C_4, K_4)$ from `34` to `37`, the Lean-proved infinite family $R(C_4, C_4, C_4, K_{3r+1}) \ge 36r + 1$ for $r \ge 1$, exhaustive verification across all `58,905` 4-subsets / `589,050` tests, `Init`-only Lean 4.37.1 `leanchecker --fresh -v SquareClique`, C++/Python 3-mode + 10 tamper rejections, and honest Law-4 scope). NO internal IDs, NO `/home/` paths, NO em-dashes `—`, NO model/vendor/CLI names! End with EXACTLY ONE closing line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr58_ramsey37_body.md --dupes --strict` (`0` failures, `0` warnings!).
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/ramsey-three-squares-and-clique --title "Add certified Ramsey lower bound 37 <= R(C4, C4, C4, K4) <= 48 and infinite family with Lean proofs" --body-file /tmp/pr58_ramsey37_body.md`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr58_ramsey37_live.md` and re-run `verify_apros_gate.py /tmp/pr58_ramsey37_live.md --dupes --strict` (`0` failures, `0` warnings!).
5. **Watch CI & Clean Up:**
   - Watch CI with `gh pr checks <num> --repo Foundation-0/math0 --watch` until ALL checks pass!
   - Remove `$HOME/.cache/aletheia-snaps/pr58_math0_ramsey37/`, `/tmp/pr58_ramsey37_body.md`, `/tmp/pr58_ramsey37_live.md`, and `/tmp/pr58_tree_check/`.
   - Confirm source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`16/16 OK`).
6. **Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local22_ramsey_ds1_followup/NANO_SHIP_LOCAL22_RECEIPT.md` (`<= 35 lines`) with PR URL, commit SHA, `git archive` checksum result, `apros` staged & live results, and CI checks table.
