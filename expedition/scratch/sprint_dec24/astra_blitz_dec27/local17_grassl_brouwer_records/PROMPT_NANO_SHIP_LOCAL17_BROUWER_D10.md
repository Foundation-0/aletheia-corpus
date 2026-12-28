# Ship Audited Study to `Foundation-0/math0` — Brouwer Constant-Weight Distance-10 Lower Bounds (`studies/coding-tables-exact-lower-bounds/`)

You are a clean git-and-PR shipping worker (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Ship the audited study package from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local17_grassl_brouwer_records/deliverable`
to **`Foundation-0/math0`** under `studies/coding-tables-exact-lower-bounds/` via a clean branch + PR (do NOT modify any file inside the source `deliverable/` directory!).

## Mandatory Verification & Shipping Steps
1. **Source Integrity & Clean Scan (Read-Only):**
   - Run `sha256sum -c SHA256SUMS` inside the source `deliverable/` (`20/20 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, or internal IDs (`LOCAL17`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`).
2. **Duplicate PR Check & Clean Clone:**
   - Check `gh pr list --repo Foundation-0/math0 --state all --limit 40 --json number,title,headRefName` to ensure no duplicate PR exists for `coding-tables-exact-lower-bounds`.
   - Clone `Foundation-0/math0` cleanly into `$HOME/.cache/aletheia-snaps/pr59_math0_brouwer_d10/`, create branch `study/coding-tables-exact-lower-bounds` from `main`.
3. **Copy, Force-Add Any Gitignored Checksummed Files & Verify Committed Tree:**
   - `mkdir -p studies/coding-tables-exact-lower-bounds && cp -a [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local17_grassl_brouwer_records/deliverable/. studies/coding-tables-exact-lower-bounds/`
   - Verify `sha256sum -c SHA256SUMS` inside `studies/coding-tables-exact-lower-bounds/` (`20/20 OK`).
   - `git add -f studies/coding-tables-exact-lower-bounds/` (so `.gitignore` never drops checksummed files!) — verify `git status --short` contains EVERY file in `SHA256SUMS` plus `SHA256SUMS` itself and ZERO junk files!
   - Commit cleanly with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`, ZERO model/vendor/CLI names, ZERO internal IDs), e.g. `"Add certified constant-weight distance-10 lower bounds A(57,10,8) >= 2916 and A(60,10,8) >= 3149 with Lean proofs"`.
   - Verify committed archive: `mkdir -p /tmp/pr59_tree_check && git archive HEAD:studies/coding-tables-exact-lower-bounds | tar -x -C /tmp/pr59_tree_check && (cd /tmp/pr59_tree_check && sha256sum -c SHA256SUMS)` (`20/20 OK`!).
4. **Push, Draft & Gate PR Body (`apros`), Open PR & Verify Live Body:**
   - Push branch `study/coding-tables-exact-lower-bounds` to `origin`.
   - Write PR body to `/tmp/pr59_brouwer_d10_body.md` in crisp, restrained British-English prose (summarizing the two explicit weight-8 distance-10 binary constant-weight codes improving Brouwer's table: $A(57,10,8) \ge 2{,}916$ (`+11` over `2,905`; upper bound `5,187`, `4,250,070` pairs checked) and $A(60,10,8) \ge 3{,}149$ (`+3` over `3,146`; upper bound `6,697`, `4,956,526` pairs checked), `9,206,596` total pairs verified across independent Python and C++17 implementations, 204 zero-axiom `Init`-only Lean 4.37.1 theorems with `leanchecker --fresh -v Records`, 36 corruption-rejection checks, and honest scope noting optimality remains open). NO internal IDs, NO `/home/` paths, NO em-dashes `—`, NO model/vendor/CLI names! End with EXACTLY ONE closing line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr59_brouwer_d10_body.md --dupes --strict` (`0` failures, `0` warnings!).
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/coding-tables-exact-lower-bounds --title "Add certified constant-weight distance-10 lower bounds A(57,10,8) >= 2916 and A(60,10,8) >= 3149 with Lean proofs" --body-file /tmp/pr59_brouwer_d10_body.md`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr59_brouwer_d10_live.md` and re-run `verify_apros_gate.py /tmp/pr59_brouwer_d10_live.md --dupes --strict` (`0` failures, `0` warnings!).
5. **Watch CI & Clean Up:**
   - Watch CI with `gh pr checks <num> --repo Foundation-0/math0 --watch` until ALL checks pass!
   - Remove `$HOME/.cache/aletheia-snaps/pr59_math0_brouwer_d10/`, `/tmp/pr59_brouwer_d10_body.md`, `/tmp/pr59_brouwer_d10_live.md`, and `/tmp/pr59_tree_check/`.
   - Confirm source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`20/20 OK`).
6. **Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local17_grassl_brouwer_records/NANO_SHIP_LOCAL17_RECEIPT.md` (`<= 35 lines`) with PR URL, commit SHA, `git archive` checksum result, `apros` staged & live results, and CI checks table.
