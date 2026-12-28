# Ship Audited Study to `Foundation-0/math0` — 23 Certified Brouwer Constant-Weight Code Bounds (`studies/constant-weight-code-upper-lower-bounds/`)

You are a clean git-and-PR shipping worker (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Ship the audited study package from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local18_brouwer_upper_lower_records/deliverable`
to **`Foundation-0/math0`** under `studies/constant-weight-code-upper-lower-bounds/` via a clean branch + PR (do NOT modify any file inside the source `deliverable/` directory!).

## Mandatory Verification & Shipping Steps
1. **Source Integrity & Clean Scan (Read-Only):**
   - Run `sha256sum -c SHA256SUMS` inside the source `deliverable/` (`31/31 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, or internal IDs (`LOCAL18`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`).
2. **Duplicate PR Check & Clean Clone:**
   - Check `gh pr list --repo Foundation-0/math0 --state all --limit 30 --json number,title,headRefName` to ensure no duplicate PR exists for `constant-weight-code-upper-lower-bounds`.
   - Clone `Foundation-0/math0` cleanly into `$HOME/.cache/aletheia-snaps/pr57_math0_brouwer23/`, create branch `study/constant-weight-code-upper-lower-bounds` from `main`.
3. **Copy, Force-Add Any Gitignored Checksummed Files & Verify Committed Tree:**
   - `mkdir -p studies/constant-weight-code-upper-lower-bounds && cp -a [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local18_brouwer_upper_lower_records/deliverable/. studies/constant-weight-code-upper-lower-bounds/`
   - Verify `sha256sum -c SHA256SUMS` inside `studies/constant-weight-code-upper-lower-bounds/` (`31/31 OK`).
   - `git add -f studies/constant-weight-code-upper-lower-bounds/` (so `.gitignore` never drops checksummed `.log` files!) — verify `git status --short` contains EVERY file in `SHA256SUMS` plus `SHA256SUMS` itself and ZERO junk files!
   - Commit cleanly with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`, ZERO model/vendor/CLI names, ZERO internal IDs), e.g. `"Add 23 certified upper and lower bounds for constant-weight binary codes with Lean proofs"`.
   - Verify committed archive: `mkdir -p /tmp/pr57_tree_check && git archive HEAD:studies/constant-weight-code-upper-lower-bounds | tar -x -C /tmp/pr57_tree_check && (cd /tmp/pr57_tree_check && sha256sum -c SHA256SUMS)` (`31/31 OK`!).
4. **Push, Draft & Gate PR Body (`apros`), Open PR & Verify Live Body:**
   - Push branch `study/constant-weight-code-upper-lower-bounds` to `origin`.
   - Write PR body to `/tmp/pr57_brouwer23_body.md` in crisp, restrained British-English prose (summarizing the 18 upper-bound cuts including $A(30,10,12) \le 4573$ (`-435`), $A(32,10,12) \le 10088$ (`-358`), $A(31,10,12) \le 6924$ (`-335`), and 5 lower-bound improvements $A(44..47,53, 8, 7)$ up to $+142$, tightening both endpoints of $A(46,8,7)$ from `[2577, 4337]` to `[2708, 4336]`, `Init`-only Lean 4.37.1 verification across `Upper`, `Spectral`, and `Lower` with 15 zero-axiom + 8 standard-axiom theorems and `leanchecker --fresh`, C++/Python 3-mode verification over `23,477,085` pairs, and honest Law-4 scope). NO internal IDs, NO `/home/` paths, NO em-dashes `—`, NO model/vendor/CLI names! End with EXACTLY ONE closing line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr57_brouwer23_body.md --dupes --strict` (`0` failures, `0` warnings!).
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/constant-weight-code-upper-lower-bounds --title "Add 23 certified upper and lower bounds for constant-weight binary codes with Lean proofs" --body-file /tmp/pr57_brouwer23_body.md`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr57_brouwer23_live.md` and re-run `verify_apros_gate.py /tmp/pr57_brouwer23_live.md --dupes --strict` (`0` failures, `0` warnings!).
5. **Watch CI & Clean Up:**
   - Watch CI with `gh pr checks <num> --repo Foundation-0/math0 --watch` until ALL checks pass!
   - Remove `$HOME/.cache/aletheia-snaps/pr57_math0_brouwer23/`, `/tmp/pr57_brouwer23_body.md`, `/tmp/pr57_brouwer23_live.md`, and `/tmp/pr57_tree_check/`.
   - Confirm source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`31/31 OK`).
6. **Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local18_brouwer_upper_lower_records/NANO_SHIP_LOCAL18_RECEIPT.md` (`<= 35 lines`) with PR URL, commit SHA, `git archive` checksum result, `apros` staged & live results, and CI checks table.
