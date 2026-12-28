# Ship Audited Study to `Foundation-0/math0` — 64 Zero-Axiom Mixed & Large-Alphabet Covering Code Lower Bounds (`studies/mixed-and-large-alphabet-covering-codes/`)

You are a clean git-and-PR shipping worker (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Ship the audited study package from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local25_covering_codes_leaps_smash/deliverable`
to **`Foundation-0/math0`** under `studies/mixed-and-large-alphabet-covering-codes/` via a clean branch + PR (do NOT modify any file inside the source `deliverable/` directory!).

## Mandatory Verification & Shipping Steps
1. **Source Integrity & Clean Scan (Read-Only):**
   - Run `sha256sum -c SHA256SUMS` inside the source `deliverable/` (`22/22 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, or internal IDs (`LOCAL25`, `LOCAL19`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`).
2. **Duplicate PR Check & Clean Clone:**
   - Check `gh pr list --repo Foundation-0/math0 --state all --limit 40 --json number,title,headRefName` to ensure no duplicate PR exists for `mixed-and-large-alphabet-covering-codes`.
   - Clone `Foundation-0/math0` cleanly into `$HOME/.cache/aletheia-snaps/pr64_math0_covering64/`, create branch `study/mixed-and-large-alphabet-covering-codes` from `main`.
3. **Copy, Force-Add Any Gitignored Checksummed Files & Verify Committed Tree:**
   - `mkdir -p studies/mixed-and-large-alphabet-covering-codes && cp -a [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local25_covering_codes_leaps_smash/deliverable/. studies/mixed-and-large-alphabet-covering-codes/`
   - Verify `sha256sum -c SHA256SUMS` inside `studies/mixed-and-large-alphabet-covering-codes/` (`22/22 OK`).
   - `git add -f studies/mixed-and-large-alphabet-covering-codes/` (so `.gitignore` never drops checksummed files!) — verify `git status --short` contains EVERY file in `SHA256SUMS` plus `SHA256SUMS` itself and ZERO junk files!
   - Commit cleanly with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`, ZERO model/vendor/CLI names, ZERO internal IDs), e.g. `"Add 64 zero-axiom mixed and large-alphabet covering code lower bounds with Lean proofs"`.
   - Verify committed archive: `mkdir -p /tmp/pr64_tree_check && git archive HEAD:studies/mixed-and-large-alphabet-covering-codes | tar -x -C /tmp/pr64_tree_check && (cd /tmp/pr64_tree_check && sha256sum -c SHA256SUMS)` (`22/22 OK`!).
4. **Push, Draft & Gate PR Body (`apros`), Open PR & Verify Live Body:**
   - Push branch `study/mixed-and-large-alphabet-covering-codes` to `origin`.
   - Write PR body to `/tmp/pr64_covering64_body.md` in crisp, restrained British-English prose (summarizing the 64 strict zero-axiom covering-code lower bounds with zero overlap against the 116 earlier uniform bounds: 53 ternary-binary mixed spaces exceeding both Keri's mixed table and van Lint and van Wee's formula across radii 2, 3, and 4, plus 11 large-alphabet uniform spaces for `q = 7..16` exceeding Keri's table using four to six free coordinates; 70 zero-axiom `Init`-only Lean 4.37.1 theorems — six general inequalities and 64 instance bounds — with `lake build --wfail` and `leanchecker --fresh -v Covering` exiting 0; independent C++17 and three-mode Python replay with 15 corruption rejections and all 272 tree-certificate nodes checked; honest scope noting lower bounds only, leaving exact minima and global priority open). NO internal IDs, NO `/home/` paths, NO em-dashes `—`, NO model/vendor/CLI names! End with EXACTLY ONE closing line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr64_covering64_body.md --dupes --strict` (`0` failures, `0` warnings!).
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/mixed-and-large-alphabet-covering-codes --title "Add 64 zero-axiom mixed and large-alphabet covering code lower bounds with Lean proofs" --body-file /tmp/pr64_covering64_body.md`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr64_covering64_live.md` and re-run `verify_apros_gate.py /tmp/pr64_covering64_live.md --dupes --strict` (`0` failures, `0` warnings!).
5. **Watch CI & Clean Up:**
   - Watch CI with `gh pr checks <num> --repo Foundation-0/math0 --watch` until ALL checks pass!
   - Remove `$HOME/.cache/aletheia-snaps/pr64_math0_covering64/`, `/tmp/pr64_covering64_body.md`, `/tmp/pr64_covering64_live.md`, and `/tmp/pr64_tree_check/`.
   - Confirm source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`22/22 OK`).
6. **Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local25_covering_codes_leaps_smash/NANO_SHIP_LOCAL25_RECEIPT.md` (`<= 35 lines`) with PR URL, commit SHA, `git archive` checksum result, `apros` staged & live results, and CI checks table.
