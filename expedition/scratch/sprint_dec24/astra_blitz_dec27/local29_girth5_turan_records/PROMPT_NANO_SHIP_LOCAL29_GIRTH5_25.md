# Ship Audited Study to `Foundation-0/math0` — 25 Zero-Axiom Girth-Five Turán Lower Bounds for n=186..210 (`studies/affine-girth-five-graphs/`)

You are a clean git-and-PR shipping worker (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Ship the audited study package from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local29_girth5_turan_records/deliverable`
to **`Foundation-0/math0`** under `studies/affine-girth-five-graphs/` via a clean branch + PR (do NOT modify any file inside the source `deliverable/` directory!).

## Mandatory Verification & Shipping Steps
1. **Source Integrity & Clean Scan (Read-Only):**
   - Run `sha256sum -c SHA256SUMS` inside the source `deliverable/` (`61/61 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, or internal IDs (`LOCAL29`, `LOCAL20`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`).
2. **Duplicate PR Check & Clean Clone:**
   - Check `gh pr list --repo Foundation-0/math0 --state all --limit 40 --json number,title,headRefName` to ensure no duplicate PR exists for `affine-girth-five-graphs`.
   - Clone `Foundation-0/math0` cleanly into `$HOME/.cache/aletheia-snaps/pr65_math0_girth5_25/`, create branch `study/affine-girth-five-graphs` from `main`.
3. **Copy, Force-Add Any Gitignored Checksummed Files & Verify Committed Tree:**
   - `mkdir -p studies/affine-girth-five-graphs && cp -a [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local29_girth5_turan_records/deliverable/. studies/affine-girth-five-graphs/`
   - Verify `sha256sum -c SHA256SUMS` inside `studies/affine-girth-five-graphs/` (`61/61 OK`).
   - `git add -f studies/affine-girth-five-graphs/` (so `.gitignore` never drops checksummed files!) — verify `git status --short` contains EVERY file in `SHA256SUMS` plus `SHA256SUMS` itself and ZERO junk files!
   - Commit cleanly with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`, ZERO model/vendor/CLI names, ZERO internal IDs), e.g. `"Add 25 zero-axiom girth-five Turan lower bounds for n=186..210 with Lean proofs"`.
   - Verify committed archive: `mkdir -p /tmp/pr65_tree_check && git archive HEAD:studies/affine-girth-five-graphs | tar -x -C /tmp/pr65_tree_check && (cd /tmp/pr65_tree_check && sha256sum -c SHA256SUMS)` (`61/61 OK`!).
4. **Push, Draft & Gate PR Body (`apros`), Open PR & Verify Live Body:**
   - Push branch `study/affine-girth-five-graphs` to `origin`.
   - Write PR body to `/tmp/pr65_girth5_25_body.md` in crisp, restrained British-English prose (summarizing the 25 explicit graphs of girth exactly five improving published `ex(n, {C_3, C_4})` lower bounds for every order `n = 186..210` from `1,089` up to `1,330` edges — gaining up to `+59` edges over the archived value at `n = 210` and `+31` edges over extending Bong's 209-vertex example — together with ten separately reported girth-five graphs for `n = 211..220` from `1,341` to `1,434` edges; `44,042` total edges verified free of triangles and four-cycles across C++17 and two Python oracles in three modes plus `280` corruption rejections; `36` zero-axiom `Init`-only Lean 4.37.1 theorems in `Girth.lean` with `leanchecker --fresh -v Girth` exiting 0; honest scope noting global maxima and cage claims remain open). NO internal IDs, NO `/home/` paths, NO em-dashes `—`, NO model/vendor/CLI names! End with EXACTLY ONE closing line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr65_girth5_25_body.md --dupes --strict` (`0` failures, `0` warnings!).
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/affine-girth-five-graphs --title "Add 25 zero-axiom girth-five Turan lower bounds for n=186..210 with Lean proofs" --body-file /tmp/pr65_girth5_25_body.md`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr65_girth5_25_live.md` and re-run `verify_apros_gate.py /tmp/pr65_girth5_25_live.md --dupes --strict` (`0` failures, `0` warnings!).
5. **Watch CI & Clean Up:**
   - Watch CI with `gh pr checks <num> --repo Foundation-0/math0 --watch` until ALL checks pass!
   - Remove `$HOME/.cache/aletheia-snaps/pr65_math0_girth5_25/`, `/tmp/pr65_girth5_25_body.md`, `/tmp/pr65_girth5_25_live.md`, and `/tmp/pr65_tree_check/`.
   - Confirm source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`61/61 OK`).
6. **Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local29_girth5_turan_records/NANO_SHIP_LOCAL29_RECEIPT.md` (`<= 35 lines`) with PR URL, commit SHA, `git archive` checksum result, `apros` staged & live results, and CI checks table.
