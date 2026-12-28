# Ship Audited Study to `Foundation-0/math0` — Eight Girth-at-Least-Five Turán Records (`studies/girth-five-graphs/`)

You are a clean git-and-PR shipping worker (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Ship the audited study package from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local20_extremal_c4_golomb_records/deliverable`
to **`Foundation-0/math0`** under `studies/girth-five-graphs/` via a clean branch + PR (do NOT modify any file inside the source `deliverable/` directory!).

## Mandatory Verification & Shipping Steps
1. **Source Integrity & Clean Scan (Read-Only):**
   - Run `sha256sum -c SHA256SUMS` inside the source `deliverable/` (`19/19 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, or internal IDs (`LOCAL20`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`).
2. **Duplicate PR Check & Clean Clone:**
   - Check `gh pr list --repo Foundation-0/math0 --state all --limit 40 --json number,title,headRefName` to ensure no duplicate PR exists for `girth-five-graphs`.
   - Clone `Foundation-0/math0` cleanly into `$HOME/.cache/aletheia-snaps/pr61_math0_girth5/`, create branch `study/girth-five-graphs` from `main`.
3. **Copy, Force-Add Any Gitignored Checksummed Files & Verify Committed Tree:**
   - `mkdir -p studies/girth-five-graphs && cp -a [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local20_extremal_c4_golomb_records/deliverable/. studies/girth-five-graphs/`
   - Verify `sha256sum -c SHA256SUMS` inside `studies/girth-five-graphs/` (`19/19 OK`).
   - `git add -f studies/girth-five-graphs/` (so `.gitignore` never drops checksummed files!) — verify `git status --short` contains EVERY file in `SHA256SUMS` plus `SHA256SUMS` itself and ZERO junk files!
   - Commit cleanly with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`, ZERO model/vendor/CLI names, ZERO internal IDs), e.g. `"Add eight certified girth-five Turan lower bounds for n=137..144 with Lean proofs"`.
   - Verify committed archive: `mkdir -p /tmp/pr61_tree_check && git archive HEAD:studies/girth-five-graphs | tar -x -C /tmp/pr61_tree_check && (cd /tmp/pr61_tree_check && sha256sum -c SHA256SUMS)` (`19/19 OK`!).
4. **Push, Draft & Gate PR Body (`apros`), Open PR & Verify Live Body:**
   - Push branch `study/girth-five-graphs` to `origin`.
   - Write PR body to `/tmp/pr61_girth5_body.md` in crisp, restrained British-English prose (summarizing the eight explicit graphs of girth at least five improving published `ex(n, {C_3, C_4})` lower bounds for `n = 137..144` to `715, 724, 733, 742, 750, 759, 767, 776` edges — gains of `+3` to `+7` edges over published baselines and beating every induced subgraph of the 145-vertex graph — alongside 23 clearly separated deletion/extension table updates across `n = 146..171`; `31` graphs and `26,571` edges independently checked with zero triangles and zero four-cycles across C++17 and two Python oracles in three modes plus `372` planted-cycle and `60` corrupt-file rejections; `Init`-only Lean 4.37.1 proofs in `Girth.lean` with `leanchecker --fresh -v Girth` RC=0 and 63 standard-axiom reports; honest scope noting exact maxima remain open). NO internal IDs, NO `/home/` paths, NO em-dashes `—`, NO model/vendor/CLI names! End with EXACTLY ONE closing line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr61_girth5_body.md --dupes --strict` (`0` failures, `0` warnings!).
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/girth-five-graphs --title "Add eight certified girth-five Turan lower bounds for n=137..144 with Lean proofs" --body-file /tmp/pr61_girth5_body.md`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr61_girth5_live.md` and re-run `verify_apros_gate.py /tmp/pr61_girth5_live.md --dupes --strict` (`0` failures, `0` warnings!).
5. **Watch CI & Clean Up:**
   - Watch CI with `gh pr checks <num> --repo Foundation-0/math0 --watch` until ALL checks pass!
   - Remove `$HOME/.cache/aletheia-snaps/pr61_math0_girth5/`, `/tmp/pr61_girth5_body.md`, `/tmp/pr61_girth5_live.md`, and `/tmp/pr61_tree_check/`.
   - Confirm source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`19/19 OK`).
6. **Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local20_extremal_c4_golomb_records/NANO_SHIP_LOCAL20_RECEIPT.md` (`<= 35 lines`) with PR URL, commit SHA, `git archive` checksum result, `apros` staged & live results, and CI checks table.
