# Ship Audited Study to `Foundation-0/math0` — Four Zero-Axiom Bipartite Ramsey Lower Bounds (`studies/biclique-ramsey-49-61/`)

You are a clean git-and-PR shipping worker (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Ship the audited study package from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local28_ramsey_ds1_multicolor_sweep/deliverable`
to **`Foundation-0/math0`** under `studies/biclique-ramsey-49-61/` via a clean branch + PR (do NOT modify any file inside the source `deliverable/` directory!).

## Mandatory Verification & Shipping Steps
1. **Source Integrity & Clean Scan (Read-Only):**
   - Run `sha256sum -c SHA256SUMS` inside the source `deliverable/` (`22/22 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, or internal IDs (`LOCAL28`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`).
2. **Duplicate PR Check & Clean Clone:**
   - Check `gh pr list --repo Foundation-0/math0 --state all --limit 40 --json number,title,headRefName` to ensure no duplicate PR exists for `biclique-ramsey-49-61`.
   - Clone `Foundation-0/math0` cleanly into `$HOME/.cache/aletheia-snaps/pr63_math0_biclique_ramsey/`, create branch `study/biclique-ramsey-49-61` from `main`.
3. **Copy, Force-Add Any Gitignored Checksummed Files & Verify Committed Tree:**
   - `mkdir -p studies/biclique-ramsey-49-61 && cp -a [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local28_ramsey_ds1_multicolor_sweep/deliverable/. studies/biclique-ramsey-49-61/`
   - Verify `sha256sum -c SHA256SUMS` inside `studies/biclique-ramsey-49-61/` (`22/22 OK`).
   - `git add -f studies/biclique-ramsey-49-61/` (so `.gitignore` never drops checksummed files!) — verify `git status --short` contains EVERY file in `SHA256SUMS` plus `SHA256SUMS` itself and ZERO junk files!
   - Commit cleanly with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`, ZERO model/vendor/CLI names, ZERO internal IDs), e.g. `"Add four zero-axiom bipartite Ramsey lower bounds from Peisert 49 and Paley 61 with Lean proofs"`.
   - Verify committed archive: `mkdir -p /tmp/pr63_tree_check && git archive HEAD:studies/biclique-ramsey-49-61 | tar -x -C /tmp/pr63_tree_check && (cd /tmp/pr63_tree_check && sha256sum -c SHA256SUMS)` (`22/22 OK`!).
4. **Push, Draft & Gate PR Body (`apros`), Open PR & Verify Live Body:**
   - Push branch `study/biclique-ramsey-49-61` to `origin`.
   - Write PR body to `/tmp/pr63_biclique_ramsey_body.md` in crisp, restrained British-English prose (summarizing the four two-colour bipartite Ramsey lower bounds improving Radziszowski's Dynamic Survey DS1 Revision 18 §3.3.1(k) p. 23: `R(K_{3,8}, K_{3,8}) >= 50` from `43`, `R(K_{4,5}, K_{4,5}) >= 50` from `42`, `R(K_{4,6}, K_{4,6}) >= 50` from `43` via the self-complementary Peisert 49 graph, and `R(K_{4,7}, K_{4,7}) >= 62` from `54` via Paley 61; independent algebraic reconstruction from `GF(49)` and `GF(61)` and exhaustive incidence counts across `1,504,310` sets by C++17 and two Python oracles in three modes plus `84` tamper rejections; `Init`-only Lean 4.37.1 proofs in `Bicliques.lean` where all four public theorems print zero axioms and `leanchecker --fresh -v Bicliques` exits 0; honest scope noting upper bounds are absent from the survey and publication priority remains unconfirmed). NO internal IDs, NO `/home/` paths, NO em-dashes `—`, NO model/vendor/CLI names! End with EXACTLY ONE closing line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr63_biclique_ramsey_body.md --dupes --strict` (`0` failures, `0` warnings!).
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/biclique-ramsey-49-61 --title "Add four zero-axiom bipartite Ramsey lower bounds from Peisert 49 and Paley 61 with Lean proofs" --body-file /tmp/pr63_biclique_ramsey_body.md`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr63_biclique_ramsey_live.md` and re-run `verify_apros_gate.py /tmp/pr63_biclique_ramsey_live.md --dupes --strict` (`0` failures, `0` warnings!).
5. **Watch CI & Clean Up:**
   - Watch CI with `gh pr checks <num> --repo Foundation-0/math0 --watch` until ALL checks pass!
   - Remove `$HOME/.cache/aletheia-snaps/pr63_math0_biclique_ramsey/`, `/tmp/pr63_biclique_ramsey_body.md`, `/tmp/pr63_biclique_ramsey_live.md`, and `/tmp/pr63_tree_check/`.
   - Confirm source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`22/22 OK`).
6. **Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local28_ramsey_ds1_multicolor_sweep/NANO_SHIP_LOCAL28_RECEIPT.md` (`<= 35 lines`) with PR URL, commit SHA, `git archive` checksum result, `apros` staged & live results, and CI checks table.
