# Ship Audited Study to `Foundation-0/math0` — Twelve Zero-Axiom Difference Triangle Set Records (`studies/difference-triangle-sets/`)

You are a clean git-and-PR shipping worker (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Ship the audited study package from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local23_combinatorial_designs_records/deliverable`
to **`Foundation-0/math0`** under `studies/difference-triangle-sets/` via a clean branch + PR (do NOT modify any file inside the source `deliverable/` directory!).

## Mandatory Verification & Shipping Steps
1. **Source Integrity & Clean Scan (Read-Only):**
   - Run `sha256sum -c SHA256SUMS` inside the source `deliverable/` (`30/30 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, or internal IDs (`LOCAL23`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`).
2. **Duplicate PR Check & Clean Clone:**
   - Check `gh pr list --repo Foundation-0/math0 --state all --limit 40 --json number,title,headRefName` to ensure no duplicate PR exists for `difference-triangle-sets`.
   - Clone `Foundation-0/math0` cleanly into `$HOME/.cache/aletheia-snaps/pr60_math0_dts12/`, create branch `study/difference-triangle-sets` from `main`.
3. **Copy, Force-Add Any Gitignored Checksummed Files & Verify Committed Tree:**
   - `mkdir -p studies/difference-triangle-sets && cp -a [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local23_combinatorial_designs_records/deliverable/. studies/difference-triangle-sets/`
   - Verify `sha256sum -c SHA256SUMS` inside `studies/difference-triangle-sets/` (`30/30 OK`).
   - `git add -f studies/difference-triangle-sets/` (so `.gitignore` never drops checksummed files!) — verify `git status --short` contains EVERY file in `SHA256SUMS` plus `SHA256SUMS` itself and ZERO junk files!
   - Commit cleanly with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`, ZERO model/vendor/CLI names, ZERO internal IDs), e.g. `"Add twelve zero-axiom Difference Triangle Set scope records with Lean proofs"`.
   - Verify committed archive: `mkdir -p /tmp/pr60_tree_check && git archive HEAD:studies/difference-triangle-sets | tar -x -C /tmp/pr60_tree_check && (cd /tmp/pr60_tree_check && sha256sum -c SHA256SUMS)` (`30/30 OK`!).
4. **Push, Draft & Gate PR Body (`apros`), Open PR & Verify Live Body:**
   - Push branch `study/difference-triangle-sets` to `origin`.
   - Write PR body to `/tmp/pr60_dts12_body.md` in crisp, restrained British-English prose (summarizing the twelve explicit Difference Triangle Sets `DTS(n, k)` improving published scope upper bounds: for `k = 6`, `n = 6..11, 13` achieving scopes `143, 169, 194, 219, 245, 271, 320`; for `k = 7`, `n = 9..11, 13..14` achieving scopes `316, 350, 389, 460, 497`; six two-unit and six one-unit reductions; `121` rulers and `2,940` strictly distinct positive differences independently re-verified across C++17 and two Python oracles in three modes plus `1,092` tamper-rejection tests; `Init`-only Lean 4.37.1 proofs in `Triangles.lean` with all 15 axiom reports empty and `leanchecker --fresh -v Triangles` RC=0; honest scope noting minimum scopes and unindexed work remain open). NO internal IDs, NO `/home/` paths, NO em-dashes `—`, NO model/vendor/CLI names! End with EXACTLY ONE closing line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr60_dts12_body.md --dupes --strict` (`0` failures, `0` warnings!).
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/difference-triangle-sets --title "Add twelve zero-axiom Difference Triangle Set scope records with Lean proofs" --body-file /tmp/pr60_dts12_body.md`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr60_dts12_live.md` and re-run `verify_apros_gate.py /tmp/pr60_dts12_live.md --dupes --strict` (`0` failures, `0` warnings!).
5. **Watch CI & Clean Up:**
   - Watch CI with `gh pr checks <num> --repo Foundation-0/math0 --watch` until ALL checks pass!
   - Remove `$HOME/.cache/aletheia-snaps/pr60_math0_dts12/`, `/tmp/pr60_dts12_body.md`, `/tmp/pr60_dts12_live.md`, and `/tmp/pr60_tree_check/`.
   - Confirm source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`30/30 OK`).
6. **Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local23_combinatorial_designs_records/NANO_SHIP_LOCAL23_RECEIPT.md` (`<= 35 lines`) with PR URL, commit SHA, `git archive` checksum result, `apros` staged & live results, and CI checks table.
