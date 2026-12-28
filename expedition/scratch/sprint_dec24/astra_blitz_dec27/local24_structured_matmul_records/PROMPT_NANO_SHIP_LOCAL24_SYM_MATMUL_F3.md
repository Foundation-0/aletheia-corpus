# Ship Audited Study to `Foundation-0/math0` — Full 3x3 Symmetric MatMul over F_3 in 14 Products / 47 Additions (`studies/symmetric-matmul-f3/`)

You are a clean git-and-PR shipping worker (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Ship the audited study package from:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local24_structured_matmul_records/deliverable`
to **`Foundation-0/math0`** under `studies/symmetric-matmul-f3/` via a clean branch + PR (do NOT modify any file inside the source `deliverable/` directory!).

## Mandatory Verification & Shipping Steps
1. **Source Integrity & Clean Scan (Read-Only):**
   - Run `sha256sum -c SHA256SUMS` inside the source `deliverable/` (`19/19 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, or internal IDs (`LOCAL24`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`).
2. **Duplicate PR Check & Clean Clone:**
   - Check `gh pr list --repo Foundation-0/math0 --state all --limit 40 --json number,title,headRefName` to ensure no duplicate PR exists for `symmetric-matmul-f3`.
   - Clone `Foundation-0/math0` cleanly into `$HOME/.cache/aletheia-snaps/pr62_math0_sym_matmul_f3/`, create branch `study/symmetric-matmul-f3` from `main`.
3. **Copy, Force-Add Any Gitignored Checksummed Files & Verify Committed Tree:**
   - `mkdir -p studies/symmetric-matmul-f3 && cp -a [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local24_structured_matmul_records/deliverable/. studies/symmetric-matmul-f3/`
   - Verify `sha256sum -c SHA256SUMS` inside `studies/symmetric-matmul-f3/` (`19/19 OK`).
   - `git add -f studies/symmetric-matmul-f3/` (so `.gitignore` never drops checksummed files!) — verify `git status --short` contains EVERY file in `SHA256SUMS` plus `SHA256SUMS` itself and ZERO junk files!
   - Commit cleanly with author `shahid arifuddin <shahid@askaconsult.com>` (ZERO `Co-Authored-By`, ZERO model/vendor/CLI names, ZERO internal IDs), e.g. `"Add 14-product 47-addition 3x3 symmetric matrix multiplication circuit over F3 with Lean proofs"`.
   - Verify committed archive: `mkdir -p /tmp/pr62_tree_check && git archive HEAD:studies/symmetric-matmul-f3 | tar -x -C /tmp/pr62_tree_check && (cd /tmp/pr62_tree_check && sha256sum -c SHA256SUMS)` (`19/19 OK`!).
4. **Push, Draft & Gate PR Body (`apros`), Open PR & Verify Live Body:**
   - Push branch `study/symmetric-matmul-f3` to `origin`.
   - Write PR body to `/tmp/pr62_sym_matmul_f3_body.md` in crisp, restrained British-English prose (summarizing the full 3x3 symmetric matrix multiplication circuit over `F_3` computing all nine ordered entries in `14` products, `47` additions across stages `13 + 12 + 22`, and `119` nonzeros with height-one balanced coefficients, saving four additions over prior 14-product constructions; exhaustive verification over all `324` tensor coordinates and all `531,441` ordered pairs across C++17 and two Python oracles in three modes plus `588` factor and `47` gate tamper rejections; exhaustive 46-gate exclusion across `234` basis-change representatives; `Init`-only Lean 4.37.1 proof with `leanchecker --fresh -v Symmetric` RC=0; honest scope noting global additive optimality remains open and product rank lower bound follows Reed Theorem 1.1). NO internal IDs, NO `/home/` paths, NO em-dashes `—`, NO model/vendor/CLI names! End with EXACTLY ONE closing line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr62_sym_matmul_f3_body.md --dupes --strict` (`0` failures, `0` warnings!).
   - Open PR with `gh pr create --repo Foundation-0/math0 --base main --head study/symmetric-matmul-f3 --title "Add 14-product 47-addition 3x3 symmetric matrix multiplication circuit over F3 with Lean proofs" --body-file /tmp/pr62_sym_matmul_f3_body.md`.
   - Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr62_sym_matmul_f3_live.md` and re-run `verify_apros_gate.py /tmp/pr62_sym_matmul_f3_live.md --dupes --strict` (`0` failures, `0` warnings!).
5. **Watch CI & Clean Up:**
   - Watch CI with `gh pr checks <num> --repo Foundation-0/math0 --watch` until ALL checks pass!
   - Remove `$HOME/.cache/aletheia-snaps/pr62_math0_sym_matmul_f3/`, `/tmp/pr62_sym_matmul_f3_body.md`, `/tmp/pr62_sym_matmul_f3_live.md`, and `/tmp/pr62_tree_check/`.
   - Confirm source `deliverable/` still passes `sha256sum -c SHA256SUMS` untouched (`19/19 OK`).
6. **Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local24_structured_matmul_records/NANO_SHIP_LOCAL24_RECEIPT.md` (`<= 35 lines`) with PR URL, commit SHA, `git archive` checksum result, `apros` staged & live results, and CI checks table.
