# Ship Audited Deliverable to `Foundation-0/math0`: 35 Exact-Certified CSS qLDPC Capacity Improvements

Target repository: `Foundation-0/math0`
Target path: `studies/qldpc-35-exact-css-improvements/`
Branch name: `study/qldpc-35-exact-css-improvements`
Source deliverable (READ-ONLY — never modify!):
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local11_qldpc_sweep2/deliverable/`
Receipt to write on completion:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local11_qldpc_sweep2/NANO_SHIP_LOCAL11_RECEIPT.md`

## Step-by-Step Procedure
1. Read `$HOME/.agents/skills/apros/SKILL.md` first for prose voice and external writing rules.
2. Verify source deliverable integrity (`sha256sum -c SHA256SUMS` must be `108/108 OK`; confirm zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, host paths, or internal IDs).
3. Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr53_math0_qldpc35/` (`gh repo clone Foundation-0/math0 [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr53_math0_qldpc35`). Check `gh pr list --repo Foundation-0/math0 --state open` to confirm no duplicate PR exists.
4. Create branch `study/qldpc-35-exact-css-improvements` from `main`. Copy source deliverable verbatim into `studies/qldpc-35-exact-css-improvements/` via `cp -a`. Verify `sha256sum -c SHA256SUMS` inside `studies/qldpc-35-exact-css-improvements/` (`108/108 OK`). Watch `.gitignore` so ZERO checksummed files are skipped (`git add -f` if needed). Verify committed git tree via `git archive HEAD:studies/qldpc-35-exact-css-improvements` matches `108/108 OK` (109 files total including `SHA256SUMS`).
5. Commit cleanly (no Co-Authored-By / no model or vendor names) and push `study/qldpc-35-exact-css-improvements` to `origin`.
6. Draft PR body in `/tmp/pr53_qldpc35_body.md` summarizing:
   - **35 exact-certified CSS qLDPC fixed-budget improvements** (`16` shortened + `19` coupled cyclic codes), each strictly beating the best eligible direct-sum combination of all `8,910` public `qecchallenge.com` board entries, our nine earlier published results, and every other code in this set (granting full credit to listed upper bounds).
   - Weight-8 highlights: largest logical-qubit gain `[[230, 62, 11]]` (`+16` over `46`, exact `kd^2/n = 3751/115 = 32.6174`), seven codes exceeding `kd^2/n > 32`, plus `[[246, 82, 8]]`, `[[142, 18, 13]]`, `[[90, 30, 7]]`.
   - Weight-6 highlights: `[[115, 10, 9]]`, `[[164, 10, 13]]`, and `[[186, 12, 13]]` (best score `338/31`, honestly noting below `64/5`).
   - Exact negative result: all `81,680` single and double cuts on the 126- and 158-qubit parents produced distance at most `4` and `6` respectively (no distance-8 chain).
   - Verification summary: `326` `Init`-only Lean 4.37.1 theorems (`lake build --wfail` and `leanchecker --fresh -v Frontier` exit 0, standard axioms only) certifying commutation, ranks, basis proofs, row weights, and all 70 logical witnesses; exact distance lower bounds certified computationally via C++17 `-O3 -mpopcnt` exhaustive exclusion; dual independent stdlib-only Python oracles matching byte-for-byte across all 3 interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Honest scope statement: these are fixed-budget improvements over the published board; no absolute board record is claimed; distance lower bounds are exact computational exclusions.
   - ZERO internal tracking IDs, ZERO host paths, ZERO model/vendor/CLI names, ZERO em-dashes.
   - End the PR body with the exact line: `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr53_qldpc35_body.md --dupes --strict` until exit 0, 0 failures, 0 warnings.
7. Open PR against `main` via `gh pr create --repo Foundation-0/math0 --base main --head study/qldpc-35-exact-css-improvements --title "Add 35 exact-certified CSS qLDPC capacity improvements with Lean and C++ verification" --body-file /tmp/pr53_qldpc35_body.md`.
8. Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr53_qldpc35_live.md` and run `verify_apros_gate.py /tmp/pr53_qldpc35_live.md --dupes --strict` (`0` failures, `0` warnings).
9. Wait for all GitHub Actions CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) and record exact results.
10. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr53_math0_qldpc35/`, `/tmp/pr53_qldpc35_body.md`, and `/tmp/pr53_qldpc35_live.md`. Confirm source deliverable untouched (`108/108 OK`).
11. Write a concise receipt (<=40 lines) to `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local11_qldpc_sweep2/NANO_SHIP_LOCAL11_RECEIPT.md`.
