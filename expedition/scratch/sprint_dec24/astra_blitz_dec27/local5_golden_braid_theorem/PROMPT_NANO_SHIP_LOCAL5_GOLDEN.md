# Ship Audited Deliverable to `Foundation-0/math0`: Golden Return Grids

Target repository: `Foundation-0/math0`
Target path: `studies/golden-return-grids/`
Branch name: `study/golden-return-grids`
Source deliverable (READ-ONLY — never modify!):
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local5_golden_braid_theorem/deliverable/`
Receipt to write on completion:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local5_golden_braid_theorem/NANO_SHIP_LOCAL5_RECEIPT.md`

## Step-by-Step Procedure
1. Read `$HOME/.agents/skills/apros/SKILL.md` first for prose voice and external writing rules.
2. Verify source deliverable integrity (`sha256sum -c SHA256SUMS` must be `9/9 OK`; confirm zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, host paths, or internal IDs).
3. Clone `Foundation-0/math0` into an isolated temp directory `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr49_math0_golden/` (`gh repo clone Foundation-0/math0 [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr49_math0_golden`). Check `gh pr list --repo Foundation-0/math0 --state open` to confirm no duplicate PR exists.
4. Create branch `study/golden-return-grids` from `main`. Copy source deliverable verbatim into `studies/golden-return-grids/` via `cp -a`. Verify `sha256sum -c SHA256SUMS` inside `studies/golden-return-grids/` (`9/9 OK`). Watch for any `.gitignore` rules (like `*.log`) that could omit checksummed files — use `git add -f` on any checksummed file if needed so EVERY entry in `SHA256SUMS` plus `SHA256SUMS` itself is committed! Verify via `git archive HEAD:studies/golden-return-grids | ...` that all 9 entries pass `sha256sum -c`.
5. Commit cleanly (no Co-Authored-By / no model or vendor names) and push `study/golden-return-grids` to `origin`.
6. Draft PR body in `/tmp/pr49_golden_body.md` summarizing the exact Smith invariant factor table `(d_1, d_2)`, the golden observation row `23x + 31y (mod 1)` exact fiber loss `5^[4|n] * 229^[114|n]`, first failure at `n = 4`, time-24 Smith factors `(144, 720)` with `103,680` fixed points and `20,736` distinct pairs, cyclic Fibonacci carry theorem (`n/2` sharp even minimum Hamming distance), `93` Lean 4.37.1 `Init`-only kernel-checked theorems (`leanchecker --fresh -v Golden`), dual exact Python verification across `3,844` rows, and verification instructions.
   - ZERO internal tracking IDs, ZERO host paths, ZERO model/vendor/CLI names, ZERO em-dashes, British or clean direct prose matching Raz's voice.
   - End the PR body with the exact line: `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr49_golden_body.md --dupes --strict` until exit 0, 0 failures, 0 warnings.
7. Open PR against `main` via `gh pr create --repo Foundation-0/math0 --base main --head study/golden-return-grids --title "Add golden return grids exact Smith factors and Lean proofs" --body-file /tmp/pr49_golden_body.md`.
8. Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr49_golden_live.md` and run `verify_apros_gate.py /tmp/pr49_golden_live.md --dupes --strict` (`0` failures, `0` warnings).
9. Wait for all GitHub Actions CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) to finish and record exact check results.
10. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr49_math0_golden/`, `/tmp/pr49_golden_body.md`, and `/tmp/pr49_golden_live.md`. Confirm source deliverable untouched.
11. Write a concise receipt (<=40 lines) to `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local5_golden_braid_theorem/NANO_SHIP_LOCAL5_RECEIPT.md` with PR number, URL, commit SHA, file count, SHA256SUMS result, apros local + live results, and CI status.
