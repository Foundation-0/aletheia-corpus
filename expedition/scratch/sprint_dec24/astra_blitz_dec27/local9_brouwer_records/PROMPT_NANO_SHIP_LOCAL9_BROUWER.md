# Ship Audited Deliverable to `Foundation-0/math0`: Seven Constant-Weight Code Lower-Bound Records `A(37..43, 8, 7)`

Target repository: `Foundation-0/math0`
Target path: `studies/constant-weight-code-records-w7/`
Branch name: `study/constant-weight-code-records-w7`
Source deliverable (READ-ONLY — never modify!):
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local9_brouwer_records/deliverable/`
Receipt to write on completion:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local9_brouwer_records/NANO_SHIP_LOCAL9_RECEIPT.md`

## Step-by-Step Procedure
1. Read `$HOME/.agents/skills/apros/SKILL.md` first for prose voice and external writing rules.
2. Verify source deliverable integrity (`sha256sum -c SHA256SUMS` must be `32/32 OK`; confirm zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, host paths, or internal IDs).
3. Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr50_math0_brouwer7/` (`gh repo clone Foundation-0/math0 [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr50_math0_brouwer7`). Check `gh pr list --repo Foundation-0/math0 --state open` to confirm no duplicate PR exists.
4. Create branch `study/constant-weight-code-records-w7` from `main`. Copy source deliverable verbatim into `studies/constant-weight-code-records-w7/` via `cp -a`. Verify `sha256sum -c SHA256SUMS` inside `studies/constant-weight-code-records-w7/` (`32/32 OK`). Check `.gitignore` so zero checksummed files are skipped (`git add -f` if needed). Verify committed git tree via `git archive HEAD:studies/constant-weight-code-records-w7` matches `32/32 OK`.
5. Commit cleanly (no Co-Authored-By / no model or vendor names) and push `study/constant-weight-code-records-w7` to `origin`.
6. Draft PR body in `/tmp/pr50_brouwer7_body.md` summarizing:
   - All seven certified lower-bound improvements on Brouwer's live table (`d=8, w=7`, checked 27 December 2026):
     - `A(37,8,7) >= 924` (vs 918, +6)
     - `A(38,8,7) >= 1099` (vs 1080, +19)
     - `A(39,8,7) >= 1308` (vs 1266, +42; also +30 over shortening the public length-41 seed)
     - `A(40,8,7) >= 1561` (vs 1512, +49; also +19 over shortening)
     - `A(41,8,7) >= 1861` (vs 1851, +10)
     - `A(42,8,7) >= 2181` (vs 2109, +72)
     - `A(43,8,7) >= 2297` (vs 2250, +47)
   - Seven zero-axiom `Init`-only Lean 4.37.1 theorems (`Records.A37_8_7`..`Records.A43_8_7`, `leanchecker --fresh -v Records` RC=0), independent dual-oracle Python verification over all `9,847,111` pairs across all three interpreter modes (`-I -B`, `-I -O -B`, `-I -B -W error`), and honest note on the spherical code quantization tests (beat scalar signs in 28/28 fixed-budget tests; beat entropy scalar on 7/7 Gaussian and lost 7/7 Laplace).
   - ZERO internal tracking IDs, ZERO host paths, ZERO model/vendor/CLI names, ZERO em-dashes.
   - End the PR body with the exact line: `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr50_brouwer7_body.md --dupes --strict` until exit 0, 0 failures, 0 warnings.
7. Open PR against `main` via `gh pr create --repo Foundation-0/math0 --base main --head study/constant-weight-code-records-w7 --title "Add seven certified constant-weight code lower bounds A(37..43, 8, 7) with zero-axiom Lean proofs" --body-file /tmp/pr50_brouwer7_body.md`.
8. Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr50_brouwer7_live.md` and run `verify_apros_gate.py /tmp/pr50_brouwer7_live.md --dupes --strict` (`0` failures, `0` warnings).
9. Wait for all GitHub Actions CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) and record exact results.
10. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr50_math0_brouwer7/`, `/tmp/pr50_brouwer7_body.md`, and `/tmp/pr50_brouwer7_live.md`. Confirm source deliverable untouched (`32/32 OK`).
11. Write a concise receipt (<=40 lines) to `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local9_brouwer_records/NANO_SHIP_LOCAL9_RECEIPT.md`.
