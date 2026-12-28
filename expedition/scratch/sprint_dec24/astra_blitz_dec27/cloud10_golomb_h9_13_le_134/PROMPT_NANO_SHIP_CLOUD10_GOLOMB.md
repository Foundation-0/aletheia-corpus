# Ship Audited Deliverable to `Foundation-0/math0`: Disjoint Golomb Rulers `H(9, 13) <= 134` and `H(2, 24) = 427`

Target repository: `Foundation-0/math0`
Target path: `studies/disjoint-golomb-rulers-h9-13/`
Branch name: `study/disjoint-golomb-rulers-h9-13`
Source deliverable (READ-ONLY — never modify!):
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud10_golomb_h9_13_le_134/deliverable/`
Receipt to write on completion:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud10_golomb_h9_13_le_134/NANO_SHIP_CLOUD10_RECEIPT.md`

## Step-by-Step Procedure
1. Read `$HOME/.agents/skills/apros/SKILL.md` first for prose voice and external writing rules.
2. Verify source deliverable integrity (`sha256sum -c SHA256SUMS` must be `10/10 OK`; confirm zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, host paths, or internal IDs).
3. Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr52_math0_disjoint_golomb/` (`gh repo clone Foundation-0/math0 [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr52_math0_disjoint_golomb`). Check `gh pr list --repo Foundation-0/math0 --state open` to confirm no duplicate PR exists.
4. Create branch `study/disjoint-golomb-rulers-h9-13` from `main`. Copy source deliverable verbatim into `studies/disjoint-golomb-rulers-h9-13/` via `cp -a`. Verify `sha256sum -c SHA256SUMS` inside `studies/disjoint-golomb-rulers-h9-13/` (`10/10 OK`). Check `.gitignore` so zero checksummed files are skipped (`git add -f` if needed). Verify committed git tree via `git archive HEAD:studies/disjoint-golomb-rulers-h9-13` matches `10/10 OK`.
5. Commit cleanly (no Co-Authored-By / no model or vendor names) and push `study/disjoint-golomb-rulers-h9-13` to `origin`.
6. Draft PR body in `/tmp/pr52_disjoint_golomb_body.md` summarizing:
   - Exact packing of **9 pairwise disjoint 13-mark Golomb rulers inside `[1, 134]`** (`117` marks used, `17` unused positions), establishing **`H(9, 13) <= 134`** and improving the previously published bound `135` (narrowing `H(9, 13)` to `[131, 134]`).
   - Exact packing of **2 disjoint 24-mark Golomb rulers inside `[1, 427]`** together with a formalized endpoint-exclusion argument proving **`H(2, 24) = 427`** conditional on the established OGR-24 lower bound (no 24-mark Golomb ruler fits in `[1, 425]`).
   - Five `Init`-only Lean 4.37.1 theorems (`cert`, `bound`, `step`, `cert24`, `exact24`, `lake build --wfail` and `leanchecker --fresh -v DisjointGolomb` exit 0, standard axioms only), plus dual independent Python verifiers passing all 6 runs (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - ZERO internal tracking IDs, ZERO host paths, ZERO model/vendor/CLI names, ZERO em-dashes.
   - End the PR body with the exact line: `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr52_disjoint_golomb_body.md --dupes --strict` until exit 0, 0 failures, 0 warnings.
7. Open PR against `main` via `gh pr create --repo Foundation-0/math0 --base main --head study/disjoint-golomb-rulers-h9-13 --title "Add disjoint Golomb ruler record H(9, 13) <= 134 and exact H(2, 24) = 427 with Lean proofs" --body-file /tmp/pr52_disjoint_golomb_body.md`.
8. Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr52_disjoint_golomb_live.md` and run `verify_apros_gate.py /tmp/pr52_disjoint_golomb_live.md --dupes --strict` (`0` failures, `0` warnings).
9. Wait for all GitHub Actions CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) and record exact results.
10. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr52_math0_disjoint_golomb/`, `/tmp/pr52_disjoint_golomb_body.md`, and `/tmp/pr52_disjoint_golomb_live.md`. Confirm source deliverable untouched (`10/10 OK`).
11. Write a concise receipt (<=40 lines) to `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/cloud10_golomb_h9_13_le_134/NANO_SHIP_CLOUD10_RECEIPT.md`.
