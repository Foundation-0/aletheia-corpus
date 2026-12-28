# Ship Audited Deliverable to `Foundation-0/math0`: Four-Point XOR Convolution Exact Division-Free Minimum (8 Products, 19 Additions)

Target repository: `Foundation-0/math0`
Target path: `studies/four-point-xor-convolution/`
Branch name: `study/four-point-xor-convolution`
Source deliverable (READ-ONLY — never modify!):
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local6_algebraic_compute_multiplier/deliverable/`
Receipt to write on completion:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local6_algebraic_compute_multiplier/NANO_SHIP_LOCAL6_RECEIPT.md`

## Step-by-Step Procedure
1. Read `$HOME/.agents/skills/apros/SKILL.md` first for prose voice and external writing rules.
2. Verify source deliverable integrity (`sha256sum -c SHA256SUMS` must be `39/39 OK`; confirm zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, host paths, or internal IDs).
3. Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr55_math0_xor_conv/` (`gh repo clone Foundation-0/math0 [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr55_math0_xor_conv`). Check `gh pr list --repo Foundation-0/math0 --state open` to confirm no duplicate PR exists.
4. Create branch `study/four-point-xor-convolution` from `main`. Copy source deliverable verbatim into `studies/four-point-xor-convolution/` via `cp -a`. Verify `sha256sum -c SHA256SUMS` inside `studies/four-point-xor-convolution/` (`39/39 OK`). Watch `.gitignore` so ZERO checksummed files are skipped (`git add -f` if needed). Verify committed git tree via `git archive HEAD:studies/four-point-xor-convolution` matches `39/39 OK` (40 files total including `SHA256SUMS`).
5. Commit cleanly (no Co-Authored-By / no model or vendor names) and push `study/four-point-xor-convolution` to `origin`.
6. Draft PR body in `/tmp/pr55_xor_conv_body.md` summarizing:
   - Exact division-free separated bilinear circuit minimum for four-point XOR convolution: **8 products and 19 additions** over both the integers and `GF(2)` (improving on nested Gauss at 9 products and 20 additions).
   - Exhaustive C++ search excludes rank 7 and checks all `113,568` rank-8 bases; an integer lift attains 19 additions with no division (avoiding the division by 4 in the standard Walsh-Hadamard formula).
   - Lean 4.37.1 (`import Init` only, `lake build --wfail` and `leanchecker --fresh -v Astra` exit 0, 10 theorems, standard axioms only) verifies the universal identity, cost, fixed-factor floor, and rational axis bound; dual independent Python oracles verify all 64 entries under `-I -B`, `-I -O -B`, and `-I -B -W error` with tamper rejection.
   - Honest scope accounting: priority for the optimum remains unverified (no priority record claim); nested Gauss remains faster in double-precision CPU microbenchmarks (`2.144 ns` vs nested Gauss).
   - ZERO internal tracking IDs, ZERO host paths, ZERO model/vendor/CLI names, ZERO em-dashes.
   - End the PR body with the exact line: `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr55_xor_conv_body.md --dupes --strict` until exit 0, 0 failures, 0 warnings.
7. Open PR against `main` via `gh pr create --repo Foundation-0/math0 --base main --head study/four-point-xor-convolution --title "Add exact division-free minimum (8 products, 19 additions) for four-point XOR convolution with Lean proofs" --body-file /tmp/pr55_xor_conv_body.md`.
8. Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr55_xor_conv_live.md` and run `verify_apros_gate.py /tmp/pr55_xor_conv_live.md --dupes --strict` (`0` failures, `0` warnings).
9. Wait for all GitHub Actions CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) and record exact results.
10. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr55_math0_xor_conv/`, `/tmp/pr55_xor_conv_body.md`, and `/tmp/pr55_xor_conv_live.md`. Confirm source deliverable untouched (`39/39 OK`).
11. Write a concise receipt (<=40 lines) to `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local6_algebraic_compute_multiplier/NANO_SHIP_LOCAL6_RECEIPT.md`.
