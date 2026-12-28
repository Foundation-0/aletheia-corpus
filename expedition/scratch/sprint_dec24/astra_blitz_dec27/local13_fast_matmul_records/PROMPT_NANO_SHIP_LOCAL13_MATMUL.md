# Ship Audited Deliverable to `Foundation-0/math0`: 4x4 Skew-Symmetric Integer Matrix Multiplication (22 Products, 54 Additions)

Target repository: `Foundation-0/math0`
Target path: `studies/fast-matmul-flip-graph-records/`
Branch name: `study/fast-matmul-skew-4x4-22p-54a`
Source deliverable (READ-ONLY — never modify!):
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local13_fast_matmul_records/deliverable/`
Receipt to write on completion:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local13_fast_matmul_records/NANO_SHIP_LOCAL13_RECEIPT.md`

## Step-by-Step Procedure
1. Read `$HOME/.agents/skills/apros/SKILL.md` first for prose voice and external writing rules.
2. Verify source deliverable integrity (`sha256sum -c SHA256SUMS` must be `17/17 OK`; confirm zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, host paths, or internal IDs).
3. Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr51_math0_skew_matmul/` (`gh repo clone Foundation-0/math0 [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr51_math0_skew_matmul`). Check `gh pr list --repo Foundation-0/math0 --state open` to confirm no duplicate PR exists.
4. Create branch `study/fast-matmul-skew-4x4-22p-54a` from `main`. Copy source deliverable verbatim into `studies/fast-matmul-flip-graph-records/` via `cp -a`. Verify `sha256sum -c SHA256SUMS` inside `studies/fast-matmul-flip-graph-records/` (`17/17 OK`). Check `.gitignore` so zero checksummed files are skipped (`git add -f` if needed). Verify committed git tree via `git archive HEAD:studies/fast-matmul-flip-graph-records` matches `17/17 OK`.
5. Commit cleanly (no Co-Authored-By / no model or vendor names) and push `study/fast-matmul-skew-4x4-22p-54a` to `origin`.
6. Draft PR body in `/tmp/pr51_skew_matmul_body.md` summarizing:
   - Exact division-free ternary (`{-1, 0, 1}`) bilinear circuit for full `4 x 4` skew-symmetric integer matrix multiplication using **22 products and 54 additions/subtractions** (`12 + 12 + 30`, `140` nonzeros total, `80` separate sums).
   - Exact comparison against the two published 22-product factor sets: Khoruzhii, Gelß and Pokutta (`arXiv:2511.10786`, 255 nonzeros, proven lower bound `>= 65` shared sums -> saving `>= 11` additions) and Arab Appendix F (`doi:10.5281/zenodo.24874614`, 203 nonzeros, proven lower bound `>= 59` shared sums -> saving `>= 5` additions).
   - Honest scope statement: establishes the 22-product / 54-addition upper bound; global additive optimality remains open; weighted operation cost favors this circuit over reused-diagonal direct evaluation (50 ops) whenever one multiplication costs more than `17/4` additions.
   - Lean 4.37.1 (`import Init` only, `lake build --wfail` + `leanchecker --fresh -v Skew` RC=0, 9 theorems, standard axioms only), independent dual-oracle Python verification across all `576` tensor coordinates and `10,000` random integer pairs, plus tamper-rejection tests.
   - ZERO internal tracking IDs, ZERO host paths, ZERO model/vendor/CLI names, ZERO em-dashes.
   - End the PR body with the exact line: `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr51_skew_matmul_body.md --dupes --strict` until exit 0, 0 failures, 0 warnings.
7. Open PR against `main` via `gh pr create --repo Foundation-0/math0 --base main --head study/fast-matmul-skew-4x4-22p-54a --title "Add 22-product 54-addition ternary circuit for 4x4 skew-symmetric integer matrix multiplication with Lean proofs" --body-file /tmp/pr51_skew_matmul_body.md`.
8. Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr51_skew_matmul_live.md` and run `verify_apros_gate.py /tmp/pr51_skew_matmul_live.md --dupes --strict` (`0` failures, `0` warnings).
9. Wait for all GitHub Actions CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) and record exact results.
10. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr51_math0_skew_matmul/`, `/tmp/pr51_skew_matmul_body.md`, and `/tmp/pr51_skew_matmul_live.md`. Confirm source deliverable untouched (`17/17 OK`).
11. Write a concise receipt (<=40 lines) to `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local13_fast_matmul_records/NANO_SHIP_LOCAL13_RECEIPT.md`.
