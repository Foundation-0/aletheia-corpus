# Ship Audited Deliverable to `Foundation-0/math0`: Zarankiewicz Quadratic Defect Classification & Witt `S(5,6,12)` Bounds

Target repository: `Foundation-0/math0`
Target path: `studies/zarankiewicz-quadratic-defect-classification/`
Branch name: `study/zarankiewicz-quadratic-defect-classification`
Source deliverable (READ-ONLY — never modify!):
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local12_sadhu_unbounded_formal/deliverable/`
Receipt to write on completion:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local12_sadhu_unbounded_formal/NANO_SHIP_LOCAL12_RECEIPT.md`

## Step-by-Step Procedure
1. Read `$HOME/.agents/skills/apros/SKILL.md` first for prose voice and external writing rules.
2. Verify source deliverable integrity (`sha256sum -c SHA256SUMS` must be `35/35 OK`; confirm zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, host paths, or internal IDs).
3. Clone `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr54_math0_sadhu_defect/` (`gh repo clone Foundation-0/math0 [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr54_math0_sadhu_defect`). Check `gh pr list --repo Foundation-0/math0 --state open` to confirm no duplicate PR exists.
4. Create branch `study/zarankiewicz-quadratic-defect-classification` from `main`. Copy source deliverable verbatim into `studies/zarankiewicz-quadratic-defect-classification/` via `cp -a`. Verify `sha256sum -c SHA256SUMS` inside `studies/zarankiewicz-quadratic-defect-classification/` (`35/35 OK`). Watch `.gitignore` so ZERO checksummed files are skipped (`git add -f` if needed). Verify committed git tree via `git archive HEAD:studies/zarankiewicz-quadratic-defect-classification` matches `35/35 OK` (36 files total including `SHA256SUMS`).
5. Commit cleanly (no Co-Authored-By / no model or vendor names) and push `study/zarankiewicz-quadratic-defect-classification` to `origin`.
6. Draft PR body in `/tmp/pr54_sadhu_defect_body.md` summarizing:
   - Exact classification of `215` of `216` grid points (`202` equalities, `13` failures, single open interval `141..142` for `z(10, 31; 3, 3)`).
   - Kernel-checked Lean 4.37.1 (`import Init` only, `91` named theorems, `lake build --wfail` and `leanchecker --fresh -v Defect` exit 0, standard axioms only) proofs of `z(10, 25; 3, 2) = 100`, the endpoint equivalence (`iff 3 | lambda`), the quadratic defect lower bound, the additional exact infinite family `z(10, 64 + 36j; 3, 6 + 3j) = 311 + 180j` for all nonnegative `j`, and Witt `S(5, 6, 12)` lower bounds `2, 4, 6, 8` plus all `792` five-subset multiplicities.
   - Honest scope distinction: the report gives written proofs that the asymptotic defect rate `Delta / m^2 -> 2/105` via Keevash's decomposition theorem and sharpens the Witt `S(5, 6, 12)` minimum defects to `11, 13, 15, 17` (distinct from the Lean-formalized bounds `2, 4, 6, 8`).
   - Dual independent stdlib-only Python oracles (`verify/subsets.py`, `verify/intersections.py`) passing all 6 runs (`-I -B`, `-I -O -B`, `-I -B -W error`) plus mutation-rejection checks and C++20 `-O3` replay of all 23 bases.
   - ZERO internal tracking IDs, ZERO host paths, ZERO model/vendor/CLI names, ZERO em-dashes.
   - End the PR body with the exact line: `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" /tmp/pr54_sadhu_defect_body.md --dupes --strict` until exit 0, 0 failures, 0 warnings.
7. Open PR against `main` via `gh pr create --repo Foundation-0/math0 --base main --head study/zarankiewicz-quadratic-defect-classification --title "Add Zarankiewicz quadratic defect classification, Witt bounds, and 91 Lean proofs" --body-file /tmp/pr54_sadhu_defect_body.md`.
8. Fetch live PR body via `gh pr view <num> --repo Foundation-0/math0 --json body --jq .body > /tmp/pr54_sadhu_defect_live.md` and run `verify_apros_gate.py /tmp/pr54_sadhu_defect_live.md --dupes --strict` (`0` failures, `0` warnings).
9. Wait for all GitHub Actions CI checks (`gh pr checks <num> --repo Foundation-0/math0 --watch`) and record exact results.
10. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr54_math0_sadhu_defect/`, `/tmp/pr54_sadhu_defect_body.md`, and `/tmp/pr54_sadhu_defect_live.md`. Confirm source deliverable untouched (`35/35 OK`).
11. Write a concise receipt (<=40 lines) to `$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local12_sadhu_unbounded_formal/NANO_SHIP_LOCAL12_RECEIPT.md`.
