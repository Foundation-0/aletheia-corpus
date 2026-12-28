# PR Shipper — Quadratic Gluing of Integral Character Tables (`Foundation-0/math0`)

## Target
Ship the independently verified, blinded-audit-passed (`7/7 PASS`, `0` defects) deliverable from:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local1_openai8_conjecture_crack/deliverable/`
into a clean PR on **`Foundation-0/math0`** at path **`studies/quadratic-gluing-character-tables/`**!

## Strict Shipping Protocol
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** so your PR title and PR body strictly follow Raz's voice and clean-writing rules.
2. **NEVER mutate any file inside the source `deliverable/` directory!**
3. Clone a fresh copy of `Foundation-0/math0` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_math0_cubeglue/` (and remove the clone after shipping & verifying CI!).
4. Check `git status` and confirm `studies/quadratic-gluing-character-tables/` does NOT already exist on `main`.
5. Create branch `feat/quadratic-gluing-character-tables`, copy ALL 12 files from `deliverable/` into `studies/quadratic-gluing-character-tables/` preserving executable bits (`chmod +x` on `*.sh`), and verify:
   - `sha256sum -c SHA256SUMS` inside `studies/quadratic-gluing-character-tables/`: **12/12 OK**!
   - `0` forbidden files (`.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`), `0` `/home/` paths, `0` internal tracking IDs, `0` model/vendor/CLI names!
   - ONLY `studies/quadratic-gluing-character-tables/` is modified in `git diff --stat`.
6. Draft PR body in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_math0_cubeglue/PR_BODY.md`:
   - Plain, crisp mathematical summary of the theorem (`2^n - n - 1` independent bits, rank-3 `32,768 -> 16` minimal colouring, `132/132` axiom-free `Init`-only Lean 4.37.1 theorems, `leanchecker --fresh` RC=0, `267,270` exact Python checks, honest `N0`/`N1`/`N2 candidate` attribution & prior art).
   - End with exactly ONE final line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_math0_cubeglue/PR_BODY.md --dupes --strict` — MUST be **`0 failure(s), 0 warning(s)`** BEFORE posting!
   - Also manually sweep `PR_BODY.md` for 0 internal IDs (`LPI-`, `SOP-`, `LOCAL1`, `Track S`, `CS-`, `K-06`, `AUDIT-`), 0 `/home/` paths, 0 em-dashes, 0 model/vendor/CLI names!
7. Push branch to `origin` and open PR against `main` via `gh pr create --repo Foundation-0/math0 --base main --head feat/quadratic-gluing-character-tables --title "Add quadratic gluing theorem for integral character tables" --body-file ...`.
8. **Live Read-Back & CI Verification:**
   - Fetch the published PR body via `gh pr view <num> --repo Foundation-0/math0 --json body -q .body` into a temp file and re-run `verify_apros_gate.py <live_body> --dupes --strict` — MUST be `0/0`!
   - Wait briefly / check `gh pr checks <num> --repo Foundation-0/math0` until CI checks finish (or record exact check states cleanly).
   - Re-verify source `deliverable/` `sha256sum -c SHA256SUMS` is still `12/12 OK` (untouched!).
9. Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_math0_cubeglue/` and write the complete ship receipt to:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local1_openai8_conjecture_crack/NANO_SHIP_LOCAL1_RECEIPT.md`
(Include PR URL, PR number, head SHA, file count, source+clone `SHA256SUMS` 12/12 OK, pre-post & live read-back `apros 0/0`, and CI check table!).
