Work inside `/tmp/alpoge_v0_solo18` (already cloned from `1337isnot1337/alpoge-lean-deobfuscated` at latest `main`).

### Goal
Make ONE focused, genuinely helpful, crystal-clear mathematical exposition improvement in `Guides/*.md` (a short subsection of ~25-45 lines explaining a non-obvious step in one of the Lean proof guides, with exact `P.M*` line citations verified directly from the Lean source files in `/tmp/alpoge_v0_solo18`!).

### Strict Rules
1. First inspect recent commits (`git log -15 --oneline` or read `Guides/` files) so you pick a Guide and step that has NOT already been explained! Good candidates: `Guides/SUnitEquation.md`, `Guides/MordellPlaneCurves.md`, `Guides/SiegelIntegralPoints.md`, `Guides/ThueMahler.md`, `Guides/BakerLinearForms.md`, `Guides/FaltingsFiniteness.md`, or any other `Guides/*.md` file that has a dense/unexplained formalization step.
2. Read the ACTUAL cited Lean module(s) (`P/M*.lean` or corresponding files referenced in that Guide) to verify EVERY formula, theorem name, and line range (`P.Mxxxxx L1–L2`) verbatim — ZERO fabricated line numbers or symbols!
3. Do NOT touch any `.lean` files, `scripts/`, or `data/` — ONLY edit ONE `Guides/*.md` file with ONE clean, concise, self-contained mathematical subsection (`~25–45` lines).
4. Write in direct, concise mathematical prose (matching the repo's exact guide style). ZERO AI/vendor/CLI mentions, ZERO internal IDs, ZERO `Co-Authored-By` trailers!
5. Note: if shell execution is unavailable in your sandbox, simply create/edit the file cleanly and write a concise receipt (`<=12` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_alpoge_solo18_prep_receipt.txt` giving:
   - `FILE_EDITED`
   - `BRANCH_NAME` (e.g. `feat/<short-descriptive-slug>`)
   - `COMMIT_TITLE` (1 line, imperative)
   - `PR_BODY` (2-3 crisp sentences describing the mathematical point & exact `P.M*` citations)
   - `CITATIONS_VERIFIED` (list of exact `P.M*` files + line numbers you inspected)
   (If shell IS available, do NOT run `lake build` and do NOT push; just create the branch and commit cleanly, and write the receipt! The host will run `PYTHONPATH=scripts python3 -B scripts/check.py`, push, and open the PR.)
