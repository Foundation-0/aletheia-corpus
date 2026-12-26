# Task: Inventory All Improved `abc-lean` Work Across `Foundation-0/math0` & Local Scratch (`LPI-164`)

The PI wants to maintain our improved `abc` proof canonically inside `Foundation-0/math0` (building on what we already started there) and push further improvements there since `lsernau/abc-lean` is not accepting contributions and people want a canonical place to look for newer versions.

## Output Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_maintained_abc/`

## Steps
1. Check `Foundation-0/math0` (`main` AND all open/recent PRs via `gh pr list --repo Foundation-0/math0 --state all --limit 30 --json number,title,state,headRefName,files,url`):
   - Identify every branch/PR/directory in `Foundation-0/math0` that touches `abc` (e.g., `#190`, `#196`, any `studies/abc-*`, `studies/effective-abc-*`, `Astra/*.lean`, etc.).
   - Check `lsernau/abc-lean` license & README in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo/` (check `LICENSE`, `README.md`, current upstream commit SHA, current upstream `abc` constant / explicit bound, and whether upstream has pushed any newer commits since `6b1a33c1`).
2. Inventory ALL local `abc` improvement artifacts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` (search for sharpened constants, improved exponents, `Astra`, `abc_explicit`, `abc-lean`, `Sharpened`, `EffectiveAbc`, etc. — list exact file paths, Lean theorem names, verified statuses, and current best constant vs upstream `lsernau/abc-lean`).
3. Inspect what `Foundation-0/math0` already has on `main` vs open PRs (especially `#190` and `#196`) to see:
   - What is already on `main` vs still in open PRs?
   - What is the cleanest canonical directory layout in `Foundation-0/math0` (e.g. `studies/abc-improved/` or consolidating/extending the existing `studies/abc-*` path already started) so someone visiting `Foundation-0/math0` immediately finds:
     - A standalone `lakefile` / buildable Lean 4 package (or cleanly pinned dependency/overlay on `lsernau/abc-lean` with full upstream LICENSE + attribution + changelog of every version/constant improvement!),
     - Exact versioned ledger of improvements (v0 upstream vs v1 our sharpened constant vs v2+ further constant/exponent/structural improvements),
     - Zero internal IDs, zero host paths, `apros`-ready structure.
4. Also append `LPI-164` cleanly to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (`SOP-12`), recording the PI directive to canonically maintain and advance our improved `abc` proof in `Foundation-0/math0`.
5. Write a concise summary (`<= 35 lines`, max 150 chars/line) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_maintained_abc/INVENTORY_SUMMARY.md` with:
   - Upstream `lsernau/abc-lean` HEAD SHA, license, and upstream explicit constant.
   - Exact existing `Foundation-0/math0` PRs/branches/paths containing our `abc` improvements.
   - Exact list of all local sharpened `abc` Lean files/theorems + verified constants/improvements not yet merged or consolidated.
   - Concrete recommended layout & next constant-sharpening targets for `Foundation-0/math0`.

Do NOT push or open PRs yet — inventory + plan + SOP-12 ledger update only.
