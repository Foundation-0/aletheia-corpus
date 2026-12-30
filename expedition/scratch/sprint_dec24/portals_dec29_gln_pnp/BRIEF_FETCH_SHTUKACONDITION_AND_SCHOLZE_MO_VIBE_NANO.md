# Task: Fetch Verbatim `ShtukaCondition` Lean Source + Scholze Dec 29 MathOverflow Update + Live MIT Check

Fast, surgical, read-only public T0 fetch (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, NO repo cloning onto `/home`!).
Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/`.

## 1. Locate & Download `ShtukaCondition` (and Bridge to `ShtukaOf`) in `constantterm/gln`
- Use `shtuka_legs_door/gln_repo_tree_filtered.txt` and GitHub code search / API (`gh api "search/code?q=ShtukaCondition+repo:constantterm/gln"` or inspecting `Shtuka` / `Legs` paths in `gln_repo_tree_filtered.txt`) to find the exact `.lean` file(s) defining `ShtukaCondition`, `pos` (jet filtration relative position), and the theorem(s) linking `ShtukaCondition` to `ShtukaOf` / `RepresentationHasShtuka` / `FormsAsCovers`.
- Download ONLY those specific small `.lean` files (up to ~10 files max) into `shtuka_legs_door/raw_shtuka_src/` via `gh api` or `https://raw.githubusercontent.com/constantterm/gln/9924a353b78b2920c20fdf585ae0e302d6206451/...`.
- Extract verbatim Lean definitions of `ShtukaCondition`, jet filtration, `pos`, and any bridge lemma between `ShtukaCondition` and `ShtukaOf` with exact file:line citations!

## 2. Fetch Public Community / Scholze Dec 29 MathOverflow Update & Exposition Context
- Use public HTTP / `gh api` / StackExchange public API (`https://api.stackexchange.com/2.3/search/advanced?order=desc&sort=activity&q=gln&site=mathoverflow` or `q=shtuka+Spec+Z` / `q=Alpoege` / `q=constantterm`) to locate Peter Scholze's December 29, 2026 MathOverflow comment/update on Alpöge's `constantterm/gln` (and any public exposition PDF / README / issues on `constantterm/gln`!).
- Strictly public endpoints ONLY — zero CAPTCHA/anti-bot bypass! If MathOverflow HTML is gated, use the official StackExchange JSON API (`api.stackexchange.com/2.3/...`) or report honestly what was accessible.
- Save verbatim public excerpts (Scholze's exact qualification/questions, any known bugs/verifications reported on `constantterm/gln` issues/README) to `shtuka_legs_door/scholze_mo_dec29_raw.txt`.

## 3. Refresh Live MIT Verification Scoreboard
- Fetch `https://math.mit.edu/~drew/gln/` and check whether `Updated ...` changed from `06:34 UTC` or if `comparator` / `Lean paranoid` finished!

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/SHTUKACONDITION_AND_SCHOLZE_MO_REPORT.md` (<= 160 lines) containing:
- Exact GitHub file paths + verbatim Lean definitions for `ShtukaCondition` (and any bridge to `ShtukaOf`)
- Exact verbatim summary of Scholze's Dec 29 MathOverflow update & any community audit findings (strictly cited with URLs)
- Live MIT scoreboard timestamp & status of all 8 checks
- Final line: `# VERDICT: SHTUKACONDITION_AND_SCHOLZE_FETCHED`
