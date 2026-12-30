# Task: Fetch Scholze's `Jugendtraum.pdf` (Dec 29, 2026) + Alpöge's `LangTheoremOverIntegers`, `Scaling.TheoremC`, `Positive.Motive`

Fast public read-only T0 extraction (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`, NO repo cloning!).
Work directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/scholze_jugendtraum/` (create it).

## 1. Download & Extract Peter Scholze's `Jugendtraum.pdf` (Posted Dec 29, 2026 10:05 UTC)
- Download `https://people.mpim-bonn.mpg.de/scholze/Jugendtraum.pdf` to `scholze_jugendtraum/Jugendtraum.pdf` (public HTTP, zero bypass). Record HTTP status, Content-Length, Last-Modified, and SHA-256.
- Extract full text (`pdftotext` or `pypdf`/`pymupdf` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) to `scholze_jugendtraum/Jugendtraum_fulltext.txt` (with page markers!).
- Also fetch `https://github.com/lsernau/abc-lean` metadata/README (`gh api repos/lsernau/abc-lean` — cited in Scholze's MO answer edit of Dec 19!) and check if `constantterm/gln` has a `README.md` or exposition PDF!

## 2. Extract Alpöge's Remaining `AbelianMotives.Shtukas` Components Verbatim
From `raw/mit_gln_challenge.lean` and targeted GitHub raw API fetches from `constantterm/gln` commit `9924a353b78b2920c20fdf585ae0e302d6206451`:
- Locate and extract verbatim Lean definitions/statements for:
  1. `Scaling.TheoremC`
  2. `LangTheoremOverIntegers`
  3. `Positive.Motive` and `m.IsPositive`
  4. `NoisesExist` and `HeightedPlaceSystem`
  5. Where (if anywhere) `ShtukaCondition` (`Results/Clauses/Shtukas/Defs.lean:221`) is actually proved or used in `constantterm/gln` (`gh api "search/code?q=ShtukaCondition+repo:constantterm/gln"` — check all hits!).
- Save raw snippets to `scholze_jugendtraum/alpoge_shtukas_components.lean.txt`.

## 3. Refresh Live MIT Scoreboard
- Check `https://math.mit.edu/~drew/gln/` timestamp & status of `comparator` + `Lean paranoid`.

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/scholze_jugendtraum/SCHOLZE_JUGENDTRAUM_T0_SUMMARY.md` (<= 160 lines) containing:
- `Jugendtraum.pdf` metadata (pages, SHA-256, Table of Contents / section outline, verbatim core definition of Scholze's shtuka over `Spec Z` / main theorems & conjectures stated in the notes!)
- Verbatim Lean statements of `Scaling.TheoremC`, `LangTheoremOverIntegers`, `Positive.Motive`, `NoisesExist`, and whether `ShtukaCondition` is referenced anywhere else in `constantterm/gln`
- Live MIT scoreboard status
- Final line: `# VERDICT: SCHOLZE_JUGENDTRAUM_T0_EXTRACTED`
