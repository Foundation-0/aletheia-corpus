# Fast Synthesis Pass: Open Conjectures Wave 2 Dossier

All raw data (`all_candidates_issues.txt`, arXiv `.txt` extractions, issue/PR JSONs, etc.) has ALREADY been downloaded into:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/raw/`

**DO NOT re-download PDFs or scrape bulk feeds.** Work strictly from the files already in `raw/` (only run at most 1-2 targeted `gh` lookups if `1337isnot1337/solved-conjectures` cross-check files aren't already in `raw/`).

## Task (Finish in <= 4 minutes)
1. List `raw/` and inspect the already-fetched candidate issues/PRs (`#12719` Erdős #388, `#12714/#12715` arXiv:2612.40025 wild-matching Ramsey growth, plus the sharpest fresh `google-deepmind/formal-conjectures` candidates from `all_candidates_issues.txt` and `arxiv_2612.*.txt`).
2. Confirm `N0` open status (cross-checking against `1337isnot1337/solved-conjectures` and PR comments in `raw/`).
3. Rank the Top-4 genuinely OPEN, crisp, self-contained mathematical conjectures best suited for an immediate pure-mathematics proof / disproof + `Init`-only Lean 4.37.1 formalization strike (with concrete finite/algebraic/combinatorial attack vectors or fast exact Python falsification hooks).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/OPEN_CONJECTURES_W2_DOSSIER.md` (<= 80 lines, crisp Markdown) containing:
   - Ranked Top-4 genuinely OPEN targets: exact issue/PR URL, verbatim mathematical statement & definitions, verified `N0` open status, concrete proof-vs-disproof attack vector, and exact file paths in `raw/`.
   - Any candidates eliminated as already solved/duplicated (with exact URL/PR).
   - Clear #1 recommendation for an immediate pure-math + `Init`-only Lean 4.37.1 attack.
