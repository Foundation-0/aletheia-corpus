# Read-Only Open-Conjecture Target Scout (Wave 2)

Scout the sharpest genuinely OPEN mathematical conjectures on `google-deepmind/formal-conjectures` (cross-checked against `1337isnot1337/solved-conjectures`, `erdosproblems.com`, and arXiv) that are ripe for a rigorous pure-mathematics attack and an `Init`-only Lean 4.37.1 formalization.

## Strict Constraints
- Read-only / research only: ZERO pushes, ZERO PRs/comments, ZERO GPU usage, ZERO Lean builds.
- Full-text `N0` prior-art check: never rely on titles alone. Verify whether a conjecture is genuinely open vs already proved/disproved in literature, in `1337isnot1337/solved-conjectures`, or in `google-deepmind/formal-conjectures` PR comments.
- Save all fetched raw text / receipts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/raw/`.

## Targets to Excavate
1. Inspect `google-deepmind/formal-conjectures` issues/PRs:
   - `#12719` (Erdős #388 finiteness statements)
   - `#12714` and `#12715` (arXiv:2612.40025 wild-matching Ramsey growth)
   - Also list the 15 newest open PRs/issues in `google-deepmind/formal-conjectures` (excluding `#12704/#12705` which we already addressed in `math0#439`) and pick the 3-4 sharpest combinatorial, number-theoretic, or algebraic conjectures with crisp, self-contained statements.
2. For each candidate (at least `#12719`, `#12714/#12715`, plus top 3 fresh candidates):
   - Fetch the exact mathematical statement (including the Lean file diff from the PR/issue if present, plus exact definitions from arXiv / MathOverflow / Erdős problem page if referenced).
   - Cross-check `1337isnot1337/solved-conjectures` (branches `main`, `research`, open PRs) and PR comments to confirm whether it is STILL OPEN or already resolved/claimed.
   - Assess whether a pure-math breakthrough (either an unconditional proof of a sharp special case/family/threshold, a full proof, or an explicit exact counterexample/disproof) is tractable in 1-2 focused sessions AND formalizable in `Init`-only Lean 4.37.1.
   - Check if any sub-problem admits a fast exact Python/SAT/divisor/combinatorial falsification check first.

## Output
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/OPEN_CONJECTURES_W2_DOSSIER.md` (<= 80 lines, crisp Markdown) containing:
1. Ranked Top-4 genuinely OPEN targets with exact issue/PR URLs, exact mathematical statements (verbatim definitions, zero handwaving), verified `N0` open status, and concrete proof-vs-disproof attack vectors.
2. Any candidates eliminated as already solved/duplicated (with exact source URL/PR).
3. Recommended #1 target for an immediate pure-mathematics + `Init`-only Lean 4.37.1 strike, with exact raw file paths in `raw/`.
