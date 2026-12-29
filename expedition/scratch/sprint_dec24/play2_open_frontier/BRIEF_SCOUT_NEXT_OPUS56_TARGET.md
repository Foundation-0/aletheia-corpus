# Fast Frontier Portal Scout: `google-deepmind/formal-conjectures#12714` & Open Conjectures Triage

We need a clean, verified scouting report before launching a pure-Lean (`Init`-only Lean 4.37.1) frontier proof strike.

## Tasks
1. **Excavate `google-deepmind/formal-conjectures#12714` (`arXiv:2612.40025`):**
   - Use `gh api repos/google-deepmind/formal-conjectures/pulls/12714` and `gh api repos/google-deepmind/formal-conjectures/pulls/12714/files` and `gh api repos/google-deepmind/formal-conjectures/issues/12714/comments` (plus review comments).
   - Extract the EXACT mathematical statement(s), Lean definitions/theorems, arXiv ID, authors, and whether it is still open/unsolved/unclaimed.
   - Check prior art (Law 4): search `isitsolved/lean-receipts`, `1337isnot1337/solved-conjectures`, `openai/math`, and `Foundation-0/math0` open PRs/branches to confirm ZERO duplicate solves exist!
2. **Identify 2 Backup Open Pure-Math Targets (just in case `#12714` has hidden prior art or is unsuitable for `Init`-only Lean 4.37.1):**
   - List the 5 most recent open PRs/issues in `google-deepmind/formal-conjectures` with `0` comments and concrete combinatorial/algebraic/number-theoretic statements suitable for exact finite/structural `Init`-only Lean 4.37.1 work (zero Mathlib dependence needed).
   - Also check `https://github.com/Foundation-0/math0/pulls?state=open` so we never duplicate an active study!

## Deliverable
Write a crisp report (`<= 60` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/SCOUT_NEXT_OPUS56_TARGET.md` with:
- Full verified statement & Lean formulation of `#12714`, prior-art status (`N0`/`N1`/`N2`), and suitability verdict (`GO` / `SKIP`) for an `Init`-only Lean 4.37.1 strike (including exact finite-witness / counterexample / structural-proof angle!).
- 2 ranked backup targets with exact PR numbers, statements, and prior-art check.
