# Fetch Exact Statements for Top 4 Fresh Upstream Convergence Targets (Read-Only)

## Mission
Read-only GitHub fetch (ZERO PRs, ZERO comments, ZERO Lean/GPU) to pull the exact mathematical & Lean statements, open questions, and current solver status for our top 4 upstream intersections flagged in `PEER_CONVERGENCE_SCOUT_REPORT.md`:

1. `1337isnot1337/solved-conjectures` issue `#3204` (Vector-space / matroidal Kővári–Sós–Turán lower bounds) — fetch issue body, comments, and any linked PR/file.
2. `google-deepmind/formal-conjectures` PR `#11887` (`OpenQuantumProblems/6` — Nice error bases monomiality) + `#11725` / `#7723` (MUBs dim 6) — fetch exact Lean theorem statements, `category`, and open proof/counterexample status.
3. `google-deepmind/formal-conjectures` PR `#11612` & issue `#11607` (Laver tables first-row periods, OEIS A098820) — fetch exact Lean statements and what remains open vs proved.
4. `google-deepmind/formal-conjectures` PR `#12811` (+ `#12810`/`#12842`/`#12843`) (Insertion/deletion covering-code leading constants) — fetch exact Lean statements and open bounds.

## Deliverable
Write a tight, structured reference note (<= 200 lines) to:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/nano_peer_scout/UPSTREAM_4_TARGETS_EXACT.md`
For each target include:
- Exact URL & status (`open`/`merged`/`solved`/`unsolved`)
- Exact mathematical statement & verbatim Lean signature (compact, <= 25 lines per target)
- Concrete exact-operator attack angle (what finite/algebraic/SDP/exact-arithmetic witness or pure-`Init` Lean proof could advance or settle it).
