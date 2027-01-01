# FMM Witt-1 Record Hunt — Fast Audit-Only Summary (`<=60s`)

Read ONLY the files inside `./audit/` (`artifacts.log`, `drop.log`, `dual.log`, `four.log`, `pairs.log`, `rect.log`, `replay-proofs.log`, `replay-rect.log`, and the line count of `manifest.sha256`). Do NOT scan other directories or run any C++ searches.

Write a crisp, factual `<=120`-line report to `FMM_2027_RECORD_HUNT_REPORT.md` containing:
1. Top-line Verdict: `STRUCTURAL_OBSTRUCTION_RESULT_NO_NEW_RECORD` (explicitly state whether any new world rank record over $\mathbb{Z}/\mathbb{Q}/\mathbb{F}_2$ was beaten, and note the `95`/`96` padded-ghost check if evidenced in `audit/`).
2. Summary Table of all audited tensor families (`<3,4,5>`, `<3,5,5>`, `<4,4,5>`, `<4,5,5>`, `<5,5,5>`): exact state/flip counts, connected component structure, integer-liftable vs obstructed counts, nearest exact flip distances (`d0/d1/d2`), dual certificate counts (`1105 + 12366 + 16`), and minimal obstruction circuit weights.
3. Exact verification receipts (`audit/*.log` PASS statuses and `audit/manifest.sha256` entry count).
4. Honest Escalation Decision (`HOLD_NO_PR` or `OPTIONAL_STRUCTURAL_NOTE_ON_MATH0_629`, never overclaiming a new FMM rank record).
