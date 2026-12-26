# Light Bulk Sweep (Mistral 5 Nano): Open PRs on google-deepmind/formal-conjectures + Cross-Check Matrix

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_fc_open_prs/`. Create the directory if needed.

## Mission (Fast, Thorough Open-PR Sweep — `SOP-9`, `SOP-19`, `SOP-23`)
Our earlier 2-minute scout of `google-deepmind/formal-conjectures` only inspected the latest 30 mixed PRs (catching the Bell-number `OEIS/54767.lean` merge `#10278`). Now do a complete, clean sweep of ALL recent **OPEN PRs** on `google-deepmind/formal-conjectures`!

1. **Paginated Open-PR Dump (`gh api`, read-only):**
   - Fetch the latest 200+ OPEN PRs on `google-deepmind/formal-conjectures` via `gh api 'repos/google-deepmind/formal-conjectures/pulls?state=open&sort=updated&direction=desc&per_page=100&page=1'` (and `page=2`, `page=3` if more exist; also check total open PR count via `gh api repos/google-deepmind/formal-conjectures --jq .open_issues_count` or search API `is:pr is:open`). Save compact JSON to `fc_open_prs.json`.
   - Write a tiny stdlib Python (`python3 -I -B`, zero bare `assert`s, zero `__pycache__`) classifier `index_fc_open_prs.py` grouping ALL open PRs by:
     * **Erdős problems** (exact problem numbers `#N` being formalized, proved, or updated — CRITICAL anti-duplicate table for our Neon Erdős swarm!),
     * **Bell numbers / OEIS / combinatorics / number theory** (`54767`, Bell primes `#10495`, Touchard, Stirling, modular forms, supercongruences, $p$-adic),
     * **Geometry / lattices / graphs / Ramsey / chromatic / optimization / physics**,
     * **Proof PRs vs Statement-only PRs vs Bug/Fix PRs** (flagging which open PRs actually contain full `0 sorry` proofs vs conjecture statements!).
2. **Spot-Check Top 10 High-Value Open PRs:**
   - Fetch file lists / bodies for the top 10 open PRs that either (a) prove a conjecture (especially Bell numbers, Erdős, or number theory/geometry), or (b) directly overlap our `Foundation-0/math0` PRs `#135..#185` (e.g., Erdős `#311`, `#1082`, `#361`, `#243`, `#273`, `#628`, `#151`, `#686`, `#352`, `#642`, etc.!).
3. **Output Clean Index & Findings:**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_fc_open_prs/OPEN_PRS_INDEX.md` (clean categorized Markdown table of open PRs, Erdős PR map, Bell/OEIS PR map, and proof-PR highlights)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_fc_open_prs/FINDINGS.md` (**strictly <=30 lines**: total open PR count, top clusters, ALL Erdős `#N` open PRs touching our targets, Bell-numbers open PRs, and top 3 upstream PR / convergence opportunities).

Be fast, clean, and thorough. Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
