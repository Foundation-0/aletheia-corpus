# FINDINGS — formal-conjectures open-PR sweep

- **Total open PRs: 1580** (search API `is:pr is:open`; full dump in `fc_open_prs.json`, all 16 pages fetched).
- Clusters: 605 Erdős-related PRs covering **329 distinct Erdős problems**; 603 proof-claim PRs (236 of them Erdős); 122 Bell/OEIS/combinatorics/number-theory PRs; 207 geometry/graphs/Kourovka; 84 fix/chore.
- Hottest Erdős clusters: #349 (11 open PRs), #36, #60, #64, #138, #174, #307, #413 (3 each).
- **Erdős targets with OPEN upstream PRs (anti-duplicate alerts for our swarm):**
  - #686 → PR #7915 (prove k=2/k=4 impossibility variants, +158)
  - #642 → PR #8295 (cycle-chord bounds + exact f(n) n≤5, +205)
  - #151 → PR #8345 (sqrt_bound + cliqueFree_three, +86, AI-disclosed)
  - #311 → PR #8411 (delta_ge_inv_lcm, +24)
  - #273 → PR #8741 (variants.three via covering system mod 360, +38)
- **Erdős targets with NO open PR (clear to work):** #1082, #361, #243, #628, #352.
- Bell-numbers open PRs: **#10495 "Bell primes"** (new `Wikipedia/BellPrimes.lean`, asks whether infinitely many Bell numbers are prime, closes #10493) — direct overlap with our Bell/OEIS line; plus 121 other OEIS/combinatorics PRs (A403005 recurrence #10745 proved, Wieferich #10535, Catalan/Pillai #10595, etc.).
- Top convergence opportunities:
  1. **Erdős #311/#151/#273/#642/#686 proof PRs are small (+24 to +205 lines, single file)** — upstream is actively proving exactly our target problems; coordinate or differentiate variant choices before opening our PRs.
  2. **Bell primes PR #10495 is statement-only (37 lines, no proof)** — prime-infinitude remains unformalized upstream; a proof PR here would be high-value and non-duplicate.
  3. **External-proof linking pattern** (PRs #10475 Erdős #910, #10746 Erdős #943/Palomar, #9912 Erdős #1193) shows maintainers accept linked sorry-free proofs — our Neon swarm proofs can ride the same channel.
- Method: `gh api` read-only, 16 pages × 100; classifier `index_fc_open_prs.py` + spot-checks in `spot_*.json`; no pushes, no PRs opened; Python run with `python3 -I -B`, no `__pycache__`.
