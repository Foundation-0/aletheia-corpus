You ALREADY hardened `probe_erdos23_neighbors.py` (now 136 KB, `sha256:57a2a3248fde`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/`.

CRITICAL TIME BUDGET (`<= 10` tool calls):
1. Do NOT rewrite `probe_erdos23_neighbors.py` from scratch. Quickly verify it runs cleanly in 3-mode R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), has 0 bare `assert`s and 0 floats, and rejects tampered certificates (float/decimal JSON, bad hash, mismatched dims, perturbed diagonal/slack). Fix ONLY if a test fails.
2. Update `ERDOS23_WHY_PEEL_AND_NEIGHBORS.md` and `NEIGHBORS_SUMMARY.md` (`<= 22` lines) to incorporate all P1.1..P1.8 and P2.1..P2.3 findings from `BLINDED_AUDIT_K4_ASTRA.md` (root-probability normalization of cut multipliers, sum over 120 orderings vs pointwise negativity, Equality Classification proof for balanced `C_7`/`C_9` blow-ups when `D_2 = N^2/n^2 > 0` noting regularity alone admits bipartite graphs, `N = 0` separation, target-centered mean square vs variance, lens numbering/Ising normalization, EGS 1992 full text now verified via `PRIOR_ART_LOCK_K4_AND_GENERAL_K.md`, honest Lean-checked vs Python-refereed boundary).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/HARDENING_SUMMARY.md` (`<= 18` lines) with exact SHA-256s, tamper test results, 3-mode R4 parity status, and checklist of P1.1..P1.8 + P2.1..P2.3 resolved.

STYLE: ZERO em dashes (U+2014), ZERO en dashes (U+2013), ZERO `/home/` paths, ZERO model/vendor names.
