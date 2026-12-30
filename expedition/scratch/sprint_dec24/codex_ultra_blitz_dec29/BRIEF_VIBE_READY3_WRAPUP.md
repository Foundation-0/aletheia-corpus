# Wrap Up & Verify `READY-3` ($\mathbb{F}_4$ Hermitian Cuts & Sub-200 Non-Abelian qLDPC Shortlist)

The previous run ALREADY did almost all heavy computation in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve/`:
- `metacyclic_sub200_shortlist.json` (`52.5 KB`, `199` unique non-Abelian groups, `831,257` `(A,B)` candidates screened!) + `metacyclic_sieve_notes.md`
- `f4_hermitian_candidates.json` (`4.2 KB`) + `f4_sieve_results_n130_k16.jsonl` (`121 KB`) + `f4_sieve.py` (was mid-run on `3,490` cells when 40m clock hit).

Your job is strictly to finish cleanly in <= 12 minutes so our post-reset frontier strike (`ASTRA-2`) has exact, verified, zero-float target tables:
1. **Task A ($\mathbb{F}_4$ Hermitian Farkas Cuts):**
   - Inspect `f4_hermitian_candidates.json`, `f4_sieve_run.log`, and `f4_sieve_run2.log`. If `f4_sieve_run2` can complete in <= 3 minutes (or summarize all already-found strict `UB_old -> UB_new` candidates / tightest near-misses from `f4_sieve_results_n130_k16.jsonl` + `f4_hermitian_candidates.json`), run it or extract the verified candidate table.
   - Independently check every strict or near-miss candidate with exact `fractions.Fraction` / `int` arithmetic (zero floats, zero bare `assert`s) and record exact `(n, k, d_LB, d_UB_grassl, d_UB_f4_hermitian, dual_gap)`.
2. **Task B (Sub-200 Non-Abelian Bilayer qLDPC Shortlist):**
   - Inspect `metacyclic_sub200_shortlist.json` and `metacyclic_sieve_notes.md`. Extract the **Top 20 non-Abelian / metacyclic codes** with $n = 2|G| < 200$, $w = |A|+|B| \le 6$, $k \ge 12$, ranked by exact `(n, k, d_Z_ub/lb, d_X_ub/lb, 4-cycle count, commutator non-vanishing)` — explicitly verifying exact CSS orthogonality $H_X H_Z^T = 0 \pmod 2$ and exact $k$ over $\mathbb{F}_2$ for all Top-20 entries!
3. **Write `READY3_SIEVE_REPORT.md`:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/vibe_ready3_f4_hermitian_metacyclic_sieve/READY3_SIEVE_REPORT.md` with:
     - Executive summary of Task A (exact $\mathbb{F}_4$ Hermitian hits / honest obstruction if Grassl's table already absorbed simple 1-cut bounds, and exact higher-order cut recommendations for `ASTRA-2`).
     - Executive summary + full Top-20 table for Task B (`metacyclic_sub200_shortlist.json` verified `H_X H_Z^T = 0` & `k`, exact group presentations & generator sets `A, B` ready to feed directly into `ASTRA-2` for circuit-level $d_{\text{circ}}$ & non-Abelian hook-contraction search!).
     - SHA-256 manifest of `f4_hermitian_candidates.json`, `metacyclic_sub200_shortlist.json`, and 3-mode R4 check receipt.
