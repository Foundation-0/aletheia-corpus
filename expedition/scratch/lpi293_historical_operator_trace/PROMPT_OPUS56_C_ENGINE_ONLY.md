# Deterministic C11 Bitmask Pattern-Matching, DAG Lineage, and Permutation-Null Engine

Build a standalone, zero-dependency, 100% deterministic ISO C11 command-line tool (`hist_op_matcher.c`) that ingests a structured JSON catalog of tagged records (`historical_operators` and `modern_frontier_classes`), performs bitmask pattern matching, chronological DAG chain extraction, missing-tag gap analysis, and degree-preserving Monte Carlo permutation-null calibration, and verifies exact byte-for-byte reproducibility across compiler optimization levels (`-O3` vs `-O0 -fsanitize=address,undefined`).

## Scope & Paths
- Input catalog for verification run: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/HISTORICAL_OPERATOR_CATALOG_PURE_MATH.json`
- Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/`
- Deliverables:
  1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/hist_op_matcher.c`
  2. Compiled binaries `hist_op_matcher` (`-O3`) and `hist_op_matcher_san` (`-O0 -g -fsanitize=address,undefined`)
  3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/MATCHER_RESULTS_PURE_MATH.json`
  4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/RECEIPT_OPUS56_C_ENGINE.md` (strictly `<= 20` lines)
- Do NOT hardcode record IDs or tag names to one dataset: `./hist_op_matcher <any_catalog.json>` must work cleanly on any valid JSON matching this schema (up to 64 tags in `feature_vocabulary`, up to 1024 records in `historical_operators`, up to 256 records in `modern_frontier_classes`).

## Exact Specification for `hist_op_matcher.c`
1. **Self-Contained Strict JSON Parser (ISO C11, libc only):**
   - Parse `feature_vocabulary` (array of up to 64 tag strings, assigning bit `1ULL << idx` to tag `idx`), `historical_operators` (extracting `id`, `scholar`, `century_ce`, `source_repo`, `degree`, `arity_dim`, `features`, `symmetry_group`, `lean_or_r4_verified`, `unopened_higher_branch`), and `modern_frontier_classes` (extracting `id`, `degree`, `arity_dim`, `features`, `symmetry_group`).
   - Handle escaped strings, integers (including negative BCE centuries and `null`/missing numeric fields as `-1`), booleans, nested/extra fields skipped cleanly without buffer overflows, and fail fast with clear stderr diagnostics on malformed JSON.
2. **Deterministic Integer / Fixed-Point Scoring (Zero Platform or Optimization Drift):**
   - To guarantee bit-identical output between `-O3` (with FMA/vectorization) and `-O0 -fsanitize=address,undefined`, do ALL ranking comparisons and IDF weights with **exact 64-bit integer / fixed-point arithmetic** (for example, precompute per-tag IDF weights in deterministic integer micro-units `uint64_t idf_micro[64]` using a simple deterministic integer-rounded `llround(1000000.0 * log2((double)(N_total + 1) / (double)(df[t] + 1)))` computed once per tag, OR pure integer rational scaling, so sums over tag bitmasks are exact `uint64_t` integer additions with zero floating-point associativity drift!).
   - For every `(hist_i, target_j)` pair, compute:
     - `inter_mask = hist_i.mask & target_j.mask`, `overlap = popcount64(inter_mask)`
     - `union_mask = hist_i.mask | target_j.mask`, `union_cnt = popcount64(union_mask)`
     - `missing_mask = target_j.mask & ~hist_i.mask`, `gap_cnt = popcount64(missing_mask)`
     - `idf_overlap_micro = sum_{t in inter_mask} idf_micro[t]`
     - `jaccard_ppm = (union_cnt > 0) ? (overlap * 1000000ULL) / union_cnt : 0`
     - `contain_ppm = (hist_pop > 0) ? (overlap * 1000000ULL) / hist_pop : 0`
     - `degree_delta = (hist_i.degree >= 0 && target_j.degree >= 0) ? (target_j.degree - hist_i.degree) : 0`
     - `arity_delta = (hist_i.arity_dim >= 0 && target_j.arity_dim >= 0) ? (target_j.arity_dim - hist_i.arity_dim) : 0`
   - Derive an 8-bit **gap-transition classification bitmask** from the metadata delta + missing tag names (matching substrings in `feature_vocabulary` dynamically, not hardcoded indices!):
     - Bit 0 `DEGREE_UP`: `degree_delta > 0`
     - Bit 1 `DIM_UP`: `arity_delta > 0`
     - Bit 2 `CONE_LIFT`: missing tag matches `cone` or `sos`
     - Bit 3 `MODULAR_LIFT`: missing tag matches `modular` or `finite_difference`
     - Bit 4 `SECTOR_LIFT`: missing tag matches `sector`
     - Bit 5 `NONCOMM_LIFT`: missing tag matches `noncommutative` or `matrix`
     - Bit 6 `CAUSTIC_LIFT`: missing tag matches `caustic` or `discriminant` or `quartic`
     - Bit 7 `SPECTRAL_SERIES_LIFT`: missing tag matches `walsh` or `phase` or `series` or `contraction`
3. **Exact Degree-Preserving Permutation Null Calibration (`B = 10000` default, `--null-iters B`):**
   - Use a deterministic `splitmix64` PRNG seeded with `0xA1E7E1A293ULL`.
   - For each iteration `b = 0..B-1`, generate a degree-preserving null realization of the target-class tag sets (keeping every target class's exact tag popcount `k_j = popcount64(target_j.mask)` while sampling `k_j` distinct tags without replacement weighted by empirical tag frequency OR via bipartite edge-switching Markov chain on the `(record x tag)` incidence matrix so BOTH row degrees and column tag frequencies are preserved!). Document which exact null model you implement (bipartite degree-preserving edge-swap chain with fixed deterministic burn-in is gold standard — if used, make sure it preserves exact row AND column marginals and assert that invariant in `--self-test`!).
   - For each `(hist_i, target_j)` pair, count `ge_hits` where `null_idf_overlap_micro >= obs_idf_overlap_micro` (and also track `max_overlap` null if helpful).
   - Compute exact integer-represented empirical p-value numerator `p_num = ge_hits + 1`, denominator `p_den = B + 1`, and apply exact **Holm-Bonferroni step-down correction** across all `H * M` pairs (using exact 64-bit integer comparison `p_num * rank_mult` capped at `p_den`, with deterministic tie-breaking by `idf_overlap_micro desc`, `overlap desc`, `gap_cnt asc`, `hist_id asc`, `target_id asc`!).
4. **Four Structured Deterministic Outputs (Printed to stdout AND serialized to `--json-out <file>`):**
   - **(A) Longest Chronological Lineage Chains (Historical DAG):** Directed edges `u -> v` among `historical_operators` with `century_u < century_v` (strictly advancing century so the graph is guaranteed acyclic!), `popcount(u.mask & v.mask) >= 2`, and `popcount(v.mask & ~u.mask) >= 1`. Compute exact longest chains by DP in chronological order (with deterministic tie-breaking) and output top 10 longest chains!
   - **(B) Top 15 High-Overlap, Small-Gap Bridges ("Missed Forks"):** Pairs `(hist_i, target_j)` with `overlap >= 3` and `gap_cnt >= 1`, ranked by Holm-adjusted significance, then `idf_overlap_micro desc`, then `gap_cnt asc` (showing missing tags + transition flags + exact `p_num/p_den` and `p_holm`).
   - **(C) Top 10 Convergence Hubs:** Historical records matching `>= 3` distinct target classes at `overlap >= 3`, ranked by matched-target count desc, total IDF overlap desc, `id asc`.
   - **(D) Top 10 Orphaned Historical Records:** Historical records with `popcount(mask) >= 3` ranked by `(own_idf_micro - best_target_idf_overlap_micro) desc` (high internal structural mass, lowest match to existing modern targets).
5. **CLI Flags & Self-Test:**
   - `./hist_op_matcher <catalog.json> [--json-out <out.json>] [--null-iters 10000] [--seed 0xA1E7E1A293] [--self-test]`
   - `--self-test` must validate: popcount/bitmask algebra, JSON parser edge cases, exact row+column marginal preservation in the permutation null, synthetic orthogonal negative control (disjoint masks -> `p = 1.0`), synthetic planted exact-match positive control (`p = 1/(B+1)`), and deterministic tie-breaking.

## Build, Verification, and Receipt Steps
1. Compile BOTH binaries cleanly with zero warnings:
   - `gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -o hist_op_matcher hist_op_matcher.c -lm`
   - `gcc -std=c11 -O0 -g -Wall -Wextra -Werror -fsanitize=address,undefined -o hist_op_matcher_san hist_op_matcher.c -lm`
2. Run `./hist_op_matcher --self-test` AND `./hist_op_matcher_san --self-test` — both must exit `0` with zero sanitizer findings.
3. Run the catalog benchmark THREE times:
   - Run 1 (`-O3`): `./hist_op_matcher HISTORICAL_OPERATOR_CATALOG_PURE_MATH.json --json-out MATCHER_RESULTS_PURE_MATH.json > /tmp/run1_out.txt` (Wait: write temp outputs inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/` and remove temp files after hashing — do NOT clutter `/tmp`!)
   - Run 2 (`-O3`): repeat to `run2_out.txt` / `run2.json`
   - Run 3 (`-O0 + ASan/UBSan`): `./hist_op_matcher_san HISTORICAL_OPERATOR_CATALOG_PURE_MATH.json --json-out run3.json > run3_out.txt`
   - Verify exact byte-for-byte identical SHA-256 across all 3 runs for BOTH stdout AND JSON output! Delete temporary `run1..3` copies after recording their verified SHA-256.
4. Keep `hist_op_matcher.c` and `RECEIPT_OPUS56_C_ENGINE.md` free of em/en dashes (`—`, `–`), `/home/` paths, and internal tracking tags (`LPI-`, `SOP-`, `EXP-`).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/RECEIPT_OPUS56_C_ENGINE.md` (**strictly `<= 20` lines**) containing:
   - Build flags + warning count (0) + ASan/UBSan status (0 errors) + `--self-test` PASS
   - Exact `-O3` vs `-O0+ASan/UBSan` byte-identical SHA-256 for stdout and `MATCHER_RESULTS_PURE_MATH.json` + wall time in ms
   - Summary counts: historical records, target classes, Holm-significant pairs (`p_holm <= 0.05`), longest chronological chain length + endpoints
   - Top 5 Missed-Fork bridges (1 concise line each: `hist_id -> target_id`, overlap/gap, `p_holm`, missing tags)
   - Top Convergence Hub + Top Orphaned Record
   - SHA-256 of `hist_op_matcher.c` and `MATCHER_RESULTS_PURE_MATH.json`.
