# Pure ISO C11 Systems Task: Build `aletheia/csrc/alg_sieve.c` (Deterministic Exact-Integer Invariant Sieve)

## Scope
Pure ISO C11 computer-algebra & systems engineering ONLY.
Do NOT read unrelated repository files (`README.md`, `AGENTS.md`, `aletheia/*.py`, `docs/`, `tests/`). Read ONLY the single reference C11 source file below, upgrade it cleanly, write ONE C11 file, compile and verify it under `-O3` and ASan/UBSan, remove temporary test binaries, and write a compact receipt.

## Input Reference (Read ONLY This File + Test Fixture)
1. Reference C11 source:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/hist_alg_sieve.c`
2. Validation JSON fixture (for `-O3` vs ASan/UBSan parity check only):
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALGEBRAIC_OBJECTS_PURE_MATH.json`

## Target Output File
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/aletheia/csrc/alg_sieve.c`

## Exact Upgrades Over `hist_alg_sieve.c`
Keep ALL existing exact `__int128` Faddeev-LeVerrier, primitive squarefree part, 12-prime modular DDF Frobenius cycle types, primitive-PRS Sturm root/cusp counts, forward-difference vanishing orders, 6-prime modular Berlekamp-Massey recurrence lengths, xoshiro256** deterministic permutation null, and Holm-Bonferroni correction, AND add these four focused upgrades:

1. **Domain-Neutral JSON Input/Output (Backward-Compatible):**
   - Accept EITHER `"source_objects"` + `"target_objects"` OR legacy `"historical_objects"` + `"modern_objects"` in the input JSON (accept optional `"domain"` / `"scholar_or_domain"` / `"century_ce"` / `"description"` metadata).
   - Emit JSON schema `"aletheia.alg_sieve_result.v1"` (using `"source_id"` and `"target_id"` plus `"kind"`, `"score"`, `"p_pooled"`, `"p_holm_pooled"`, `"p_stratified"`, `"p_holm_stratified"`, and full per-object fingerprints).
   - CLI flags: `--input <path>`, `--json-out <path>`, `--perms <B>` (default 10000), `--seed <S>` (default 42), `--alpha <A>` (default 0.05), `--self-test`, `--version`.
   - Fail closed (non-zero exit code + clear stderr message) on malformed JSON, asymmetric `sym_matrix` (`M[i][j] != M[j][i]`), `dim < 1 || dim > 8`, `poly` leading coeff `0` or `deg < 1 || deg > 12`, or `sequence` length `< 4`.

2. **Tier-3 Upgrade A — Exact Discriminant Prime-Conductor & Square Test (`poly` & matrix charpoly):**
   - For degree `<= 4`, compute exact `__int128` polynomial discriminant `Delta` (closed-form exact formulas for deg 2, 3, 4; check overflow safely), record `disc_is_zero`, `disc_is_square` (exact integer `isqrt` check on `Delta > 0`, cleanly distinguishing cyclic `C3` from `S3` cubics!), and `ramified_primes`: sorted primes `p` in `{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}` where `Delta mod p == 0` (computed via modular Sylvester resultant mod `p` for ALL degrees `<= 12`, so it works cleanly for every degree!).
   - Include exact `disc_is_square` agreement and `ramified_primes` Jaccard overlap in the polynomial/matrix exact-invariant similarity score (so `p = 7` ramified cubics separate cleanly from `p = 3` and other ramified primes!).

3. **Tier-3 Upgrade B — Repeated-Root / Cusp Multiplicity Guard (`Delta == 0` Anti-Collapse):**
   - Whenever `deg(gcd(f, f')) >= 1`, record exact `(deg_gcd, deg_sqfree_quot)` AND the DDF/Sturm signature of the primitive squarefree quotient `f / gcd(f, f')` AND whether `gcd(f, f')` splits linearly over `Q` vs stays irreducible, so structurally distinct `Delta == 0` polynomials cannot collapse blindly into one bucket!

4. **Tier-3 Upgrade C — Mod-`p` Divided-Power / Lucas Carry Period Profile (`sequence`):**
   - For integer sequences, for each prime `p in {2, 3, 5, 7}`, compute:
     - `fp_diff_order[p]`: smallest `k >= 1` such that `Delta^k(seq) == 0 mod p` across all available differences (or `-1` if non-vanishing),
     - `fp_period[p]`: minimal verified period `T >= 1` (`seq[i + T] == seq[i] mod p` for all valid `i`, with at least one full repeat `T <= len / 2`, else `-1`).
   - This strictly separates monomial power sums (`n^k mod p`, always strictly `p`-periodic because `n^p == n mod p`) from binomial/divided-power sequences (`C(n+d, d) mod p`, period `p^r > p`!). Include this profile in sequence similarity scoring.

## Verification Checklist (Mandatory)
1. Compile with BOTH:
   - `cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/aletheia/csrc/alg_sieve.c -lm -o /tmp/alg_sieve_opt`
   - `cc -std=c11 -O0 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/aletheia/csrc/alg_sieve.c -lm -o /tmp/alg_sieve_asan`
   Confirm ZERO compiler warnings and exit code `0` for both!
2. Run BOTH `/tmp/alg_sieve_opt --self-test` and `/tmp/alg_sieve_asan --self-test`:
   Confirm `>= 35` built-in self-tests PASS (covering all Tier-2 tests PLUS Tier-3 Upgrades A, B, C, domain-neutral schema, and fail-closed checks on asymmetric matrix / leading-zero poly!) with ZERO ASan/UBSan errors.
3. Run BOTH binaries on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALGEBRAIC_OBJECTS_PURE_MATH.json` (`--perms 10000 --seed 42 --json-out ...`), verify **byte-identical stdout SHA-256 and JSON SHA-256** between `-O3` and `-O0 + ASan/UBSan`!
4. Delete `/tmp/alg_sieve_opt`, `/tmp/alg_sieve_asan`, and any temporary JSONs under `/tmp/` when done (ZERO binaries in worktree!).
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi295_aletheia_alg_sieve/RECEIPT_C11_ALG_SIEVE.md` (`<=16` lines) with SHA-256 of `alg_sieve.c`, self-test count, `-O3` vs ASan/UBSan stdout & JSON SHA-256, and pooled/stratified Holm hit counts on the 22x14 fixture.
