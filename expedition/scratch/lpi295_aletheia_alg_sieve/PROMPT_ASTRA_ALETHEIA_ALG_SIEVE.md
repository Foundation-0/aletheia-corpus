# LPI-295: Complete `aletheia alg-sieve` Integration + Tier-3 C11 Upgrades in `Foundation-0/aletheia`

## Context
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve` is a clean git worktree of `Foundation-0/aletheia` on branch `feat/alg-sieve-deterministic-matcher` (branched from `origin/main`).
We have ALREADY seeded `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/aletheia/csrc/alg_sieve.c` with our verified, zero-warning 47.2 KB ISO C11 core (`hist_alg_sieve.c`, `29/29` self-tests PASS, `-O3` & ASan/UBSan byte-identical).

Your job is to **incrementally upgrade** `alg_sieve.c` in place (do NOT rewrite from scratch — extend cleanly!), wire the Python wrapper, CLI subcommand, schema, tests, and docs, run all verifications + 3-mode R4 + hygiene audit, run the upgraded Tier-3 engine on the merged 36x14 manuscript dataset, and commit cleanly in `wt_aletheia_alg_sieve`.

## Step 1: Upgrade `aletheia/csrc/alg_sieve.c` (Incremental, Zero-Warning C11)
Keep ALL existing exact `__int128` Faddeev-LeVerrier, primitive squarefree part, 12-prime modular DDF Frobenius cycle types, primitive-PRS Sturm counts, forward-difference vanishing orders, 6-prime modular Berlekamp-Massey, xoshiro256** permutation null, and Holm-Bonferroni correction, AND add:

1. **Flexible CLI & Domain-Neutral Schema (Backward-Compatible):**
   - Accept BOTH positional `alg_sieve INPUT.json OUTPUT.json` AND flagged `--input <path> --json-out <path> --perms <B> --seed <S> --alpha <A> --self-test --version`.
   - Accept EITHER `"source_objects"` + `"target_objects"` OR legacy `"historical_objects"` + `"modern_objects"` in input JSON (and optional metadata keys `"domain"`, `"scholar_or_domain"`, `"century_ce"`, `"description"`, `"source_file"`, `"source_lines"`).
   - Output JSON `"schema": "aletheia.alg_sieve_result.v1"` with per-object fingerprints (including Tier-3 fields below) and pairwise matches (`source_id`, `target_id` — plus keep `historical`/`modern` or clean domain-neutral fields documented in schema).
   - Fail closed (non-zero exit + clear stderr) on malformed JSON, asymmetric `sym_matrix` (`M[i][j] != M[j][i]`), `dim < 1 || dim > 8`, `poly` leading coeff `0` or `deg < 1 || deg > 12`, or `sequence` length `< 4`.

2. **Tier-3 Upgrade A — Discriminant Prime-Conductor & Square Test (`poly` & matrix charpoly):**
   - Compute exact `__int128` polynomial discriminant `Delta` for `deg <= 4` (with safe overflow flag), recording `disc_is_zero`, `disc_is_square` (exact integer `isqrt` check on `Delta > 0`, cleanly separating abelian `C3` from `S3`!), and `ramified_primes`: sorted primes `p` in `{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}` where `gcd(f, f') mod p` has degree >= 1 or leading coeff vanishes mod `p` (i.e. modular discriminant vanishes mod `p`, working cleanly for ALL degrees `<= 12`!).
   - Incorporate `disc_is_square` and `ramified_primes` overlap into the exact similarity score so `p = 7` ramified cubics (`C_7` / al-Buzjani) cleanly separate from `p = 3` (`biruni_nonagon_cubic` / `kashi_trisection_c3_cubic`)!

3. **Tier-3 Upgrade B — Cusp / Repeated-Root Guard (`Delta == 0` Anti-Collapse):**
   - Whenever `deg(gcd(f, f')) >= 1`, record `deg_gcd`, `deg_sqfree_quot`, and whether `gcd(f, f')` splits linearly, PLUS for cubics with a rational double root `r_dbl` and rational simple root `r_sgl` (when `r_dbl != 0`), record the exact reduced rational root ratio `r_sgl / r_dbl` (numerator/denominator in lowest terms, or marked flag when `r_dbl == 0`), tagging generic affine-collapsed cusps clearly so distinct cusp geometries don't blindly conflate!

4. **Tier-3 Upgrade C — Mod-`p` Divided-Power / Lucas Carry Period Profile (`sequence`):**
   - For each prime `p in {2, 3, 5, 7}`:
     - `fp_diff_order[p]`: smallest `k >= 1` with `Delta^k(seq) == 0 mod p` (or `-1` if non-vanishing),
     - `fp_period[p]`: minimal verified period `T >= 1` (`seq[i + T] == seq[i] mod p` for all valid `i` with `T <= len / 2`, else `-1`).
   - Include this mod-`p` profile in sequence similarity scoring so strictly `p`-periodic monomial power sums (`n^k mod p`) separate cleanly from `p^r`-periodic divided-power / Shen Kuo binomial sequences (`C(n+d, d) mod p`)!

5. **Strict C11 Verification + Run Merged 36x14 Benchmark:**
   - Compile with BOTH:
     - `cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic aletheia/csrc/alg_sieve.c -lm -o /tmp/alg_sieve_opt`
     - `cc -std=c11 -O0 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic aletheia/csrc/alg_sieve.c -lm -o /tmp/alg_sieve_asan`
   - Run `--self-test` on BOTH (`>= 36` passing self-tests, zero ASan/UBSan diagnostics!).
   - Run BOTH on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALGEBRAIC_OBJECTS_PURE_MATH.json` (`--perms 10000 --seed 42`) and verify **byte-identical stdout & JSON SHA-256**!
   - Run `/tmp/alg_sieve_opt` on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/MERGED_ALGEBRAIC_OBJECTS.json` (`36 x 14 = 504` pairs) with `--perms 100000 --seed 42 --json-out [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi294_doors_deep_strike/MERGED_SIEVE_RESULTS_TIER3.json`!
   - Delete `/tmp/alg_sieve_opt` and `/tmp/alg_sieve_asan` (ZERO binaries left anywhere in worktree!).

## Step 2: Python Wrapper, CLI Subcommand, Schema, Tests & Docs
1. **`aletheia/alg_sieve.py`** (pure stdlib, ZERO bare `assert`s — use `if not ...: raise ValueError(...)` for R4 `-O` parity!):
   - Auto-compiles `aletheia/csrc/alg_sieve.c` to SHA-256-keyed cache (`$XDG_CACHE_HOME/aletheia/bin/alg_sieve_<sha12>` or `~/.cache/aletheia/bin/...`, atomic write via tmp + `os.replace`), respecting `CC` env var.
   - Strict Python-side input validator (fail closed on asymmetric matrix, invalid poly, short sequence, malformed types).
   - Clean public API: `compile_binary(force=False, asan=False)`, `self_test(asan=False)`, `run_sieve(data_or_path, perms=10000, seed=42, alpha=0.05, json_out=None)`, `main(argv=None)`.
2. **`aletheia/cli.py`** & **`pyproject.toml`**:
   - Register `aletheia alg-sieve` subcommand (`--input`, `--json-out`, `--perms`, `--seed`, `--alpha`, `--self-test`, `--compile-only`, `--asan`).
   - Check `pyproject.toml` so `aletheia/csrc/*.c` is included in package data!
3. **`schemas/alg_sieve_v1.schema.json`**: Clean JSON Schema for input & output packets.
4. **`tests/test_alg_sieve.py`**:
   - Tests `-O3` and ASan/UBSan builds + `--self-test` (`>= 36` checks), byte-identical SHA-256 parity on a bundled pure-math fixture (including `C_7` vs `biruni_nonagon` conductor separation, `C_3` vs `S_3`, `Delta=0` cusp guard, Walsh `H_4`, and Shen Kuo vs monomial `F_p` period separation!), CLI end-to-end tests, and fail-closed adversarial validation tests.
5. **`docs/ALG_SIEVE.md`**: Crisp technical documentation (zero internal IDs like `LPI-*`/`SOP-*`/`Track S*`, zero `/home/` paths, zero private repo names!).

## Step 3: Full Verification, Hygiene Audit & Local Commit
1. Run `PYTHONPATH=. python3 -I -B -m unittest tests/test_alg_sieve.py` AND 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`) AND run the existing `aletheia` test suite to confirm ZERO regressions!
2. Run hygiene audit:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py \
     [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/docs/ALG_SIEVE.md \
     [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/aletheia/alg_sieve.py \
     [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/aletheia/csrc/alg_sieve.c
   ```
   Confirm `ok=True`!
3. Confirm `git status` has ZERO compiled binaries and ZERO `__pycache__`, then commit cleanly on `feat/alg-sieve-deterministic-matcher` (do NOT push and do NOT delete the worktree).

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi295_aletheia_alg_sieve/RECEIPT_LPI295_ALETHEIA_ALG_SIEVE.md` (`<=20` lines) with:
- Commit SHA + branch in `wt_aletheia_alg_sieve`
- SHA-256s of `alg_sieve.c`, `alg_sieve.py`, `test_alg_sieve.py`, `ALG_SIEVE.md`, and `MERGED_SIEVE_RESULTS_TIER3.json`
- Self-test count, `-O3` vs ASan/UBSan parity SHA-256, unittest & 3-mode R4 results, `audit_hygiene.py` verdict, and summary of `MERGED_SIEVE_RESULTS_TIER3.json` (`36x14` at `B=100,000`: total pooled/stratified Holm hits & top new Savant-1.5 hits!).
