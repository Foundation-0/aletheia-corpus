# Engineering Task: Integrate Deterministic C11 Algebraic-DNA Pattern Matcher (`aletheia alg-sieve`) into `Foundation-0/aletheia`

## Scope & Build Contract
Pure ISO C11 systems engineering, deterministic computer-algebra fingerprinting, Python stdlib CLI integration, JSON schema, and automated unit tests inside a clean git worktree of `Foundation-0/aletheia` branched from `origin/main`.
Zero binaries committed to git. Zero external libraries beyond standard C11 (`libc`, `-lm`) and Python 3 stdlib.

## Step 1: Worktree Setup & Inspect Existing Repo Conventions
1. Create a clean disk worktree (NOT `/tmp`) from `origin/main` of `Foundation-0/aletheia`:
   ```bash
   git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine fetch origin main
   git -C [REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine worktree add -B feat/alg-sieve-deterministic-matcher [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve origin/main
   ```
2. Inspect the repo's exact CLI & test conventions in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/`:
   - `aletheia/cli.py`, `aletheia/__init__.py`, `pyproject.toml`, and 1-2 files in `tests/`.
3. Inspect our reference C11 implementation (already verified 29/29 self-test, zero warnings `-O3` + ASan/UBSan):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/hist_alg_sieve.c`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/ALGEBRAIC_OBJECTS_PURE_MATH.json`

## Step 2: Port & Upgrade C11 Engine to `aletheia/csrc/alg_sieve.c`
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/aletheia/csrc/alg_sieve.c` based on `hist_alg_sieve.c` with the following clean product-grade generalizations & Tier-3 deterministic upgrades:

1. **Domain-Neutral Schema Support (with Backward Compatibility):**
   - Accept BOTH generic keys (`"source_objects"` and `"target_objects"`) AND legacy keys (`"historical_objects"` and `"modern_objects"`) in input JSON, with optional metadata fields (`"domain"`, `"scholar_or_domain"`, `"century_ce"`, `"description"`).
   - Output JSON schema `"aletheia.alg_sieve_result.v1"` with deterministic SHA-256-reproducible formatting, full per-object fingerprints, pairwise exact-invariant matches, pooled & kind-stratified permutation p-values, and Holm-Bonferroni adjusted p-values (`--perms B`, `--seed S`, `--alpha A`).
   - Support CLI flags: `--input <path>`, `--json-out <path>`, `--perms <B>`, `--seed <S>`, `--alpha <A>`, `--self-test`, `--version`.

2. **Preserve ALL Proven Exact-Integer Tier-2 Invariants (`__int128` + 12-Prime DDF + Sturm + BM):**
   - `sym_matrix` (`dim <= 8`, symmetric integer entries): exact `__int128` Faddeev-LeVerrier characteristic polynomial, trace, determinant, Frobenius norm squared, exact symmetry validation (fail closed on asymmetric input!).
   - `poly` (`1 <= deg <= 12`, ascending integer `coeffs`, non-zero leading coeff): primitive squarefree part, 12-prime modular DDF Frobenius cycle types (`p = 3..41`), primitive-PRS Sturm real-root & multiplicity counts, Galois-group lower-bound tag (`C3`, `S3`, `C2`, `S4`, etc.).
   - `sequence` (`>= 4` integer terms): exact forward-difference vanishing order `Delta^k = 0` over `Z`, modular Berlekamp-Massey linear-recurrence lengths over 6 primes.

3. **Add Three Deterministic Tier-3 Exact-Integer Upgrades:**
   - **Upgrade A — Exact Discriminant Prime-Conductor & Square-Test (`poly` & matrix charpoly):**
     For degree `<= 4`, compute exact `__int128` discriminant `Delta` (and exact `Delta mod p` across primes `p in {2, 3, 5, ..., 97}` for all degrees), determine:
     - `disc_is_zero` (exact repeated root / cusp flag),
     - `disc_is_square` (exact integer square root test on `Delta > 0`, cleanly separating abelian `C3` from `S3` for cubics!),
     - `ramified_primes`: sorted list of primes `p <= 97` dividing the primitive discriminant (cleanly separating e.g. `p = 7` heptagon cubic from `p = 3` nonagon cubic and from `sin(1 deg)`!).
     Include `ramified_primes` overlap and `disc_is_square` agreement in the exact invariant similarity score!
   - **Upgrade B — Cusp / Repeated-Root Scale-Free Guard (`Delta == 0` Anti-Collapse):**
     When `deg(gcd(f, f')) >= 1`, compute the exact integer quotient `q = f / gcd(f, f')` and the repeated-factor degree profile `(deg_gcd, deg_squarefree_quot)` plus exact rational root-ratio sign / integer root multiplicity signature (when degree <= 4), preventing generic `Delta = 0` repeated-root polynomials from collapsing blindly into one equivalence class when their multiplicity/factorization profiles differ!
   - **Upgrade C — Mod-`p` Divided-Power / Lucas Carry Profile (`sequence`):**
     For integer sequences, compute for each prime `p in {2, 3, 5, 7}`:
     - `fp_diff_order[p]`: smallest `k` where `Delta^k(seq) == 0 mod p` (or `-1` if non-vanishing within sequence length),
     - `fp_period[p]`: minimal observed period of `seq mod p` (distinguishing monomial power sums `n^k mod p`, which are strictly `p`-periodic because `n^p == n mod p`, from binomial/divided-power sequences `C(n+d, d) mod p`, whose period is `p^r > p` via Lucas's theorem!).
     Include the `F_p` divided-power/period signature in sequence matching!

4. **Strict Zero-Warning & Sanitizer Verification:**
   Compile `alg_sieve.c` with BOTH:
   - `cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic alg_sieve.c -lm -o /tmp/alg_sieve_opt`
   - `cc -std=c11 -O0 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic alg_sieve.c -lm -o /tmp/alg_sieve_asan`
   Run `--self-test` (`>= 35` internal tests covering Tier-2 + all three Tier-3 upgrades!) AND run both binaries on `ALGEBRAIC_OBJECTS_PURE_MATH.json` (`--perms 10000 --seed 42`), verifying **byte-identical stdout & JSON SHA-256** between `-O3` and `-O0 + ASan/UBSan`! Remove `/tmp/alg_sieve_*` binaries afterward so ZERO binaries remain in the worktree!

## Step 3: Python Stdlib Wrapper, CLI Registration, Schema & Tests
1. **`aletheia/alg_sieve.py`** (pure Python stdlib, ZERO bare `assert`s — use explicit `if not cond: raise ValueError(...)` for R4 `-O` parity!):
   - Locates `aletheia/csrc/alg_sieve.c` via `pathlib.Path(__file__).resolve().parent / "csrc" / "alg_sieve.c"`.
   - Auto-compiles to a deterministic SHA-256-keyed cache path (`$XDG_CACHE_HOME/aletheia/bin/alg_sieve_<sha12>` or `~/.cache/aletheia/bin/...`, atomic temp-file + `os.replace` so concurrent callers never race!), respecting `CC` env var (default `cc`).
   - Validates input dict/JSON strictly (fail closed on missing keys, asymmetric `sym_matrix`, invalid `poly` leading zero, non-integer entries, degree > 12, dim > 8).
   - Public Python API: `compile_binary(force=False, asan=False) -> Path`, `self_test(asan=False) -> dict`, `run_sieve(data_or_path, perms=10000, seed=42, alpha=0.05, json_out=None) -> dict`, `main(argv=None) -> int`.
2. **`aletheia/cli.py`**:
   - Register `aletheia alg-sieve` subcommand (`--input`, `--json-out`, `--perms`, `--seed`, `--alpha`, `--self-test`, `--compile-only`, `--asan`).
   - Verify `pyproject.toml` includes `aletheia/csrc/*.c` as package data so editable/wheel installs always find `alg_sieve.c`!
3. **`schemas/alg_sieve_v1.schema.json`**:
   - Clean JSON Schema documenting `source_objects`/`target_objects` (plus `historical_objects`/`modern_objects` compatibility), `poly`, `sym_matrix`, `sequence`, and result output packet.
4. **`tests/test_alg_sieve.py`**:
   - Tests:
     - C11 `-O3` and `-O0 + ASan/UBSan` compilation + `--self-test` PASS (`>= 35` checks).
     - Byte-identical SHA-256 parity between `-O3` and ASan/UBSan on a bundled 10x10 pure-math fixture (including heptagon `C_7` vs `al-Kashi` separation, `C_3` vs `S_3`, `Delta=0` cusp guard, Walsh `H_4`, and Shen Kuo binomial vs monomial `F_p` period separation!).
     - End-to-end `python3 -m aletheia alg-sieve --self-test` and `--input ...` CLI tests.
     - Fail-closed adversarial tests (asymmetric matrix, leading-zero poly, malformed JSON).
     - 3-mode R4 parity check (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).
5. **`docs/ALG_SIEVE.md`**:
   - Clear, concise documentation of the C11 engine, exact algebraic invariants (Tier-2 + Tier-3), CLI usage, Python API, and Holm-Bonferroni null methodology.
   - Crisp, direct prose: ZERO internal project IDs (`LPI-*`, `SOP-*`, `Track S*`, `CS-*`), ZERO `/home/` host paths, ZERO private repo references!

## Step 4: Verify, Audit Hygiene, and Commit Locally
1. Run the existing `aletheia` test suite + new `tests/test_alg_sieve.py` (using `PYTHONPATH=. python3 -I -B -m unittest discover -s tests` or `pytest` — match repo convention) AND verify `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `test_alg_sieve.py`!
2. Run hygiene audit on all new/modified docs & source files:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py \
     [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/docs/ALG_SIEVE.md \
     [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/aletheia/alg_sieve.py \
     [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve/aletheia/csrc/alg_sieve.c
   ```
   Confirm `ok=True`!
3. Confirm `git status` shows ZERO compiled binaries, ZERO `__pycache__`, ZERO temp files.
4. Commit cleanly on branch `feat/alg-sieve-deterministic-matcher` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve` (do NOT push and do NOT remove the worktree — coordinator will review, push, and open the PR).

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi295_aletheia_alg_sieve/RECEIPT_LPI295_ALETHEIA_ALG_SIEVE.md` (`<=20` lines) with:
- Commit SHA + branch name in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_aletheia_alg_sieve`
- File paths + SHA-256 hashes of `alg_sieve.c`, `alg_sieve.py`, `test_alg_sieve.py`, `ALG_SIEVE.md`
- Self-test count, `-O3` vs ASan/UBSan byte-identical SHA-256, `unittest`/R4 parity pass counts, and `audit_hygiene.py` verdict.
