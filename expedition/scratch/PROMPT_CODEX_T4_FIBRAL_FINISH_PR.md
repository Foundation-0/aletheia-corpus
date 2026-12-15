You are completing and shipping an add-only exact-arithmetic physical-engineering PR on `aska-physical/fibral-rigidity` (`studies/non-affine-schur-relaxation/`, branch `feat/non-affine-schur-relaxation`) in existing working clone `/tmp/fibral_t4_schur`.

### Starting Point (Already Drafted in `/tmp/fibral_t4_schur`)
- `studies/non-affine-schur-relaxation/schur_relaxation.py` (14 KB) is already drafted and outputs JSON, currently returning `"all_checks_passed": false` on one or more subchecks.
- Inspect `/tmp/fibral_t4_schur/verify.py` (`homogenize_periodic_truss`) and `studies/non-affine-schur-relaxation/schur_relaxation.py` to diagnose and fix why `"all_checks_passed"` is `false` (verify all exact-$\mathbb{Q}$ math carefully — e.g. `C_A == C_B`, Sylvester inertia $0 \preceq C_{\mathrm{eff}} \preceq C_{\mathrm{affine}}$, explicit `FULL_RANK_SCHUR` / `COMPATIBLE_FLOPPY_MODE` / `INCOMPATIBLE_MECHANISM` classification, stiff/soft float64 cliff trap, and unimodular congruence $P \in GL(n_u, \mathbb{Z})$ invariance!).

### Deliverables Inside `/tmp/fibral_t4_schur/studies/non-affine-schur-relaxation/`
1. **`schur_relaxation.py`** (Pure stdlib `fractions.Fraction`, `int`, `math.gcd` — **ZERO floats in certification path**, **ZERO bare `assert`s**, **ZERO unseeded RNG**):
   - Must pass ALL 5 benchmark groups with `"all_checks_passed": true`:
     1. 2D cross-braced periodic cell (`FULL_RANK_SCHUR`, `C_A == C_B`, strict non-affine softening $C_{\mathrm{eff}} \prec C_{\mathrm{affine}}$).
     2. 2D Kagome / tri-bar periodic cell with bracing $k_d \in \{0, 1, 1/1000\}$: explicitly discloses `COMPATIBLE_FLOPPY_MODE` or `INCOMPATIBLE_MECHANISM` at $k_d = 0$ (never silent `pinv`/`lstsq`!) and `FULL_RANK_SCHUR` at $k_d > 0$.
     3. 3D periodic truss unit cell verifying `C_A == C_B` and $0 \preceq C_{\mathrm{eff}} \preceq C_{\mathrm{affine}}$.
     4. Near-singular stiff/soft contrast float64 cliff trap where float64 `lstsq`/Gauss loses rank or misreports relaxation error while exact-$\mathbb{Q}$ Python & ISO C11 agree bit-for-bit (for the diagnostic float64 comparison, keep it strictly isolated in a clearly labeled diagnostic helper outside the exact certification path, with deterministic inputs).
     5. Matched unimodular congruence null ($P \in GL(n_u, \mathbb{Z}), \det P = \pm 1$: $K_{uu}' = P^\top K_{uu} P, K_{ue}' = P^\top K_{ue}$ preserves $C_{\mathrm{eff}}$ identically over $\mathbb{Q}$).
   - Add a `--write-cert` flag (or write `SCHUR_RELAXATION_CERT.json` cleanly when invoked with `--out <path>`, and print exact canonical JSON to stdout by default).
2. **`schur_relaxation_oracle.c`** (Standalone ISO C11 exact integer/rational oracle using `__int128` or multi-word exact rational GCD arithmetic — **ZERO floating-point math**, compiles with ZERO warnings under BOTH `cc -std=c11 -O3 -Wall -Wextra -Werror` AND `cc -std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror`):
   - Produces the **EXACT byte-for-byte identical JSON** (`SCHUR_RELAXATION_CERT.json`) as `schur_relaxation.py` (same SHA-256 across all 5 runs: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, C11 `-O3`, C11 ASan/UBSan, with `0 B` stderr!).
3. **`test_schur_relaxation.py`** (Pure stdlib `unittest`, **ZERO bare `assert`s**, **ZERO unseeded RNG**):
   - Verifies 5-way exact byte parity (Python 3x `-I` + C11 `-O3` + C11 ASan/UBSan).
   - Verifies all 5 benchmark groups, exact `C_A == C_B`, exact Sylvester inertia $C_{\mathrm{affine}} - C_{\mathrm{eff}} \succeq 0$, explicit singularity disclosure, float64 cliff detection, and unimodular congruence invariance.
   - Includes a clean **semantic mutation suite** (`>=12` non-tautological mutations of `schur_relaxation.py`, proving `100%` mutant kill under `python3 -I -O -B`!).
4. **`SCHUR_RELAXATION_CERT.json`**, **`SHA256SUMS`** (verified via `sha256sum -c SHA256SUMS`), **`README.md`** (clean concise prose in Ahraz Arifuddin's voice — honest discrete spring-network scope, **ZERO internal IDs** like `T4`/`WEAVE-4M`/`EXP-`/`SOP-`/`LPI-`/`Track`, **ZERO AI/model/CLI names**, **ZERO `/home/` paths**), and `.github/workflows/non-affine-schur-relaxation.yml` (add-only CI running 3x `-I` Python + C11 `-O3` + ASan/UBSan + 5-way parity + `sha256sum -c SHA256SUMS`).

### Mandatory Verification Gates (ALL MUST PASS!)
1. 5-way exact byte parity: identical SHA-256 across `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, C11 `-O3`, C11 ASan/UBSan; `all_checks_passed: true`; `0 B` stderr.
2. `test_schur_relaxation.py` PASSES `100%` across `python3 -I -B`, `-I -O -B`, `-I -B -W error` (including `100%` mutant kill under `-O`).
3. `sha256sum -c SHA256SUMS` PASSES.
4. Remove compiled binaries and `__pycache__` before auditing/committing!
5. Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan /tmp/fibral_t4_schur/studies/non-affine-schur-relaxation/` and confirm `status=PASS`, `leak_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `pycache_count: 0`.
6. Check `git status` is strictly add-only (`studies/non-affine-schur-relaxation/` + `.github/workflows/non-affine-schur-relaxation.yml`), commit cleanly on branch `feat/non-affine-schur-relaxation`, `git push -q -u origin feat/non-affine-schur-relaxation`, and open PR on `aska-physical/fibral-rigidity` via `gh pr create` (clean prose, zero internal IDs/model names).
7. Write a compact receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/t4_fibral_schur_pr_receipt.txt` with PR URL, branch, commit SHA, 5-way SHA-256, test & mutant-kill counts, float64 cliff summary, and `audit-check` status.
