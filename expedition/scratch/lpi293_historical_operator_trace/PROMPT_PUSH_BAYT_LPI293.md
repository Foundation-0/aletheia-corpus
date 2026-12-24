# Package & Open PR for Historical Operator C11 Trace + Six Unopened Doors on `Foundation-0/bayt-al-hikma`

Package the complete verified historical-operator C11 pattern-matching suite (`hist_op_matcher.c` + `hist_alg_sieve.c` + catalogs + results) and exact-rational 6-door study (`verify_unopened_historical_doors.py` + `ASTRA_UNOPENED_DOORS_STUDY.md`) onto a clean PR in `Foundation-0/bayt-al-hikma` under `studies/historical-operator-c-trace/`.

## Strict Public-Repo Hygiene Rules
- **ZERO** mention of any private repository name anywhere in any file, commit message, PR body, or tracker comment!
- **ZERO** internal tracking IDs (`LPI-`, `SOP-`, `EXP-`, `CS-`, `Track S`, `AUDIT-`, `SGQ4` if flagged — NOTE: check with `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py`, NOT the scrubbed corpus copy! Note `audit_hygiene.py` flags `LPI-`, `SOP-`, `SGQ4`, `/home/`, em/en dashes `—`, `–`, and private repo names! Clean any schema strings like `"lpi293.*"` inside JSON files to `"hist_trace.*"` and replace `"sgq4_p537"` in public copies ONLY if `audit_hygiene.py` flags it — wait: if you modify `HISTORICAL_OPERATOR_CATALOG.json` or `ALGEBRAIC_OBJECTS_PURE_MATH.json`, re-run `./hist_op_matcher` and `./hist_alg_sieve` on the public copies to confirm identical mathematical results and zero warnings!).
- **ZERO** compiled binaries checked into git (commit `.c` source files, `.py` verifier, `.json` inputs/results, `.md` docs — do NOT commit ELF binaries `hist_op_matcher`, `hist_alg_sieve`, `*_san`!).
- **ZERO** `/tmp` clutter, **ZERO** `__pycache__`, use a clean disk worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_bayt_lpi293`.
- Write clean, direct technical prose (no AI stock filler, no em/en dashes, natural British/direct phrasing).

## Exact Steps
1. Fetch `origin/main` in `[REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma` and create worktree:
   ```bash
   git -C [REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma fetch origin main
   git -C [REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma worktree add -b feat/historical-operator-c-trace [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_bayt_lpi293 origin/main
   ```
2. Inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_bayt_lpi293`, create `studies/historical-operator-c-trace/` and copy from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/`:
   - `hist_op_matcher.c`
   - `hist_alg_sieve.c`
   - `HISTORICAL_OPERATOR_CATALOG.json`
   - `ALGEBRAIC_OBJECTS_PURE_MATH.json`
   - `verify_unopened_historical_doors.py`
   - `ASTRA_UNOPENED_DOORS_STUDY.md` -> `UNOPENED_DOORS_STUDY.md`
3. Clean any internal schema prefixes (`"lpi293."` -> `"hist_trace."`, `"sgq4_p537"` -> `"spectral_grad_quartic"` if flagged by `audit_hygiene.py`, and remove any `LPI-`/`SOP-` tags in JSON/markdown/C comments) so `audit_hygiene.py` passes with `ok=True` and ZERO findings across EVERY file in `studies/historical-operator-c-trace/`! (Do NOT touch the math in `verify_unopened_historical_doors.py` or `hist_op_matcher.c` or `hist_alg_sieve.c`!).
4. Compile and verify BOTH C11 engines inside the worktree (using temp build dir `build_tmp/` inside scratch, NEVER committing binaries, and deleting `build_tmp/` before `git add`!):
   - `gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -o build_tmp/hist_op_matcher studies/historical-operator-c-trace/hist_op_matcher.c -lm`
   - `gcc -std=c11 -O3 -Wall -Wextra -Werror -pedantic -o build_tmp/hist_alg_sieve studies/historical-operator-c-trace/hist_alg_sieve.c`
   - Run `--self-test` on BOTH (exit 0!), and run both on the packaged JSONs (`build_tmp/hist_op_matcher studies/historical-operator-c-trace/HISTORICAL_OPERATOR_CATALOG.json --null-iters 10000` and `build_tmp/hist_alg_sieve studies/historical-operator-c-trace/ALGEBRAIC_OBJECTS_PURE_MATH.json`) to confirm clean execution and record exact SHA-256 hashes. Delete `build_tmp/`.
5. Run 3-mode R4 (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `studies/historical-operator-c-trace/verify_unopened_historical_doors.py` — confirm rc=0, empty stderr, bit-identical stdout (`10,390` checks, `19` tamper reasons), zero `__pycache__`.
6. Write a crisp `studies/historical-operator-c-trace/README.md` (~60-80 lines, no em/en dashes, no internal IDs, no host paths) summarizing:
   - The two-tier deterministic C11 pattern-matching architecture (`hist_op_matcher.c` 24-tag bitmask + chronological DAG + bipartite edge-swap null showing `0` Holm-significant pairs at `B = 100,000` / `1,000,000`, proving coarse tags are a candidate sieve only; vs `hist_alg_sieve.c` exact-integer Faddeev-LeVerrier + 12-prime modular distinct-degree Frobenius cycle types + primitive-PRS Sturm + Berlekamp-Massey + finite-difference engine breaking Holm-Bonferroni significance with `17/308` pooled / `7/308` kind-stratified significant matches including `al-Buzjani = C_7`, `Nasir al-Din al-Tusi H_4 = 4D 2+2 Gram`, `Khayyam / al-Kashi cusp = 3D Gram envelope`, and cleanly rejecting `al-Kashi C_3` vs `C_7` as distinct fields!).
   - The Six Unopened Historical Doors table (`10,390` exact-Q/F_p checks, `19` tamper reasons, 4 `OPENED_EXACT_THEOREM` + 2 `PARTIAL_WITH_EXACT_OBSTRUCTION` including explicit `LAW5_REJECTED_DISANALOGY` for Tusi planar symmetrization vs isotropic $H_a$ damping):
     - Door 1: 4D trace-one simplex weighted-SOS identity $\frac{1}{256} - ABCD = \frac{(U-V)^2}{4}(m^2+UV) + \frac{(A-B)^2}{4}V^2 + AB\frac{(C-D)^2}{4}$ + `3+1` vs `2+2` collision separation.
     - Door 2: al-Farisi rainbow fold (`C2, S3, S6`), Ibn al-Haytham mirror quartic (`S4`), and point-charge caustic (`S6, S4, S6`) Galois separation.
     - Door 3: Madhava-Nilakantha rational end-correction lifted to symmetric PSD matrix resolvents $C_j = 2B \sum (-T)^\ell$, exact spectral norm $\rho^{N+j}/((1+\rho)(2+\rho)^j)$, and damped crossover $\lambda_{\max}(H)-1 < a(1-\bar h)$.
     - Door 4: Shen Kuo stacked binomial sums vs monomial power sums mod $p$ ($p=3,5,7,11$: first lost monomial $t^p-t$, binomial reading the next base-$p$ digit).
     - Door 5: al-Kashi independent gap stability (`[4,12,22,54,64]` bit-loss schedule) vs honest disanalogy on Tusi couple symmetrization vs $H_a$.
     - Door 6: Wasan cyclic inradius theorem relaxed to parallelograms, rhombi, kites, trapezoids, and scalene quadrilaterals (`0, 0, -1/3, 8/5, -2, 3/2`) + proof that al-Kindi's Gromov 4-point defect does not determine the inradius defect.
   - Exact build and reproduction commands (`gcc -std=c11 -O3 ...`, `python3 -I -B ...`).
7. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_blog_writeups/audit_hygiene.py` on EVERY file inside `studies/historical-operator-c-trace/` — fix any finding until `ok=True` with ZERO findings across all files!
8. Commit cleanly (`git add studies/historical-operator-c-trace && git commit ...`) and push branch `feat/historical-operator-c-trace` to `origin`.
9. Open a PR on `Foundation-0/bayt-al-hikma` (`gh pr create --repo Foundation-0/bayt-al-hikma --base main --head feat/historical-operator-c-trace ...`) with a clean, factual summary (no internal IDs, no dashes, no private repo mentions). Check if there is an open Breakthrough Tracker issue on `Foundation-0/bayt-al-hikma` (`gh issue list --repo Foundation-0/bayt-al-hikma --state open --limit 10`); if one exists, post a concise factual update comment there too!
10. Remove the worktree cleanly: `git -C [REDACTED_SECRET:unix_home_path]/Projects/bayt-al-hikma worktree remove [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_bayt_lpi293`.
11. Write a `<= 18` line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi293_historical_operator_trace/RECEIPT_PUSH_BAYT_LPI293.md` with PR URL, commit SHA, tracker comment URL (if any), both C `--self-test` PASSes, 3-mode R4 SHA-256, `audit_hygiene.py ok=True` for all files, and worktree removal confirmed.
