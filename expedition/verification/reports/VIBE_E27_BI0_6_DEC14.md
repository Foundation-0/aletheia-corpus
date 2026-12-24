# Blinded Adversarial RO Audit Report — `Foundation-0/bi0#6` (`VIBE-E27`)

- **Target PR:** [`Foundation-0/bi0#6`](https://github.com/Foundation-0/bi0/pull/6) (`feat/order1-periodic-trace-schmitt` -> `main@b6b2cffe2d75292dc0fd6c5dfc785557b316418b`, strictly add-only `14` files: `.github/workflows/order1-schmitt-ci.yml` + `13` files under `studies/order1-periodic-trace-schmitt/`)
- **Audited PR Commit:** `97f14abf35759e3f0eadcde29260c62b6047d11c` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `14` added files, `+8,044/-0`, strictly add-only, `WEIGHTS=0`; all `14/14` exported files git-blob-SHA verified against GitHub PR files API)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell/write calls, 100% blinded `8,047 B` prompt mechanically verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `66.9s` [`03:06:40.783Z`–`03:07:47.689Z`], `steps=5`, `307,374` input / `180,224` cached / `6,147` output tokens, `cost_usd=0.0`, `23` unique `file_system.read_file` calls inspecting all `15/15` snapshot files)
- **Snapshot Lifecycle:** Exported exact `97f14abf35759e3f0eadcde29260c62b6047d11c` PR tree (`14/14`) + `PR_6_BODY.md` (`15` files / `328,229 B` total) into `$HOME/.cache/aletheia-snaps/bi0_6_audit/` (`chmod -R a-w`); post-verdict unlocked (`chmod -R u+w`), purged (`rm -rf`), and empty parent `$HOME/.cache/aletheia-snaps/` removed via `rmdir` (verified absent).
- **Live GitHub CI (`gh pr checks 6 --repo Foundation-0/bi0`):** **5/5 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) —
  - `Order-1 Schmitt-PAC and factorial sieve certificates / verify` (`pull_request` run `49202108571`, `1m37s`; `push` run `49202064158`, `1m28s`): SHA-256-pinned Lean `4.36.0` (`2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`), `Built Order1Schmitt (2.1s)`, `THEOREMS=83 AXIOMS=[]`, `leanchecker --fresh Order1Schmitt` (`RC=0`), `35/35` mutants killed across all 3 `-I` modes, `12/12` `SHA256SUMS` `OK`, `PASS all six stages`.
  - `CodeQL / Analyze (c-cpp)` (run `49202104867`, `52s`), `CodeQL / Analyze (python)` (`37s`), `CodeQL` check (`1s`).

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS`** (**`0` blockers**, **`0` majors**, **`0` minors**, **`2` info**; merge-safe as-is).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS`** (`0` blockers, `0` majors, `0` minors, `1` info; all `15/15` snapshot files inspected via `23` `file_system.read_file` calls, `0` bash/write calls).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU)

Executed on an isolated temporary writable copy prior to `chmod -R a-w` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `LC_ALL=C.UTF-8`, `<200 MiB` RAM; temporary copy removed immediately on exit). Local `MemAvailable` was `734 MiB` (`< 2,048 MiB`), so local `lake build` was skipped per Host Guard while Lean `4.36.0` compilation, `#print axioms`, and `leanchecker --fresh` replay were verified directly from live CI run `49202108571` alongside full local static & signature inspection:

- **`SHA256SUMS` & Canonical Certificate:**
  - `sha256sum --check SHA256SUMS`: `RC=0`, `12/12` entries `OK` (100% coverage of all study files other than `SHA256SUMS` itself).
  - `certificate.json` (`2,766 B`, `105 L`, `8` witness tables: `schmitt_chatter` `30`, `schmitt_equivalence` `8`, `schmitt_periodic` `16`, `unipotent_diffs` `5`, `unipotent_lifts` `8`, `lagrange_moments` `4`, `presburger_census` `4`, `factorial_sieve` `10`): exact SHA-256 = `490669dec57f09b597982d3db8a0082de9e1fc3461bde8344fbb58251a8a7435`.
- **3-Mode R4 Python Parity (`python/verify_order1_schmitt.py`, `925 L`):**
  - `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` all exited `RC=0` with `0 B` stderr and produced output byte-identical to `certificate.json` (`sha256=490669dec57f09b597982d3db8a0082de9e1fc3461bde8344fbb58251a8a7435`).
- **Strict ISO C11 Parity (`src/order1_schmitt_cert.c`, `1,280 L`):**
  - `gcc -O3 -std=c11 -Wall -Wextra -Werror -pedantic`: `0` warnings, `RC=0`, byte-identical to `certificate.json`.
  - `gcc -O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie -std=c11 -Wall -Wextra -Werror -pedantic`: `0` warnings, `0` ASan/UBSan traps, `RC=0`, byte-identical to `certificate.json`.
  - Static check: `int64_t` only with four-quadrant UB-free `checked_add`/`checked_sub`/`checked_mul` overflow guards; `0` `float`/`double`/`__int128`/`__uint128_t`; `0` heap allocations (`malloc`/`calloc`/`realloc`/`free`). Largest certificate value is `19! = 121,645,100,408,832,000 < INT64_MAX = 9,223,372,036,854,775,807` (`~75.8x` headroom).
- **Mutation Suite (`python/test_mutations.py`, `272 L`):**
  - Executed under all `3` isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), each testing all `35` single-site mutations across all `3` internal modes (`base`, `optimized`, `warnings`): `RC=0`, `all_killed=true`, `mutants_total=35`, `killed_by_mode={"base": 35, "optimized": 35, "warnings": 35}`, `survivors=[]`, byte-identical JSON across all `3` invocations.
  - AST audit confirmed `35` unique mutation names, `35` unique single-site targets (`count == 1`), `0` no-ops, and `0` `SyntaxError`s across all `35` mutated source trees (every mutant is a genuine semantic change).
- **Python AST & Lean Static Audit:**
  - Across both Python files (`verify_order1_schmitt.py`, `test_mutations.py`): `0` `ast.Assert`, `0` `ast.Div` (`/`), `0` `ast.Pow` (`**`), `0` float/complex constants, `0` `float`/`complex`/`math` references.
  - `lean/Order1Schmitt.lean` (`5,086 L`): explicit `import Init` (`L1`), `83` public `theorem` declarations + `210` `private theorem` declarations (`293` total), exact `83/83` set **and declaration-order** match with `lean/VerifyAxioms.lean` (`85 L`), `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`extern`/`partial`/`macro`, `0` `decide` occurrences. All backticked Lean identifiers in `README.md` and `PR_6_BODY.md` resolve to declarations in `Order1Schmitt.lean` (`0` missing).
- **Clean-Room Attribution & Release Hygiene (`15/15` Snapshot Files):**
  - `0` `VictorTaelin` / `polyregular-lean` / `Taelin` / `license: null` copied code; only `2` mentions of `polyregular` (`README.md:5`, `PR_6_BODY.md:9`), both explicit negative scope disclaimers separating decidable order-1 hysteresis guards from undecidable general order-2 polyregular equivalence.
  - `0` internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG-*`, `VIBE-*`, `#45xx`/`#7xxx`), `0` host paths (`/home/`, `/Users/`, `/mnt/`, `/root/`, username), `0` credentials/secrets, `0` AI-vendor/model/CLI/swarm names, `0` `WC_PRIV`/`HOLD_PRIVATE_TOS`, `0` `TODO`/`FIXME`/`XXX`/`HACK`, `WEIGHTS=0`, `0` `__pycache__`/`.pyc`, `0` CRLF/NUL bytes.

---

## 3. Pillar-by-Pillar Audit & Findings

### Pillar (a): Mathematical Rigor & Non-Vacuity of All `83` Public Lean `4.36.0` Theorems — **PASS**

- **Order-1 Trace View & Schmitt-PAC Automata (`L1052–L2496`, 38 public theorems):** `Order1View` (`len`, `live`, `label`, `less`, no predecessor relation) uniquely determines streams (`order1View_ext`) and lifts to identical outputs and switch counts (`schmitt_order1_view_equiv`). `ValidParams` (`thetaLow < thetaHigh ∧ 1 ≤ dwell`) is cleanly satisfiable; dwell separation (`t1 + dwell ≤ t2`, `schmitt_dwell_safety`), potential-derived chatter upper bound (`traceSwitches p w ≤ natDiv (w.length + p.dwell - 1) p.dwell`, `schmitt_chatter_bound`), and tight witness equality (`schmitt_chatter_tight`) are exact and non-vacuous. The state-minimisation dichotomy (`schmitt_stateless_collapse` when `thetaHigh = thetaLow + 1 ∧ dwell = 1` vs `schmitt_myhill_nerode_minimal` under exact complement `thetaLow + 1 < thetaHigh ∨ 2 ≤ dwell`) covers all `2 * dwell` reachable states with zero gap. Decidable equivalence (`schmitt_equiv_iff_params_eq`, `schmitt_order1_equiv_iff_witnesses`, `schmitt_order1_equiv_decidable`) is backed by constructive `findSeparator` (`≤ natMin p1.dwell p2.dwell + 1`) inside `canonicalWitnesses` (`6` words, `≤ max(d1, d2) + 1`).
- **Forward Differences, Unipotent-Corner Truncation & Hensel Lift (`L2815–L3472`, 17 public theorems):** `fwdDiffIter_binomial`, `fwdDiffIter_fallPow_vanish`, `fwdDiffIter_pow_vanish`, `fwdDiffIter_pow_self`, `fwdDiffIter_poly_vanish`, `newton_gregory_expansion`, and `unipotent_corner_truncation` are proved over constructive `Int.subNatNat` ring arithmetic with zero axioms. `unipotent_lift_idempotent_amp` proves the exact integer identity `u_h(x) * (1 - u_h(x)) = (x * (1 - x))^h * (geomSum (1 - x^h) h * (geomSum x h)^h)` and modular lifting `unipotent_lift_mod_idempotent`.
- **Cleared-Denominator Lagrange Interpolation & Rank Moments (`L3565–L3955`, 9 public theorems):** `lagrange_cleared_indicator`, `lagrange_factorial_interpolation`, `polyTraceSum_eq_moment_linear`, `rankMoment_recovers_trace_bit`, and `schmitt_trace_eq_iff_moments` recover Boolean trace bits from integer rank moments with zero rational division.
- **Presburger-Census Gauge & Periodic Switch Transfer (`L4039–L4183`, 9 public theorems):** `PresburgerAlike` equivalence (`refl`/`symm`/`trans`), congruences (`add`, `mul_const`, `coarsen`), key bijection (`presburgerAlike_iff_key_eq`, valid even at `mod = 0` since `natMod a 0 = a`), and `schmitt_periodic_presburger_switches` are exact and non-vacuous.
- **Constructive GCD/LCM, Bezout & Nair Factorial Sieve (`L4320–L5059`, 10 public theorems):** Fuel-bounded structural recursion yields `[]`-axiom `natGcd_dvd_both`, `natGcd_bezout`, `natLcm_universal`, `central_binom_scaled_lower` (`4^e ≤ (2e + 1) * C(2e, e)`), `factorial_sieve_lower_bound` (`4^e * (e!)^2 ≤ (2e + 1)!`), `nair_beta_cleared_identity`, `nair_lcm_divisible_by_central`, `nair_lcm_ge_four_pow`, `lcmRange_half_eq_full`, and constructive separating modulus `factorial_sieve_separating_modulus`.

### Pillar (b): Triple-Oracle Parity & `35/35` Mutation Suite — **PASS**

- Hand-verified concrete witnesses match Lean definitions, Python, C11, and `certificate.json` verbatim:
  - Lagrange moments (`p = (-1, 2, 1)`, stream `[0, 3, 1, -2, 2]`): trace `[F, T, T, F, T]`, active indices `{1, 2, 4}`, moments `(3, 7, 21, 73)`, bitmask `2 + 4 + 16 = 22` -> row `[5,3,3,7,21,73,22,1]`.
  - Hensel lift (`x = 2, h = 3`): `u_3(2) = 1 - (1 - 8)^3 = 344`, `u(1 - u) = -117,992`, `(x(1 - x))^3 = -8`, `geomSum(-7, 3) * geomSum(2, 3)^3 = 43 * 343 = 14,749`, `-8 * 14,749 = -117,992` -> row `[2,3,344,-117992,-8,14749]`.
  - Nair sieve (`e = 9`): `4^9 = 262,144`, `19 * C(18, 9) = 923,780`, `lcm(10..19) = 232,792,560 = 252 * 923,780`, `4^9 * (9!)^2 = 34,519,618,525,593,600 ≤ 19! = 121,645,100,408,832,000` -> row `[9,262144,923780,232792560,252,34519618525593600,121645100408832000,10]`.
- All `35/35` single-site source mutants in `test_mutations.py` target real semantic logic (thresholds, cooldowns, separator cases, Horner sign, alternating signs, Lagrange mask/sign, Presburger cap/key, Euclidean mod/Bezout/lcm, Nair beta sign, sieve lower bound) and are killed across all three `-I` modes.

### Pillar (c): Clean-Room Attribution, Prose & Workflow Security — **PASS**

- `README.md` and `PR_6_BODY.md` accurately state scope boundaries (order-1 finite-state hysteresis guards vs undecidable general order-2 polyregular functions; finite integer grids vs universal Lean proofs) and credit classical foundations (Myhill-Nerode, Newton-Gregory, Hensel, Lagrange, Bezout, Nair 1982).
- `.github/workflows/order1-schmitt-ci.yml` uses least-privilege `permissions: contents: read`, `persist-credentials: false`, path-scoped triggers, `timeout-minutes: 25`, and SHA-256 verification before extracting Lean `4.36.0`. `check.sh` uses `set -euo pipefail`, `mktemp -d` with `EXIT`/`HUP`/`INT`/`TERM` traps, `flock`, and fail-closed gates on all six stages.

### Findings Table (Informational Only)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **I1** | **info** | Mech (+ Blinded note) | `studies/order1-periodic-trace-schmitt/lean/Order1Schmitt.lean:6-7` | **Lean options (`maxHeartbeats 1000000`, `linter.unusedSimpArgs false`):** Raises default heartbeat budget `5x` and silences unused-simp-arg lint while keeping `linter.unusedVariables true` (`L5`) enabled. Soundness is unaffected (kernel-checked and replayed via `leanchecker --fresh`). |
| **I2** | **info** | Mech | `studies/order1-periodic-trace-schmitt/README.md:15`, `check.sh:106,107,143` | **Default POSIX lock path `/tmp/lean_build.lock`:** Intentional overridable runtime `LEAN_BUILD_LOCK` default in standard `/tmp/`, not a private home path. |

*(Audit-harness note on blinded reviewer's `F1`: the blinded reviewer correctly caught that `PR_6_BODY.md` has `16` lines rather than the `19` listed in the brief, and remarked that `Order1Schmitt.lean` lacked an explicit `import` line solely because `vibe`'s `file_system.read_file` uses 0-indexed `offset=1`, skipping line 1; independent inspection confirmed `Order1Schmitt.lean:1` is verbatim `import Init`, `verify_order1_schmitt.py:1` is `#!/usr/bin/env python3`, and `order1_schmitt_cert.c:1` is `#include <inttypes.h>`. The blinded reviewer also cited `3.45e16` as the largest certificate entry; the actual maximum is `19! = 1.216e17`, still well below `INT64_MAX = 9.223e18`.)*

---

## 4. Blinded Reviewer Raw Verdict Excerpt (`vibe/mistral-large-4-0`)

> **VERDICT: PASS** — `BLOCKER: 0 | MAJOR: 0 | MINOR: 0 | INFO: 1`
>
> All 15 files read end-to-end.
>
> **Bottom line:** the PR's claims are accurate, the 83 theorems are non-vacuous and fully covered, the three oracles are semantically aligned with hand-verified witness arithmetic, all 35 mutants are genuine, and the CI is pinned and fail-closed. PASS.
