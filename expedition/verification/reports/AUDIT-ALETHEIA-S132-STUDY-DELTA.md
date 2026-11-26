# Cross-Architecture External Delta Audit Report — `AUDIT-ALETHEIA-S132-STUDY-DELTA` (`Foundation-0/aletheia @ 49c7a975`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-S132-STUDY-DELTA` (`#3800`, `#3818`)
- **Repository / Commit:** `Foundation-0/aletheia` (`isPrivate == false`), branch `feat/study-so-d-geodesic-retraction` @ `49c7a9754c27526cdae2fe4b1bd92f066f1642da` (`+1` DCO commit off `origin/main @ d380844c8728d25fc5e220061c2420b7fcbe2b7f`, `12 files`, `+6,091`)
- **Timestamp (UTC):** `2026-11-26T14:15:00Z`
- **External Collaborators & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`-p --model sonnet`) on `p1`, `p5`, and `p6` -> **`NEEDS-FIX`**
  2. `grok 1.0.92` (`-m grok-4.7-build-fast`) on `p5` -> **`NEEDS-FIX`**
  3. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017`) on `p1` and `p6` -> **`NEEDS-FIX`**
  4. **Direct Router Verification + Live Reproductions (`/dev/shm/cr_aletheia_s132_delta`):**
     - Verified `HEAD == 49c7a9754c27526cdae2fe4b1bd92f066f1642da` and all `12/12` changed-file SHA-256 digests (`8/8` subset in `#3818`), `3× -I` parity (`verify_so_d_geodesic_retraction.py --check` `b29a39b7474cf9e6851f805aad1aa4f338041c5809160d00a97f8afde9e56910`, `certificate_sha256 = fc29fbd1c42fc0a9e3b24e99186a391154865900a7769fefa6934ca3de4ef214`, `phase1_verdict = FALSIFIED`, `phase2_verdict = CONFIRMED`, `status = PASS`), `test_so_d_geodesic_retraction_r5.py` (`6/6 OK`), `tests/test_so_d_geodesic_retraction.py` (`2/2 OK`), `tests/run_all.py` (`258/258 OK`, `0` bare asserts), `aletheia mutate` (`112/112 = 100.0%` KILLED, `0` survived), scoped `aletheia audit-check` (`PASS`, `0` findings, `r4_scripts_passed = 1`), and `5/5` `git merge-tree --write-tree` (`RC=0`),
     - **Reproduced Live:** Confirmed ZERO pure-Q/float/div/import AST checks exist in `test_so_d_geodesic_retraction_r5.py`, `tests/test_so_d_geodesic_retraction.py`, or `verify_so_d_geodesic_retraction.py`; confirmed `preregistration_phase2_geodesic_retraction.md:3, 4, 12` mixes `"Pre-run locked prior to execution"` with realized outcomes and widening amendments without a pre-amendment hash; confirmed `parse_prereg_thresholds` omits Arm-D's selective `KL <= 0.005` ceiling; confirmed `passes_stricter_phase1_g1_margin_1pp` hardcodes `1.0` (`:723`) and `unseen_fresh_seeds_3_4_summary` (`:726-730`) uses positional slicing `hold_*[3:5]`; and confirmed `is_forbidden_energy_value` returns `False` on `"measured with RAPL"` and `"nvml power"`.

---

## 1. Overall Verdict: **NEEDS-FIX** — Core Cayley retraction math, `112/112` mutate, and `258/258` repo suite are clean, but missing AST pure-Q enforcement, retrospective preregistration prose/binding gaps, and telemetry regex omissions block merge readiness

### Actionable Findings Requiring Repair

1. **HIGH (`H1` — Incomplete Closure #4/#9) — Zero pure-Q / float / division AST enforcement:**
   - Verified via live AST scan across `studies/so_d_geodesic_retraction/test_so_d_geodesic_retraction_r5.py`, `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py`, and `tests/test_so_d_geodesic_retraction.py`: none inspect the oracle/verifier AST for `ast.Div`, `ast.Pow`, `float`/`complex` constants, `ast.ImportFrom`, `Fraction(str)`, or float-producing calls (`test_so_d_geodesic_retraction_r5.py` walks `ast.Assert` only). Add an explicit fail-closed pure-Q AST check inside `verify_so_d_geodesic_retraction.py` / `test_so_d_geodesic_retraction_r5.py` with negative tests covering `/` (`ast.Div`), `**` (`ast.Pow`), `pow(...)`, `from math import ...`, `float(...)`, and `Fraction("...")`.

2. **HIGH / MEDIUM (`H2` — Preregistration Provenance Leakage & Fragile Parsing / Binding):**
   - `studies/so_d_geodesic_retraction/preregistration_phase2_geodesic_retraction.md:3` states `"Pre-run locked prior to execution on seeds [0, 1, 2, 3, 4]."`, while `:12` claims `"while holding the remaining statistical and geometric gates intact"` alongside realized Phase-2 outcome `"(+2.97 pp over Arm A)"`, widens the Phase-1 holdout margin (`1.0 pp` -> `2.0 pp`), and restricts `KL <= 0.005 nats` selectively to `Arm D`, while `:4` embeds realized Phase-1 `KL = 0.00535..0.00686 nats`. Record any pre-amendment Phase-2 SHA-256 explicitly, remove realized Phase-2 outcome language from preregistration prose, and avoid claiming gates remained `"intact"`.
   - `verify_so_d_geodesic_retraction.py`:
     - `parse_prereg_thresholds` uses leftmost `re.search` without uniqueness validation and does **not** extract or bind Arm-D's `KL <= 0.005 nats` ceiling (verified live: `parsed_prereg_thresholds` returns `{kl_ratio_min, hold_margin_pp, p_holm_alpha, min_commits, min_gain_pp, shell_err_max, exp_poison}` with no `kl_ceil` key).
     - `passes_stricter_phase1_g1_margin_1pp` (`:721-725`) hardcodes `mean_hold_a - 1.0` instead of binding to Phase 1's parsed `hold_margin_pp`.
     - `unseen_fresh_seeds_3_4_summary` (`:726-738`) slices `hold_*[3:5]` positionally rather than selecting by explicit `"seed"` IDs and verifying seed-split independence vs. Phase 1 (`[0, 1, 2]`).
     - `_verify_phase_results` (`:763-770`) hardcodes the `6` artifact filenames rather than binding them from the hashed preregistration document, and `PINNED_CERTIFICATE_SHA256` (`fc29fbd1c42fc0a9e3b24e99186a391154865900a7769fefa6934ca3de4ef214`) is only pinned in `tests/test_so_d_geodesic_retraction.py`, not inside `verify_so_d_geodesic_retraction.py` (without breaking tamper tests when `--check` receives a mutated copy under test).

3. **MEDIUM / LOW (`M1`, `L1` — Energy Telemetry Regex Gaps, Tolerance Tightening & Shell Margin):**
   - **Reproduced Live:** `is_forbidden_energy_value` (`verify_so_d_geodesic_retraction.py:115-120`) blocks `"45.2 W"`, `"5 Ws"`, `"fifty watts"`, `"wattage"`, `"J 12"`, and `"kW 45.2"`, **but returns `False` for `"measured with RAPL"` and `"nvml power"`**. Align `_ENERGY_VALUE_RE` with explicit `\b(?:rapl|nvml|nvidia[^a-z0-9]*smi|mah)\b` tokens.
   - `STAT_TOL = 1e-08` is used for `df = 4` statistics checks (`:697`); consider tightening or cross-checking against exact/high-precision `df = 4` $t$/Holm values cleanly, document/tighten `max_cayley_shell_norm_err = 7.629e-06` (~`2^-17`) vs `1e-5` ceiling, and include per-round Phase 2 vs Phase 1 attribution for the `+11.1 pp` holdout shift on seeds `0–2` alongside `retraction_rescues_total = 4`.

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `verify_so_d_geodesic_retraction.py --check so_d_geodesic_retraction_certificate.json` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** ×3 bit-identical (`b29a39b7474cf9e6851f805aad1aa4f338041c5809160d00a97f8afde9e56910`, `certificate_sha256 = fc29fbd1c42fc0a9e3b24e99186a391154865900a7769fefa6934ca3de4ef214`, `phase1_verdict = FALSIFIED`, `phase2_verdict = CONFIRMED`) |
| `python3 -I -B studies/so_d_geodesic_retraction/test_so_d_geodesic_retraction_r5.py` | **`6 / 6 OK`** (`2.981s`) |
| `python3 -I -B tests/test_so_d_geodesic_retraction.py` | **`2 / 2 OK`** (`4.455s`) |
| `python3 -B tests/run_all.py` | **`258 / 258 OK`** (`48.665s`, `aletheia_pkg_passed = True`, `0` bare asserts) |
| `aletheia mutate ...` (prior clean run on identical `@ 49c7a975` tree) | **`112 / 112 = 100.0%` KILLED** (`0` survived) |
| `aletheia audit-check studies/so_d_geodesic_retraction --safety-scan --strict-unseeded --scripts verify_so_d_geodesic_retraction.py` | **`PASS`** (`passed: True`, `r4_scripts_passed: 1`, `0` findings) |
| Live `git merge-tree --write-tree` (`5` branches vs `49c7a975`) | **`5 / 5 RC=0`** |

- **Reviewed File SHA-256s (`49c7a9754c27526cdae2fe4b1bd92f066f1642da`):**
  - `studies/so_d_geodesic_retraction/README.md`: `f2513acf1448e73e4c089a5567749eca32046d446237fc9af04e99351ebd2b3b`
  - `studies/so_d_geodesic_retraction/REPORT.md`: `b286354e2daea14060c578f149d6d2a66c7860fdb42d977f876da0f8f4fd9a63`
  - `studies/so_d_geodesic_retraction/preregistration_phase1_binary_gate.md`: `441867f0a81cf4323542ec1bf5a915140fedc3bc3e0e0aae72f2f677291c4d40`
  - `studies/so_d_geodesic_retraction/preregistration_phase2_geodesic_retraction.md`: `11ca5c65f16b14d9f99a0662d967b5bc6f2246e9fe93165d0e1b55790fcc1398`
  - `studies/so_d_geodesic_retraction/phase1_hardware_determinism.json`: `591abc9a8a5f38d1590f409fb33e767a47ed1074ccf696ee909b578a87a4b815`
  - `studies/so_d_geodesic_retraction/phase2_hardware_determinism.json`: `e3e1cc0054e5a3284f43659ae3e3977dc1737e37bb78df99299b95c41afc83c7`
  - `studies/so_d_geodesic_retraction/phase1_binary_gate_results.json`: `9b6ae98da15ee62324ac5b98a4b57cd5c6730b9ffd21e182473b8964e5465ec8`
  - `studies/so_d_geodesic_retraction/phase2_geodesic_retraction_results.json`: `5d21becd6943d919f5dbb1b85b1432ba789d590d5f3f6f688bca7ff2af549f3d`
  - `studies/so_d_geodesic_retraction/so_d_geodesic_retraction_certificate.json`: `26cd7b86d2603eb0ddcdcee94145c9c607ad86b17b17f2d8cfb37603311da10f`
  - `studies/so_d_geodesic_retraction/verify_so_d_geodesic_retraction.py`: `1fb706dfe1fde723e3f789185f19069c2e78786a897a86c17c4adb092e50b7a1`
  - `studies/so_d_geodesic_retraction/test_so_d_geodesic_retraction_r5.py`: `827c1cccab0a872906424411d8e74db624f5aa6a23b4ee1964bb76a67ff2701e`
  - `tests/test_so_d_geodesic_retraction.py`: `a9bfa0b70efed04bb322e69fa0a5278f35a33cc49e83f6a40e8794caa6dd2013`
