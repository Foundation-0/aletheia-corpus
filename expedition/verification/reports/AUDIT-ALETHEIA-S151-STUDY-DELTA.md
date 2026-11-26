# Cross-Architecture External Delta Audit Report — `AUDIT-ALETHEIA-S151-STUDY-DELTA` (`Foundation-0/aletheia @ abe61c5e`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-S151-STUDY-DELTA` (`#3799`, `#3805`)
- **Repository / Commit:** `Foundation-0/aletheia` (`isPrivate == false`), branch `feat/study-multimodal-historical-interposition` @ `abe61c5e0679256f881e29cecea5ac0c6c118661` (`+1` DCO commit off `origin/main @ d380844c`, `6 files`, `+2,957`)
- **Timestamp (UTC):** `2026-11-26T13:58:00Z`
- **External Collaborators & Verification Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `claude 2.1.332` (`-p --model sonnet --strict-mcp-config --tools "" --permission-mode plan`) across all `4` verbatim slices (`p1`: `verify_multimodal_interposition.py`; `p2`: `test_study_multimodal_historical_interposition.py`; `p3`: `ANALYSIS_PLAN.md` + `README.md` + `REPORT.md`; `p4`: `open_room_interposition_results.json`) -> **`NEEDS-FIX`**
  2. `grok 1.0.92` (`-m grok-4.7-build-fast --reasoning-effort low --max-turns 2 --always-approve --no-memory --no-subagents --disable-web-search`) on `p1` (`verify_multimodal_interposition.py`) -> **`NEEDS-FIX`**
  3. `vibe 3.1.4` (`--model deepseek-v4-1-flash-1017 --disabled-tools bash,write_file,edit,read_file --max-turns 1 --time-limit 225`) on `p3` (`ANALYSIS_PLAN.md` + `README.md` + `REPORT.md`) -> **`NEEDS-FIX`**
  4. **Direct Router Verification + Live Reproductions (`/dev/shm/cr_aletheia_s151_delta`):**
     - Verified `HEAD == abe61c5e0679256f881e29cecea5ac0c6c118661` and all `6/6` SHA-256 digests (`#3805`), `3× -I` parity (`--check-bundle` `5fde3f04...`, `--selftest` `638350e2...`, `10/10 OK`), `tests/run_all.py` (`266/266 OK`, `13/13` mutate self-check, `0` bare asserts), `aletheia mutate` (`109/109 = 100.0%` KILLED, `0` survived), scoped `audit-check` (`passed: True`, `0` findings), and `2/2` `git merge-tree --write-tree` (`origin/main` + `origin/pr-120` `RC=0`),
     - **Reproduced Live:** Confirmed `open_room_interposition_results.json:1008, 1150` still retains `"Causal cross-modal coupling"` and `:1024-1025` sets `"p_raw": 0.0, "p_holm": 0.0`; confirmed `_scan_exact_ast_violations` returns `[]` on `pow(2, -1)` / `float(1)` / `from math import log; log(2)` / `fractions.Fraction(1, 2)` / `2 ** (0 - 1)` AND on missing `func_names`.

---

## 1. Overall Verdict: **NEEDS-FIX** — Substantial 5/5 remediation progress & clean deterministic suite (`266/266`, `109/109` mutate), but stale `"Causal"` text in JSON (`:1008, :1150`), free-float Panini gate, and AST/test blind spots require one quick pass

### Closure Scorecard vs. Prior `EXT` Audit (`#3795`)

| Prior Finding | Delta Status | Direct Verification Notes |
|---|---|---|
| 1. `H20-C2` graded on `default_70_78_85_ladder` (`PARTIAL`) | **Mostly Closed (`M` verifier gap)** | Graded strictly as `PARTIAL` (`4.50x < 5.0x`); `panini_ok` uses free `compression_ratio_float > 1.0` instead of exact `exp_ratio`, `test_07` omits a live exploratory `12.0x` override check, and `results.json:1024-1025` carries `p_raw = p_holm = 0.0`. |
| 2. `PREREGISTRATION.md -> ANALYSIS_PLAN.md` + `+5.1 s` tail | **Mostly Closed** | Honest post-acquisition plan disclaimer (`:3`) + consistent `+5.1 s` disclosure & `stopped_before_hard_stop == (stop_ep <= hard_stop)` check; however `ANALYSIS_PLAN.md:42` embeds operating-band `91/93/95 deg C` derived from observed `93 C` median, and shutoff check allows up to `+120 s`. |
| 3. `H20-B3` `PARTIAL` / `H20-C1` observational / holonomy caveat | **NOT CLOSED in JSON (`HIGH`)** | `H20-B3` and `REPORT.md` fixed cleanly, **but `open_room_interposition_results.json:1008` and `:1150` STILL read `"Causal cross-modal coupling survives circular+IAAFT nulls with nonzero H^1"`**, and `:628` has no JSON caveat field. |
| 4. `--check-bundle` raw-bytes SHA-256 + `object_pairs_hook` + `parse_constant` | **CLOSED** | `PINNED_RESULTS_FILE_SHA256`, `PINNED_ANALYSIS_PLAN_SHA256`, `_no_duplicate_keys`, `_reject_nonfinite_constant` + `math.isfinite`, and clear `--check` vs `--check-bundle` docs all verified in code. |
| 5. AST exact-Q guard & energy/leak regex (`0x2D W`, `5 hp`, `C:\Users\`, emails) | **Mostly Closed (`M` AST holes)** | `0x2D W`, `5 hp`, `C:\Users\`, and emails guarded in verifier; `_scan_exact_ast_violations` in `test_10` still misses non-attribute builtins/aliases (`pow(2,-1)`, `float()`, `from math import log`) and missing `func_names`. |

### Actionable Findings Requiring Repair

1. **HIGH (`H1` — Incomplete Closure #3 in Committed JSON) — Stale `"Causal"` claim in `open_room_interposition_results.json:1008, 1150` & missing holonomy caveat (`:628`):**
   - Directly verified at `open_room_interposition_results.json:1008` (`H20-C1.verdict_note`) and `:1150` (`summary.verdict_notes.H20-C1`): both still say `"Causal cross-modal coupling survives circular+IAAFT nulls with nonzero H^1"`, directly contradicting `REPORT.md`'s observational Markov-screening revision. Also add an explicit descriptive/uncalibrated caveat field directly beside `cech_h1_mean_abs_lag_holonomy_s` (`:628`).

2. **HIGH / MEDIUM (`M1`) — Free-float Panini gate & impossible `0.0` C2 p-values (`verify_multimodal_interposition.py:607-613`, `results.json:1024-1031`):**
   - `panini_ok` (`:607-608`) checks untied `compression_ratio_float > 1.0` instead of exact `exp_ratio > Fraction(1, 1)` (leaving `compression_ratio_float` unverified against `compression_ratio_q` — `spine_len=3` with `"compression_ratio_q": "3/4"` and `"compression_ratio_float": 2.0` would pass!). Also check `default_red` against raw ladder switch counts rather than trusting a scalar ratio, and reject `reduction_ratio is None` fail-closed.
   - In `open_room_interposition_results.json:1024-1025`, deterministic replay `H20-C2` carries `"p_raw": 0.0, "p_holm": 0.0` (impossible under `B=2,500` permutation min `1/2501 = 0.00039984` and outside the 6-test `holm_bonferroni_pvals` `:1136` — use `null` + `"deterministic gate"`), and the non-monotone `c1p_admissible: false` block (`:1028-1031`) should not report `"compression_ratio_q": "16/3"`.

3. **MEDIUM (`M2` — Live Reproduced in `tests/test_study_multimodal_historical_interposition.py:57-90, 529-536`):**
   - `_scan_exact_ast_violations` misses `pow(2, -1)`, `float(1)`, `from math import log; log(2)`, `fractions.Fraction(1, 2)`, and `2 ** (0 - 1)`, and silently returns `[]` if any `func_names` entry is missing/renamed (reproduced live: both return `[]`).
   - `test_07` (`:529-536`) comments `"exploratory 12.0x must NOT override!"` without setting an exploratory profile to `12.0` alongside `default_70_78_85_ladder == 4.5`. Also move the pure-exact AST check inside the study module/audit command if claiming whole-bundle enforcement.

4. **MEDIUM / LOW (`M3`, `L1`) — Operating-band provenance in `ANALYSIS_PLAN.md:42`, shutoff bound (`:393, 402`), & prose/regex precision:**
   - Disclose explicitly in `ANALYSIS_PLAN.md:42` that the secondary `"operating-band 91/93/95 deg C"` profiles reflect the session's observed median package temp (`93.0 C`), rather than presenting `ANALYSIS_PLAN.md` as free of realized outcome knowledge; optionally pin `hard_stop == ABSOLUTE_HARD_STOP_EPOCH` & bounded teardown tail.
   - In `REPORT.md:13`, clarify `"187,065,600"` (`48,000 × 3,897.2 s` per-channel vs 4-channel sum `4×`), align `"All 4 independent tests"` (`:24`, five metrics listed, `3.1x` applies to 4-pole BLDC lock), note non-vacuity caveat on `35/35` C1 triples, and extend `LEAK_VALUE_RE` for `c:/users/`, `/Users/`, and `/root/`.

---

## 2. Deterministic Gates & Verified Manifest

| Gate | Result |
|---|---|
| `verify_multimodal_interposition.py --check-bundle` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`PASS`** ×3 bit-identical (`5fde3f04895ca1c29bca3f06084c16d96bffcd4bb5c85d056667df1f6e77a724`) |
| `verify_multimodal_interposition.py --selftest` (`3× -I`) | **`PASS`** ×3 bit-identical (`638350e2e59acd8d5dbb81a198de3a2884abf6caeb2f6cab175d0acfa4ce72a7`) |
| `tests/test_study_multimodal_historical_interposition.py` (`3× -I`) | **`10 / 10 OK`** ×3 (`0.40s`) |
| `python3 -I -B tests/run_all.py` | **`266 / 266 OK`** (`failures=0, errors=0`, `13/13` mutate self-check, `0` bare asserts) |
| `aletheia mutate ... --work-root . --add-cwd --workers 4 --timeout 25 --max-mutants 0` | **`109 / 109 = 100.0%` KILLED** (`0` survived, `truncated: False`) |
| `aletheia audit-check studies/multimodal_historical_interposition --strict-ancestors --safety-scan --strict-unseeded --scripts verify_multimodal_interposition.py` | **`PASS`** (`passed: True`, `r4_scripts_passed: 1`, `0` findings) |
| Live `git merge-tree --write-tree` (`origin/main` & `origin/pr-120`) | **`2/2 RC=0`** (`5b838418...`, `580c8b15...`) |

- **Reviewed File SHA-256s (`abe61c5e0679256f881e29cecea5ac0c6c118661`):**
  - `studies/multimodal_historical_interposition/ANALYSIS_PLAN.md`: `ded27a25dc7fb4a7a96f02c9dc472518fbdcabca7561d73735d49360bdb0cae1`
  - `studies/multimodal_historical_interposition/open_room_interposition_results.json`: `879f388e44813bd7abbb88238a7ea668cea2534ba3694f5ec4f1847c72a94b1b`
  - `studies/multimodal_historical_interposition/verify_multimodal_interposition.py`: `763d1cb7a218610c3e9ae67df173b49384858445f882c465305ae7bfeeab7bb0`
  - `studies/multimodal_historical_interposition/REPORT.md`: `0a45f52f241b0de276658975ed135e0404fb359883013b75018f0b9cea9cdf04`
  - `studies/multimodal_historical_interposition/README.md`: `bd59a58bc9149df0e4784f881fd8914e36f4294b7d3bffd6b41c64e9918a4d9b`
  - `tests/test_study_multimodal_historical_interposition.py`: `2b100f2904d01f26b3a6f9bb33a32ce33b766fbd3f24cf649d717404cbd85cb8`
