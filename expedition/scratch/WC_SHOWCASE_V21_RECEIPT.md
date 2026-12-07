# Receipt: `Foundation-0/wc-showcase` v2.1 + `Foundation-0/wc-spec#1` R2 PASS

- **Timestamp (UTC):** `2026-12-03T16:54Z`
- **Privacy Verified (`gh repo view`):** `Foundation-0/wc-spec` (`isPrivate=true`, `0` edits/clean `main@a40404c493702337dd44b669596688ebe4283593`) and `Foundation-0/wc-showcase` (`isPrivate=true`, pushed `main@c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`, parent `6075050b4ff7b1d8b88b1885b476a0b32c02f181`).

## 1. `Foundation-0/wc-spec#1` Blinded External R2 PASS Receipt
- **Issue Comment URL:** `https://github.com/Foundation-0/wc-spec/issues/1#issuecomment-7385441307` (`id=7385441307`, `6` lines, link-only).
- **Verdict & Gates:** Blinded External R2 **PASS** (`0 P0 | 0 P1 | 4 P2`), ALL `5/5` R1 P1 & `16/16` R1 P2 closed, `0` live H200 measurements altered, `105/105 (100%)` `aletheia mutate` (zero-arg & `--test`), `12/12` `3x -I` bit-identical, `aletheia audit-check` `0` findings (`r4=1/1`, `--prereg-check`, `87`-file RO snap).
- **Headline (`120` unseen) & Honest Disclosures:** `pass@4 = 51/120` (`42.5%`, `+7` vs R03), union `p@4|K=2 = 60/120` (`50.0%`, `+5` vs R03), `T2` `4x` recovery (`9/30` union; `p@4=8`, `K=2=4`), `T4` `p@1` doubled (`12/30`, `K=2=15/30`); honest `G5` VRAM (`46.365 GB <= 50 GB`), `G9` `FAIL_PRIMARY_EFFICACY` (`T3` `-12` & `T2 K=2 = 4 < 10`), `G6` `PASS_SAFE_FALLBACK`, and Riccati `768`-tok prompt truncation disclosed (`->` Round 05 target `70+/120`).

## 2. `Foundation-0/wc-showcase` v2.1 (Data + Verification Only)
- **Changed Files (`c027fc8a7ad71b7e4be9eb5df9c40a863e246d7f`):**
  - `scripts/sync_metrics.py` (`sha256:b970349dd9587213145fb6e2284a172048110b940d61d98cdd385551e0bdea62`): added comment-stripped Lean Pure-`Init` keyword guard (`0` `sorry`/`admit`/`axiom`/`Classical.choice`/`native_decide`/`Lean.ofReduceBool`/`Lean.trustCompiler`), ingested `wc-spec` Round 04 (`spec_r4`, `a40404c49370`, `$3.7444`, G2 SHA parity cross-check), updated `hero_kpis`, `track_spec.budget` (`$17.9937`), `scale_ladder`, `progression`, `track_spec.round4`, `verification_ledger.rounds` (`11/11` verified, `$24.7817` total reconciled), `lean_pure_init_all`, `exact_math_breakthroughs`, and `team_workspace`.
  - `data/metrics.json` (`369,409` B, `schema=wc_showcase.metrics.v2`, `payload_sha256=842f7f8f2c7c0efc01158ce5202b67990465a9e0943d9998abb7bd13ea74bce3`, `file_sha256:e1ffac63da5baf5d9a7d52ad9fb24d36f1314c5dfb9eade4bd3218df04b7bf75`).
- **3 Overnight Pure-`Init` Lean `4.36.0` Studies (`250` New Certificates + `33` `OptiEquiv` = `283` Total):**
  - `p387_bw16_had16`: `58/58` theorems (`Blinded R3 PASS 0|0|0`), `0` choice/sorry, `leanchecker --fresh` `RC=0`.
  - `p387_h4_had16_lift`: `102/102` theorems (`Blinded R2 PASS 0|0|2`), `0` choice/sorry, `leanchecker --fresh` `RC=0`.
  - `p388_jacobi_dft_lean`: `90/90` theorems (`Blinded R2 PASS 0|0|3`), `0` choice/sorry, `leanchecker --fresh` `RC=0`.

## 3. Deterministic Verification Gates
- **`3x -I -B` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** **PASS** (`--out` & `--check` bit-identical: `stdout_sha256=f50adc5d6134bff94ff41c4df983a299e8efd750d335281c20105732bd755480`, `json_sha256=e1ffac63da5baf5d9a7d52ad9fb24d36f1314c5dfb9eade4bd3218df04b7bf75`, `369,409` B).
- **Headless Chromium CDP (`/` Judge & `/?view=team` Team):** **PASS** (`0` console errors, `0` page exceptions, `0` failed/external CDN requests, `8/8` KPIs, `11/11` rounds reconciled `$24.7817`, `283/283` Pure-`Init` theorems, `6/6` manifest cross-checks passed, Round 04 ladder/progression + `a40404c49370` pin verified).
- **`aletheia audit-check` (`--safety-scan --include-host-hygiene --scripts sync_metrics.py` & `--safety-scan`):** **PASS** (`9` files, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` safety findings, `r4=1/1`).
