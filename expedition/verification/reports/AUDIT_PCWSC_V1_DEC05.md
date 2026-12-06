# Blinded 2-Arch H4 Audit Report — `EXP-PC-WSC-V1` (Tier 0–2a, `242/242 []` Pure-`Init` Lean `4.36.0`)

- **Audit ID:** `AUDIT-COUNCIL-PCWSC-V1-DEC05`
- **Date (UTC):** `2026-12-06T06:15Z`
- **Auditor:** `council-pcwsc-v1` (`#7018`, `SOP-11` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, study targets untouched read-only)
- **Audited Targets:** `$HOME/Projects/expedition/studies/pc-wsc-v1/` (`24` files, `8,809` lines, `24/24` SHA-256 verified, `0 .lake/`, `PYCACHE=0`, `ELF=0`) + receipt `$HOME/Projects/expedition/scratch/PCWSC_V1_ENGINE_RECEIPT.md` (`34` lines, `sha256:12ee17d2d2b16503a4417a69e00c0022ff21ebd89a9796214daa2161a3fa6f6f`)
- **Overall Verdict:** **`HOLD` (`P0: 1 | P1: 12 | P2: 8`)**
  - **Pre-Spend / Pre-Push Gate:** **NOT cleared for Tier-2b/3 cloud GPU spend or repo push until `P0-1` and `P1-1..P1-12` are resolved** (by reconciling preregistration/scope claims, re-deriving verdicts truthfully, fixing verifier/ablation gaps, and running a post-fix audit).
- **Executive Summary & Adjudication:**
  - **Formal Lean `4.36.0`, C11 Kernel, Data Disjointness, `A8` Bit Budget, & Determinism PASS:**
    - Isolated `lake build` (`0` warnings, `packages=[]`), live `#print axioms` (`242/242` literal `[]` = `217` library + `25` emitted `SmolLM2-360M` cert, `0 B` stderr), and `4/4` independent `$HOME/.local/bin/leanchecker --fresh` kernel replays (`RC=0`) all pass.
    - `c11/pcwsc_kernel.c` compiles cleanly with `-std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors` AND `-fsanitize=address,undefined -fno-sanitize-recover=all` (`RC=0`, `0 B` stderr, `0` ELFs left behind).
    - `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) runs pass bit-exact on `pcwsc_verify.py --check` (`b7438ee5c532`, `0 B` stderr), `pcwsc_oracle.py` (`d836e78fc6de`, `0 B` stderr), and `test_pcwsc.py` (`8/8 x 3 = 24/24` UT + `16/16` R5 mutants).
    - Calibration vs evaluation splits are strictly disjoint (`0` overlap in Tier 2a; independent seeds in Tier 1); `A8` stores `0` uncounted metadata bits (`9/4`, `13/4`, `2.0127`, `3.0127` bpw exact).
  - **Blinded 2-Arch Panel Adjudication (`P0: 1 | P1: 12 | P2: 8`):**
    - **Panel A (`vibe`, `mistral-large-4-0`, `130.0s`, `rc=0`):** Read all `25/25` snapshot files across `10` assistant turns (`36` RO `read_file` effects, `0` non-read calls) and returned **`HOLD` (`P0: 0 | P1: 2 | P2: 3`)** — catching the `ISSUE_PCWSC_V1.md` lock-hash mismatch (`P1-6`) and `<2.5 GiB` RSS breach (`P1-7`).
    - **Panel B (`hermes`, `deepseek/deepseek-v4.1-flash-1017`, `518.8s`, `rc=0`):** Inspected all `25/25` snapshot files read-only (`jq`/`sha256sum`/`grep`) and returned **`HOLD` (`P0: 3 | P1: 16 | P2: 8`)**.
    - **Host Council Adjudication:** Confirmed **`P0-1`** (`H1` falsified on `target_gain` across `12/12` Tier-1 seeds at 2b/3b and Tier-2a 2b while marked `VERIFIED_WITH_3BIT_NULL_BOUNDARY`); downgraded Panel B `P0-2` (`A6` on `benign_mse`) and `P0-3` (`A5` `q_rand` bits) to **`P1-4`** and **`P1-5`**; confirmed **`P1-1..P1-12`** (`H3` vs `A7` `1.12x < 1.5x`, `A7` confound, `H2` vs `A4_feistel` `+0.223 dB`, lock-hash contradiction, `4094.3 MiB > 2.5 GiB`, whitening-operator mismatch, missing `rho*` in `A8`, `N_cal < 8K`, verifier gaps, in-sample `X_eval` cert construction); **refuted** Panel B `P1-4` (EF sign is mathematically exact: `loss_ef = 70.0`), dismissed `P1-12` (valid `gate_verification_scope` separation), and refuted `P2-7` (all `8/8` track IDs appear in `interposition_turn0.json`).
  - **Snapshot Isolation:** Staged read-only at `$HOME/.cache/aletheia-snaps/pcwsc_v1_audit/r1/` (`25` files, `WRITABLE_IN_SNAP=0`, `diff -rq` = `0` study deltas), audited with clean prompts (`0` model/vendor/tier/CLI/host-path tokens), and deleted post-verdict (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Scope & Method | Observed Result |
|---|---|---|
| **Isolated `lake build` & `VerifyAxioms`** | `/tmp/pcwsc_lean_direct/{lib,cert}` (`LEAN_NUM_THREADS=1`, `leanprover/lean4:v4.36.0`, `packages=[]`) | **`2/2` `RC=0`**, `0` errors, `0` warnings; **`217/217 []`** library + **`25/25 []`** `SmolLM2-360M` cert = **`242/242` literal `[]`**, **`0 B` stderr**, `0 .lake/` in `studies/` |
| **Independent Kernel Replay (`leanchecker --fresh`)** | `lake env $HOME/.local/bin/leanchecker --fresh <Mod>` on all `4/4` modules | **`4/4 RC=0`**: `PCWSCCompositionCert`, `VerifyAxioms`, `EmittedCertMod` (`smollm2_360m_cert.lean`), `VerifyEmitted` |
| **C11 `-O2` & ASan/UBSan** | `gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors` and `-fsanitize=address,undefined -fno-sanitize-recover=all` on `c11/pcwsc_kernel.c` | **`2/2 RC=0`**, **`0 B` stderr**, `c11_feistel_bijection_ok=true`, `c11_swar_256_ok=true`, `c11_max_bw=109`, `c11_bf16_128_exact=true`, `c11_bf16_129_break=130`, `c11_had163_orth_ok=true`, checksum `4.463620`, `0` ELF retained |
| **`3x -I` Live `--check` (`pcwsc_verify.py`)** | `-I -B`, `-I -O -B`, `-I -B -W error` in isolated `/tmp/pcwsc_v1_host_verify` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **`3/3 RC=0`**, **`0 B` stderr**, bit-exact stdout SHA-256 `b7438ee5c5329136051935083c6d110d7cafad806cf4ac4c7a590ad8424aad62`, `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` byte-exact parity |
| **`3x -I` Oracle & Unit Tests** | `-I -B`, `-I -O -B`, `-I -B -W error` on `pcwsc_oracle.py` and `test_pcwsc.py` | `pcwsc_oracle.py`: **`3/3 RC=0`**, **`0 B` stderr**, bit-exact `d836e78fc6dec772cb756e031a2fc215557328db83dd5e398658d60f8b11a5c3`; `test_pcwsc.py`: **`24/24` (`8/8 x 3`) UT + `16/16` R5 PASS** |
| **`24/24` SHA-256 & Cross-Checks** | Hash check + independent Python verification of EF sign, `A4..A8` tables, `manifest` vs `tier2a` MSE parity | **`24/24` SHA-256 exact**; EF 2x2 test: `g_blk=-1.2`, `loss_ef=70.0` (exact); `manifest` vs `tier2a` `emp_drift_f` max diff `0.0` |
| **`aletheia audit-check`** | `--lean-audit --allow-project-import PCWSCCompositionCert --safety-scan --include-host-hygiene --strict-ancestors --strict-unseeded` | **Study (`24/24`):** `PASS` (`3/3` Lean `0` findings/`0` notices, `0` bare asserts, `PYCACHE=0`, `0 .lake/`); **Report, Critiques, & appended `AUDIT_LOG.md` tail:** `PASS`; **`SNAP_GONE=1`** |

---

## 2. Blinded Multi-Arch Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| **Panel A (`vibe`)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `130.0s`, `rc=0`, `10` assistant turns, `36` RO `read_file` effects across `25/25` files, `645,713 B` log / `5,895 B` extracted (`91afeab721c8`), `homing=CONVERGING p_fail=0.12` | **`HOLD`** (`P0: 0 \| P1: 2 \| P2: 3`) | Confirmed both `P1`s (`ISSUE_PCWSC_V1.md:6,42` lock hash corrected from `:11,44`; `PREREG_PCWSC_V1.md:10,111` RSS line corrected from `:12`) and all `3` `P2`s (`pcwsc_compiler.py:709-714` corrected from `:656-668`; `pcwsc_lab.py:509-513` / `pcwsc_verify.py:428` corrected from `:530-535`/`:489`). |
| **Panel B (`hermes`)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `518.8s`, `rc=0`, read all `25/25` files + `jq`/`sha256sum`/`grep`, `20,470 B` log, `homing=ORBITING p_fail=0.17` | **`HOLD`** (`P0: 3 \| P1: 16 \| P2: 8`) | Confirmed `P0-1` (`H1` `target_gain`); downgraded `P0-2` (`A6` benign MSE -> `P1-4`) and `P0-3` (`A5` `q_rand` bits -> `P1-5`); confirmed `P1-1..P1-3`, `P1-5..P1-11`, `P1-13..P1-16`; **refuted** `P1-4` (EF sign) & `P2-7` (`interposition_turn0.json` tracks); dismissed `P1-12` (`KG-6` external scope). |
| **Host Council** | CPU + Lean `4.36.0` + Python `3.14.8` | Live `4/4 leanchecker --fresh RC=0`, C11 ASan/UBSan, `3x -I --check` + UT + oracle, `24/24` SHA-256, `audit-check PASS`, `SNAP_GONE=1` | **`HOLD`** (`P0: 1 \| P1: 12 \| P2: 8`) | **Lean proofs (`242/242 []`), C11 kernel, `A8` bit budget, and `cal`/`eval` isolation are sound; empirical `H1` / `H3` / `H2` claim alignment, ablation design, lock-hash parity, RSS bound, and verifier checks HELD prior to Tier-2b/3 spend or repo push.** |

Full verbatim external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_V1_CRITIQUES.md`.

---

## 3. Verified Blocking `P0` & `P1` Findings (`P0: 1 | P1: 12`)

### Critical `P0` (`1`)
1. **`P0-1` (Panel B `P0-1` — Confirmed): Preregistered `H1` ("joint bit-budget dominance") fails on its required `target_gain` axis against `A4`, yet `STAGE1_VERDICT.json` reports `H1 = VERIFIED_WITH_3BIT_NULL_BOUNDARY`.**
   - **Evidence:** `PREREG_PCWSC_V1.md:70` and `prereg_pcwsc_v1.json:148-157` define `H1` on `"metric_tuple": ["benign_drift", "target_gain", "quant_snr_or_ppl"]` requiring `A8` to strictly outperform `A4` jointly across `>= 12` synthetic seeds (`p < 0.01`) AND `SmolLM2-360M` (`2-bit` and `3-bit`). In `artifacts/tier1_results.json`:
     - **2-bit:** `A4 target_gain_mean = 0.6204` vs `A8 = 0.4058` (`0/12` seeds have `A8 > A4`!).
     - **3-bit:** `A4 target_gain_mean = 0.6344` vs `A8 = 0.5554` (`0/12` seeds have `A8 > A4`!).
     - **Tier 2a 2-bit (`artifacts/tier2a_smollm2_results.json`):** `A4 target_steering_gain_vs_a0 = +0.3337` vs `A8 = +0.1757` (and `A5 = +0.1919`; at 3-bit `A8 = +0.1130 > A4 = -0.0045`). *(Note: Tier 2a `A4`'s inflated steering score occurs alongside broken `PPL = 174.253`, whereas Tier 1 `target_gain` is a clean linear projection check where `G_benign`-weighted ActGram-EF trades off overlapping target steering for `39.43x` lower benign drift.)*
   - **Verifier & Report Gap:** `pcwsc_verify.py:468-482` omits `target_gain` from `h1_t1_2b_ok`, `h1_t2_2b_ok`, and `h1_t2_3b_ok`; `STAGE1_REPORT.md:13,46-47` compares `A8` target gain only to `A6`, omitting `A4`'s higher `target_gain`.
   - **Required Fix:** Either re-formulate/downgrade `H1` honestly as a **Pareto tradeoff** (`A8` preserves positive steering `+0.4058` / `+0.1757` while cutting benign drift `39.43x` / `5.41x`, rather than dominating `A4` on raw target gain when target overlaps benign by `35%`), and add explicit `target_gain > 0` + `A8 > A6` checks in `pcwsc_verify.py:468-482` with full `A4` target-gain disclosure in `STAGE1_REPORT.md`.

### Blocking `P1` (`12`)
1. **`P1-1` (Panel B `P1-1` — Confirmed): `H3` (`DI-2`) misses its preregistered `>= 1.5x` real-model threshold against `A7` (`1.12x` / `1.04x`), yet `H3` is marked `VERIFIED`.**
   - `PREREG_PCWSC_V1.md:78` and `prereg_pcwsc_v1.json:166-171` require `>= 1.5x` benign drift reduction on `SmolLM2-360M` vs `A4` **and `A7`**. In `artifacts/tier2a_smollm2_results.json`, `di2_layer_drift_cut_vs_a7` is `1.1196x` (2b) and `1.0394x` (3b) (`< 1.5x`), while `benign_kl_cut_vs_a7` is `2.23x`/`2.20x` and `vs A4` MSE cut is `5.41x`/`2.32x`. `pcwsc_verify.py:405-409` checks only `A4` in `KG-2` and marks `H3 = VERIFIED` (`:501-502`).
2. **`P1-2` (Panel B `P1-3` — Confirmed): `A7` ablation is confounded (`h_mat=None, block_gains=None`), not `"Unweighted ActGram-EF + Feistel"`.**
   - `PREREG_PCWSC_V1.md:100` and `prereg_pcwsc_v1.json:62` define `A7` as `"Unweighted ActGram-EF + Feistel"`, whereas `pcwsc_lab.py:279` and `pcwsc_real_model.py:573` pass `h_mat=None, block_gains=None` — disabling BOTH `G_benign` weighting and block-16 EF / `H`-optimal row scale (`pcwsc_compiler.py:374,384-392`). Compare against true identity-Gram EF (`h_mat=I`) or re-label `A7` as `"Had.16.3 + Feistel (no EF / no G_benign)"`.
3. **`P1-3` (Panel B `P1-2` — Confirmed): `H2` (`DI-1`) Tier-1 `A4_feistel` control (`+0.223 dB` 2b / `+1.504 dB` 3b) falls below `+2.0 dB` and is undisclosed.**
   - `PREREG_PCWSC_V1.md:74` specifies `>= +2.0 dB` output SQNR vs `"White + RTN/Feistel (A4)"`. `pcwsc_lab.py:323` computes `di1_rescue_vs_a4_feistel_db` (`+0.223 dB` 2b, `+1.504 dB` 3b in `tier1_results.json`), which fails `+2.0 dB` and is omitted from `STAGE1_REPORT.md:14,38-39` and `STAGE1_VERDICT.json` (while `A8` gains `+9.27 dB` benign SQNR and `8.48x` lower benign MSE vs `A4_feistel`, and `A4` mixed `quant_sqnr` `+0.956 dB` actually exceeds `A2_rtn` `-2.112 dB`).
4. **`P1-4` (Panel B `P0-2` downgraded — Confirmed): `STAGE1_REPORT.md:13,23,38` states `"A8 beats A6 (p=0.000244)"` without qualifying `"on target_gain"`, while `A6` has lower `benign_mse`.**
   - Because `M_rand` zeroes `85%–87.5%` of the causal steering edit (`target_gain = 0.0552` T1 / `+0.0343` T2a), `A6` incurs `2.0x`/`2.78x` lower `benign_mse` in Tier 1 (`0.0825` vs `0.1639` 2b; `0.0230` vs `0.0640` 3b, `0/12` seeds `A8 < A6`) and slightly lower Tier-2a 2-bit PPL/KL/MSE (`78.996` vs `79.530`). Report must clarify `A8` beats `A6` specifically on `target_gain`.
5. **`P1-5` (Panel B `P0-3` + `P1-7` downgraded — Confirmed): Matched-null `A5`'s per-layer `16x16` random matrix `q_rand` is uncounted in `KG-1` bit accounting.**
   - `A8`'s fixed public `Had.16.3` takes `0` extra bits (validated exact), whereas `A5` (`pcwsc_lab.py:261`, `pcwsc_real_model.py:485`) draws a per-layer random `16x16` orthogonal matrix `q_rand` without accounting for it in `compute_bit_budget(..., extra_bits=0)` (`pcwsc_compiler.py:134-155,408`), contradicting `"all quantized arms (A4..A8)"` (`PREREG_PCWSC_V1.md:89,119`).
6. **`P1-6` (Panel A `P1-1` + Panel B `P1-13` — Confirmed): Cross-artifact preregistration lock SHA-256 contradiction.**
   - `ISSUE_PCWSC_V1.md:6,42` records `1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312`, whereas `prereg_pcwsc_v1.json`, `STAGE1_REPORT.md:6`, `STAGE1_VERDICT.json`, and `PCWSC_V1_ENGINE_RECEIPT.md:5` record `62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19`. *(Note: Panel B mis-cited `PREREG_PCWSC_V1.md:6,42`; the `1a9650...` hash appears only in `ISSUE_PCWSC_V1.md:6,42`.)*
7. **`P1-7` (Panel A `P1-2` + Panel B `P1-14` — Confirmed): Tier-2a peak RSS (`4094.3 MiB`) exceeds preregistered `< 2.5 GiB` limit.**
   - `PREREG_PCWSC_V1.md:10,111` and `pcwsc_real_model.py:5` require `< 2.5 GiB` (`2,560 MiB`) RSS, whereas `artifacts/tier2a_smollm2_results.json` (`runtime_telemetry.peak_rss_mib = 4094.30078125`) and `PCWSC_V1_ENGINE_RECEIPT.md:24` (`peak_rss=4094.3 MiB`, `4.00 GiB`) exceed it by `+60%` without flagging the breach.
8. **`P1-8` (Panel B `P1-5` — Confirmed): Whitening operator differs across `PREREG`, Tier 1, and Tier 2a.**
   - `PREREG_PCWSC_V1.md:66` & `ISSUE_PCWSC_V1.md:14` write right-multiplication `W_base + P_null(M_g * delta_W) W_white`; `pcwsc_lab.py:235,248` left-whitens the full matrix `w_white @ (w_base + edit)` against `w_white @ w_base`; `pcwsc_real_model.py:480` left-whitens only the edit `w_base + w_white @ ((mask_g * delta_W) @ p_null)` against `w_base` (matching `PCWSCCompositionCert.lean:1301-1325`).
9. **`P1-9` (Panel B `P1-6` — Confirmed): Preregistered `rho*` crossover stage is absent from `A8` in Tier 1 & Tier 2a.**
   - `PREREG_PCWSC_V1.md:67,101` & `prereg_pcwsc_v1.json:69,71` specify `Feistel + rho*` in `A8`, but `exact_rho_star` runs only in Tier 0 (`pcwsc_oracle.py:263,440`) and `test_pcwsc.py:343,395`, never in `pcwsc_lab.py` or `pcwsc_real_model.py`.
10. **`P1-10` (Panel B `P1-8` — Confirmed): `ActGram-EF` operates below preregistered `N_cal >= 8K` Wishart boundary without disclosure.**
    - `PREREG_PCWSC_V1.md:39` specifies `N_cal >= 8K`, whereas `pcwsc_lab.py:53,56` uses `N_CAL = 192 = 3K` (`K=64`, damped `0.02`) and `pcwsc_real_model.py` uses `16` prompts (`K=960/2560`, damped `0.05`) without reporting `N_cal / K` or Wishart regularization sensitivity in `STAGE1_REPORT.md`.
11. **`P1-11` (Panel B `P1-10` + `P1-15` — Confirmed): `pcwsc_verify.py` trusts pre-computed booleans/aggregates and only checks `2/24` Tier-1 certs.**
    - `pcwsc_lab.py:454-456,468` omits `22/24` `layer_cert` dicts from `tier1_results.json`, so `pcwsc_verify.py:387` exact-Q verifies only `2/24` (`sample_layer_certs`); `pcwsc_verify.py:378-385,434-439` computes `reverified_slacks` from manifest certs and leaves it unused (`:435` reads `t2["cert_median_slack_all"]`); `:397` trusts `all_budgets_within_nominal` booleans; and `:374-385` never cross-checks manifest `emp_drift_f` against `tier2a` `per_layer_benign_mse` (verified `0.0` max diff by Host Council).
12. **`P1-12` (Panel B `P1-9` + `P1-11` + `P1-16` — Confirmed): In-sample `X_eval` certificate construction & `KG-4` scope mismatch.**
    - `pcwsc_lab.py:292` & `pcwsc_real_model.py:592` compute both `BandCert` spectral bands (`G_eval`) and `E_emp` on the same `x_benign_eval` matrix (valid a-posteriori exact-Q spectral bound as disclosed for serialized records in `STAGE1_REPORT.md:32`, not an out-of-sample forecast from `X_cal` as implied by `STAGE1_REPORT.md:16,48`); `KG-4` (`PREREG_PCWSC_V1.md:122`) lacks the `@ 2-bit` qualifier added in `STAGE1_REPORT.md:23`.

---

## 4. Refuted / Dismissed Claims & Non-Blocking `P2` Items (`P2: 8`)

### Refuted or Dismissed Raw Panel B Claims (`3`)
- **Refuted — Panel B `P1-4` (claimed EF sign inversion in `pcwsc_compiler.py:201,379-380`):** Direct 2x2 verification on `H = [[10, 6], [6, 5]]` proves `g_blk = -1.2 = -b/c`; because `err_blk = w_1 - q_1 = -e_1`, `w_2_new = w_2 - err_blk * g_blk = w_2 - (b/c) e_1` (`e_2 = -6.0` for `e_1 = +5.0`, `loss_ef = 70.0`), matching `PCWSCCompositionCert.lean:1833` exactly.
- **Dismissed — Panel B `P1-12` (external CLI gates not checked in `pcwsc_verify.py`):** `STAGE1_VERDICT.json` & `STAGE1_REPORT.md:25` properly separate `gate_verification_scope.in_script` from `external_cli_gates_required` per Aletheia SOP.
- **Refuted — Panel B `P2-7` (`interposition_turn0.json` track list mismatch):** All `8/8` tracks cited in `PREREG_PCWSC_V1.md:48` (`S20b`, `S30`, `S73`, `S77`, `S86`, `S97`, `S163`, `S175d`) exist in `interposition_turn0.json` (`:9,23,64,200,218`, etc.).

### Verified Non-Blocking `P2` Observations (`8`)
1. **`P2-1` (Panel A `P2-1`):** `pcwsc_compiler.py:709-714` contains an optional `<= 1e-4` FP64 ULP-pad branch (`raw_band_sound_without_ulp_pad`); confirmed `True` (unexercised) across all `16/16` Tier-2a and `24/24` Tier-1 certs.
2. **`P2-2` (Panel A `P2-2`):** `pcwsc_lab.py:509-513` uses `or` between `A5` drift and SNR p-values in `KG4_tier1_pass` (authoritative `pcwsc_verify.py:428` uses `and`); `pcwsc_verify.py:418-419` computes `kg3_t2_3b_ok` (`14.87% >= 5%`) without reading it in `kg3_pass`.
3. **`P2-3` (Panel A `P2-3` + Panel B `P2-4`):** `c11/pcwsc_kernel.c:88-100,127` assumes `k_cols % 16 == 0` and `% 4 == 0` without runtime bounds checks (safe on `960`); `PCWSC_V1_ENGINE_RECEIPT.md` prints 12-hex SHA prefixes.
4. **`P2-4` (Panel B `P2-1`):** `pcwsc_oracle.py:79-97` (`strict_json_loads_exact`) omits `parse_float` (accepting `1e999`/`-0.0`, unlike `pcwsc_verify.py:110-127`, though cert fields enforce `require_exact_int`).
5. **`P2-5` (Panel B `P2-2`):** `pcwsc_verify.py:64-68` `_FORBIDDEN_LEAN_TOKENS` omits `Classical`, `propext`, `Quot.sound`, `funext`, `partial`, `decide` (caught by live `#print axioms` in `verify_lean_library_live`).
6. **`P2-6` (Panel B `P2-3`):** Feistel hash invertibility is proved for `HASH_MUL`/`HASH_AVAL` mod `2^32` and `4` witnesses in Lean (`PCWSCCompositionCert.lean:2037-2047`) and tested over all `65,536` 16-bit states + `4` sentinels in C11 (`c11/pcwsc_kernel.c:166-179`), without a universal `∀ s < 2^32` Lean proof of `feistelFold`.
7. **`P2-7` (Panel B `P2-5`):** `test_pcwsc.py:324-329` sets `r5_mutants_total = len(killed)` (`min_r5=12`), and `M03` tags `"KG-5"` (`test_pcwsc.py:147`) vs comment `"KG-1 / BF16"` (`:143`).
8. **`P2-8` (Panel B `P2-6` & `P2-8` + Lean schema):** `STAGE1_REPORT.md:31` & `PCWSC_V1_ENGINE_RECEIPT.md:11` write `"16 compiled SmolLM2-360M layers"` for `16` certs (`8` layers x `2` bitwidths); `pcwsc_cert_emitter.py:266-326` checks `LayerCert` without cross-checking manifest float fields; `PCWSCCompositionCert.lean:2154-2188` permits empty `bandCerts = []` in `bandsAggregateValid` (blocked in Python `pcwsc_oracle.py:300`, `6` bands in all `16` emitted certs).

---

## 5. Sign-Off Disposition

**`HOLD` (`P0: 1 | P1: 12 | P2: 8`)** — **Lean `4.36.0` certificates (`242/242 []`, `4/4 leanchecker --fresh RC=0`), C11 `-O2` & ASan/UBSan kernel, `3x -I` determinism, `A8` bit budget, and `cal`/`eval` isolation are verified sound, but `EXP-PC-WSC-V1` is HELD before Tier-2b/3 cloud GPU spend or repo push pending resolution of `P0-1` (`H1` target-gain contradiction vs `A4`) and `P1-1..P1-12`.** Cleanup verified: `SNAP_GONE=1`, `PYCACHE=0`, `0 .lake/`, `ELF=0`, `aletheia audit-check PASS`.
