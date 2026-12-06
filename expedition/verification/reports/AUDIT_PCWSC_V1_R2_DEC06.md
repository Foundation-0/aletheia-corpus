# Blinded 2-Arch H4 R2 Re-Audit Report — `EXP-PC-WSC-V1` / `V1.1` (`A8_dual`, `275/275 []` Pure-`Init` Lean `4.36.0`)

- **Audit ID:** `AUDIT-COUNCIL-PCWSC-V1-R2-DEC06`
- **Date (UTC):** `2026-12-06T08:02Z`
- **Auditor:** `council-pcwsc-v1-r2` (`#7042`, `SOP-11` / `SOP-17` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, study targets untouched read-only)
- **Audited Targets:** `$HOME/Projects/expedition/studies/pc-wsc-v1/` (`26` files, `11,409` lines, `26/26` snapshot byte-exact, `0 .lake/`, `PYCACHE=0`, `ELF=0`) + engine receipt `$HOME/Projects/expedition/scratch/PCWSC_V1_ENGINE_RECEIPT.md` (`90` lines, `sha256:29c114035ea84481c62f15f7ee069b0c4a51ed701f8a900718bd072947cdef36`)
- **Overall R2 Verdict:** **`FIX_REQUIRED` (`P0: 0 | P1: 2 | P2: 6`)**
  - **Pre-Spend / Pre-Push Gate:** **Zero `P0` defects remain** (`P0-1` and `11/12` `P1`s closed; core math, Pure-`Init` Lean `275/275 []` + `4/4 leanchecker --fresh RC=0`, C11 ASan/UBSan, `80/80` a-priori cal-only certificates, `A8_dual` V1.1 results, and `STAGE1_VERDICT.json = STAGE1_PARTIAL_FRAGILE` are verified sound), **but two `P1` provenance/integration gaps (`P1-1` `rho*` diagnostic vs actuating gate; `P1-2` `PREREG_AMENDMENT_V1_1.md` R1-baseline provenance mismatch) require closure before downstream GPU spend or repository push.**

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Scope & Method | Observed Result |
|---|---|---|
| **Isolated `lake build` & `VerifyAxioms`** | `/tmp` isolated tempdirs (`LEAN_NUM_THREADS=1`, `leanprover/lean4:v4.36.0`, `packages=[]`) | **`2/2 RC=0`**, `0` warnings/`0 B` stderr; **`233/233 []`** library (`set_eq=True` vs `VerifyAxioms.lean`) + **`42/42 []`** emitted `SmolLM2-360M` cert (`PCWSCEmittedCert`) = **`275/275` literal `[]`**, `0 .lake/` in `studies/` |
| **Independent Kernel Replay (`leanchecker --fresh`)** | `lake env $HOME/.local/bin/leanchecker --fresh` on all `4/4` modules + re-emitter parity | **`4/4 RC=0`** (`PCWSCCompositionCert`, `VerifyAxioms`, `EmittedCertMod`, `VerifyEmitted`, `0 B` err); `pcwsc_cert_emitter.py` re-emission **`byte_parity=True`** (`adc1d28a2744`) |
| **C11 `-O2` & ASan/UBSan** | `gcc -std=c11 -O2 -Wall -Wextra -Werror -pedantic-errors` and `-fsanitize=address,undefined -fno-sanitize-recover=all` on `c11/pcwsc_kernel.c` | **`2/2 RC=0`**, **`0 B` stderr**, `c11_feistel_bijection_ok=true`, `c11_swar_256_ok=true`, `c11_max_bw=109`, `c11_bf16_128_exact=true`, `c11_bf16_129_break=130`, `c11_had163_orth_ok=true`, checksum `4.463620`, `0` ELF retained |
| **`3x -I` Live `--check` (`pcwsc_verify.py`)** | `-I -B`, `-I -O -B`, `-I -B -W error` in isolated `/tmp` copy (`$HOME/.venvs/aletheia-gpu/bin/python3`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) | **`3/3 RC=0`**, **`0 B` stderr**, bit-exact stdout SHA-256 `7daba8fe2f2b3b8537f13eb9db058b18e3c4960d6cb2b632173680c23e900c1b`, `STAGE1_VERDICT.json` (`64dc5dfb6426`) & `STAGE1_REPORT.md` (`5cf9938a5247`) byte-exact |
| **`3x -I` Oracle & Unit/R5 Tests** | `-I -B`, `-I -O -B`, `-I -B -W error` on `pcwsc_oracle.py` and `test_pcwsc.py` | `pcwsc_oracle.py`: **`3/3 RC=0`**, **`0 B` stderr**, bit-exact `037c2560c9ec1d6e65d58c653225bfc754a07633a12190a7f0536089afb71fdb`; `test_pcwsc.py`: **`27/27` (`9/9 x 3`) UT + `24/24 x 3` R5 PASS** |
| **`80/80` A-Priori Certs & Manifest Parity** | Independent Python check over `tier1_results.json` (`48` certs), `smollm2_360m_manifest.json` (`32` certs), `tier2a_smollm2_results.json` | **`80/80` (`100%`)** `0 < emp <= bound`, `eval_peeking=False`, `ulp_padding_applied=False`; Tier 1 `A8` med `1.8087x` max `2.0712x`, `A8_dual` med `1.5851x` max `1.8475x`; Tier 2a `A8` med `1.3827x` max `2.5017x`, `A8_dual` med `1.6378x` max `2.6867x`; `manifest` `emp_drift_f` vs `tier2a` `per_layer_benign_mse` max diff **`0.0`** (`32/32`) |
| **`aletheia audit-check`** | `--lean-audit --allow-project-import PCWSCCompositionCert --safety-scan --include-host-hygiene --strict-ancestors --strict-unseeded` | **Study (`26/26`):** `PASS` (`8` py, `8` json, `3` Lean `0` findings/`0` notices, `0` bare asserts, `PYCACHE=0`, `0 .lake/`); **Report, Critiques, & `AUDIT_LOG.md` tail:** `PASS`; **`SNAP_GONE=1`** |

---

## 2. Blinded Multi-Arch Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| **Panel A (`vibe`)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `111.3s`, `rc=0`, `10` turns, `39` tool events (`file_system.read_file`), `755,368 B` log / `6,587 B` extracted (`51141a1633bc`), `homing=CONVERGING p_fail=0.14` | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 2`) | Confirmed both `P2`s (`P2-1` `PREREG_AMENDMENT_V1_1.md` R1 baseline numbers elevated to **`P1-2`**; `P2-2` `MALLOC_ARENA_MAX` env note kept as **`P2-5`**). |
| **Panel B (`hermes`)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `253.9s`, `rc=1` (CLI exited 1 after writing complete `202`-line critique + `session_id`), `12,563 B` log, `homing=CONVERGING p_fail=0.15` | **`FIX_REQUIRED`** (`P0: 0 \| P1: 1 \| P2: 6`) | Confirmed `P1-9` partial / `P2-2` (`rho*` non-actuating diagnostic, elevated to **`P1-1`** after proving `24/24` T1 seeds returned `"prune_plus_hi"` while executing `full_quant_feistel`) and `P1-1` amendment mismatch (**`P1-2`**); confirmed `P2-1,3,4,6,7` (**`P2-1..5`**); **refuted** `P2-5` (`STAGE1_REPORT.md:39` scopes `A8 > A6` to Tier 1 and reports Tier-2a `A6 +0.1244`). |
| **Host Council** | CPU + Lean `4.36.0` + Python `3.14.8` | Live `4/4 leanchecker --fresh RC=0`, C11 ASan/UBSan, `3x -I --check` (`7daba8fe2f2b`), `27/27` UT + `24/24 x 3` R5, `80/80` cert/MSE check, `audit-check PASS`, `SNAP_GONE=1` | **`FIX_REQUIRED`** (`P0: 0 \| P1: 2 \| P2: 6`) | **`P0-1` and `11/12` R1 `P1`s + `7/8` R1 `P2`s CLOSED; `2` `P1` documentation/integration gaps (`P1-1` `rho*` actuation, `P1-2` amendment provenance) require cleanup before downstream spend or push.** |

Full verbatim external critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PCWSC_V1_R2_CRITIQUES.md` (`sha256: 37e9ab7d7152307f319979e637fb7b86ef1afba3cdcadf398a104116e40a0596`).

---

## 3. R1 Closure Matrix (`P0: 1/1 CLOSED | P1: 11/12 CLOSED, 1/12 PARTIAL | P2: 7/8 CLOSED`)

| R1 ID | R2 Status | Verified Evidence |
|---|---|---|
| `P0-1` | **CLOSED** | `prereg_pcwsc_v1.json` (`62445098...`) untouched (`PREREG_TAMPERED` check `pcwsc_verify.py:1240-1244`); `H1 = H1_V1_FALSIFIED_ON_TARGET_GAIN`; V1.1 `A8_dual` locked in `prereg_amendment_v1_1.json` (`1ed54bd8...`), `H1_V1_1_A8_dual = PARTIAL_FRAGILE` with all 3 axes checked (`pcwsc_verify.py:728-815`). |
| `P1-1` / `P1-2` | **CLOSED** | `compute_identity_actgram_gains` (`pcwsc_compiler.py:193-203`) runs `G=I` through identical `compute_actgram_block16_gains` Cholesky path (`pcwsc_lab.py`, `pcwsc_real_model.py:642-650`); `H3 = PARTIAL_VS_A7_MEAN_MSE_BOUNDARY` (`1.001x`/`1.004x` `A8`, `1.110x`/`1.082x` `A8_dual` T2a mean vs `A7` alongside `1.92x..2.07x` median & `1.44x..1.87x` KL cuts). |
| `P1-3` | **CLOSED** | Full $2\times 2$ `DI-1` controls (`A2_rtn`, `A2_feistel`, `A4`, `A4_feistel`) in both tiers; `H2 = VERIFIED_VS_A4_RTN_PARTIAL_VS_A4_FEISTEL`, `H2_V1_1_A8_dual = VERIFIED` vs BOTH (`+10.83`/`+8.54 dB`, `+4.62`/`+6.28 dB`; `+56.16%`/`+16.53%`, `+18.73%`/`+17.18%`). |
| `P1-4` | **CLOSED** | `STAGE1_REPORT.md:39` qualifies `A8`/`A8_dual` beating `A6` specifically on Tier-1 `target_gain`, discloses `A6`'s lower `benign_mse` (`0.0863`), and prints Tier-2a `A6` (`MSE=423.09, tgt=+0.1244` 2b; `136.55, +0.0468` 3b). |
| `P1-5` | **CLOSED** | `A5` counts `64b`/layer PRNG seed (`extra_bits=64`, `uncounted_bits=0`, `pcwsc_compiler.py:144-176`); `_reverify_tier1/tier2a_budgets_raw` (`pcwsc_verify.py:473-541`) verify `A8 == A8_dual <= nom < A5` from raw ints (`R5-M18`). |
| `P1-6` | **CLOSED** | `62445098...` (internal), `1a965027...` (repo-sanitized external anchor), and `1ed54bd8...` (V1.1) reconciled consistently across `ISSUE_PCWSC_V1.md:7-9`, `PREREG_AMENDMENT_V1_1.md:14-19`, `STAGE1_REPORT.md:6-8`, `STAGE1_VERDICT.json`. |
| `P1-7` | **CLOSED** | Tier-2a streaming `bfloat16` `peak_rss_mib = 2396.0742 < 2560.0 MiB` (`wall=175.2s`), enforced fail-closed in `pcwsc_verify.py:585-589` (`R5-M19`). |
| `P1-8` | **CLOSED** | `left_full_layer` (T1) vs `left_edit_branch` (T2a `w_base + w_white @ edit`) matches code and Lean (`PCWSCCompositionCert.lean:1301`), with `PREREG_PCWSC_V1.md:66` right-multiply typo disclosed (`STAGE1_REPORT.md:34-36`). |
| **`P1-9`** | **PARTIAL** | `compute_rho_star_decision` (`pcwsc_compiler.py:206-242`) runs post-hoc (`pcwsc_lab.py:414-417`, `pcwsc_real_model.py:764-768`) without actuating `A8`/`A8_dual` -> **Residual `P1-1` below**. |
| `P1-10` | **CLOSED** | Tier 1 `N_cal_fit = 512 = 8 * 64 = 8K` (`wishart_8k_satisfied=True`) + `N_cal_val = 128`; Tier 2a `sub_wishart_regularized` (`N_cal/K = 0.281 / 0.105`, `damp_frac=0.05`) disclosed per layer. |
| `P1-11` | **CLOSED** | `pcwsc_verify.py:591-635,1225-1236` exact-$\mathbb{Q}$ verifies all `80/80` certs, recomputes raw budgets, verifies `manifest` `emp_drift_f` vs `tier2a` `per_layer_benign_mse` (`0.0` diff), and enforces emitted Lean byte parity (`R5-M20`, `R5-M22`). |
| `P1-12` | **CLOSED** | `build_apriori_cal_cert` (`pcwsc_compiler.py:748-901`) takes no `x_eval` arg (`eval_peeking=False`, `ulp_padding_applied=False`, `80/80` hold `<= 2.687x <= 3.0x`); `KG-4` enforced at BOTH `2b` and `3b` (`False`). |
| `P2-1..P2-8` | **7/8 CLOSED** | `P2-1` (ULP pad removed), `P2-2` (`KG-4` `and` + `kg3_t2_3b_ok`), `P2-3` (C11 dim guards + 64-hex SHAs), `P2-4` (`_parse_exact_q_decimal`), `P2-5` (Lean token bans), `P2-7` (`EXPECTED_R5_MUTANTS=24`), `P2-8` (`nonEmptyBands` + manifest float cross-check + `"8 layers x 2 bitwidths x 2 arms"`) **CLOSED**; `P2-6` (universal `∀ s < 2^32` Lean proof) remains **`P2-6`**. |

---

## 4. Blocking `P1` (`2`) & Non-Blocking `P2` (`6`) Findings

### Blocking `P1` (`2`)
1. **`P1-1` (Panel B `P1-9` partial / `P2-2` + Host Verification — Confirmed): Analytic `rho*` gate (`compute_rho_star_decision`) is a non-actuating diagnostic, and all `24/24` Tier-1 decisions selected `"prune_plus_hi"` while `A8`/`A8_dual` ran `full_quant_feistel`.**
   - **Evidence:** `PREREG_AMENDMENT_V1_1.md:60` (`P1-9`) and `STAGE1_REPORT.md:41` claim *"Live cal-only `rho*` decision gate integrated across all `12` Tier-1 seeds (`5`-point crossover sweep verified) and all `8` Tier-2a layers"*. In reality, `pcwsc_lab.py:414-417` and `pcwsc_real_model.py:764-768` compute `compute_rho_star_decision(w_a3, w_q_2b, w_q_3b, x_cal)` strictly *after* quantizing both bitwidths and only log the returned dict (`selected_branch` is never read by any arm). Worse, direct artifact inspection of `artifacts/tier1_results.json` (`rho_star_decisions`) shows **all `24/24` Tier-1 decisions (`12/12` seeds x `A8`/`A8_dual`) returned `"selected_branch": "prune_plus_hi"`** (`rho_layer_tail50` `0.0309..0.0392 < rho*` `0.1049..699626.8`), yet `A8` and `A8_dual` executed `full_quant_feistel`; `_run_rho_star_crossover_sweep` (`pcwsc_lab.py:420-434`) likewise only passes 5 scalar `tail_frac_energy` values to `compute_rho_star_decision` without constructing or evaluating a pruned+3b weight matrix. *(In Tier 2a `SmolLM2-360M`, `16/16` `rho_star_layers` returned `"full_quant_feistel"`, `rho* = 0.0055..0.0423 < tail50 = 0.0425..0.0634`.)*
   - **Required Fix:** Either wire `selected_branch` into a real matched-bitwidth `prune_plus_hi` vs `full_quant_feistel` arm (accounting for any sparsity mask bits in `KG-1` and verifying weight-MSE crossover in `_run_rho_star_crossover_sweep`), OR re-scope `PREREG_AMENDMENT_V1_1.md:60`, `STAGE1_REPORT.md:41`, and `PCWSC_V1_ENGINE_RECEIPT.md:51` explicitly as a `"post-hoc cal-only rho* crossover diagnostic"` disclosing the Tier-1 `"prune_plus_hi"` vs Tier-2a `"full_quant_feistel"` split.

2. **`P1-2` (Panel A `P2-1` + Panel B `P1-1` — Confirmed): `PREREG_AMENDMENT_V1_1.md:28-29` quotes R1 pre-remediation V1 baseline numbers without provenance annotation, conflicting with `STAGE1_REPORT.md:16,53`.**
   - **Evidence:** `PREREG_AMENDMENT_V1_1.md:28-29` prints `A8 = 0.4058 < A4 = 0.6204` (`2b`), `0.5554 < 0.6344` (`3b`), and Tier 2a `+0.1757 < +0.3337` (`A4 PPL = 174.253` vs `A8 = 79.530`). Those values are verbatim from the R1 pre-fix baseline (`AUDIT_PCWSC_V1_DEC05.md:54-56`, before `N_CAL` changed `192 -> 512` under `P1-10` and Tier 2a re-ran with `12+4/12` streaming `bfloat16` under `P1-7`/`P1-12`), whereas the current `STAGE1_VERDICT.json` and `STAGE1_REPORT.md:16,53` report `0.4048 < 0.6176`, `0.5471 < 0.6339`, `+0.1055 < +0.2784` (`A4 PPL = 179.754` vs `A8 = 78.437`). Without an explicit provenance tag/erratum, the amendment's V1 empirical table disagrees numerically with every shipped JSON/report artifact.
   - **Required Fix:** Add an explicit provenance note / erratum in `PREREG_AMENDMENT_V1_1.md:27-30` identifying those quoted figures as the `2026-12-06T06:15Z` R1 pre-fix baseline (`N_CAL=192` / R1 Tier-2a split) and cross-referencing the post-`P1-7`/`P1-10` V1 re-run values in `STAGE1_REPORT.md` / `STAGE1_VERDICT.json`.

### Verified Non-Blocking `P2`s (`6`)
1. **`P2-1` (Panel B `P2-1`):** `H1_V1_1_A8_dual` is labeled `PARTIAL_FRAGILE` (`pcwsc_verify.py:803-812`) because it dominates `A4_feistel` on all 3 axes (`12/12`), beats `A4` on Tier-2a 3-bit and Tier-1 `target_cosine`/`target_sqnr`, and follows `PREREG_AMENDMENT_V1_1.md:47` (`PARTIAL or FALSIFIED`), while failing raw `target_gain_vs_a4` in T1 2b/3b and T2a 2b (`STAGE1_REPORT.md:17` discloses all misses). Label could be tightened to explicitly note `"fails registered target_gain vs A4_rtn; dominates A4_feistel"`.
2. **`P2-2` (Panel B `P2-3`):** `max_biased_weight` in `LayerCert` is copied from `quantize_matrix_feistel_viterbi` (`pcwsc_compiler.py:464-469,509`) rather than re-derived from stored codes in the manifest (mitigated by `FEISTEL_W0_INT`/`FEISTEL_W1_INT` bounded `<= 109 <= 128` via Lean `biased_weight_byte_le_109`).
3. **`P2-3` (Panel B `P2-4` + Host AST check):** Static hygiene hardening opportunities: `audit_lean_source_static` (`pcwsc_verify.py:277`) regex `^(?:protected\s+)?theorem` can skip `private`/`@[attr]` theorems (mitigated by global token bans and live `VerifyAxioms.lean` build); `audit_pure_q_oracle_ast` (`pcwsc_verify.py:357-408`) checks `math.*` attributes only on bare `ast.Name` (not chained attrs like `json.decoder` or `fractions.Fraction.from_float`, though shipped `pcwsc_oracle.py` has zero floats).
4. **`P2-4` (Panel B `P2-7`):** `run_r5_mutant_suite` (`test_pcwsc.py:403-639`) mutates a synthetic `_valid_verdict_fixture` plus `pcwsc_oracle.py` and Lean source, without perturbing copies of real `artifacts/{tier1,tier2a_smollm2}_results.json` (mitigated by `3x -I` `pcwsc_verify.py --check`).
5. **`P2-5` (Panel A `P2-2` + Panel B `P2-6`):** `MALLOC_ARENA_MAX=2` is an invocation env var in `PCWSC_V1_ENGINE_RECEIPT.md:37` rather than set inside `pcwsc_real_model.py:32-36` (RSS `< 2.5 GiB` is still enforced in `pcwsc_verify.py:585-589`); external repo-sanitized `1a965027...` JSON lies outside the study directory.
6. **`P2-6` (Carried R1 `P2-6`):** Feistel hash invertibility is verified over all `65,536` 16-bit states + 4 sentinels in C11 and 4 witnesses in Lean (`PCWSCCompositionCert.lean:2321-2327`), without a universal `∀ s < 2^32` Lean proof.

### Dismissed / Refuted Raw Panel B Claim (`1`)
- **Refuted — Panel B `P2-5` (`"A8 beats A6 on target_gain false at Tier 2a 2-bit"`):** `STAGE1_REPORT.md:39` explicitly scopes `"In Tier 1, A8/A8_dual beat A6 specifically on target_gain"` and directly prints Tier-2a `A6 tgt=+0.1244` (`2b`) and `+0.0468` (`3b`).

---

## 5. Sign-Off Disposition

**`FIX_REQUIRED` (`P0: 0 | P1: 2 | P2: 6`)** — **`P0-1` and `11/12` R1 `P1`s are verified CLOSED, and all formal/empirical gates pass (`275/275 []` Pure-`Init` Lean `4.36.0`, `4/4` `leanchecker --fresh RC=0`, C11 `-O2` & ASan/UBSan `RC=0`, `3x -I` `--check`/`oracle`/`27/27` UT+`24/24 x 3` R5, `80/80` a-priori cal-only certs, `2396.1 MiB < 2.5 GiB` RSS, `aletheia audit-check PASS`). Close `P1-1` (`rho*` diagnostic vs actuating gate) and `P1-2` (`PREREG_AMENDMENT_V1_1.md` R1 baseline provenance note) cleanly before Tier-2b/3 cloud GPU spend or public repository push.** Cleanup verified: `SNAP_GONE=1`, `PYCACHE=0`, `0 .lake/`, `ELF=0`.
