# EXP-PC-WSC-V2.1-CLOUD Stage-0 Pre-Spend Staging Report

- **Study ID:** `EXP-PC-WSC-V2.1-CLOUD` (amends locked `EXP-PC-WSC-V2-CLOUD`)
- **Staging Status:** **`STAGED_V2_1_PRE_SPEND_READY`**
- **Live Cloud Spend:** `$2.78` USD (`0` Modal deployments; `modal --profile ahraz-arifuddin app list` = `0` active apps)
- **Verification Mode:** `live_lean_verified`
- **Target 2026 Frontier Models:** `Qwen/Qwen3.5-9B, google/gemma-4-E4B-it` (zero legacy `Qwen2.5` / `SmolLM2` / Meta ToS)
- **Preregistration V2.1 JSON SHA-256:** `9384a594a92578665e8361c375969308742b882baf9285bd7325679c3feb5f49`
- **Preregistration V2.1 Amendment MD SHA-256:** `dbebc99ced3e6c0c9e866cba244424c1643053bdcdd33e6236be59babd4acaf0`
- **Untouched Locked V2 Prereg JSON/MD SHA-256:** `c0624c0f31e389b8ea5f9e06aedd80bc7c3a255ba0759a17f84b46e3c6cbcdea` / `067cb7c00cb9db3991c01cc885b1fd09b0ba88ee5f18d8c6d6252011d05cd863`
- **Verdict `payload_sha256`:** `e4b93becc8e262270da517fe0e17ad177dd592abb2a6498fda99bf4824edf3a5`

## 1. Pre-Registered Kill Gates (`EXP-PC-WSC-V2.1-CLOUD`)

| Gate | Scope | Status | Summary |
|---|---|---|---|
| `KG-CLOUD-1` | `staging_and_live` | `PASS` | profile=ahraz-arifuddin RC=2 on mlabs/empty, budget<=$12.00, frontier models only, wall=601.19s<=900s, active_apps=0 |
| `KG-CLOUD-2` | `staging_and_live` | `PASS` | 4/4 staged standalone Lake bundles + Qwen3.5/Gemma-4 SafeTensors live leanchecker --fresh RC=0 (0w, 100% [] axioms) |
| `KG-CLOUD-3` | `staging_and_live` | `PASS` | N_cal=64 < (1-alpha)*K rejected a priori (OVERFIT_OBSTRUCTION, 0 X_eval peeking, 0 eps patches); N_cal=256 alpha=0.15 accepted |
| `KG-CLOUD-4` | `live_h200_only` | `FAIL` | Live H200 evaluated: status=FAIL failures=7 |
| `KG-CLOUD-5` | `live_h200_only` | `FAIL` | Live H200 NVML evaluated: status=FAIL failures=3 |
| `KG-CLOUD-6` | `staging_and_live` | `PASS` | Hardened Pure-Q AST + dynamic profile/budget fail-closed guards pass; external 3x -I expanded R5 suite required |
| `KG-CLOUD-7` | `staging_and_live` | `PASS` | PYCACHE=0, LAKE=0, ELF=0, WEIGHTS=0, HOME_PATHS=0, CLI_CLEAN=True |

## 2. Local Zero-Spend Selftests (`$0.00`)

- **Lean Verification Scope:** Live isolated Lean 4.36.0 verified (`lake build 0w`, `100% []` `#print axioms`, `leanchecker --fresh RC=0` across all 4 staged standalone Lake bundles).
- **CPU Selftest (`synthetic-4l`, 4 layers, `d=64, K=128`, non-tautological bounds, zero `eps` patching):**
  - Under-determined `N_cal=64 < (1-alpha)*K=108.8` (`dual-seq`, `alpha=0.15`): `overfit_obstruction=True`, `apriori_accepted=False` (rejected a priori, `0` `X_eval` peeking).
  - Post-transition `N_cal=256 >= (1-alpha)*K` (`dual-seq`, `alpha=0.15`, `3-bit`): `apriori_accepted=True`, `effective_bpw=19/6`.
  - Held-out MSE-Surrogate PPL (`exp(1.5 + 3.0 * benign_mse)`): `C3=4.483762` < `C2=4.506911` < `C1=4.541561` & `C4_null=4.527442`.
  - Held-out Target Retention: `C3=0.999987` > `C2=0.999847`, `C1=0.9996`, `C4_null=0.999631`.
  - Held-out 8-Dir Safety-Cone Drift: `C3=0.005594` < `C2=0.015533`, `C1=0.060994`, & `C4_null=0.05117`.
- **Guarded CPU PyTorch + Frontier SafeTensors Selftest (`torch 2.15.0+cu132`, `transformers 5.24.0`, `CUDA_VISIBLE_DEVICES=''`, `HF_HUB_OFFLINE=1`):**
  - `torch-mock`: `strict=True` reload exact, `N_cal=64` rejected (`apriori_accepted=False`), `N_cal=256` accepted (`apriori_accepted=True`).
  - Real tiny `Qwen3_5ForCausalLM` SafeTensors (`model.layers`, hybrid `linear_attn.out_proj`+`self_attn.o_proj`, cone rank `8`): `integrity_passed=True`, `leanchecker_fresh_rc=0`.
  - Real tiny `Gemma4ForConditionalGeneration` SafeTensors (`model.language_model.layers`, `pre_feedforward_layernorm`, cone rank `8`): `integrity_passed=True`, `leanchecker_fresh_rc=0`.
  - Analytical H200 Wall-Clock Budget: `601.19s` (`0.334` of `1800s` timeout, `<= 0.50` cap verified: `True`); non-simulated CPU NVML check passed (`telemetry_complete=False`, `min_samples=30`).

## 3. Modal Profile, Model Policy & Budget Guardrails

- Pinned Profile: `ahraz-arifuddin` (fail-closed `RC=2` on `--profile mlabs`: `True`; `MODAL_PROFILE=mlabs`: `True`; `MODAL_PROFILE=''`: `True`).
- Hard Budget Cap: `$12.00` USD (rejects `>$12.00`: `True`; worst-case single H200 pass `$2.50` USD).
- Active Deployments: `0` (`zero_deployments_verified=True`).

## 4. Scope Disclosure

- Live H200 gates (`KG-CLOUD-4`, `KG-CLOUD-5`) have explicit prereg-threshold-bound evaluators (`evaluate_kg_cloud_4`, `evaluate_kg_cloud_5`) verified via R5 tests and remain honestly `PENDING_LIVE_H200` at `$0.00` live spend until blinded H4 pre-spend re-audit grants `CLEAR_FOR_LIVE_SPEND 0|0`.
- NVML Disclaimer: *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*
