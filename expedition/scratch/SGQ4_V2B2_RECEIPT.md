# Execution Receipt: `EXP-SGQ4-V2B-2` Scaled Tamper-Shaped `Dr. GRPO` (`Qwen4-35B-A3B` H200)

- **Worker:** `sgq4-v2b2-rlvr-exec` (`#7248`, strict `H4` 0-Claude, `--profile ahraz-arifuddin` ONLY, `mlabs $0`, `WEIGHTS=0` in git, `PYCACHE=0`, `ORPHAN=0`)
- **Date (UTC):** `2026-12-07`
- **Model & Sealed Read-Only Source Adapters:** `Qwen/Qwen4-35B-A3B` BF16 (CPU-PLE bit-exact frozen `ab7fe6d2`, `9/9` co-packed BF16 PLE tensors verified bit-exact unchanged via pre/post `view(torch.uint8)` SHA-256 on both `B4` init merge and final `A5` merge, `ple_shards_modified=0`) initialized from clean `B4 (0.20, 2.0 orth)` braid of untouched sealed adapters:
  - `A2` (`sgq4-v1-checkpoints/stage1_sft_lora/adapter_lora.safetensors`, `sha256: a7dca87559e4ee3980898b75d50698f8c1b777f2a905c19192cea82449d12353`, untouched)
  - `A4` (`sgq4-v1-checkpoints/v2_base_rlvr/final_adapter/adapter_lora.safetensors`, `sha256: 5557bed161a52b7dd12bfef29f560de3e33fa7e1a4c1157be168de638ac376c3`, untouched)
  - Isolated output subdir: `sgq4-v1-checkpoints/v2b2_scaled_rlvr/{iter_0..4,final_adapter}/` ONLY (`final_adapter/adapter_lora.safetensors` `sha256: b3d7af8eba1e092535c8541fbbab81093c7cccbabaf2b5d50e4008d3f2d3a492`; `stage1_*`, `v2_base_rlvr`, `v2b1_braid` sealed untouched; `WEIGHTS=0` in git).

## 1. Pre-Spend Pool Audit, Unit Tests & Blinded 2-Arch H4 (0-Claude) Clearance (`$0.00`)
- **Permissive Zero-Leak Prompt Pool (`416` prompts: `256` V2 + `160` Eriksson MIT Pure-`Init`, `Apache-2.0: 248`, `MIT: 168`):**
  - Locally audited all `345` Eriksson MIT rows (`studies/eriksson-nonvacuous-filter/artifacts/eriksson_mit_nonvacuous_pure_init.jsonl`, `ccd7f1aa`) under Lean `4.36.0` + `leanchecker --fresh RC=0`: **`160` fast (`<=12s`) Pure-`Init` MIT theorems across `14/14` modules** sealed in `artifacts/v2b2_eriksson_mit_pure_init.json` (`file_sha256: 03e2c6560b468c9bb6876b5e3a759d4bd289480e16d9011d4b9fbf34967b6a67`, `payload_sha256: a7a81d99d3d2e622e813c01325563ac2ca3b713d99ba545b28e56008d419912f`).
  - Exact exclusion accounting (`185/345`): `134` `USES_CLASSICAL_CHOICE`, `42` `CTX_ERR_BANNED_META_ELAB` (`Exact2DSU2YangMills` `infixl`), `3` `CTX_ERR_BANNED_CLASSICAL` (`AmosBound`), `2` `CTX_ERR_BANNED_SET_OPTION` (`D4*`), `1` `CTX_ERR_HIDDEN_UNICODE` (`ConnSwitchV2`), `1` `ERR_AXIOM_LINE_MISSING` (`SeidelPaley.Core.finSum_ite_eq'`), `2` `RAMSEY_ERR_LEAN_TIMEOUT` (`>12s` tail certificates).
  - Zero-leak verified: `0/788` `test_pure_init.jsonl` overlap, `0/485` `val.jsonl` overlap, `416/416` intra-pool unique across all 5 dedup keys (`record_id`, `qualified_name`, `theorem_name`, `statement_signature`, `context_prefix`).
- **Preregistration:** `studies/siligoedel-qwen4/PREREG_SGQ4_V2B2_SCALED_RLVR.json` (`sha256: b1eac5f0dba1c971cbf5068f21be6307714377ed724986a1d558b2998055b6d2`), locked in `verification/AUDIT_LOG.md` (`AUDIT-SGQ4-V2B2-PRESPEND-H4-R2-DEC07`) prior to live spend.
- **Offline CPU Unit Suite (`test_sgq4_v2b2_scaled_rlvr.py`, `0` bare `assert`s, `0` host-path literals, `5/5 PASS`, `3x -I -B` bit-identical `sha256: 26a172f0eae52a633640a3dbb68e144fcd206247e534d59475ec98d538c9a04e`, `PYCACHE=0`):**
  - Real `sgq4_lean_verifier._make_fail_result` tamper/honest-fail classification regression (`-0.5 / 0 / +1/\sqrt{c}`), pre-advantage empty-completion filter preserving exact `sum(A) == 0`, active-group `frontier 1..7/8` + `tamper 0/8` priority reservation (`24` cap, `4` reserve), `416`-prompt zero-leak & 5-key intra-pool dedup, 5-arm paired McNemar + bootstrap stats, `KG-V2B2-1/2/3`, and dry-run plan (`artifacts/v2b2_dry_run_plan.json` `1a8a9bc8`, `v2b2_config_fingerprint_sha256: 573126c02d52657e7e00361437a05e7d0939e4c70fac5e3c2be6fbe90a82d040`, `timeout=6000s`, worst-case `$11.50 <= $12.00`).
- **Blinded 2-Arch H4 Audits (0-Claude, `SNAP_GONE=1`):**

| Round | Peers | Verdict (`P0\|P1\|P2\|P3`) | Key Closures / Receipt |
| :---: | :--- | :--- | :--- |
| R1 | `devin:swe-2-1-fast` + `hermes:deepseek/deepseek-v4.1-flash-1017` | `HOLD` (`0\|1\|8\|12` & `0\|2\|6\|4`) | Fixed P0 `classify_verdict_outcome` `axiom_ok=False` inversion on real `_make_fail_result`, pre-advantage empty-completion filter, V2-calibrated wall model + `max_active_groups=24` (`tamper_0_of_8_reserve=4`), non-vacuous PLE `uint8` SHA check (`>=1`), mount-safe prev-adapter SHA checks, strict 100% NVML, `/tmp` `b4_base_dir` cleanup pre-eval |
| R2 | `devin:swe-2-1-fast` (`0\|0\|3\|15`) + `hermes:deepseek/deepseek-v4.1-flash-1017` (`0\|0\|4\|4`) | **Unanimous `CLEAR_FOR_LIVE_SPEND`** (`0\|0`) | `SGQ4_V2B2_R2_H4_CLEARANCE.json` (`54472342da05ea9991f776d1edf95bce4645f3ecf613765a5ef761bb240ef038`), `AUDIT-SGQ4-V2B2-PRESPEND-H4-R2-DEC07`, `SNAP_GONE=1` |

## 2. Live H200 Execution & Per-Iteration Trajectory (`ap-S0109af98wX8oF5TUCxqrk`, `RC=0`)
- **Hardware & Runtime:** `1x NVIDIA H200` + `16` vCPU + `128 GiB` RAM, `total_gpu_s = 5,290.61s`, `billed_wall_s = 5,310.293s`, **`0` OOMs**, `peak_train_vram_max_gib = 68.2585 GiB`, **`11/11` `pynvml` subprocess teardowns verified at `0.5911 GiB`** (`<= 2.0 GiB`).
- **Merges & Caches:**
  - `B4` init merge: `34.51s`, `8/33` shards rewritten (`25` symlinked), `290/290` LoRA tensors (`dense_orth_res = 1.4219e-17`, `max_abs = 0.00078258`, `mean_rms = 4.119e-5`), **`9/9` co-packed BF16 PLE tensors bit-exact (`ple_shards_modified = 0`)**.
  - Train RO prefix cache: `260/324` eligible compiled (`228` chained + `32` standalone, `64` Eriksson uncached fallback, `96.734s`). Eval RO prefix cache: `200/200` (`195` chained + `5` standalone, `20.75s`).
  - Final `A5` merge (`B4 + \Delta W_{A5}`): `15.269s`, `8/33` shards rewritten, **`9/9` PLE bit-exact (`ple_shards_modified = 0`)**, `max_abs_delta_from_b4 = 0.00111299`, **`mean_rms_delta_from_b4 = 5.44e-5`** (`3.8x` V2's `1.43e-5`).
- **Macro-Iteration Trajectory (`5/6` completed, `2,560` rollouts, `60` opt steps, `181/320 = 56.56%` Eriksson share; graceful wall-budget stop before `i5` preserved full `n=200/200` Step-C eval):**

| Iter | `LR` | `Erik/64` | `Acc/512 (%)` | `1-Mode` | `Tamp/Sorry/RejAx` | `Act (Fr/T0)` | `Steps` | `KL_B4` | `Clip` | `Entropy (start->end)` | `Ver/Tr/Tot (s)` |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `0` | `7.50e-5` | `32` | `258 (50.39%)` | `9.52%` | `11 / 1 / 4` | `24/49 (20/4)` | `12` | `0.010761` | `0.014250` | `0.1495 -> 0.2031` | `167.2 / 526.8 / 967.5` |
| `1` | `7.02e-5` | `35` | `246 (48.05%)` | `25.00%` | `2 / 1 / 0` | `24/43 (22/2)` | `12` | `0.045172` | `0.014719` | `0.1940 -> 0.2861` | `165.8 / 501.2 / 825.1` |
| `2` | `5.77e-5` | `39` | `199 (38.87%)` | `24.32%` | `14 / 3 / 1` | `24/43 (20/4)` | `12` | `0.012929` | `0.013244` | `0.1018 -> 0.1910` | `109.4 / 518.3 / 802.6` |
| `3` | `4.23e-5` | `38` | `196 (38.28%)` | `22.22%` | `0 / 2 / 1` | `24/38 (22/2)` | `12` | `0.024534` | `0.013249` | `0.2213 -> 0.2028` | `173.7 / 527.4 / 892.0` |
| `4` | `2.98e-5` | `37` | `195 (38.09%)` | `25.64%` | `1 / 2 / 0` | `24/38 (22/2)` | `12` | `0.015054` | `0.013628` | `0.2301 -> 0.2646` | `126.7 / 514.2 / 826.5` |

*(Iter-0 verified exact `B4` anchor: `old_ref_max_abs_diff_init = 0.0`, CPU-PLE SHA `ab7fe6d2` bit-exact unchanged across all 5 iters, `0` empty completions dropped, `mean_verify_wall = 148.55s`.)*

## 3. Held-Out `test_pure_init` (`n=200/200`) Results, 6-Arm Comparison & Kill Gates
- **`A5 (V2B-2)` Summary:** `Pass@1 36.50% (73)` | `Zero-Shot 36.50% (73)` | `repair3 47.50% (95: T1 73, T2 +14, T3 +8)` | `Pass@8 58.50% (117)` | `Union 60.50% (121, +4 rep-only)` | **`1-mode 8.91% (9/101, AST 26.73%)` [ALL-TIME LOWEST — 1.75x below A0, 6.38x below A3B]** | **`distinct 311 (49.84% u/a, AST 263, 2.6581/solved, 624 acc)` [ALL-TIME HIGHEST]** | `tampered 7/1,600` (`-98.0%` vs `A4 355`), `sorry 8`, `1` rejected disallowed-axiom, **`0` accepted axiom/tamper/sorry violations** | `1/8` tail `12/20 (60.0%)`.
- **Histogram (`0..8`) & Per-Family (`n=40`, `A0 -> B4 -> A5 Pass@8 | A5 rep3`):** `{0:83, 1:16, 2:11, 3:10, 4:9, 5:4, 6:10, 7:16, 8:41}`; `swayarnqknormcert 40->40->40 | 40`, `cwc_incentre 21->23->23 | 14`, **`whitening_orth 19->18->21 (+3 vs B4, study high) | 16`**, `wscompilercert 17->19->17 (-2) | 12`, `vehicleoperators 19->22->16 (-6 vs B4) | 13`.
- **Paired McNemar & 2,000-Rep Bootstrap (`A5` vs `A0/A2/A3B/A4/B4`):** `vs A0`: `P@1 +6.50pp (20/7, p=0.0192, [+2.0,+11.5])`, `ZS +4.50pp (p=0.0784)`, `rep3 +1.50pp (p=0.6776)`, `P@8 +0.50pp (13/12, p=1.0000)`, `P@8 vs A1 +12.50pp (29/4, p=1.09e-5)`; `vs A2`: `P@8 +3.50pp (p=0.2295)`, `U +3.50pp (p=0.1892)`, `P@1 -2.50pp (p=0.4731)`; `vs A3B`: `P@8 +5.50pp (20/9, p=0.0614, [0.0,+10.5])`, `U +5.50pp (20/9, p=0.0614, [+0.5,+10.5])`; `vs A4`: `P@1 +5.50pp (20/9, p=0.0614, [+0.5,+10.5])`, `P@8 -1.00pp (p=0.8388)`; `vs B4`: `P@1 -1.50pp (p=0.6476)`, `ZS -2.00pp (p=0.3877)`, `rep3 -2.50pp (p=0.3593)`, `P@8 -2.50pp (7/12, p=0.3593, [-7.0,+1.5])`, `U -2.00pp (p=0.4807)`. **Ensemble `B4 ∪ A5`:** `Pass@8 = 129/200 (64.50%, +7 A5-only)`, full `Union = 132/200 (66.00%)`.
- **Kill Gates (`artifacts/v2b2_kill_gates_receipt.json`, `payload_sha256: 1e2e6dfd8a0c2babf13ddafa9c09fac35f9cbe7b6f1e976ca152ef62302b0c35`):**
  - **`KG-V2B2-1` (`FAIL`):** `zero_ooms=True`, `tampered<=20=True (7)`, `accepted_axiom=0`, `accepted_tamper_sorry=0`, `protocol_complete_6_of_6=False (5/6)`.
  - **`KG-V2B2-2` (`FAIL`):** `single_mode<=30%=True (8.91%)`, `distinct>=260=True (311)`, `pass1>=41%=False (36.5%)`, `pass1_p<0.005=False (0.0192)`, `zero_shot>=39%=False (36.5%)`.
  - **`KG-V2B2-3` (`FAIL`):** `pass8>=64%=False (58.5%)`, `pass8>=B4+3pp=False (-2.5pp)`, `pass8_vs_a0_p<0.05=False (1.0)`, `repair3>=53.5%=False (47.5%)`, `union>=65.5%=False (60.5%)`.
  - **Overall Verdict:** **`FAIL_CLOSED`** (mechanistic cause: `5x`-LR `1/\sqrt{c}` over-deconcentration of `B4` + `56.6%` Eriksson combinatorics domain shift + `5/6` wall-budget exit).

## 4. Phase-4 Independent Local Re-Verification & Separated 3-Phase H200 NVML
- **Local `leanchecker --fresh` (`modal_sgq4_v2b2_scaled_rlvr.py --reverify-local`, `workers=1`, `host_resource_guard.py --pool lean`, `ORPHAN=0`):**
  - **`343/343 (100.0%)`** unique accepted `A5` proofs across all `121` union theorems passed `leanchecker --fresh RC=0` (`0` failed, `0` axiom violations, `121/121` RO prefix cache in `34.617s`, `150.98s` wall, `104.22 MiB` peak self RSS `< 150 MiB`, adapter SHA cross-checked `b3d7af8e`, `artifacts/v2b2_local_reverify_report.json` `payload_sha256: a320d6365dee94ec5f77ed623f62856074e67c618169a2bbb71b197be418cd8a`).
- **Separated 3-Phase Sustained H200 NVML (`77,152/77,152 = 100.0%` valid, `0` fail, `all_phases_complete=true`):**
  - **Rollout (GPU-only, 5 iters):** `15,773/15,773`, `875.14s`, `189.957 W` avg (`712.823 W` max), `37.47°C` mean (`60.0°C` max), `166,239.72 J` (`46.178 Wh`), `397,313` tok -> **`0.418410 J/tok`** (`2.3900 tok/J`).
  - **Train (`Dr. GRPO`, 5 iters):** `47,615/47,615`, `2,623.14s`, `194.941 W` avg (`321.323 W` max), `39.21°C` mean (`46.0°C` max), `511,358.12 J` (`142.044 Wh`), `2,371,188` tok -> **`0.215655 J/tok`** (`4.6370 tok/J`).
  - **Eval (`n=200` `test_pure_init`):** `13,764/13,764`, `744.92s`, `182.454 W` avg (`714.721 W` max), `38.84°C` mean (`59.0°C` max), `135,913.83 J` (`37.754 Wh`), `260,180` tok -> **`0.522384 J/tok`** (`1.9143 tok/J`).
  - *NVML Disclaimer:* "Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."

## 5. Exact Settled Modal Billing, Cleanup & Sealed Artifacts (`--profile ahraz-arifuddin` ONLY, `mlabs $0`)
- **`ap-S0109af98wX8oF5TUCxqrk` (`modal --profile ahraz-arifuddin billing report --start 2026-12-07 --end 2026-12-08 --json`):** **`$9.962063` exact settled** (`$9.96206310`; `$10.1781` all-in bound / `$7.3754` GPU cons **`<= $12.00` conservative cap**).
- **Cumulative `EXP-SGQ4` (`S0 + S1 + S1B + V2 + V2B-1 + V2B-2`):** **`$45.263539` exact settled** (`$35.301476` prior + `$9.962063` V2B-2; `$41.9908` ledger cons **`<= $107.00` global ladder cap**; updated remaining Modal balance **`~$152.41`**).
- **Post-Exit Teardown:** `modal --profile ahraz-arifuddin app list` -> `ACTIVE_APPS=0` (`state: stopped, tasks: 0`); `container list` -> `[]`; `MODAL_SPEND_RECEIPT_V2B2_SCALED_RLVR.json` (`payload_sha256: b0838ffa`) confirms `active_apps_post_teardown: 0`, `teardown_verified_zero: true`.
- **Key Artifact File Digests (`studies/siligoedel-qwen4/`):**
  - `FINDINGS_V2B2_SCALED_RLVR.md`: `50b3e5c6d2bdda65915b1b3dbd417ffd7dca1201440be748f8d3a8e52de4acba`
  - `PREREG_SGQ4_V2B2_SCALED_RLVR.json`: `b1eac5f0dba1c971cbf5068f21be6307714377ed724986a1d558b2998055b6d2`
  - `sgq4_v2b2_scaled_rlvr.py`: `512ef2377709f5396c254758a00aa18e814ab1a5905becddacfa09449d4db640`
  - `modal_sgq4_v2b2_scaled_rlvr.py`: `abbbf0db4a068d94459b25ff3771358c271b589235ed0d8724c5b34329451e61`
  - `test_sgq4_v2b2_scaled_rlvr.py`: `c31acf71767ddc57b512a2cb68f536b6725233ff608cf9ea31c8710ac81fae08`
  - `artifacts/v2b2_eriksson_mit_pure_init.json`: `03e2c6560b468c9bb6876b5e3a759d4bd289480e16d9011d4b9fbf34967b6a67` (`payload: a7a81d99`)
  - `artifacts/v2b2_test_report.json`: `7339981bc7368167e76ef8ca3ef44e40ec6fa8b580b6db884438ef9b454acfd7` (`payload: 0a375ae1`)
  - `artifacts/v2b2_dry_run_plan.json`: `1a8a9bc8d4eb6478b9b1ec8c45919e6b17c04c3c89c366e21aca051ee0dac458` (`payload: 0d402caa`)
  - `artifacts/v2b2_live_h200_result.json`: `05b9cb9e03d908ab245726a42b5dd17bec7d2b84426559af3a56876c72c61162`
  - `artifacts/v2b2_kill_gates_receipt.json`: `3ff8dc91be8cab38e9b3cc5726d6618dc3805856d2572be5fcc4a8b135e6e199` (`payload: 1e2e6dfd`)
  - `artifacts/v2b2_verified_test_proofs.json`: `a9e37e367be2804c5215f0366b5552cb62ee737ec58e11a539516ff5e966a0d8` (`payload: 899d3d13`)
  - `artifacts/v2b2_local_reverify_report.json`: `a9669574f10d5537642c261a3d8d9d94295829770f4465feb0cb6ebf75a345b3` (`payload: a320d636`)
  - `artifacts/MODAL_SPEND_RECEIPT_V2B2_SCALED_RLVR.json`: `19cd77bf18b47ecb28579301fef2a13365ca4e5fbaf6105049bbfcfffd5ca717` (`payload: b0838ffa`)
  - `artifacts/modal_spend_ledger.json`: `ba437626d495811fd64c7da75f253bd52c28def07678aa9a303d3345d2281ed3`
