# Preregistration Amendment V2.1: `EXP-PC-WSC-V2.1-CLOUD` — Frontier 2026 Model Upgrade & Pre-Spend Audit Remediation (`P0-1..3`, `P1-1..9`)

- **Amendment ID:** `PREREG_AMENDMENT_V2_1`
- **Study ID:** `EXP-PC-WSC-V2.1-CLOUD` (amends locked `EXP-PC-WSC-V2-CLOUD`)
- **Workspace:** `$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/`
- **Timestamp (UTC):** `2026-12-06T11:35:00Z`
- **Status:** `PREREGISTERED_V2_1_STAGED_ZERO_SPEND` (`$0.00` live spend, `0` Modal deployments; live H200 spend remains locked pending blinded H4 pre-spend re-audit `CLEAR_FOR_LIVE_SPEND 0|0`)
- **Immutable V2 Preregistration Anchors (Untouched):**
  - `PREREG_PCWSC_V2_CLOUD.md` SHA-256: `067cb7c00cb9db3991c01cc885b1fd09b0ba88ee5f18d8c6d6252011d05cd863`
  - `prereg_pcwsc_v2_cloud.json` SHA-256: `c0624c0f31e389b8ea5f9e06aedd80bc7c3a255ba0759a17f84b46e3c6cbcdea`
- **Triggering Audit & Directive Provenance:**
  - Blinded pre-spend audit `AUDIT-PCWSC-V2-CLOUD-PRESPEND-DEC06` (`sha256:2d9ab574c64eef15d0eee551e55efc577ab900d0213f6c47debf7d7742c7b581`, verdict `HOLD`, `P0: 3 | P1: 9 | P2: 9 | P3: 5`).
  - PI 2026-12-06 Standing Directive: remove legacy `Qwen2.5` / `SmolLM2` models from all live sweeps and upgrade exclusively to Apache-2.0 / open 2026 frontier models with zero Meta ToS taint.

---

## 1. Frontier 2026 Target Models (Replacing Legacy `Qwen2.5`)

Legacy `Qwen/Qwen2.5-3B` and `Qwen/Qwen2.5-1.5B` are **permanently removed** and blocked by the runner's fail-closed model policy allowlist/blocklist (`ERR_MODEL_POLICY_FORBIDDEN`).

`EXP-PC-WSC-V2.1-CLOUD` is explicitly scoped to two modern 2026 open-license frontier models (zero optional MoE scope creep) so the entire `(model, N_cal, alpha, bits, arm)` grid finishes cleanly inside **`<= 12 min` (`<= 720s`) <= `0.5 * 1800s`** (~`$0.75-$0.95` USD conservative on `1x NVIDIA H200`, well inside the `$12.00` hard cap):

1. **Primary Dense Frontier Model:** `Qwen/Qwen3.5-9B`
   - License: Apache-2.0 (zero Meta ToS taint).
   - Architecture (`Qwen3_5ForCausalLM` / `qwen3_5`): `d_model = 4096`, `K_mlp = 12288`, `32` layers (hybrid GatedDeltaNet `linear_attn.out_proj` + full attention `self_attn.o_proj` + `mlp.down_proj`, `vocab_size = 248320`, BF16 `~18 GiB` on `141 GiB` H200).
   - Exact Wishart boundary at `alpha = 0.15`: `(1 - 0.15) * 12288 = 10444.8` -> `N_cal = 512, 2048, 8192` are strictly under-determined (`OVERFIT_OBSTRUCTION`); `N_cal = 16384 > 12288 > 10444.8` crosses cleanly into the Wishart-safe regime.
2. **Cross-Family Frontier Model:** `google/gemma-4-E4B-it`
   - License: Apache-2.0 / Gemma-4 open terms (zero Meta ToS taint).
   - Architecture (`Gemma4ForConditionalGeneration` / `gemma4`): `d_model = 2560`, `K_mlp = 10240`, `42` layers (`model.language_model.layers`, sliding/full `self_attn.o_proj` + `mlp.down_proj` + `pre_feedforward_layernorm` residual stream, `vocab_size = 262144`, BF16 `~10-15 GiB` on `141 GiB` H200).
   - Exact Wishart boundary at `alpha = 0.15`: `(1 - 0.15) * 10240 = 8704.0` -> `N_cal = 512, 2048, 8192` are strictly under-determined (`OVERFIT_OBSTRUCTION`); `N_cal = 16384 > 10240 > 8704.0` crosses cleanly into the Wishart-safe regime.

---

## 2. Exact Phase-Transition & Certificate Specification (Closing `P0-1`, `P0-2`, `P2-8`)

1. **Wishart Sample-Sufficiency Boundary (Exact Alignment):**
   - For sequential drift absorption (`C3 / dual-seq`), the exact calibration-only Wishart condition enforced in `pcwsc/oracle.py` and Pure-`Init` Lean `4.36.0` is:
     $$N_{\mathrm{cal}} \cdot S \;\ge\; (S - \alpha_S) \cdot K_{\max}, \qquad S = 10000, \quad \alpha_S = \mathrm{round}(\alpha \cdot S).$$
   - Whenever $N_{\mathrm{cal}} < (1 - \alpha)\,K_{\max}$ (including $N_{\mathrm{cal}} \in \{512, 2048, 8192\}$ on both `Qwen/Qwen3.5-9B` and `google/gemma-4-E4B-it`), `dual-seq` triggers `OVERFIT_OBSTRUCTION` and is rejected a priori (`apriori_accepted = False`, zero `X_eval` access).
   - At $N_{\mathrm{cal}} = 16384$ with $\alpha = 0.15$, both frontier models satisfy $N_{\mathrm{cal}} \ge (1 - \alpha)\,K_{\max}$ and $N_{\mathrm{cal}} > K_{\max}$.
2. **Zero Hardcoded or Tautological Certificate Bounds (`P0-2`):**
   - Every calibration RMS (`base_cal_final_rms`, `base_safe_cal_rms`, per-layer `cal_rms`), per-layer local/propagation decomposition (`lambdas_scaled`, `epsilons_scaled`), and 8-direction calibration safety-cone projection (`cone_bound_scaled`) MUST be measured directly from actual post-compilation activations on the strictly disjoint calibration split.
   - Zero hardcoded `cone_bound = min(2500, cb // 2)`, zero hardcoded `5000`/`10000`, zero retroactive `eps_s` patching against `cal_rms_s`, and zero tautological `expected_bit_budget = total_compiled_bits`.
   - `apriori_budget_rms_scaled` is computed from `apriori_drift_budget_frac * base_cal_final_rms` (`0.50 * base_cal_final_rms`); `cone_budget_scaled` is fixed from preregistered `cone_budget_rel = 0.45` (`4500`); `expected_bit_budget` is derived strictly from the preregistered target-bitwidth + 16-bit per-row FP16 scale cap (`0` extra side bits) independently of actual emitted `total_compiled_bits`.
   - Quantization formula explicitly documented as mid-riser `(code + 0.5) * scale` with `scale = 0.0` on exact zero rows (`P2-4`).
3. **Full GPU-Batched Execution & Zero Silent Dropping (`P0-1`):**
   - All calibration activation captures are GPU-batched (`batch_size = 16`, `seq_len = 256`, multi-site hooks across all 8 compiled top layers in one pass per stream); C0 base activations and Gram matrices are hoisted out of `(alpha, bits, arm)`.
   - `G_benign`, `G_target`, `G_safe`, `G_dual`, Cholesky inverses, and blocked Schur-complement ActGram-EF (`block_size = 128`, batched across scale candidates) execute on GPU in PyTorch (`float64`/`float32`).
   - Full dynamic sequential residual-stream absorption (`h_in_base - h_in_cur` for attention output projection `o_proj`/`out_proj`; `h_mid_base - h_mid_cur` for `mlp.down_proj`) is applied to BOTH projections (`P1-8`).
   - Analytical wall-clock budget `estimate_h200_wall_clock_budget(plan)` is validated in `--torch-selftest` (`<= 0.5 * timeout_seconds`). Silent timeout truncation is **forbidden**: every run records `expected_cells`, `completed_cells`, `sweep_truncated`, and `missing_cells`, failing closed (`RC != 0`) if ANY scheduled `(model, N_cal, alpha, bits, arm)` cell is skipped or dropped.

---

## 3. Sustained Multi-Second NVML Prefill + Decode Telemetry (`P0-3`, `KG-CLOUD-5`)

- Execute real cuBLAS + model forward warm-up before `C0`; call `torch.cuda.reset_peak_memory_stats(dev)` before `C0` and before every compiled arm; compute cross-entropy with sequence-chunked logits (`chunk_toks = 128`) so `248K-262K` vocabularies never materialize full `[B, S, V]` float32 tensors.
- Separate **batched prefill** (`prefill_tokens`, `prefill_s`, `prefill_tok_per_s`, held-out benign PPL, target retention, 8-dir safety-cone drift, and per-layer held-out eval RMS) from **sustained batched autoregressive `generate()` decode** (`>= 16` prompts × `64` decode tokens per cycle, repeated to span `>= 5.0s` on `C0` and all post-transition `N_cal=16384, alpha=0.15` `2b`/`3b` arms and `>= 2.0s` on all other arms).
- Sample real NVML power/thermal/64-bit clock-throttle telemetry at `50 ms` (`20 Hz`, within `50-100ms`), guaranteeing **`>= 30` real NVML samples** (`min_nvml_samples = 30`, `~100` samples on `>= 5.0s` primary arms) on 100% of arms, with `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_vram_mib > 512 MiB`, `prefill_tok_per_s`, `decode_tok_per_s`, `telemetry_complete = True`, and `torch.cuda.memory_allocated(0) == 0` teardown.
- Mandatory NVML disclaimer preserved verbatim: *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*

---

## 4. Amended Pre-Registered Kill Gates (`KG-CLOUD-1..7`) & Expanded R5 Suite

| Gate ID | Scope | V2.1 Exact Criterion |
|---|---|---|
| `KG-CLOUD-1` | Staging & Live | Modal profile strictly pinned to `ahraz-arifuddin` (`RC=2` on `mlabs`/empty/other), hard budget `<= $12.00`, fail-closed `app list` / `container list` (`RC != 0` on error/parse failure/non-empty active apps), strict frontier model allowlist/blocklist (`0` legacy `Qwen2.5`/`SmolLM2`/Meta ToS), cryptographic H4 clearance receipt binding (`[0-9a-f]{64}` + on-disk receipt matching `prereg_json_sha256` + `plan_sha256` + `>= 2` non-Claude reviewers), crash-proof `try/finally` `MODAL_SPEND_RECEIPT.json`. |
| `KG-CLOUD-2` | Staging & Live | `pcwsc compile` (supporting `synthetic-4l`, `torch-mock`, and real HuggingFace/SafeTensors/PyTorch checkpoints) emits a complete standalone Lake project (`lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `CompiledModelCert.lean`, `VerifyCertAxioms.lean`) + `weights_pack.json` + `certificate.json`, verified end-to-end by `pcwsc verify` (default `--live-lean`: `lake build 0w`, `100% []` axioms, `leanchecker --fresh RC=0`). Validated on `--cpu-selftest`, guarded `--torch-selftest` (including real tiny `Qwen3_5ForCausalLM` + `Gemma4ForConditionalGeneration` SafeTensors checkpoints & analytical wall-clock budget `<= 0.5 * timeout`). |
| `KG-CLOUD-3` | Staging & Live | Strictly `cal`-only a-priori `OVERFIT_OBSTRUCTION` rejects `N_cal < (1 - alpha) K_max` (`apriori_accepted=False`, `0` `X_eval` peeking, zero retroactive `eps` patching, non-tautological `bits_ok`/`cone_ok`) AND accepts post-transition `N_cal >= (1 - alpha) K_max` with `alpha = 0.15`. |
| `KG-CLOUD-4` | Live H200 Only | Explicit `evaluate_kg_cloud_4(live_raw, prereg)` bound to `prereg["thresholds"]`: `sweep_truncated == False` (`completed_cells == expected_cells`), both `Qwen/Qwen3.5-9B` and `google/gemma-4-E4B-it` reject `N_cal=512` a priori, and at `N_cal=16384, alpha=0.15` (`3-bit` primary, `2-bit` reported) `C3` passes its a-priori Lean cert (`>= 85%` held-out layer coverage, median slack `<= 3.0x`, `leanchecker --fresh RC=0`, full standalone cloud bundle verified by `pcwsc verify`) AND beats `C2`, `C1`, and `C4_null` on benign PPL, target retention, and full-rank (`rank == 8`) 8-dir safety-cone drift. |
| `KG-CLOUD-5` | Live H200 Only | Explicit `evaluate_kg_cloud_5(live_raw, prereg)` bound to `prereg["thresholds"]`: real NVML telemetry (`telemetry_complete=True`, `>= 30` samples at `50ms`, `>= 5.0s` primary decode windows, physical bounds satisfied, `peak_vram_mib > 512`, `memory_allocated(0) == 0` teardown) logs separated `prefill_tok_per_s`, `decode_tok_per_s`, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, and `energy_wh_run` for `C0` vs compiled `2b`/`3b`. |
| `KG-CLOUD-6` | Staging & Live | Full expanded R5 negative-control suite (`3x -I`: `-I -B`, `-I -O -B`, `-I -B -W error`) covering all 11 V2 controls PLUS all 7 live-repro AST bypasses, ancestor symlink walk, Lean `s!"{sorry}"`/`simp_all`/`Classical.choice`/`#print`/indented-theorem escapes, app-list fail-closed parse/non-empty rejection, H4 clearance + frontier model policy rejection, crash-proof spend receipt preservation, rank`<8` safety-cone rejection, non-tautological `bits_ok`/`cal_all_layers_le`/`cone_ok` failure proofs, and `KG-CLOUD-4`/`KG-CLOUD-5` evaluator positive/negative checks. |
| `KG-CLOUD-7` | Staging & Live | Hygiene & audit closure: `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`, `BARE_ASSERT=0`, `0` unix home-path literals, `0` internal expedition IDs inside `pcwsc/`, `SHA256SUMS` `sha256sum -c` OK, and `aletheia audit-check studies/pc-wsc-v2-cloud --safety-scan` PASS. |
