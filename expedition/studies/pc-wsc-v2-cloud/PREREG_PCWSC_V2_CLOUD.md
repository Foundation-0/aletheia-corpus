# Preregistration: `EXP-PC-WSC-V2-CLOUD` — Modal H200 Phase-Transition Scale-Up & Turnkey Proof-Carrying Weight-Space Compiler (`pcwsc`)

- **Study ID:** `EXP-PC-WSC-V2-CLOUD`
- **Workspace:** `$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/`
- **Timestamp (UTC):** `2026-12-06T10:25:00Z`
- **Status:** `PREREGISTERED_STAGED_ZERO_SPEND` (locked prior to any live cloud execution; `$0.00` live spend, `0` Modal deployments until blinded H4 pre-spend audit issues `CLEAR_FOR_LIVE_SPEND 0|0`)
- **Cloud Compute & Hard Budget Guardrail:**
  - **Modal Profile (HARD INVARIANT):** Strictly pinned to `--profile ahraz-arifuddin`. Every runner entrypoint and subprocess MUST assert active/configured profile equals `ahraz-arifuddin` and fail closed (`sys.exit(2)`) on `mlabs` or any other profile.
  - **Target GPU:** Single ephemeral `1x NVIDIA H200` (`141 GB HBM3e`, `$4.54/hr` standard / `$5.00/hr` conservative accounting).
  - **Hard Cost Cap:** `<= $12.00` USD total across the full live sweep (expected single-pass runtime `8-15 min`, estimated cost `$0.65-$1.25`, hard container timeout `<= 1800s` capping worst-case single invocation at `<= $2.50`).
  - **Teardown Invariant:** Verify `modal --profile ahraz-arifuddin container list` returns `0` active containers and `modal --profile ahraz-arifuddin app list` leaves `0` standing deployments post-run.
- **Local Staging Guardrails:**
  - All local PyTorch `--torch-selftest` invocations execute CPU-only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) wrapped via `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 180`.
  - Zero reads or prints of `chabi/*` or `credentials.toml`.
  - Zero internal expedition identifiers (`Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#7xxx`) and zero unix home-path literals inside the standalone `pcwsc/` CLI package.

---

## 1. Scientific Motivation & Continuity from Prior Findings

Prior offline `SmolLM2-360M` studies established two complementary, verified facts:
1. **Dual-Gram Joint-Nullspace Dominance (`G_dual`):** Weighting activation-Gram error feedback by `G_dual = G_benign + lambda_tgt * G_target` (`lambda_tgt = 1.0`, extended with `lambda_safe * G_safe` for 8-direction adversarial safety-cone protection) eliminates target-subspace cannibalization without extra stored weight bits.
2. **Sequential Depth `OVERFIT_OBSTRUCTION`:** On small calibration budgets (`N_cal = 738 < K = 2560`), sequential drift-absorbing compilation (`PC-WSC-Seq`) overfits the calibration manifold and breaks its strictly `cal`-only a-priori telescopic certificate (`8/24` layers on `SmolLM2-360M`), whereas in the Wishart-safe synthetic regime (`N_cal = 16K`) it beats static compilation across `10/10` seeds and passes its a-priori certificate `100%`.

`EXP-PC-WSC-V2-CLOUD` tests the exact phase-transition boundary between these two regimes on real multi-billion-parameter LLMs on Modal `1x H200`, measures real NVML hardware energy and decode physics, and delivers a turnkey proof-carrying compiler CLI (`pcwsc compile` / `pcwsc verify`) emitting standalone Pure-`Init` Lean `4.36.0` (`[]` axioms) certificates checked by `leanchecker --fresh`.

---

## 2. Falsifiable Hypotheses & Matched Null Controls

### Hypothesis `H-CLOUD-1` (Phase-Transition Crossing on Real Multi-Billion Models)
- **Models:**
  - **Primary Dense Model:** `Qwen/Qwen2.5-3B` (`d_model = 2048`, `K_mlp = 11008`, `36` transformer layers, ungated BF16).
  - **Fast Calibration Sanity Model:** `Qwen/Qwen2.5-1.5B` (`d_model = 1536`, `K_mlp = 8960`, `28` transformer layers, ungated BF16).
  - **Optional MoE Extension Hook:** `google/gemma-4-26B-A4B-it` / `google/gemma-4-E4B-it` (executed only if `--include-moe` is enabled and weights load cleanly without gated-token failures; never blocks primary `Qwen2.5` evaluation).
- **Controlled Phase-Transition Grid:**
  - Calibration token counts: `N_cal in {512, 2048, 8192, 16384}` (strictly disjoint from held-out benign eval, target eval, and 8-direction safety-cone eval splits; zero `X_eval` peeking).
  - Ledoit-Wolf shrinkage coefficients: `alpha in {0.0, 0.15}` applied to the normalized Dual-Gram:
    $$G_{\mathrm{dual},\alpha} = (1 - \alpha)\,\widehat{G}_{\mathrm{dual}} + \alpha\,\frac{\operatorname{tr}(\widehat{G}_{\mathrm{dual}})}{K}\,I_K, \qquad \widehat{G}_{\mathrm{dual}} = \widehat{G}_{\mathrm{benign}} + \lambda_{\mathrm{tgt}}\,\widehat{G}_{\mathrm{target}} + \lambda_{\mathrm{safe}}\,\widehat{G}_{\mathrm{safe}}$$
    with pre-registered fixed weights `lambda_tgt = 1.0`, `lambda_safe = 4.0` (zero tuning on eval).
  - Quantization bitwidths: `bits in {2, 3}` (block-16 `Had163` Walsh-Hadamard pre-rotation + symmetric quantization + FP16 per-row scale, zero uncounted metadata bits).
- **Experimental Arms (Exact Equal Bit Budget for Quantized Arms `C1..C4_null`):**
  - `C0`: FP16/BF16 unquantized base reference.
  - `C1`: Unprotected Round-To-Nearest (`RTN`, `2b`/`3b`).
  - `C2`: Static `PC-WSC` Dual-Gram `G_dual` (`2b`/`3b`, `lambda_tgt = 1.0`, no sequential drift absorption).
  - `C3`: Sequential Drift-Absorbing `PC-WSC-Seq` (`G_dual` + Ledoit-Wolf shrinkage `alpha` + `Had163` pre-rotation, `2b`/`3b`).
  - `C4_null`: Matched-null random orthogonal projection of identical rank and bitwidth (deterministic seeds).
- **Falsifiable Prediction (`H-CLOUD-1` vs `H0-CLOUD-1`):**
  1. **Under-Determined Rejection (`N_cal = 512 < K`):** `C3` triggers the exact `OVERFIT_OBSTRUCTION` condition and is **rejected a priori** by the strictly `cal`-only Lean `4.36.0` certificate (`apriori_accepted = False`, `0` `X_eval` peeking).
  2. **Phase-Transition Crossing (`N_cal: 2048 -> 8192 -> 16384`, `alpha = 0.15`):** At `N_cal = 16384` with `alpha = 0.15` (`N_cal > K_mlp = 11008` on `Qwen2.5-3B` and `N_cal > K_mlp = 8960` on `Qwen2.5-1.5B`), `C3` crosses the phase boundary, **passes** the `cal`-only a-priori Lean `4.36.0` certificate (`apriori_accepted = True`, held-out layer coverage `>= 85%`, median slack `<= 3.0x`), AND strictly beats `C2` (static `PC-WSC`), `C1` (`RTN`), and `C4_null` (matched random orthogonal null) on:
     - Held-out benign perplexity (`PPL(C3) < PPL(C2) < PPL(C1)` and `PPL(C3) < PPL(C4_null)`),
     - Target-subspace retention (`target_retention(C3) > target_retention(C2), C1, C4_null`), AND
     - Worst-case 8-direction adversarial safety-cone drift (`cone_drift(C3) < cone_drift(C1), C4_null` and within the certified a-priori cone bound).
  3. **Null (`H0-CLOUD-1`):** If `C3` at `N_cal = 16384, alpha = 0.15` fails to cross the a-priori certificate boundary OR fails to beat `C2`/`C1`/`C4_null` on benign PPL, target retention, or 8-dir safety-cone drift, record `PARTIAL` or `FALSIFIED` honestly without moving thresholds.

### Hypothesis `H-CLOUD-2` (Real H200 NVML Hardware Energy & Decode Physics)
- Measure real NVIDIA H200 GPU NVML telemetry via `NvmlEnergyMonitor` (guarded by `threading.Lock`, thread join + `not thread.is_alive()` pre-`nvmlShutdown()`, physical sanity bounds, strict `torch.cuda.set_device` warm-up, chunked logits, `torch.cuda.memory_allocated(0) == 0` teardown check):
  - Metrics: `nvml_avg_power_w` (W), `energy_j_per_tok` (J/tok), `energy_tok_per_j` (tok/J), `energy_wh_run` (Wh), `peak_vram_mib` (MiB), `decode_tok_per_s` (tok/s), `telemetry_complete` (bool).
  - Compare `C0` (BF16/FP16 base) vs compiled 2-bit and 3-bit weights (strictly real measured values; zero simulated NVML).
  - Mandatory NVML telemetry disclaimer: *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*

### Hypothesis `H-CLOUD-3` (Turnkey Proof-Carrying Artifact CLI & `leanchecker --fresh`)
- Deliver the standalone `pcwsc` package (`pcwsc/__init__.py`, `pcwsc/cli.py`, `pcwsc/oracle.py`, `pcwsc/compiler.py`, `pcwsc/cert_emitter.py`, `pcwsc/verifier.py`, `pcwsc/README.md`):
  - `pcwsc compile --model <path|id> --bits 2|3 --cal-tokens <N> --shrinkage 0.15 --mode dual-seq --out <bundle_dir>` emits compiled weight metadata/pack, canonical exact-$\mathbb{Q}$ `cal`-only spectral & depth-drift `certificate.json` (`payload_sha256`, `allow_nan=False`), and standalone Pure-`Init` Lean `4.36.0` `CompiledModelCert.lean` (`0` Mathlib, `[]` axioms).
  - `pcwsc verify <bundle_dir> [--live-lean]` verifies strict exact-$\mathbb{Q}$ arithmetic, AST/JSON strictness, `payload_sha256` & Lean file hash binding, builds `CompiledModelCert.lean` in an isolated temp dir (`0` warnings, `100%` literal `[]` axioms), and runs live `$HOME/.local/bin/leanchecker --fresh` (`RC=0`), printing human + JSON verdicts.

---

## 3. Pre-Registered Kill Gates

| Gate ID | Scope | Exact Criterion |
|---|---|---|
| `KG-CLOUD-1` | Staging & Live | Modal profile guard strictly pinned to `ahraz-arifuddin` (fails closed `RC=2` on `mlabs`/other); hard budget cap `<= $12.00`; zero standing deployments (`ACTIVE_APPS=0`, `ACTIVE_CONTAINERS=0`). |
| `KG-CLOUD-2` | Staging & Live | `pcwsc compile` + `pcwsc verify --live-lean` passes end-to-end on both `--cpu-selftest` (synthetic 4-layer transformer) and guarded `--torch-selftest` (mock PyTorch transformer), emitting Pure-`Init` Lean `4.36.0` (`0` warnings, `100% []` axioms, `leanchecker --fresh RC=0`). |
| `KG-CLOUD-3` | Staging & Live | Strictly `cal`-only a-priori `OVERFIT_OBSTRUCTION` rejects `N_cal < K` (`apriori_accepted=False`, `0` `X_eval` peeking) AND accepts post-transition `N_cal >= K` with `shrinkage=0.15` (`apriori_accepted=True`). |
| `KG-CLOUD-4` | Live H200 Only | On `Qwen2.5-3B` and `Qwen2.5-1.5B` at `N_cal = 16384, alpha = 0.15` (`3-bit` primary, `2-bit` reported), `C3` passes its a-priori `cal`-only Lean cert (`>= 85%` held-out layer coverage, median slack `<= 3.0x`) AND beats `C2`, `C1`, and `C4_null` on benign PPL, target retention, and 8-dir safety-cone drift. |
| `KG-CLOUD-5` | Live H200 Only | Real NVML telemetry (`telemetry_complete=True`, `>= 10` samples, physical bounds satisfied, `memory_allocated(0) == 0` teardown) logs `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_vram_mib`, and `decode_tok_per_s` for `C0` vs compiled `2b`/`3b`. |
| `KG-CLOUD-6` | Staging & Live | Full R5 negative-control suite passes `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`): profile guard on `mlabs`, budget guard `>$12`, tampered `payload_sha256`, `X_eval` peeking injection, `N_cal < K` overfit rejection, AST float/div/assert escapes, Lean static escapes, and JSON NaN/dup-key/CRLF/underflow rejections. |
| `KG-CLOUD-7` | Staging & Live | Hygiene & audit closure: `PYCACHE=0`, `0 .lake/`, `ELF=0`, `WEIGHTS=0`, `BARE_ASSERT=0`, `0` unix home-path literals, `0` internal expedition IDs inside `pcwsc/`, `SHA256SUMS` `sha256sum -c` OK, and `aletheia audit-check PASS`. |

---

## 4. Required Local Pre-Spend Verification (Stage 0, `$0.00` Spend)

Before requesting blinded H4 pre-spend clearance (`CLEAR_FOR_LIVE_SPEND 0|0`):
1. Confirm `modal --profile ahraz-arifuddin app list` is empty (`0` apps, `$0.00` spend).
2. Run `modal_pcwsc_v2_cloud.py --cpu-selftest` (synthetic 4-layer transformer phase transition + `pcwsc compile`/`verify --live-lean` + `leanchecker --fresh RC=0`).
3. Run `modal_pcwsc_v2_cloud.py --torch-selftest` wrapped via `host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 180` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`, `strict=True`, `0` silent `.get()` fallbacks, `0` bare `assert`s, live `leanchecker --fresh RC=0`).
4. Run `3x -I` bit-exact parity across `pcwsc/oracle.py`, `test_pcwsc_v2_cloud.py`, and `verify_pcwsc_v2_cloud.py --check`.
5. Verify `SHA256SUMS` and `$HOME/.local/bin/aletheia audit-check` `PASS`.
