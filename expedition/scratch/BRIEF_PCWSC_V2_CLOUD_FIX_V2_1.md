# Brief: `pcwsc-v2-cloud-fixer` (`EXP-PC-WSC-V2.1-CLOUD` — Close ALL 3 P0 + 9 P1 + Upgrade to 2026 Frontier Models, `$0` Spend)

## Mission
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `$HOME/Projects/expedition/verification/reports/AUDIT_PCWSC_V2_CLOUD_PRESPEND_DEC06.md` (bounded `<=120L` slices) + `studies/pc-wsc-v2-cloud/` (`<=120L` slices).
Close **ALL 3 P0s and ALL 9 P1s** from the blinded pre-spend audit AND apply the **PI's 2026-12-06 Standing Directive (ZERO legacy `Qwen2.5` / `SmolLM2`)** via a formal **`PREREG_AMENDMENT_V2_1`** (keep locked V2 `PREREGISTRATION.md` untouched, log `PREREG_AMENDMENT_V2_1.md` SHA-256 in `verification/AUDIT_LOG.md`). **STRICTLY `$0.00` live spend (`0` Modal runs/deployments!).**

## Mandatory Target Model Upgrade (`PREREG_AMENDMENT_V2_1`)
- Remove legacy `Qwen2.5-1.5B`/`Qwen2.5-3B` from the Modal H200 live sweep completely!
- Replace with **modern 2026 frontier models** (all Apache-2.0/open, zero Meta ToS taint, fast on 1x 141 GiB Modal H200 `--profile ahraz-arifuddin`):
  - **Primary Dense Frontier Model:** **`Qwen/Qwen3.5-9B`** (fits comfortably in ~18 GiB BF16 on H200 -> fast GPU-batched forward + **GPU PyTorch eigendecomposition/Gram** instead of slow CPU `11008^2` loop!).
  - **Cross-Family Frontier Model:** **`google/gemma-4-E4B-it`** (or **`google/gemma-4-E2B-it`** — verify exact `transformers` Gemma-4 architecture loading in `--torch-selftest` with explicit layer/module discovery and clean exception handling, NO uncaught Gemma-4 crashes!).
  - **Optional MoE Frontier Probe (bounded single-layer / router proof-of-concept if within `<$12` budget):** **`Qwen/Qwen4-35B-A3B`** (Apache-2.0) — OR explicitly scope V2.1 to `Qwen/Qwen3.5-9B` + `google/gemma-4-E4B-it` with tight wall-clock budgeting (`<= 12 min` total H200 time = `~$0.90`, well inside the `$12` hard cap and `1800s` timeout!) so **every single `N_cal` point completes without silent truncation**!

## Mandatory Closures for ALL 3 P0s + ALL 9 P1s
1. **`P0-1` (Runtime Feasibility & Zero Silent Dropping):**
   - Vectorize calibration activations in GPU batches (NOT 704 sequential forwards per `N_cal`) and compute `G_benign`, `G_harm`, `G_dual`, and EF projections **on GPU in float64/float32** (NOT a CPU `d_ff^2` loop!).
   - Derive exact wall-clock budget analytically and validate scaling in `--torch-selftest` (confirming total wall time `<= 0.5 * timeout` for the full `N_cal` grid); **fail closed (`RC != 0`)** if ANY scheduled `(model, N_cal)` grid point is skipped or dropped!
2. **`P0-2` (Zero Hardcoded/Tautological Certs):**
   - Delete every hardcoded `cone_bound = min(2500, cb//2)/5000/10000`, every `eps` patch, and every `bits_ok = X <= X` tautology!
   - Compute exact rational bounds directly from the **actual measured post-compilation Gram/drift residuals & real parameter bit budgets**, passing true preregistered thresholds (`KG-CLOUD-*`) into the Lean `4.36.0` cert emitter so a failing run genuinely FAILS Lean proof checking!
3. **`P0-3` (Real Multi-Second NVML Decode + Prefill Telemetry `KG-CLOUD-5`):**
   - Benchmark sustained batched prefill + multi-token autoregressive decode (e.g., `>= 64` prompts × `>= 64` decode tokens or explicit warm-up + sustained >= 5s NVML window sampling at `50–100ms`, guaranteeing **`>= 30` real NVML samples**), separating `prefill_tok_per_s`, `decode_tok_per_s`, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` cleanly!
4. **ALL 9 P1s:**
   - **App-list fail-closed:** `modal --profile ahraz-arifuddin app list` MUST fail closed (`RC != 0`) on non-zero exit, parse error, or non-empty active apps (never fail-open!).
   - **H4 guard:** Enforce strict model-family/vendor allowlist/blocklist (not brittle `len == 64` hack!).
   - **Crash-proof Spend Receipt:** Wrap Modal execution in `try/finally` that flushes partial/final `SPEND_RECEIPT.json` + cleans up CUDA memory + captures Gemma-4/Lean errors cleanly without losing spend telemetry.
   - **Implement `KG-CLOUD-4` & `KG-CLOUD-5` completely** (zero unimplemented/placeholder gates!).
   - **`pcwsc compile` & `pcwsc verify` End-to-End Parity:** Ensure `pcwsc compile` accepts real HuggingFace/SafeTensors/PyTorch model checkpoints (as well as synthetic fixtures) and emits a **complete standalone Lake project** (with whitelisted `lakefile.toml`, `lean-toolchain`, `.lean` cert, and manifest) that **`pcwsc verify`** verifies directly via live `lake build` + `leanchecker --fresh` (`RC=0`)!
   - **Strong `weights_sha256`:** Hash full weight tensors (or verified SafeTensors shard SHA-256 manifest, not a weak sample slice!).
   - **True Full-Rank 8-Dir Adversarial Cone:** Construct genuine `rank = 8` (full 8 linearly independent directions, verified by SVD/QR rank assertion `== 8`, NOT degenerate `rank <= 4`!).
   - **Full Dynamic `down_proj` / Target Projection Compilation:** Do NOT leave half of `down_proj` static; compile and verify the complete targeted projection cleanly.
   - **Close ALL 7 live-repro AST/oracle bypasses** listed in `AUDIT_PCWSC_V2_CLOUD_PRESPEND_DEC06.md` + add explicit `R5` negative regression tests reproducing all 7 exploits and confirming fail-closed `RC != 0`!

## Hardened Verification (`profiles/engineer.md`, `$0` Spend)
- Run `--cpu-selftest` and `--torch-selftest` (strictly CPU / mock models, `<1 GiB` RAM, ZERO live Modal calls, `modal --profile ahraz-arifuddin app list == []`).
- Run `3x -I` deterministic oracle + `pcwsc verify --check`, `unittest` (`-I -B`, `-I -O -B`, `-I -B -W error`, ALL new `R5` regression tests passing!), `4/4` live `leanchecker --fresh RC=0` (`[]` literal axioms on every theorem, `--static-lean` fails closed `RC != 0`), `SHA256SUMS` updated & verified, `aletheia audit-check studies/pc-wsc-v2-cloud --safety-scan` PASS, `0` home paths, `0` `.pyc`/`.lake`/weights.
- Write concise receipt to `$HOME/Projects/expedition/scratch/PCWSC_V2_1_CLOUD_FIX_RECEIPT.md`.
- End your FINAL turn with `post_message` (`<=8L`, `<=1,500 B`, `[done]`, receipt path + SHA-256 + every P0/P1 closed + verification counts) + `swarm_wait` in the same turn.
