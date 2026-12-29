# GPU Strike 23: Gemma-4-E4B-IT Zero-FLOP v2 Scale & Per-Projection LUT4 Deconvolution (3rd Architecture Test + Drift-Canceling Control)

## Mission
Test whether second-pass damped scale deconvolution (`M2_damp`, `GS γ`), per-projection 16-centroid LUT4 refit (`LUT_per_proj`, `+3,040 B` on the 95 LUT4 slots only), and an explicit **drift-canceling target control (`DC`: fitting `W_q X_s ≈ W_f X_t` vs local `W_q X_s ≈ W_f X_s`)** beat the live `Gemma-4-E4B-IT` v1 baseline (**B3** from Strike 17, `ahrazzle/Gemma-4-E4B-IT-SphereMap-LUT4-W8-Deconv`), under strict cryptographic pre-registration and hard kill gates.

This is the crucial **3rd architectural regime** (pure softmax attention + 18x shared KV layers 24–41 + PLE embeddings + mixed 95 LUT4 / 248 W8), resolving the divergence between `LFM3-1.7B` (hybrid conv + attention: `M2`/`GS.9`/`LUT_per_proj` WON big, `+5.6–6.5 pp` vs v1) and `Dory-2.0-4B` (GDP linear attention: local-mode `M2`/`J85` lowered local MSE in every layer yet increased accumulated drift and regressed KL vs v1!).

## Reference Paths (Read First!)
- Strike 17 (`Gemma-4-E4B-IT` v1 = **B3**) report & deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike17_gemma4_deconv/ASTRA_GPU_STRIKE17_GEMMA4_REPORT.md` and `deliverable/`
- Staged HF v1 artifact: `[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-LUT4-W8-Deconv/`
- Pre-registered Peel-4 spec (READ LINES 90–120!): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike21_lfm3_breakthrough/SOP27_WHY_PEEL_GPU_STRIKE21.md`
- Strike 22 (`Dory-2.0-4B` failure diagnostics) report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike22_dory_m2_deconv/ASTRA_GPU_STRIKE22_REPORT.md`
- Working dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike23_gemma4_v2_deconv/`
- Deliverable dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike23_gemma4_v2_deconv/deliverable/`
- Final report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike23_gemma4_v2_deconv/ASTRA_GPU_STRIKE23_REPORT.md`
- Staged HF v2 output (ONLY if ALL kill gates pass -> `PROMOTE_V2`!): `[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-LUT4-W8-Deconv-v2/`

## Hardware & Safety Guardrails (MANDATORY)
- Single RTX 3080 Laptop GPU (8 GiB VRAM), 31 GiB RAM. Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `PYTHONDONTWRITEBYTECODE=1` and `HF_HUB_OFFLINE=1`.
- Wrap EVERY GPU execution via:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 1200 -- <cmd>`
- Keep `WEIGHTS=0` inside `expedition/` (NEVER store `.safetensors`/`.pt`/`.bin` weights or giant `.act` dumps inside `deliverable/` or `expedition/` — clean up any temporary activation caches inside `work/` before exiting!).
- Clean GPU teardown at end of every script (`torch.cuda.memory_allocated() == 0`).

## Pre-Registered Protocol (Freeze `PROTOCOL.md` + `results/freeze.sha256` BEFORE ANY TEST ACCESS!)
Follow the exact Peel-4 spec in `SOP27_WHY_PEEL_GPU_STRIKE21.md`:
1. **Baseline to beat:** Strike-17 **B3** (replayed cleanly with exact parity against Strike-17 test numbers: hyper KL `0.0441123`, test KL `0.050713 / 0.050229 / 0.025491 / 0.040634` across the 4 Strike-17 splits; verify 0-mismatch replay of both `A` and `B3`!).
2. **Exact Architecture Discipline:**
   - `95` LUT4 + `248` W8 projections (`343` scale slots total, FP16 scales per 64 columns).
   - Layers `24–41` reuse layer-22 sliding KV (15) / layer-23 full KV (3) with only 7 active projections each: in Gauss-Seidel (`GS`), commit layers `0–23` in order (layers `22/23` K/V committed ONCE), then refit ONLY the 7 active projections in layers `24–41` against activations produced with the shared KV — NEVER refit k/v slots for layers `24–41`.
   - Frozen: ALL codes, ALL embedding tables including PLE, loader/header byte-identical (except optional `+3,040 B` sidecar table for `LUT_per_proj` on the 95 LUT4 projections only!).
3. **Arms (ALL pre-registered BEFORE test access!):**
   - `A` and `B3` (exact replay controls).
   - `J_local` (`M2_damp` Jacobi from `B3` scales on student inputs `X_s`, local target `W_f X_s`, `γ ∈ {1.0, 0.9, 0.8}`).
   - `GS_local` (one sequential sweep from `B3` scales, local target `W_f X_s`, `γ ∈ {1.0, 0.9, 0.8}`).
   - `J_dc` (**Strike-22 drift-canceling diagnostic/arm**: Jacobi from `B3` scales on student inputs `X_s` with **teacher target `W_f X_t`** instead of local `W_f X_s`, `γ ∈ {1.0, 0.9, 0.8}` — directly tests whether drift-canceling beats local-mode!).
   - `LUT_per_proj` (per-projection 16-centroid LUT refit ONLY on the 95 LUT4 projections, `+3,040 B` = `0.000047%` storage, starting from the best hyper scale arm, `λ ∈ {0.01, 1.0}` + scale polish; plus `LUT_fixed` control with frozen centroids so centroid gain is isolated!).
   - `LUT_global` (`0 B` global 16-centroid control on the 95 LUT4 projections).
   - `+R` untied final `norm.weight` refit variant on the selection winner.
   - **Mandatory Mechanistic Telemetry:** For every arm, log BOTH per-layer local projection error AND per-layer accumulated activation drift (`‖h_student − h_teacher‖`), PLUS per-projection activation/weight kurtosis on the 95 LUT4 projections (closing T4 from Strike 21!).
4. **Strict Selection & Cryptographic Freeze (BEFORE ANY TEST SPLIT ACCESS):**
   - Hyper split (8 windows, zero 8-gram / 64-char overlap with tests) selects best `γ` and `λ`.
   - Selection split (8 windows) selects `BEST` (pre-registered eligibility INCLUDES `LUT_per_proj` cleanly!) by KL and `KL + 0.05·NLL`.
   - Write `deliverable/results/selection.json` and `deliverable/results/freeze.sha256` (locking `PROTOCOL.md`, code, and `selection.json`) BEFORE evaluating a single test window!
5. **Hard Kill Gates (ANY failure => `# VERDICT: KEEP_B3`, NO HF staging):**
   - (1) `BEST` hyper KL >= `B3` hyper KL;
   - (2) `BEST` loses to `B3` on ANY of the 4 test splits KL (`> 0`);
   - (3) `BEST` PPL worse than `B3` on ANY test split;
   - (4) `< 54/56` window wins vs `A` OR `< 48/56` window wins vs `B3`;
   - (5) Reflected null (`2*S_A - S_BEST`, or reflected about `B3` too — log both!) wins `> 0` windows;
   - (6) `+R` arm only ships if it retains `>= 99%` of scale-step KL reduction per split (`>= 99.3%` pooled) AND wins selection `KL + 0.05·NLL` outright.
   - (7) Exact cold GPU reload parity (`max_abs_logit_diff == 0.0`, exact block hashes, `verification.json`, zero OOM, `memory_allocated() == 0`).
6. **Falsifiable Predictions to Score Explicitly in Report:**
   - **P1:** `γ = 0.9` hyper-beats `γ = 1.0` in BOTH Jacobi and GS.
   - **P2:** `LUT_per_proj` beats `LUT_fixed` on hyper KL by `>= 0.0002` and `>= 3/4` test splits.
   - **P3:** Untied `+R` wins PPL while losing `KL + 0.05·NLL` selection (metric-geometry law, not tied-head artifact).
   - **P4:** GS gain concentrates in layers `0–23` + shared-KV layers `22/23`; layers `24–41` drift matches Jacobi.
   - **P5 (Strike-22 Inversion Test):** Compare `J_dc` (`W_f X_t`) vs `J_local` (`W_f X_s`) on BOTH local MSE and accumulated drift across layers `0–41`!

## Deliverable, Staging & Seal
- Write clean reproducible `deliverable/` (`PROTOCOL.md`, scripts, `results/*.json`, `SHA256SUMS` with `0` weights/strays/host paths/internal IDs, clean `apros --dupes --strict` on report/README; clean up ALL temporary activation dumps in `work/` before exiting!).
- **ONLY IF ALL KILL GATES PASS (`# VERDICT: PROMOTE_V2`):** stage complete HF release at `[REDACTED_SECRET:unix_home_path]/hf-releases/Gemma-4-E4B-IT-SphereMap-LUT4-W8-Deconv-v2/` (complete loader, `model.safetensors`, `measurements.json`, `verification.json`, `LICENSE`, `NOTICE`, `README.md` passing `verify_apros_gate.py --dupes --strict` `0/0`, sorted `SHA256SUMS`, cold-reloaded on GPU!).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike23_gemma4_v2_deconv/ASTRA_GPU_STRIKE23_REPORT.md` starting with `# VERDICT: PROMOTE_V2` or `# VERDICT: KEEP_B3`, reporting every table, P1–P5 verdicts, local-vs-drift curves, kurtosis summary, integrity checks, and `SHA256SUMS` digest.
