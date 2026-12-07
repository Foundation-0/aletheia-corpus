# Stage & Preregister `EXP-PC-WSC-V2-CLOUD` (Modal H200 `ahraz-arifuddin` Phase-Transition Scale-Up + Hackathon CLI `pcwsc compile`/`verify`, `$0.00` Live Spend)

## Strict Rules & Guardrails
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
- **STRICT ZERO LIVE SPEND (`$0.00`):** DO NOT deploy or invoke live Modal GPUs yet! Build, preregister, mock-test locally (`--cpu-selftest` + `--torch-selftest`), and pass `3x -I` + `audit-check` so the harness is ready for blinded H4 pre-spend audit (`CLEAR_FOR_LIVE_SPEND 0|0`)!
- **MODAL PROFILE SAFETY (HARD INVARIANT):** Every Modal command/config MUST explicitly assert/pin `--profile ahraz-arifuddin` and FAIL CLOSED (`sys.exit(2)`) if `MODAL_PROFILE` or active profile is `mlabs` or anything other than `ahraz-arifuddin`! Verify `modal --profile ahraz-arifuddin app list` is empty (do NOT deploy anything!).
- **NEVER read/print `chabi/*` or `credentials.toml`.**
- **HOST GUARD (`K-06`):** Wrap ANY local PyTorch mock selftest via `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 4 --timeout-seconds 180 -- env CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B ...`.
- **ZERO INTERNAL IDS IN `pcwsc` CLI / PUBLIC DOCS:** Keep the `pcwsc` CLI package clean and ready for `Moissanite-Labs/pc-wsc` (use `apros` discipline for README/CLI help strings — zero `Track *`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#7xxx`, or `/home/<user>` literals in the CLI package!).

## Scientific Design & Preregistration (`$HOME/Projects/expedition/studies/pc-wsc-v2-cloud/`)
Lock `PREREG_PCWSC_V2_CLOUD.md` + `prereg_pcwsc_v2_cloud.json` (and log SHA-256 in `$HOME/Projects/expedition/verification/AUDIT_LOG.md`) with exact falsifiable hypotheses, matched nulls, strict budget cap (`<= $12.00` hard cap on Modal H200 `ahraz-arifuddin` — single-pass ~8–15 min H200 run costs `~$1.00–$2.50`!), and kill gates:

1. **Hypothesis `H-CLOUD-1` (Phase-Transition Crossing on Real Multi-Billion Models):**
   - On **`Qwen2.5-3B`** (primary dense model, `d = 2048` / `K = 11008`) and **`Qwen2.5-1.5B`** (fast calibration sweep sanity check) — with optional MoE extension hook for `Gemma-4-26B-A4B-it` / `Gemma-4-E4B-it` if accessible without gated-token failures — run a controlled **$N_{\text{cal}}$ Phase-Transition Sweep**:
     - `N_cal ∈ {512, 2048, 8192, 16384}` tokens with **Ledoit-Wolf shrinkage (`α ∈ {0.0, 0.15}`)** comparing:
       - `C0`: FP16/BF16 Base
       - `C1`: Unprotected RTN (`2b` / `3b`)
       - `C2`: Static `PC-WSC` Dual-Gram `G_dual` (`2b` / `3b`, `λ_tgt = 1.0`)
       - `C3`: Sequential Drift-Absorbing **`PC-WSC-Seq` (`G_dual` + Shrinkage + `Had163` pre-rotation)** (`2b` / `3b`)
       - `C4_null`: Matched-null random orthogonal projection of identical rank.
   - **Exact Prediction:** At `N_cal = 512 < K`, `PC-WSC-Seq` triggers our exact `OVERFIT_OBSTRUCTION` and is **rejected a priori** by the `cal`-only Lean certificate (`0` `X_eval` peeking!). As `N_cal` crosses `2048 -> 8192 -> 16384` with Ledoit-Wolf shrinkage `0.15`, `PC-WSC-Seq` crosses the phase boundary, passes the `cal`-only a-priori Lean certificate, AND beats static `PC-WSC` (`C2`), RTN (`C1`), and matched null (`C4_null`) on BOTH held-out benign perplexity AND target-subspace retention (`+` 8-dir adversarial safety-cone drift from Strike `U-1`!).
2. **Hypothesis `H-CLOUD-2` (Real NVML Hardware Energy & Latency Physics):**
   - Measure real H200 GPU `NVML` telemetry (`NvmlEnergyMonitor` with `threading.Lock`: `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, peak VRAM MiB, decode tok/s) comparing FP16/BF16 vs compiled 2-bit/3-bit weights (strict `torch.cuda.set_device` warm-up, chunked logits, `memory_allocated() == 0` teardown check, real measured values only — zero simulated NVML!).
3. **Hypothesis `H-CLOUD-3` (End-to-End Turnkey Proof-Carrying Artifact & `leanchecker --fresh`):**
   - Build the standalone, hackathon-ready CLI **`pcwsc`** (`pcwsc/__init__.py`, `pcwsc/cli.py`, `pcwsc/compiler.py`, `pcwsc/cert_emitter.py`, `pcwsc/verifier.py`):
     - `pcwsc compile --model <path|id> --bits 2|3 --cal-tokens <N> --shrinkage 0.15 --mode dual-seq --out <bundle_dir>` -> emits compiled weights metadata/quantized pack, exact-$\mathbb{Q}$ `cal`-only spectral & depth-drift certificate JSON (`payload_sha256`, `allow_nan=False`), AND standalone Pure-`Init` Lean `4.36.0` certificate file (`CompiledModelCert.lean`, `0` Mathlib, `[]` axioms!).
     - `pcwsc verify <bundle_dir> [--live-lean]` -> runs strict exact-$\mathbb{Q}$ verification (using our `BLINDED_PASS` AST/JSON strictness!), checks `payload_sha256`, builds and verifies `CompiledModelCert.lean` with live `$HOME/.local/bin/leanchecker --fresh` (`RC=0`), and prints a clean human + JSON verification verdict!

## Local Zero-Spend Verification Gates (`$0.00`)
- Write `modal_pcwsc_v2_cloud.py` (strict `ahraz-arifuddin` profile assert, explicit `--hard-budget-usd 12.00` + wall-clock timeout guard, automatic `STAGE1_VERDICT.json` + Lean cert artifact download).
- Run `--cpu-selftest` (exact-$\mathbb{Q}$ + `pcwsc compile`/`verify` on deterministic synthetic 4-layer transformer -> emits real Pure-`Init` Lean `4.36.0` cert -> live `lake build 0w` + `$HOME/.local/bin/leanchecker --fresh RC=0`!).
- Run `--torch-selftest` (via `host_resource_guard.py`, mock tiny PyTorch transformer proving end-to-end weight extraction -> Dual-Gram `G_dual` + `Had163` + shrinkage -> `pcwsc compile` -> `pcwsc verify --live-lean` -> `leanchecker --fresh RC=0`, `strict=True`, `0` silent `.get()` fallbacks, `0` bare `assert`s!).
- Run `3x` `python3 -I -B` bit-exactness parity on unit + R5 negative-control suite (`test_pcwsc_v2_cloud.py`, testing profile-guard fail-closed on `mlabs`, tampered `payload_sha256`, `X_eval` peeking rejection, `N_cal < K` overfit cert rejection, and AST/JSON strictness!).
- Clean `0 .lake/`, `PYCACHE=0`, `ELF=0`, `0` `/home/<user>` literals, generate `SHA256SUMS` (`sha256sum -c` OK), and pass `$HOME/.local/bin/aletheia audit-check`.
- Write concise receipt to `$HOME/Projects/expedition/scratch/PCWSC_V2_CLOUD_STAGE_RECEIPT.md` (with SHA-256) and append concise entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, prereg SHA-256, CLI + selftest + `leanchecker --fresh` status, receipt path + SHA-256) AND `swarm_wait` in the same response.
