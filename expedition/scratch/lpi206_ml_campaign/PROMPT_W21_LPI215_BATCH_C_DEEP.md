You are executing the **FULL DEEP SOURCE EXCAVATION of Batch C** (upgrading the preliminary pass in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI215_BATCH_C_RL.md`, which only skimmed READMEs — enforce `K-11` zero skimming, `SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`!).

### 1. `https://github.com/magnitudedev/magnitude` (HIGH PRIORITY — Local MoE Inference Engine!)
- Clone shallow or inspect full source tree (code, kernels, MoE expert streaming/prefetch scheduler, GPU/RAM/SSD tiering, speculative decoding, shared prefix/KV cache, supported formats/models, Apple Silicon Metal vs CUDA/CPU support).
- Inspect top active branches & open PRs (`SOP-9`, e.g., `#701` multi-GPU expert reuse, `#741` decode verification consistency, `#340` SSD prefix cache, plus any quantization/diffusion/Metal/CUDA PRs).
- Scan `magnitudedev` public repos (`SOP-10`, `isPrivate==false`).
- **Exact-operator analysis (`SOP-19` + `Moissanite-Labs` synergy):** How does its MoE GPU/RAM/SSD streaming + prefetch + kernel architecture compare to `llama.cpp` / `vLLM` / `mlx` / our `Moissanite-Labs` quantization (`PC-WSC`, `Value-Brake`)? Could it solve the exact 8 GB RTX 3080 / 64 GB M1 Max bottleneck for large MoE models (like `Muse Glimmer 1.5`, `Qwen4-35B-A3B`, or MoE diffusion LLMs like `LLaDA-MoE`)?

### 2. `https://github.com/RitOnchain/awesome-free-fable` + Sibling Author Graph (`SOP-10`)
- Read full scripts, configs, and guide in `awesome-free-fable`. What exact mechanism is the **separate PLE engram** (`11.5-21.8 GB` alongside `Qwen4-35B-A3B` GGUF)? How does `llama.cpp` load/attach a separate PLE engram at inference time? Verify exact upstream HF repos/commits/licenses!
- Scan `RitOnchain`'s public repos (`SOP-10`), specifically inspecting `RitOnchain/awesome-free-ai-apis` if public — extract any verified legitimate free API/research tiers (zero sketchy proxies or ToS violations!).

### 3. `https://github.com/gke-labs/env-rl`
- Inspect actual Go/Python source files (not just README!): `ate-env-guest`, `ate-env-api`, gVisor suspend/resume checkpoint/restore implementation, SWE-bench step/eval harness, and security PRs (`#229`, `#221`).
- Scan relevant `gke-labs` public ML/RL repos (`SOP-10`).
- Identify exact architectural patterns portable to verifiable code/math/dLLM evaluation harnesses.

### 4. `SOP-19` Domain-Stripped Interposition + Clean Ledger ID Reconciliation
- Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title "<portal>" --text "<exact bare-operator primitives>" --json` on all 3 (using actual code-extracted bare operators, NOT vague keywords!).
- **Reconcile `LPI-215` ID collision:** Check the highest existing `LPI-*` number in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (since `LPI-215` already existed for NanoGPT!). Assign the next clean unused `LPI-*` ID (e.g. `LPI-216` or highest+1) cleanly in `PI_IDEAS_LEDGER.md` and `frontier_portals.md` without disturbing the existing NanoGPT `LPI-215` entry!

Write a crisp, deeply technical report (`<= 65` lines, zero em dashes!) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_LPI215_BATCH_C_DEEP.md`
with exact code-verified mechanisms, `SOP-9`/`SOP-10`/`SOP-19` findings, the reconciled `LPI-*` ID, and concrete actionable unlocks.
