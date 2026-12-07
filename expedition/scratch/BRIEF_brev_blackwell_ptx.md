# Mission: `brev-blackwell-ptx` — ALETHEION SURGE Strike 1: NVIDIA Brev Blackwell `RTX PRO Server 6000 96 GB` (`holoemit` Lean→PTX + Root `ncu` + `SiliQuant`/`wc-opti` R06 Real `31B/32B` Validation)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## HARD COST, TEARDOWN & SECURITY GUARDRAILS (NON-NEGOTIABLE!)
- **Budget Cap:** **`<= $12.00`** Wave-1 cap out of `$100` NVIDIA Brev grant (`RTX PRO Server 6000 96 GB` on `aws g7e` is `~$4.0357/hr` -> **HARD MAX WALL TIME `<= 150 min` (`2.5h`, `<$10.10`)**!).
- **MANDATORY AUTO-TEARDOWN:** ALWAYS verify `brev ls` at start and end; wrap remote work so that **ON SUCCESS, ERROR, OR TIMEOUT**, you **STOP AND DELETE** the Brev instance cleanly (`brev delete <name> -y` or `brev stop <name>`) and confirm `brev ls` shows `0` running billable instances before `[done]`! Leave `~$88+` Brev credits intact!
- **ZERO Local GPU (`K-06`):** Do NOT load PyTorch/HF models locally on the host laptop. All GPU work runs strictly on the remote Brev Blackwell instance!
- **ZERO Secret Leaks:** Credentials live at `$HOME/Documents/aletheia/setup/chabi/brev.txt` (already logged into `~/.local/bin/brev` org `org-3MyopfBqwL8fPVGMJ6QyK2tQ6bf`). NEVER print, log, echo, or commit any API key/token!
- **ZERO Claude (`H4`)** & zero model/vendor/CLI names in study artifacts.

## Scientific & Engineering Objectives (Dual Moissanite-Labs + HALO Blackwell Proof!)
1. **Provision & Verify Real Blackwell Silicon (`RTX PRO Server 6000 96 GB`, `sm_120`):**
   - Check `~/.local/bin/brev ls` and `brev search` for `RTX PRO Server 6000` (`aws g7e`, `96 GB`, `~$4.04/hr`; fallback `B200` if cheaper/available or `H200` ONLY if `RTX PRO 6000` is unavailable, respecting `<=$12` cap!).
   - SSH in, record exact hardware ground truth: `nvidia-smi -q`, GPU name, PCIe/VRAM (`96 GB`), CUDA/PTXAS/NCU versions, `sm_XX` arch, NVML sampling capability.
2. **Arm A — `Moissanite-Labs/holoemit` Lean-Certified PTX → Real Blackwell `ptxas` / `cuobjdump` SASS + Root `ncu` Roofline:**
   - Locate local `$HOME/Projects/holoemit/` (verify `compileToPTX_end_to_end_sound` & emitted PTX kernels).
   - Ship the emitted PTX / Triton fused `D^* + U_64` / `BW_16^int` / `NVFP4` kernels to the Blackwell GPU:
     - Compile with native Blackwell `ptxas` (`-arch=sm_120` or native `sm_XX`) & dump real SASS (`cuobjdump --sass`).
     - Run **root `ncu`** (`ncu --metrics ...`) measuring real DRAM bandwidth (`GB/s`), SM occupancy, tensor/ALU utilization, register count, stall reasons, AND exact numerical parity (`max_abs_err <= 1e-5`, `0.0` ortho defect) + real `NVML` (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`) + `ABBABAAB` thermal-drift speedup!
3. **Arm B — Real `Gemma-4-31B` & `Qwen3-32B` (or `Qwen3-14B` + `Gemma-4-31B`) Full-Stack Quantization Validation on `96 GB` Blackwell VRAM:**
   - Load REAL weights (using fast HF download on the Brev cloud box — 96 GB VRAM holds a full `31B/32B` BF16 model in ONE GPU!) and run a clean matched-calibration benchmark comparing:
     1. `Baseline Id` (`NVFP4_g16` & `INT4_g64`)
     2. `S14 + U_64` (R04 reference)
     3. `D^* + U_64` (R05 reference)
     4. **`D^* + U_64 + gauge_free_bilinear (up->down) + GL(d_h) Zero-Op Gauge (V->O)`** (`0` extra runtime ops!)
     5. **`+ SIH-Col` (`4.516 bpw` net on super-outlier layers like `L2_gate_proj`!)** + **`BW_16^int` & `Sinkhorn_JVP_U64`**!
   - Measure BOTH real per-layer SQNR across dense + outlier projections AND **real held-out WikiText-2 / calibration NLL perplexity delta** (plus real Blackwell `tok/s` & `tok/J` NVML!) + R5 falsification controls (wrong inverse / shuffled calibration null!).
4. **Pull All Results Locally, DELETE Brev Instance, Verify & Log:**
   - Copy all JSON receipts, `ncu` CSV/summaries, `cuobjdump` SASS summaries, scripts, and plots to `$HOME/Projects/expedition/studies/brev_blackwell_ptx/`.
   - **IMMEDIATELY DELETE/STOP Brev instance & verify `brev ls` shows `0` running instances!**
   - Run `3x -I -B` deterministic verification on local analysis/oracle scripts, `audit-check --safety-scan --include-host-hygiene` (exit 0, `WEIGHTS=0`, `PYCACHE=0`, `0` secrets/host paths), regenerate `SHA256SUMS`.
   - Write `$HOME/Projects/expedition/verification/reports/BREV_BLACKWELL_PTX_REPORT.md`, update `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (exact Brev spend!), `frontier_portals.md`, and `AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, exact Brev `$` spent, `BREV_INSTANCES=0`, report path + SHA-256 + headline Blackwell `ncu`/SQNR/NLL/`tok/J` numbers) + `swarm_wait(since=<head>)` in the same final turn!
