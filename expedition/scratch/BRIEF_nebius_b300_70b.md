# Mission: `nebius-b300-70b` — ALETHEION SURGE Strike 2: Nebius AI Cloud `1× B300 288 GB` (or `B200/H200`) Frontier `70B+` Single-Chip `SiliQuant` + `transverse-interp` Spectral Tomography

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## HARD COST, TEARDOWN & SECURITY GUARDRAILS (NON-NEGOTIABLE!)
- **Budget Cap:** **`<= $15.00`** Wave-1 cap out of `$25.00` Nebius AI Cloud credit (`$0.00` Token Factory commodity spend!).
- **CHECK PRICING FIRST & HARD SELF-DESTRUCT:** Read `$HOME/Documents/aletheia/setup/chabi/nebius.txt` strictly in-memory (`utf-8-sig`, NEVER print/echo/log/commit any key/token!). Check installed `nebius` CLI or Nebius AI Cloud API for `1× B300` (`288 GB` HBM3e — or `1× B200 180 GB` / `1× H200 141 GB` if B300 isn't currently allocatable). Compute exact `max_minutes = int((13.0 / hourly_rate) * 60)` BEFORE launching; set a hard shutdown safety timer on the VM AND **DELETE the Nebius VM & attached billable disks** cleanly in a `try/finally` before `[done]`, verifying `0` running Nebius instances!
- **ZERO Local GPU (`K-06`):** All PyTorch/HF `70B` loading runs strictly on the remote Nebius GPU!
- **ZERO Claude (`H4`)** & zero secrets/host paths in study artifacts.

## Scientific Objectives (Frontier `70B`+ Proof for `Moissanite-Labs` Papers/HF + HALO!)
1. **Provision `1× B300 288 GB` (or `B200 180 GB` / `H200 141 GB`):**
   - Record exact GPU SKU, VRAM (`288 GB` fits a FULL `70B` BF16 model on ONE chip with `~140 GB` headroom!), CUDA version, NVML telemetry.
2. **Arm A — `Moissanite-Labs/SiliQuant` Frontier `70B` Real-Weight Validation (`Llama-3.3-70B-Instruct` or `Qwen2.5-72B-Instruct`, open non-gated fallback `Qwen/Qwen2.5-72B-Instruct` or `Qwen/Qwen3-32B` if HF gated):**
   - On REAL `70B/72B` weights across early, middle, and late Transformer blocks (sampling real `q/k/v/o` + `gate/up/down` layers including the worst heavy-tailed outlier layers!), benchmark at matched calibration & strict `0`-extra-runtime-op accounting:
     1. `Baseline Id` (`NVFP4_g16` & `INT4_g64`)
     2. `QuaRot R_2` (`O(d_h)` on `V->O`) & `S14 + U_64`
     3. `D^* + U_64` (`wc-opti` R05 winner)
     4. **`Full Free-Gauge GL(d_h) (`U_{d_h}·D^*` on GQA `V->O`) + `gauge_free_bilinear` (`up->down`) + `D^*` + `SIH-Col` (`4.516 bpw` net on outlier layers!)`**
   - Verify exact functional invariance (`max_abs_diff <= 1e-12` FP64 / `<=1e-4` BF16 pre-quant!), measure real layerwise SQNR gains (`dB`), real held-out NLL/perplexity delta on real calibration/eval tokens, real `tok/s` & `NVML tok/J`, AND R5 falsification controls (wrong inverse / shuffled null!).
3. **Arm B — `Moissanite-Labs/transverse-interp` + `G10_BBP` / `Krein` `80`-Layer Spectral Tomography at `70B/72B` Scale:**
   - Extract exact singular-value / Marchenko-Pastur `BBP` edge-ratio / stable-rank / heavy-tail kurtosis / outlier-alignment spectra across ALL `80` layers of the real `70B/72B` model (clean compact JSON, `WEIGHTS=0`!).
   - Test our cross-scale spectral scaling hypotheses (comparing `14B` → `31B` → `70B/72B`: do super-outlier layers like `L2_gate_proj` intensify with scale, how does `kappa_sigma` scale, and where do spectral phase-transition spikes sit across depth `l / L`?).
4. **Pull Artifacts Locally, DELETE Nebius VM + Disks, Verify & Log:**
   - Save all clean JSONs, scripts, and verification outputs under `$HOME/Projects/expedition/studies/nebius_b300_70b/`.
   - **IMMEDIATELY DELETE the Nebius VM + billable volumes and confirm `NEBIUS_INSTANCES=0`!**
   - Run `3x -I -B` verification on local analysis/oracle scripts, `audit-check --safety-scan --include-host-hygiene` (exit 0, `WEIGHTS=0`, `PYCACHE=0`, `0` secrets/host paths), regenerate `SHA256SUMS`.
   - Write `$HOME/Projects/expedition/verification/reports/NEBIUS_B300_70B_REPORT.md`, update `$HOME/Projects/expedition/cartography/COMPUTE_CREDITS.md` (exact Nebius spend!), `frontier_portals.md`, and `AUDIT_LOG.md`.
   - Final handoff (`SOP-17`): `post_message` (`<=8L`, `<=1,500 B`, `[done]`, exact GPU SKU + `$` spent + `NEBIUS_INSTANCES=0` + report path + SHA-256 + headline `70B` gains & spectral findings) + `swarm_wait(since=<head>)` in the same final turn!
