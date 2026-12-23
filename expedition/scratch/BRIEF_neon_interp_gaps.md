# BRIEF · `neon-interp-gaps` (`[FRONTIER_SCIENCE]` · LPI-301B Deep Fundamental-Layer Interpretability & Gap Coverage)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi301_neon_interp_gaps/`
Python environment (CPU offline ONLY — NEVER use GPU, NEVER write `.pyc`):
`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`
Memory safety (`K-06`): Wrap any multi-GB (`1.5B`) checkpoint load via `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --timeout-seconds 300 -- <cmd>`. Load ONE model at a time, call `torch.no_grad()` + `.eval()`, never mutate weights on disk, `del model; gc.collect()` between models.

## Mission
An earlier read-only interpretability run in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/` invented four sharp activation-level instruments (`Order-Exchange Field`, `Tangent Light Cone & Flow Arrow`, `Write-Erase Ledger`, `KV-Group Coupling`) + one unbuilt concept (`Interaction Plaquettes`), ran them on single forward passes of `SmolLM2-360M`, `Qwen2.5-0.5B`, `Qwen3-0.6B-diffusion-bd3lm-v0.1`, and `multilingual-e5-small`, and surfaced striking empirical mysteries — while hitting safety/scope boundaries and leaving the deeper, more fundamental parts of the models untouched (explicitly catalogued in `EMPIRICAL_FINDINGS_AND_ARCH_OPTIMIZATIONS.md` Section D).

**Your job (PI directive `LPI-301B`):** Take those exact innovative concepts and extend/push them into ALL the deeper, fundamental parts of our local models that the earlier run did not or could not touch!

## Read First (Primary Sources)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/NOVEL_INTERP_CONCEPTS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/EMPIRICAL_FINDINGS_AND_ARCH_OPTIMIZATIONS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/interp_instruments.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi300_opus56_interp/run_joint_probe.py`

## Locally Cached Model Snapshots (Offline)
1. `SmolLM2-360M`: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--HuggingFaceTB--SmolLM2-360M/snapshots/f8027fd0eaeea54caa13c31d31b9fdc459c38b49`
2. `Qwen2.5-0.5B`: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-0.5B/snapshots/060db6499f32faf8b98477b0a26969ef7d8b9987`
3. `Qwen3-0.6B-diffusion-bd3lm-v0.1`: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--dllm-hub--Qwen3-0.6B-diffusion-bd3lm-v0.1/snapshots/60f77bba67ba94231c16f5fb29bc66c500b038f1`
4. `multilingual-e5-small`: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--intfloat--multilingual-e5-small/snapshots/614241f622f53c4eeff9890bdc418b3`
5. **`Qwen2.5-1.5B` Base**: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B/snapshots/8faed761d45a263340a0528343f099c05c9a4323`
6. **`Qwen2.5-1.5B-Instruct`**: `[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub/models--Qwen--Qwen2.5-1.5B-Instruct/snapshots/989aa7980e4cf806f80c7fef2b1adb7bc71aa306`

## Six Frontier Gap Strikes to Execute (With Matched Null Controls + Exact Algebraic Checks)
1. **Static Weight-Cloud Subspace Geometry (`W_O` vs `W_gate`/`W_up` & Embedding/Unembedding Spectra):**
   - Measure principal-angle / Grassmannian overlap & Frobenius cross-projection energy between each layer's attention output matrix `W_O` (column space) and the same layer's MLP input matrices `W_gate, W_up` (row spaces, incorporating RMSNorm weights!) vs matched orthogonal/random rotation nulls across `SmolLM2-360M`, `Qwen2.5-0.5B`, `Qwen3-0.6B-diffusion`, and `multilingual-e5-small`.
   - **Direct mechanistic test of Mystery A1:** Does static weight-cloud alignment (`W_O -> W_gate/W_up`) explain why MLPs react `1.07-1.35x` more to real attention writes than noise yet `~1.0x` identically to *another token's* rescaled attention write?! Also decompose the Write-Erase Ledger & top-8 residual channels in the **unembedding singular basis `U_unemb`**, and decouple LayerNorm shrinkage from true writes in `me5-small`!
2. **Surgical Direction Patching & Layer-1 / BOS Attention-Sink Protection Test:**
   - Surgically project out the top-k shared attention-write subspace (or mean attention-write direction) inside the forward pass and measure whether the `1.07-1.35x` MLP order-exchange excess collapses toward `1.0x`!
   - Re-run the selective parallel-block ablation (B1) on `SmolLM2-360M` and `Qwen2.5-0.5B` with: (a) **BOS / first-token protected**, (b) **depth-matched random control sets**, and (c) **>= 24 diverse prompts** to test whether the `Qwen2.5` Layer-1 collapse was an attention-sink artifact and whether low-order-exchange parallelization genuinely wins under depth-matched controls!
3. **RoPE & Position-Phase Decoupling on the Tangent Light Cone:**
   - Perturb RoPE frequencies / shift position IDs cleanly while keeping token content fixed (and vice versa) inside the exact forward-mode JVP Tangent Light Cone (`F[t, s]`) to isolate *positional phase transport* vs *content transport* — directly probing why decoders damp content spread (`< noise`) while the encoder amplifies it `6.6x`!
4. **Concept 5 LIVE — Interaction Plaquettes (Lattice-Gauge Curvature on `[layer, token]`):**
   - Implement and run the unbuilt **Interaction Plaquettes** instrument (2D `[layer, token]` non-commutativity / holonomy defect measuring whether moving across `(token s -> t, layer l -> l+1)` commutes vs curves, with exact algebraic vanishing on linear/decoupled controls + matched null controls!). Measure where curvature concentrates across causal vs diffusion vs encoder models!
5. **`Qwen3-0.6B-diffusion-bd3lm-v0.1` Multi-Step Denoising Trajectory + Live Directional Attention `cut` Ablation:**
   - Measure the **Flow Arrow (`log2(past->future / future->past)`)**, Order-Exchange Field, and Write-Erase Ledger across multiple masking/noise ratios (`p_mask in {0.0, 0.25, 0.5, 0.75}` / iterative denoising steps), AND actually run the **per-layer directional attention `cut` ablation** (Proposal B4!) measuring exact KL & recovery!
6. **`Qwen2.5-1.5B` Base vs `Qwen2.5-1.5B-Instruct` Weight-Delta & Live-Flow Tomography:**
   - Compute exact per-layer weight-delta spectra (`ΔW_Q, ΔW_K, ΔW_V, ΔW_O, ΔW_gate, ΔW_up, ΔW_down`, effective rank, top singular alignment with base principal subspaces, & static `W_O -> MLP` alignment shift — via safetensors streaming without loading both 1.5B models into RAM simultaneously!).
   - Run the novel instruments sequentially on `Qwen2.5-1.5B` Base vs `1.5B-Instruct` (using `host_resource_guard.py --min-mem-gib 10`) to see *exactly* where instruction tuning rewires Order-Exchange, Tangent Light Cone, Interaction Plaquettes, and Write-Erase survival!
7. **SOP-27 Recursive Why-Peeling (T1–T4 False-Bedrock Sieve) + Unified Architectural Synthesis + GUI Bridge:**
   - Peel the unified Opus + Neon findings down to certified bedrock (T1–T4) — specifically: (i) *Why* does static weight-cloud geometry / attention-sink structure govern order-exchange & parallelizability? (ii) *Why* do causal decoders damp token-content JVP spread while bidirectional encoders amplify it `6.6x`? (iii) How does instruction tuning deform the weight cloud vs activation flow? (iv) What **upgraded, evidence-hardened architectural optimization proposals** survive all falsification tests (and which ones die honestly)?
   - Export a unified **GUI-ready deep-layer telemetry payload** (`neon_deep_gui_stream.json`, extending `showcase_gui_stream.json` with static weight-cloud subspace alignment, Interaction Plaquette curvature field, RoPE phase-vs-content split, and Base-vs-Instruct delta overlay!).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi301_neon_interp_gaps/`)
- `deep_interp_instruments.py` + `run_deep_gap_lab.py`
- `verify_neon_deep_interp.py` (0 bare `assert`s; explicit `raise AssertionError(...)`; deterministic identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`; >=6 tamper rejections + exact linear/null identities!)
- `deep_gap_findings.json` + `neon_deep_gui_stream.json`
- `NEON_DEEP_INTERP_REPORT.md` (covering all 6 strikes, exact tables vs matched nulls, honest falsifications, upgraded architecture optimizations, and GUI visual mapping!)
- `SOP27_WHY_PEEL_INTERP_UNIFIED.md` (mandatory T1–T4 sieve across combined LPI-300 + LPI-301B discoveries!)
- `FINDINGS.md` (<= 30 lines: exact claims, verbatim numbers, falsifiers, bare forms, file:line, SHA-256 of deliverables + R4 3-mode stdout SHA-256)

When finished, post a compact `<=8L` `[done]` message to the board with `FINDINGS.md` path + SHA-256 + verdict and park on `swarm_wait`. NEVER end with empty `tool_calls=[]`.
