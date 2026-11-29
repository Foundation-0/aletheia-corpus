# Brief: `probe-s225-kv-showdown` — Track S225 Live RTX 3080 GPU Showdown (`0-bpw k_bias` x `S223 Full-128D H_8 ⊗ Had.16.3` x `4-tok Sink` x `silistack#1 V120/V720 600-Cell` x `LAMQ PR#16 Paley`)

Load your role profile from `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` first.
HARD RULE: Strictly non-Claude work. You are the **ONLY** live GPU worker (`K-06` Single-Loader Guard).

## Objective & Scope (`Track S225` -> `$HOME/Projects/expedition/track-s225-kv-600cell-paley-had16/`)
Execute a preregistered, apples-to-apples, live RTX 3080 (`8 GiB` VRAM) evaluation uniting Wave-26 (`Track S223`), `Moissanite-Labs/silistack#1` (`V120`/`V720` 600-cell quaternion codebooks + `18°` vs `22.24°` pruning), and Wave-27 Cluster A (`ShinMegamiBoson/lookatmyquant` PR #16 `ROTATE_PALEY` + `kv_q35` missing `k_bias` cure) on **BOTH** `Qwen2.5-3B-Instruct` (BF16 baseline) AND `SiliQwen 2.0` (verified local quantized checkpoint — check `$HOME/Projects/expedition/track-s223-kv-full128-had16/` in bounded slices for exact cached model paths, evaluation splits, `WT2 L=2048`, `40`-trial Passkey `L=2048`, `ARC-Easy 300`, Walsh/Spike stress, and `STAGE1_VERDICT.json` schema!).

## Experimental Matrix (All Pre-Registered in `PREREG.json` BEFORE Running Live GPU!)
Compare strictly on the EXACT same held-out prompts/splits (`WT2 L=2048` perplexity, `40`-trial Passkey `L=2048` exact match, `ARC-Easy 300` accuracy, plus Walsh/Spike synthetic stress & `silistack#1` pruning audit):
1. **Baselines / Controls (Anchors + R5 Must-Fail):**
   - `BF16_KV` (exact unquantized KV anchor on BF16 and `SiliQwen 2.0`)
   - `R5_NO_KBIAS_PALEY` (`LAMQ` post-RoPE Paley without `0-bpw k_bias` separation — verifies `LAMQ kv_q35.py` collapse)
   - `R5_NO_KBIAS_V120` (`silistack#1` 600-cell `V120` without `0-bpw k_bias` — verifies `L0 k_bias` swamping without `S220` cure)
   - `R5_WRONG_KBIAS` (negated/shuffled `k_bias` control — must fail closed)
   - `R5_PRUNE_18DEG_VS_22DEG` (exact live KV-cache cosine audit measuring false-negative / dropped-attention mass under `silistack#1`'s unsound `18°` packing bound vs our exact `22.2388°` `V120` covering bound and `13.52°` `V720` covering bound!)
2. **Candidate Operators (ALL with exact `0-bpw` Linear-RoPE `k_bias` separation):**
   - **`A1` (`S223` anchor):** `Full-128D H_8 ⊗ Had.16.3`, `sink=0` (`3bK/2bV` `2.5625 bpw` & `3bK/3bV` `3.0625 bpw`)
   - **`A2` (`S223 + 4-tok Sink` — near-lossless closure):** `Full-128D H_8 ⊗ Had.16.3` + `4-tok` FP16 sink (`+0.027 bpw`: `3bK/2bV` `2.590 bpw` & `3bK/3bV` `3.090 bpw`)
   - **`B1` (`LAMQ PR#16 Paley + 0-bpw k_bias`):** Exact Paley/Legendre quadratic-residue orthogonal rotation `Q_128` (`p=127`, bordered conference/Paley matrix `P_128` normalized by `1/sqrt(128)`, verify `Q_128^T Q_128 = I` exact!) + `0-bpw k_bias`, `sink=0` & `sink=4` (`3bK/2bV` & `3bK/3bV`), including Walsh/Spike stress vs `H_8 ⊗ Had.16.3` and Sylvester `H_128`!
   - **`C1` (`silistack#1` `V120` 600-cell + `0-bpw k_bias`):** Exact 120-vertex 600-cell quaternion VQ (`7-bit` index + FP16 radial norm per 4D block, `K` & `V` or `V120-K / 2b-V`, exact effective `bpw` reported!) with `sink=0` & `sink=4`.
   - **`C2` (`silistack#1` `V720` 64B-aligned 600-cell/dual refinement + `0-bpw k_bias`):** Exact 720-vertex 600-cell + dual/edge-midpoint spherical codebook (`10-bit` index per 4D block, exact `64 B`-aligned block accounting, effective `bpw` reported!) with `sink=0` & `sink=4`.

## Preregistered Kill Gates (Lock in `PREREG.json` BEFORE GPU Execution!)
- **`KG-1` (Near-Lossless Closure):** On BF16 AND `SiliQwen 2.0`, `A2` (`H_8 ⊗ Had.16.3` + `4-tok` sink) achieves `100.0%` Passkey (`40/40`) AND cuts `WT2` degradation vs `A1` (`sink=0`) to `<= 11.45` (`3bK/2bV`) / `<= 10.70` (`3bK/3bV`) on BF16 (and improves `SiliQwen 2.0` `WT2` with zero ARC drop `>= -1.0pp`).
- **`KG-2` (`0-bpw k_bias` Universality Across Geometries):** `0-bpw k_bias` improves `WT2` by `>= 90%` and Passkey by `>= +50pp` across BOTH `LAMQ Paley` (`B1` vs `R5_NO_KBIAS_PALEY`) AND `silistack#1 V120` (`C1` vs `R5_NO_KBIAS_V120`).
- **`KG-3` (Head-to-Head Pareto Frontier — `V120/V720` vs `Paley` vs `H_8 ⊗ Had.16.3`):** Honest empirical Pareto comparison at matched `bpw` + Walsh/Spike stress + `18°` vs `22.24°` pruning mass audit (report winning operator AND exact failure modes honestly — zero cherry-picking!).
- **`KG-4` (Hardware & Hygiene):** Peak VRAM `<= 4.5 GiB`, teardown `torch.cuda.memory_allocated() == 0`, post-run `nvidia-smi < 50 MiB`, live NVML energy fields (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + uncontrollable-variables disclaimer), `>= 20` R5/closure probes blocked, R4 parity, `3x -I --check` deterministic verification.

## Mandatory Host Resource Guard (`K-06` + `1-Pass GPU`)
1. Run ALL CPU self-tests (`--cpu-selftest`), mock torch smoke (`--torch-selftest` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`), AST checks, and `PREREG.json` lock BEFORE touching GPU0.
2. Wrap EVERY live GPU run in:
   `time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <script> --run-live-gpu`
   (Set `NotificationTimeoutSeconds: 300` on long GPU run calls; NEVER overlap CPU and GPU PyTorch loaders; flush `STAGE1_VERDICT.json` BEFORE teardown and verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB`!).
3. Verify `--check` (`3x -I`), `audit-check <SINGLE_PATH> --safety-scan`, zero `__pycache__`, zero `unix_home_path` leaks.
4. Close via `post_message` (`<=8L`, `<=1,500 B` `[done]` with verdict, key table metrics for `A1/A2/B1/C1/C2` + pruning audit, peak VRAM, NVML energy, paths, SHA-256s) + `swarm_wait` in the SAME final turn.
