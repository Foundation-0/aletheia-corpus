# Track S206 (`EXP-Q103a`) — `P259e` (`burtenshaw/qwen-arc-loop`) `K=2` Layer Damped Euler vs Heavy-Ball on `SiliQwen 2.0` & `Silqing`

## Mission (`#1` Pure-$\mathbb{Q}$ Smith GPU Track `819/125 = 6.5520`, `K-06` Single-Loader GPU, ZERO Claude!)
Execute `EXP-Q103a` in `$HOME/Projects/expedition/track-s206-qwen-euler-loop/`:
- Read `$HOME/Projects/expedition/scratch/PORTALS_P259_RESID_RL_LOOP.md` (`<=120L` slices, `P259e` & `EXP-Q103a` exact spec) and `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`.
- **Scientific Question (`P259e` + `Track S200` Synthesis):**
  `burtenshaw/qwen-arc-loop` found that **`K=2` layer-wise damped Euler recurrence** on selected middle transformer blocks gave `+3.16pp` ARC-Easy `acc_norm` (`58.00 -> 61.15%`), falsifying TFLT Tbl 18 heavy-ball (`+0.13pp`), AND noted MoE routing-thrash fixes on recurrent passes!
  Test this **training-free inference-time damped Euler layer loop** directly on BOTH:
  1. **BF16 `Qwen2.5-1.5B-Instruct`** AND **quantized `SiliQwen 2.0` (`.slqw v2`, from `$HOME/hf-releases/SiliQwen-2.0/` or `$HOME/Projects/expedition/track-s194-siliqwen-v2/`)** — zero large HF downloads (`HF_HUB_OFFLINE=1` using cached weights!), testing:
     - Baseline `K=1` (standard single-pass),
     - **`K=2` Damped Euler** ($h^{(k+1)} = (1 - \eta) h^{(k)} + \eta \cdot \mathrm{Block}(h^{(k)})$ over selected middle layer band, calibrating $\eta$ strictly on `cal` split ONLY — NEVER tuning on `eval`!),
     - **`K=2` TFLT Heavy-Ball momentum** (exact comparator from `P259e`),
     - **Matched Random-Layer / Wrong-Sign Adversarial Null** (`null_band`),
     - Measuring ALL 4 `Track S200` metrics (`acc_01` / `acc_norm`, `L_MCF`, `L_ans`, `NLL_unif`) + option-permutation stability + exact wall latency & NVML `J/tok` Pareto trade-off!
  2. **Check if `Silqing` (`Inkling-2-Mini` / cached MoE weights) is locally cached** (`$HOME/hf-releases/Silqing/` or local HF cache) — if locally cached and safely fits `< 7.0 GiB` VRAM / `< 16 GiB` RAM, run a paired MoE routing-freeze vs unfrozen `K=2` routing-thrash diagnostic (`route_flip_rate` across `k=1 -> k=2`); if not cached as PyTorch BF16 weights, run a clean synthetic/micro-MoE routing-thrash exact ablation on CPU and state the exact scope limit honestly per Law 4 (NEVER download 20+ GB!).

## Strict `K-06` & Anti-HARKing Contracts (Locked Before Live GPU!)
- **1-Pass Live-GPU (`profiles/probe.md`):** Run `--cpu-selftest` & `--torch-selftest` (mock small model, zero multi-GB load) BEFORE touching GPU. Wrap ALL live GPU runs in:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 600 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ...`
- **PREREG Kill Gates (`PREREG_S206.json`, locked before GPU run!):**
  - **KG-1 (`Calibrated Held-Out Gain`):** `cal`-selected `K=2` Damped Euler strictly improves held-out `eval` `L_ans` AND/OR `acc_norm` over `K=1` AND over matched `null_band` (`p < 0.05` paired bootstrap/permutation) on `Qwen2.5-1.5B` & `SiliQwen 2.0`, OR honestly emit `PARTIAL` / `FALSIFIED`!
  - **KG-2 (`Euler vs Heavy-Ball Separation`):** Test directly whether Damped Euler beats TFLT Heavy-Ball on held-out `eval` (confirming or falsifying `P259e` on `Qwen2.5-1.5B` & `SiliQwen 2.0`!).
  - **KG-3 (`Quantization Parity & Pareto`):** Quantized `SiliQwen 2.0` (`K=2`) preserves `rho(L_ans) >= 0.94` vs BF16 (`K=2`) and records honest `tok/s` & NVML `J/tok` overhead!
  - **KG-4 (`Reproducibility & Hygiene`):** Live NVML (`post-__exit__` window, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`), `cuda_alloc_after == 0`, post-exit `nvidia-smi < 50 MiB`, `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) bit-identical `--check` (`rederived == STAGE1_VERDICT.json`, `report == rendered`), `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS (`0` leaks/CRLF/asserts/weights in `expedition/`).

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/track-s206-qwen-euler-loop/` (`PREREG_S206.json`, `run_s206_euler_loop.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`).
- Keep worker context `< 280K`. Post a **`<= 8`-line and `<= 1,500 B`** `@coordinator [done]` summary with verdict, `K=1` vs `K=2` Euler vs Heavy-Ball vs Null numbers (`L_ans`, `acc_norm`, `L_MCF`, `NLL_unif`) on BF16 & `SiliQwen 2.0`, NVML, `3x -I` & `audit-check` PASS, and SHA-256s, AND call `swarm_wait` in the same final turn!
