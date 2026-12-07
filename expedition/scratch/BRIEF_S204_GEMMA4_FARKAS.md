# Track S204 (`EXP-Q96`) — `Foundation-0/quotient-lp-bounds PR#5` 1-Cochain Farkas Peeling on `Gemma-4-E4B-it` (`8B`)

## Mission (Single-Loader GPU, `K-06` Guarded, ZERO Claude!)
Execute the `#1` cached-weights reverse-convergence GPU track (`EXP-Q96`, Smith `5.2560`) in `$HOME/Projects/expedition/track-s204-gemma4-farkas/`:
- Read `$HOME/Projects/expedition/scratch/FOUNDATION0_CROSS_POLLINATION_MAP.md` (`<=120L` slices, `EXP-Q96` spec) and inspect `$HOME/Projects/expedition/track-s193-gemma4-e4b-u1/` (`STAGE1_VERDICT.json` & packer script in `<=120L` slices — NEVER modify `track-s193-*`!).
- **Target Bottleneck:** `Track S193` packed `Gemma-4-E4B-it` (`8B`) into `2.905 GB` `.slgb v3` (`+5.867 dB` `U-1`, `WT2=4.8397` vs Ref `4.8144`, `GSM8K=2.3798` vs `2.3640`, `77.77 tok/s B=1`, `485.99 tok/s B=16`, `top1=568/568`, `0H/0M` R2 audit) and was ONLY held from public HF launch (`ahrazzle/SiliGemma-4-E4B`) by `HOLD_KG1_HF_COSINE` (`raw 262K HF BF16 logit cosine = 0.882394 < 0.90`).
- **Hypothesis (Exact Operator Transfer from `Foundation-0/quotient-lp-bounds PR#5`):**
  1. Diagnose the exact layer-by-layer & token-by-token source of the `0.8824` raw-262K HF logit cosine gap (e.g., `embed_tokens` / `lm_head` / `ple` residual / extreme channel outliers / scale flooring) on `Gemma-4-E4B-it` using cached local HF weights (`HF_HUB_OFFLINE=1` — check local cache first!).
  2. Apply **`quotient-lp-bounds PR#5` exact `1`-cochain Farkas outlier peeling + `1/D` Gram pre-solve flooring** (comparing strictly against untouched `Track S193` `U-1` baseline AND matched shuffled-peel control!) to improve raw-262K HF BF16 logit cosine **without bloating size (`<= 3.05 GB`) or losing `WT2`/`GSM8K` quality**, AND also measure `Track S200`'s calibrated `L_ans` fidelity alongside `WT2`/`GSM8K`!
- **HARD RULES:** ZERO Claude models/CLIs. Strict `K-06` Single-Loader GPU discipline (`profiles/probe.md` 1-Pass Live-GPU): run `--cpu-selftest` / `--torch-selftest` BEFORE GPU, wrap ALL live GPU runs in:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B ...`
  Keep peak VRAM safely `< 7.0 GiB` (chunked logits / sequential layer offload), flush `STAGE1_VERDICT.json` + live NVML (`post-__exit__` window, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `gpu_temp_c`) BEFORE helper-scoped teardown (`memory_allocated() == 0`, post-exit `nvidia-smi < 50 MiB`).

## Preregistered Kill Gates (Locked Before GPU Run — Zero HARKing!)
- **KG-1 (`HF Logit Cosine Unlock`):** Exact quantized `.slgb` / Farkas-peeled `Gemma-4-E4B-it` achieves raw-262K HF BF16 logit cosine **`>= 0.9000`** (strictly beating `Track S193`'s `0.882394` AND matched shuffled-peel null on held-out `eval` prompts, `p < 0.01`), OR honestly emit `HOLD_COSINE_BOUNDARY` / `FALSIFIED` with exact layerwise residual attribution!
- **KG-2 (`Quality & Size Preservation`):** Quantized `WT2 <= 4.86` (vs `S193` `4.8397` / BF16 `4.8144`), `GSM8K <= 2.40`, `top1 >= 98%`, and total packed footprint delta `<= +5%` (keeping exact `SECDED(72,64)` coverage intact).
- **KG-3 (`Parity & Audit`):** Deterministic offline `--check` verifies `rederived == STAGE1_VERDICT.json` (`3x -I` bit-identical: `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s on trust paths), `aletheia audit-check <SINGLE_PATH> --safety-scan --include-host-hygiene` PASS (`0` leaks, `0` CRLF, `0` ELFs/weights left in `expedition/`).

## Deliverables & Handoff
- Write `$HOME/Projects/expedition/track-s204-gemma4-farkas/run_s204_farkas_gemma4.py`, `PREREG_S204.json`, `STAGE1_VERDICT.json`, and `STAGE1_REPORT.md` (with `N0/N1/N2`, oracle class `sampled`/`anchor`, and honest decision `PROMOTE_SILIGEMMA4_E4B` vs `PARTIAL`/`HOLD`).
- Never leave multi-GB packed checkpoints inside `$HOME/Projects/expedition/` (if producing an upgraded `.slgb`, stage only under `$HOME/hf-releases/` or delete scratch temp files before `[done]`, `WEIGHTS=0` in `expedition/`!).
- Post a `<= 12`-line `@coordinator [done]` summary with verdict, before/after raw-262K HF cosine, `WT2`/`GSM8K`/`top1`, NVML, `3x -I` & `audit-check` status, and SHA-256s, AND call `swarm_wait` in the same final turn!
