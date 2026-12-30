# GPU_STRIKE24: Preregistered Paired 2x2 Readout Ablation on Frozen Gemma-4-E4B-IT `J_local_80`

Context & scientific grounding:
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/ASTRA_PROJECTDXAI_QUANT_AND_3ARCH_WHY_PEEL.md` (Section B & "Single next strike") and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike23_gemma4_v2_deconv/deliverable/PROTOCOL.md`.
In `GPU_STRIKE23`, `J_local_80` + `+R` beat `B3` on Pooled KL (`0.047036 < 0.047152`) and slashed PPL on all 4 splits, yet failed `ARC-C` KL (`93.00% < 99%`). Our SOP-27 Why-Peel isolated the exact mechanism: `KL + 0.05 * NLL` targets `(p + 0.05 e_y) / 1.05` instead of teacher `p`, flipping the 27-proposal hyper selection from pure-KL winner **#26 (`Hyper KL = 0.043001` < B3 `0.044112`)** to `#21 (`Hyper KL = 0.044500`)`, AND baking `0.05 * NLL` directly into `norm.py` gradients/curvature.

## Mandatory Host Guard & Hygiene (`K-06`, `SOP-13`, `WEIGHTS=0`)
- Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike24_gemma4_readout_2x2/`
- Store ANY large tensors/activations/caches ONLY under `[REDACTED_SECRET:unix_home_path]/.cache/gemma-e4b-strike24/` (NEVER under `expedition/`, `WEIGHTS=0`!).
- Wrap EVERY GPU execution via:
  `time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 -- [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B ...`
- Reuse the ALREADY-FROZEN, hash-verified `J_local_80` and `B3` / `A` checkpoints in `[REDACTED_SECRET:unix_home_path]/.cache/gemma-e4b-refit/` (verify SHA-256 against `gpu_strike23_gemma4_v2_deconv/deliverable/results/selection.json` BEFORE running!). Do NOT re-run the 19-arm sweep!
- Clean GPU teardown before exit: `torch.cuda.empty_cache()`, verify `torch.cuda.memory_allocated() == 0`, confirm `nvidia-smi` `< 50 MiB`.

## Experimental Design (Strict Pre-Registered Paired 2x2)
1. **Preregister & Freeze BEFORE any test evaluation (`deliverable/PROTOCOL.md` + `freeze.sha256`):**
   - On fixed `J_local_80` (same scales, same codes, same `30 tanh(z/30)` softcap, same BF16 rounding), run the exact paired 2x2 factorial of final-norm refit:
     - `F0_R0`: `fit_nll = 0.0`, `rank_nll = 0.0`, zero-hinge strict KL-only control (`hinge = 0.0` AND standard hinge grid evaluated separately!)
     - `F0_R05`: `fit_nll = 0.0`, `rank_nll = 0.05`
     - `F05_R0`: `fit_nll = 0.05`, `rank_nll = 0.0` (must reproduce `#26` on the original hyper set as exact sanity control!)
     - `F05_R05`: `fit_nll = 0.05`, `rank_nll = 0.05` (must reproduce `#21` / S23 `+R` on the original hyper set as exact sanity control!)
   - Also include a **scalar-only temperature** control (`alpha * w`, 1 DOF) alongside diagonal norm refits (`2,560` DOF) to separate scalar calibration from diagonal overfitting.
   - Select the single frozen challenger `BEST_KL` using **strictly pure-KL on Hyper + Selection** (zero test leakage!). Freeze all scripts, protocol, and selected candidate hashes into `freeze.sha256` BEFORE scoring any held-out test window.
2. **Fresh Disjoint Held-Out Evaluation + Diagnostic Replay:**
   - Evaluate `A`, `B3`, `J_local_80`, `F0_R0` (pure-KL), `F0_R05`, `F05_R0` (`#26`), `F05_R05` (`#21`), scalar-only control, and matched reflections (`null_A`, `null_B3` on the frozen challenger) on:
     - **(a) Primary Gate — Fresh Disjoint Held-Out Windows** across all 4 domains (`WikiText-2`, `Wiki 16K`, `GSM8K`, `ARC-C`) verified with ZERO 8-gram and ZERO 64-char overlap against calibration, hyper, selection, AND S23 test windows!
     - **(b) Diagnostic Only — Original S23 Test Windows** (kept strictly labeled `DIAGNOSTIC_OLD_TEST`, never used for promotion!).
   - Record per-window KL, NLL, PPL, logit entropy, exact retention ratio vs `J_local_80`, and exact win counts vs `A` and `B3`.
3. **Strict Promotion & Kill Gates (Exact `S23/PROTOCOL.md` Standards + Honest Law-4):**
   - **Ranking-explanation kill gate:** reject the ranking explanation if `#26` (`F05_R0`) fails to beat `#21` (`F05_R05`) on fresh disjoint `ARC-C` KL!
   - **Fit-effect kill gate:** compare `F0_R0` vs `F05_R0` (and `F0_R05` vs `F05_R05`) at fixed ranking weight to isolate the fit-gradient `0.05 * NLL` effect!
   - **Promotion gate (`PROMOTE_V2` vs `KEEP_V1`):** `BEST_KL` must beat `B3` on Hyper KL, Selection KL, Pooled fresh test KL, ALL 4 fresh test splits (including `ARC-C` retention `>= 99%`, pooled retention `>= 99.3%`), win `>= 54/56` vs `A` and `>= 48/56` vs `B3`, beat both reflections (`null_A` `0` wins, `null_B3` `0` wins), and pass cold reload `max_abs_logit_diff == 0.0`. If ANY gate fails -> `# VERDICT: KEEP_V1` (do NOT stage HF release!).

## Deliverable
Write a crisp, quantitative, zero-spin report (`<= 120` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike24_gemma4_readout_2x2/ASTRA_GPU_STRIKE24_REPORT.md`
starting with `# VERDICT: PROMOTE_V2` or `# VERDICT: KEEP_V1`, including:
- Exact `#21` and `#26` reproduction check on original hyper set
- Full 2x2 factorial table (`KL`, `NLL`, `PPL`, `Entropy`, `ARC-C` retention, window wins vs `A`/`B3`, scalar vs diagonal) on BOTH fresh disjoint test windows AND diagnostic old S23 windows
- Explicit kill-gate verdicts on ranking effect, fit effect, and overall promotion
- `freeze.sha256` digest, overlap receipt (`0` overlaps), GPU teardown confirmation (`memory_allocated == 0`, `nvidia-smi < 50 MiB`), and `WEIGHTS=0` in `expedition/` confirmation.
