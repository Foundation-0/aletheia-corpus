# Execute Preregistered `LPI-420` Blueprint B Stage-1 GPU Pilot (`Moth` Causal Trailing-Lag Attention vs Matched Controls)

All upstream dependencies (`GPU_STRIKE24` and `Moissanite-Labs/kernels#83` GPU audit) are COMPLETE and the host RTX 3080 Laptop GPU is idle (`2 MiB, 0%`).

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot`
Primary spec: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md`
Output artifact dir (STRICTLY outside `expedition/`, `WEIGHTS=0` in `expedition/`): `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1`

## Exact Steps (ZERO deviation from preregistered `stage1.json` & `pilot_stage1.py`!)
1. **Pre-Flight Hash & Integrity Verification (CPU):**
   - Verify exact SHA-256 of `stage1.json` (`760cf4963d18166c650cc239f345044d231f044a8e427b2ce40c792751a8418f`), `pilot_stage1.py` (`5cd0f51826ccfb627906dca554b99d39aa88a7d3a8ad0779c99c3ed49e2ae56a`), and concatenated raw bytes (`bb77a8976789300b5d2c47c7be4912b70eedf2d250382dfc984e90857c24b16b`). Do NOT modify `pilot_stage1.py` or `stage1.json` before running Stage 1!
   - Confirm `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1` is clean/fresh before starting.
2. **Execute Preregistered Stage-1 GPU Run (STRICTLY Guarded!):**
   - Run under `host_resource_guard.py` with `HF_HUB_OFFLINE=1` and `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`:
     ```bash
     time env HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True \
       python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
       --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 300 --timeout-seconds 1500 -- \
       [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B \
       [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/pilot_stage1.py --stage1
     ```
   - Inspect exact CLI options of `pilot_stage1.py --help` first if `--out-dir` or similar flag is needed to guarantee outputs land strictly in `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1/` (and `WEIGHTS=0` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`!).
   - Verify clean GPU teardown after completion (`torch.cuda.memory_allocated() == 0` and `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` `< 50 MiB`).
3. **Independent CPU Zoo Replay (`Post156` CAT / TURTLE + Lineage Gate):**
   - Run `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B zoo_replay.py --measured` (check exact flags in `zoo_replay.py --help`) on the frozen Stage-1 outputs to reproduce ALL held-out scores (`gsm.json`, `arc.json`, `web.json`), paired row-bootstrap `[49]`, CAT loss pairs, TURTLE score, and `lineage_applicability_gate` verdict!
   - Also run a cold-reload check (fresh CPU/GPU load of the frozen saved checkpoint vs recorded held-out logits/NLL, confirming `max_abs_diff == 0.0` or exact float reproducibility).
4. **Honest `SOP-25` + `SOP-27` Verdict & Analysis:**
   - Apply the EXACT preregistered promotion & kill gates from `ASTRA_ENUMINOUS_MODEL_BLUEPRINTS.md`:
     - Treatment `(u,v)=(1,0)` vs Plain Transformer `(0,0)` AND Stale-lag Placebo `(0,1)` across all 3 disjoint lineages (`GSM8K`, `ARC-C`, `C4 en`, 256 rows each)
     - `macro ΔNLL >= 0.005` nats/byte, every `g_{jk} > 0`, bootstrap `[49] > 0`, Zoo `mean(z)*(1-min(1,SD(z))) >= 0.18`, `>= 3` applicable positives, `0` vetoes, `supported`, peak VRAM `<= 6.5 GiB`, elapsed `< 19 min`, zero NaNs/overlaps!
   - Verdict MUST be strictly `# VERDICT: PROMOTE_TO_STAGE2` or `# VERDICT: KILLED_STAGE1` (NEVER relax a preregistered gate post-hoc!).
   - Whether PROMOTED or KILLED, perform a sharp 1-equation `SOP-25` / `SOP-27` mechanistic diagnosis of WHY treatment `(1,0)` beat or lost to plain `(0,0)` and stale `(0,1)` (e.g., training curves, attention mass placed on lag indices `t-ℓ+1`, lag-similarity variance/sparsity, per-lineage deltas, and what this implies for Blueprint A `Qwen2.5-1.5B` `RSI` adapter and Blueprint C `SphereMap LUT4 × Rotation`!).
5. **Disk-Backed Logging (`SOP-7`/`SOP-12`):**
   - Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (row 144 `LPI-420` Blueprint B status + exact numbers), `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` (`LPI-420` update — remember NEVER close `LPI-420` merely because B finished; Blueprints A & C remain live!), and append the exact SHA-256 result receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`.
   - Verify `WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (zero `.pt`/`.pth`/`.safetensors`/`.bin` weight files created inside `expedition/`!).

## Output
Write a crisp, exact scientific report (`<= 90 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/ASTRA_LPI420_STAGE1_B_REPORT.md`
First line MUST be `# VERDICT: PROMOTE_TO_STAGE2` or `# VERDICT: KILLED_STAGE1`.
Include:
- Exact hardware (RTX 3080 Laptop GPU), peak VRAM, wall-clock time, final `nvidia-smi` MiB
- Full 3-arm × 3-lineage table (`Treatment (1,0)`, `Plain (0,0)`, `Stale Placebo (0,1)` on `GSM8K`, `ARC-C`, `C4 en`, paired `ΔNLL`, bootstrap `[49]`, `g_j`, `macro ΔNLL`)
- Real `Post156` CAT / TURTLE / lineage gate outputs from `zoo_replay.py --measured`
- Exact mechanistic `SOP-25`/`SOP-27` diagnosis + concrete recommendation for next step (Stage-2 / HF release vs Blueprint A `Qwen2.5-1.5B` `RSI` vs Blueprint C `SphereMap LUT4 × Rotation`).
