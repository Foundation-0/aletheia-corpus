# GPU Strike 22: Cross-Architecture Transfer of Local Student-Covariance Scale Deconvolution (`M2`, `M2_damp`, `GS_S1 γ=0.90`, `NormRefit`, `LUT_global`) to `Dory-2.0-4B` (Hybrid Mamba/SSM)

## Mission
Test our falsifiable a-priori prediction from `SOP27_WHY_PEEL_GPU_STRIKE20.md` that **2-pass Local Student-Covariance Scale Deconvolution (`M2` / `M2_damp` / deconfounded `GS_S1 γ=0.90`)** transfers with an EVEN LARGER zero-FLOP, zero-byte gain (`+4.5 to +7.0 pp` on Wiki 2K, pushing total KL reduction past `-35%`) on the hybrid Mamba/SSM architecture **`Dory-2.0-4B`** (`231` LUT4 projections, recurrent state drift)!

Read FIRST (do NOT guess any path, base revision, split, or tensor layout):
1. `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4/` (Baseline `A` checkpoint + `README.md` + loader code)
2. `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` (`v1` `M+NormFold` checkpoint + `README.md` + `measurements.json` + exact pinned teacher model/revision!)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike16_balanced_release/` (exact `Dory-2.0-4B` `v1` protocol, calibration/hyper/selection/test splits, norm-folding code, and baseline metrics!)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike21_lfm3_breakthrough/ASTRA_GPU_STRIKE21_REPORT.md` & `deliverable/` (exact `M2`, `M2_damp`, `GS_S1 γ=0.90`, and `LUT_global` formulas and ridge grid!)
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/SOP27_WHY_PEEL_GPU_STRIKE20.md` (Section 6 cross-architecture prediction & kill gates)

## Working Directory & Outputs
- Work inside: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike22_dory_m2_deconv/`
- Standalone clean deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike22_dory_m2_deconv/deliverable/` (ZERO weights, ZERO `__pycache__`, ZERO host paths, ZERO internal IDs!)
- Final report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike22_dory_m2_deconv/ASTRA_GPU_STRIKE22_REPORT.md`
- If the frozen-selection winner `BEST` clears ALL promotion gates: stage a clean, leak-free HF release candidate at `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv-v2/` (do NOT mutate `...-Deconv/` v1 or upload anything!).

## Mandatory GPU, Host, and Statistical Discipline
- Python interpreter: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Wrap EVERY GPU stage via:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 720 -- <cmd>`
- On 8 GiB VRAM with a 4B model, watch VRAM carefully (`expandable_segments:True`, chunk logits, offload teacher or student cleanly if needed so peak VRAM stays well below 8 GiB with zero OOM!), and after EVERY GPU stage confirm `torch.cuda.memory_allocated() == 0` and `nvidia-smi` `< 50 MiB`.
- Reuse the EXACT pinned `Dory-2.0-4B` teacher revision and disjoint calibration/hyper-validation/selection/test splits from `gpu_strike16_balanced_release` (verify zero 8-gram and zero 64-character overlap between calibration/selection and EVERY test split!).
- Write cryptographic `deliverable/results/freeze.sha256` locking `BEST` strictly from frozen selection BEFORE touching any test split!
- Include matched **reflected nulls** (`N_<arm>`, reflecting fitted scale/norm/LUT deltas across `A`) for `v1` and EVERY tested arm (`0` null wins mandatory!).

## Arms to Evaluate (All Strictly 0 B Extra Storage & 0 Extra Inference FLOPs!)
First reproduce `A` (baseline LUT4) and `v1` (`Dory-2.0-4B-SphereMap-v4-LUT4-Deconv`) on the pinned splits to confirm exact control parity (`max_abs_err == 0` or `< 1e-6`).
Then test:
1. **`M2` (2-Pass Local Student-Covariance Jacobi from `v1`):**
   - Run forward passes on the 48 calibration windows with the `v1` student to capture true student inputs $x_t^S$ at every one of the 231 LUT4 projections (Mamba/SSM + Attention + MLP!).
   - Fit updated per-group scales against the **strictly LOCAL student-covariance target** $y_{i,t} = W_{t,i,:} x_t^S$ (ZERO teacher-target contamination!) using the exact 12-point `(λ_α, λ_η)` ridge grid, keeping `0 B` delta and `0` extra FLOPs.
2. **`M2_damp` (`γ ∈ {0.85, 0.90}` chosen on hyper-validation):**
   - Damped pass-2 Jacobi delta `d ← γ d` (which beat `M2` on all 4 splits on LFM3!).
3. **`GS_S1` (`γ ∈ {0.90, 1.0}` chosen on hyper-validation):**
   - Deconfounded layer-by-layer sequential Gauss-Seidel starting from `v1` using the exact same 12-point `(λ_α, λ_η)` ridge grid (committing updated scales layer-by-layer along the Mamba/SSM + Attention forward cascade so downstream SSM states see the deconvolved upstream activations!).
4. **`BEST_scale + NormRefit` (`+R`):**
   - Apply the exact zero-byte `NormFold` / final-norm refit from `gpu_strike16_balanced_release` on top of the best scale arm (selected strictly on hyper/selection splits, checking both KL and reference PPL so we don't regress PPL!).
5. **`LUT_global` (Diagnostic / Bonus 0-byte Global 16-Centroid Local-Mode Refit):**
   - If `Dory-2.0-4B` uses a shared 16-entry LUT table, test one clean local-mode $16 \times 16$ ridge-regularized global centroid refit + scale update on top of the best scale arm (strictly keeping `0 B` delta if overwriting the shared 32 B LUT table, or clearly tagged as diagnostic if separate).

## Promotion Gates (All Mandatory for `VERDICT: PROMOTE_V2`)
- `BEST` selected strictly pre-test (`freeze.sha256`) beats `v1` on forward KL across ALL test splits (`>= +2.0 pp` additional KL reduction over `v1` on Wiki 2K and positive gains on ALL other test splits, with strong window-level win majority vs both `A` and `v1`!).
- Reference PPL: strictly better than `A` on ALL splits and does not regress significantly vs `v1` (report exact `A`, `v1`, and `BEST` PPL transparently on EVERY split!).
- Reflected null `N_BEST` wins **`0`** test windows across ALL splits!
- Exact `0 B` storage delta (`model.safetensors` exact byte match to baseline `A`, ONLY scale/norm/LUT tensors modified, ALL 231 packed weight matrices byte-identical!).
- Cold GPU reload reproduces `BEST` logits/KL cleanly (`< 1e-5` or exact parity).
- Paired 3-pair decode benchmark on RTX 3080 Laptop GPU (`A` vs `BEST`, alternating order `A/BEST`, `BEST/A`, `A/BEST`): `>= 95%` tok/s retention, real NVML `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + disclaimer, exact peak VRAM MiB parity!
- Check reflection ratio `R` across all splits and per-layer drift (separately breaking down **Mamba/SSM layers vs Attention vs MLP layers** to verify whether recurrent SSM layers drive the largest local student-covariance gain!).

## Packaging & Integrity (Mandatory Before Finishing)
- If `VERDICT: PROMOTE_V2`: stage `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv-v2/` with exact `LICENSE`/`NOTICE` from baseline/v1, updated `README.md` (`verify_apros_gate.py --dupes --strict` `0/0`, zero internal IDs, zero host paths, full honest disclosure of KL, PPL, greedy agreement, NVML power/energy disclaimer, and upstream license), `measurements.json`, `test_cpu.py` passing R4 3-mode checks (`-I -B`, `-I -O -B`, `-I -B -W error`), and verified `SHA256SUMS` (`100% OK`, `0` strays).
- Always package clean standalone `deliverable/` (`README.md` `apros 0/0`, `PROTOCOL.md`, code, `results/*.json`, `SHA256SUMS` `100% OK`, R4 3-mode CPU checks PASS, `0` weights, `0` `__pycache__`, `0` host paths, `0` internal IDs).
- Write crisp `ASTRA_GPU_STRIKE22_REPORT.md` (`<= 110` lines) starting with `# VERDICT: PROMOTE_V2` or `# VERDICT: KEEP_V1`, including full KL/PPL/wins/null/`R`/Mamba-vs-Attn drift/NVML decode tables and exact `SHA256SUMS` digests. Do NOT upload, push, or open any PR.
