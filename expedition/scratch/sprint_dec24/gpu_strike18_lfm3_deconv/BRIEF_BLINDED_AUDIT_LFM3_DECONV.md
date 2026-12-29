# Independent Blinded 7-Gate Pre-Publication Audit: `LFM3-1.7B-SphereMap-LUT4-Deconv`

## Role & Strict Blinded Independence
You are an independent adversarial verifier conducting a 7-gate pre-publication audit of a quantized model release and its companion experimental deliverable:
- **Staged Hugging Face release directory:** `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/`
- **Companion deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/deliverable/`
- **Summary report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/ASTRA_GPU_STRIKE18_LFM3_REPORT.md`

Do NOT edit ANY file inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` or `deliverable/`. Any scratch work must live under `$HOME/.cache/aletheia-snaps/lfm3_deconv_audit/` and be completely deleted (`chmod -R u+w` + `rm -rf` + `rmdir`) before finishing.

## 7 Mandatory Verification Gates
1. **Gate 1 — Manifest Integrity, File Hygiene & Zero Leaks (HF Release):**
   - Run `sha256sum -c SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` (confirm 100% OK, exact count, and zero unlisted stray files).
   - Verify upstream `LICENSE` / notice files from `LiquidAI/LFM3-1.7B` are included intact.
   - Scan ALL text/JSON/markdown/Python files inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` for forbidden leaks: `[REDACTED_SECRET:unix_home_path]`, `aletheia`, internal IDs (`LPI-`, `SOP-`, `CS-`, `EXP-Q`, `Track S`, `AUDIT-`, `GPU_STRIKE`, `K-1`, `K-2`, `K-3`, `Co-Authored-By`, model/vendor/CLI names). Confirm `0` hits!
   - Also run `sha256sum -c SHA256SUMS` inside `deliverable/` (confirm 100% OK and `WEIGHTS=0`: zero `.safetensors`, `.bin`, `.pt`, `.gguf`, `.npz` inside `deliverable/`).
2. **Gate 2 — Binary Zero-Byte Storage & Tensor-Header Invariants:**
   - Using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), inspect `model.safetensors` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` directly: verify exact file size (`1,304,068,752` bytes), exact SHA-256 (`a2730da080b02fb0f8ac1743e003b2590612a2d5a5de9b6b42346d2f3d87f586`), `439` tensors, exact zero-NaN/zero-Inf finiteness on all scale & norm tensors, and reconcile against `deliverable/results/storage.json` and `deliverable/results/interventions.json`.
3. **Gate 3 — Independent Cold-Reload GPU Parity & Clean GPU Teardown:**
   - Run the staged release's cold GPU verification (e.g. `verify_gpu.py` or a short independent script under `$HOME/.cache/aletheia-snaps/lfm3_deconv_audit/`) using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, wrapped with:
     ```bash
     python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 -- <cmd>
     ```
     (If RC=2 due to transient guard contention, wait 30s and retry.)
   - Independently confirm forward pass runs cleanly on the RTX 3080 Laptop GPU, reproduces stored cold-reload reference logits (`max_abs_logit_diff == 0.0` or exact match to `deliverable/results/reload.json`), releases every CUDA allocation (`torch.cuda.memory_allocated() == 0`), and leaves `nvidia-smi` memory `< 50 MiB` post-exit.
4. **Gate 4 — Exact Mathematical Reconciliation of the 5-Arm 2×2 Causal Factorial:**
   - Write an independent zero-shared-code Python check (in `$HOME/.cache/aletheia-snaps/lfm3_deconv_audit/`) reading raw `deliverable/results/*.json` directly and reconciling EVERY claim in BOTH `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/README.md` AND `ASTRA_GPU_STRIKE18_LFM3_REPORT.md`:
     - Verify `overlap.json` shows `0` shared 8-grams and `0` shared 64-char spans between calibration and all 4 test splits.
     - Verify `selection.json` chose `S+R` strictly on held-out calibration validation windows `56..63` (zero test peeking).
     - Recompute ALL 4 splits × 5 arms (`A`, `N_scale`, `S`, `R`, `S+R`): KL, NLL, `PPL = exp(NLL)`, Top-1 %, KL reduction %, window win counts, AND the exact additive 2×2 identity `Scale + Norm + Interaction == (S+R) - A` to floating-point precision (`< 1e-12`).
     - Verify `N_scale` kept `model.embedding_norm.weight` 100% identical to `A` (zero norm confound) AND worsened BOTH KL AND PPL on all 4 splits (`0/24` short wins, `0/32` long wins).
     - Reconcile decode latency medians, PyTorch/NVML peak memory, and all 4 NVML energy fields (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`) + uncontrolled laptop disclaimer.
5. **Gate 5 — R4 Unit Test Verification (All 3 Modes):**
   - Run `deliverable/` R4 tests in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) and confirm 100% PASS with zero bare `assert`s in test/library paths.
6. **Gate 6 — External Writing Quality (`apros --dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/README.md` AND `deliverable/README.md`. Confirm `0 failure(s), 0 warning(s)` on both!
7. **Gate 7 — Clean Teardown & Post-Audit Integrity:**
   - Delete `$HOME/.cache/aletheia-snaps/lfm3_deconv_audit/` completely (`chmod -R u+w` + `rm -rf` + `rmdir`).
   - Re-run `sha256sum -c SHA256SUMS` inside BOTH `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` and `deliverable/` confirming zero mutation, and verify `nvidia-smi` `< 50 MiB`.

## Output
Write a concise, evidence-backed audit report (<= 75 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/BLINDED_AUDIT_LFM3_DECONV_HF.md`
Include the 7-row Gate table, exact claim reconciliation counts (mismatches = 0 required for PASS), cold GPU reload parity + post-exit VRAM, any minor notes for scrubbing the future GitHub PR deliverable (even if HF release passes cleanly!), and a clear top-line `VERDICT: PASS` or `VERDICT: FAIL`.
