# Past-Value Capture Build 1: `CrystalSpinor v2` (`A3` Per-Row Causal Quantization Fix + `B1` Balanced BTSP/Ket-Bra Write + `fp_loss` Contraction) (`LPI-345` + `LPI-347`)

**Constraints:** STRICT `H4` (non-Claude only!). ZERO `git push`, ZERO edits to upstream repos yet — build and verify cleanly inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/`.
For any GPU run on RTX 3080 (8 GiB VRAM), MUST wrap with `scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 300`, use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, keep VRAM `<6 GiB`, flush verdict JSON before teardown, and leave `nvidia-smi < 50 MiB`!

## Primary `T^0` Sources to Read Directly
1. Stage 2B Astra frontier synthesis & exact-$\mathbb{Q}$ oracle:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224/ASTRA_STAGE2B_FRONTIER_SYNTHESIS.md` (especially Sections 2, 3, and 8 Builds #1 & #2!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224/verify_peer1224_astra_stage2b.py`
2. Stage 2A raw high-res peer image transcript (`silc.png`, `4.png`, `more/2.png` — `fp_loss`, `SympLLG`, `BoundedLLG`, `L5 BTSP`):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224/RAW_IMAGES_HIGHRES_FORENSIC_TRANSCRIPT.md`
3. Existing `CrystalSpinor-1 L6` implementation (`Moissanite-Labs/weft#549`):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v0/`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SOP27_WHY_PEEL_CRYSTALSPINOR_L6_SPLIT.md`

## Mission — Capture Stage 2B Builds #1 & #2 With Exact Verification & Matched Controls!
1. **Fix `A3` (Causal Quantization Suffix-to-Prefix Leak) on `CrystalSpinor L6`:**
   - Reproduce Stage 2B's exact bug on `CrystalSpinor-1 L6` (`W8A8` and `Q1.15` global activation scale mutating prefix logits when suffix tokens change, even though `max_future_grad == 0`).
   - Implement **strictly causal per-row (per-token) activation scaling** (`row_scale_t = max_abs(x_t) / Q_max`) in `crystalspinor_v2.py`.
   - Prove with an exact prefix-mutation oracle (`verify_a3_causal_quant.py`, `3× -I -B`):
     - Global activation scale: `prefix_logit_diffs > 0` (confirming the leak).
     - Per-row causal activation scale: **`prefix_logit_diffs == 0` (`max_abs_diff == 0.0`)** for BOTH `W8A8` AND `Q1.15`, AND `max_future_grad == 0.0` (with planted non-causal mutant triggering `planted_future_grad > 0`!), while measuring exact quantization SNR / PPL impact!
2. **Implement & Benchmark `B1` (Balanced BTSP/Ket-Bra Overwrite) + `fp_loss` Contraction (`K=6->8`):**
   - Implement `CrystalSpinor v2` supporting:
     (a) baseline amplitude-scaled delta write (`L6` v1),
     (b) Stage 2B `B1` **balanced contractive write** (preserving unit-ball corner interpolation & exact repeated-label stability!),
     (c) `fp_loss` fixed-point residual regularization (`||h^{(K)} - h^{(K-1)}||^2`) + `BoundedLLG` / `SympLLG` recurrence (`K=6` train -> `K=8` extrapolation!).
   - Run a **strictly matched 3-seed Stage-1 comparison** (byte-level associative recall / repeated-label retrieval + small byte-level LM / WikiText-2 slice on RTX 3080 wrapped in `host_resource_guard.py`, matched parameter budget, matched optimizer/LR, plus matched random/shuffled controls!).
   - Enforce falsifiable Stage-1 kill gates (`STAGE1_VERDICT.json`):
     - `A3`: `0` prefix logit mutations under suffix flip for both `W8A8` and `Q1.15` (KILL if `> 0`).
     - `B1`: balanced write beats or matches baseline on repeated-label retention + exact 8-binding synthetic probe matches Astra's `1732076671/2147483648` theoretical expectation within Monte Carlo error (KILL if worse than baseline without noise/stability win).
     - `fp_loss + BoundedLLG`: `K=6 -> K=8` extrapolation drift strictly improves vs unregularized baseline AND kick-recovery / empirical Lyapunov $\hat{\lambda}_L < 0$ (report honestly `PASS` / `PARTIAL` / `KILL`, Law 4 — zero hype!).

## Required Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/crystalspinor_v2.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/verify_a3_b1_fploss.py` (`3× -I -B`, `-I -O -B`, `-I -B -W error` deterministic CPU oracle + guarded RTX 3080 Stage-1 bench)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/STAGE1_VERDICT.json` & `CRYSTALSPINOR_V2_RECEIPT.md` (`<=30` lines, exact SHA-256 hashes, `A3`/`B1`/`fp_loss` exact numbers, NVML power/energy if GPU used, GPU idle verification `<50 MiB`, and honest Law-4 verdict!).
