[FRONTIER_SCIENCE / Track 3 Wave 4 (EXP-LPI21-E8P-CONTINUOUS-PTQ-QAT-1): Real GPU Verification on HF Jobs (< $1.00 Pre-Approved Spend, 0 Local LLM RAM!)]
Hard constraints:
- PRIV=0, H4 (0 Claude), 0 chabi/ access, WEIGHTS=0 in git/expedition.
- CRITICAL LOCAL RAM GUARD (K-06): Local host has ONLY ~1.2 GiB MemAvailable! DO NOT load any LLM checkpoint locally! Run ONLY tiny synthetic unit checks (< 50 MB RAM, `CUDA_VISIBLE_DEVICES=""`) locally, and run ALL real LLM / GPU experiments remotely on Hugging Face Jobs (`hf jobs run`)!
- Spend cap: STRICTLY `< $1.50` total (`a10g-small` or `l4x1`, `--timeout 15m` — `~$0.20–$0.40` actual cost!). Check `hf auth whoami` and `hf jobs run --help` first; PI has explicitly pre-approved HF Jobs spend.
- Keep `scratch/track3_hone_e8_scale3/`, `w2/`, `w3/` READ-ONLY. Write all Wave-4 files under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live/`.

Context:
In Wave 3 (`Moissanite-Labs/hone#24`, SHA `9bbcc37e`), `Shifted E8P16` (`2 KiB` L1 LUT) + wide Hadamard (`H256`/`H512`/`H1024`) beat BOTH uniform `INT2` (`-19.3%` to `-22.3%` MSE) and rectangular `E8` on synthetic outliers and deployed tensors, while post-hoc PTQ on `Hone #6` failed ONLY because `Hone #6` was already ternary-QAT (`KL = 1.34e-7`, original dense master unavailable).

Mission (finish within 17 minutes):
1. Write a clean, self-contained PyTorch GPU script `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live/e8p_continuous_and_qat.py` implementing our exact verified **`Shifted E8P16` (`2,048 B` LUT, 7 free signs + 1 shift bit)**, **`Shifted E8P12` (`128 B` LUT)**, **block-width `FWHT` (`H512`/`H256`)**, **`PC-WSC` ($H_a = H + aI$, $a=0.15$ Hessian-weighted block quantization)**, `Uniform INT2`, `Ternary`, and `Rectangular E8`.
   - Local preflight (< 50 MB RAM, `CUDA_VISIBLE_DEVICES=""`): run a fast `d=512` synthetic unit self-test verifying exact `Shifted E8P16` parity against Wave-2/3 codebooks, exact `FWHT` orthogonality, `0` bare asserts, and `3x -I` byte-identical unit check BEFORE submitting the HF Job!
2. Submit ONE remote HF GPU Job (`hf jobs run --flavor l4x1` or `a10g-small`, `--timeout 15m`, cost `< $1.00`!) running TWO decisive experiments on real continuous weights (reporting NVML `nvml_avg_power_w`, `energy_j_per_tok`, wall time, and exact JSON results!):
   - **Experiment A — Continuous-Weight Full-Model PTQ on `HuggingFaceTB/SmolLM2-360M` (WikiText-2 test PPL + `KL(FP16 || arm)` + top-1 token match across 128+ eval sequences, fixed seed!):**
     1. `FP16` dense baseline
     2. `Ternary + FWHT` (`1.58 bpw`)
     3. `Uniform INT2 + FWHT` (`2.0 bpw`)
     4. `Rectangular E8 + FWHT` (`2.0 bpw`, `524 KiB` LUT)
     5. **`Shifted E8P16 + FWHT` (`2.0 bpw`, `2 KiB` L1 LUT)**
     6. **`Shifted E8P16 + FWHT + PC-WSC (a=0.15)`** (exact Hessian-weighted rounding — `SOP-22b` cross-pillar braid!)
     7. **Hybrid `E8P16 (attn) + E8P12 (MLP) + FWHT`** (`~1.65–1.70 bpw`, targeting `< 24 MiB` scaling for `130M` cores!)
     - Include an honest **negative control**: `Shifted E8P16` WITHOUT FWHT (`none`) or with `H16`, verifying whether wide FWHT delivers the predicted real-PPL win!
   - **Experiment B — Apples-to-Apples Native QAT From Dense Master Weights (`Hone`-style `~15M`-param Transformer, identical init, identical WikiText-2 train/val split, identical optimizer & token budget, `~300–500` steps):**
     1. `Dense BF16/FP16` reference
     2. `Ternary QAT (BitNet STE)` (`1.58 bpw`)
     3. **`Native Shifted E8P16 + FWHT QAT (STE, 2 KiB LUT)`** (`2.0 bpw`)
     - Measure final val loss, val PPL, training throughput, and exact bit-budget parity!
3. Wait for the HF Job to complete, fetch its logs + structured JSON output into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live/hf_job_results.json` + `hf_job.log`, verify exact job ID, flavor, runtime, and estimated cost (`< $1.50`).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live/FINDINGS.md` (strict Law-4 honesty: exact PPL/KL/loss numbers, exact negative control, NVML power/energy, clear PASS or FALSIFY verdict on BOTH Experiment A and Experiment B).
5. Write a <=15-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live_receipt.txt` with: HF Job ID, flavor, runtime, cost, full Experiment A PPL/KL table (`FP16`, `Ternary`, `INT2`, `Rect-E8`, `Shifted E8P16`, `Shifted E8P16+PC-WSC`, `Hybrid`), Experiment B native QAT val PPL (`Dense` vs `Ternary QAT` vs `Shifted E8P16 QAT`), and PASS/FALSIFY verdict.
