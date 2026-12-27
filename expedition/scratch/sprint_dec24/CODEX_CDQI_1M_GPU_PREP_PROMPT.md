You are building the **1M-Parameter RTX 3080 GPU Scaling & Hardware-Immunity Falsification Suite** for **`Arch-Genesis v4 (CDQI)`** in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/arch_genesis_v4_gpu_scale/`.

**CONTEXT (Read primary `T^0` files FIRST):**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/arch_genesis_v4_carbon/` (read all code + `FINDINGS*.md` — sealed `45,958`-param CDQI v4: `100.0%` `1x->16x` OOD, `24.1x` lower kurtosis, `1,128.38x` native ANE `Q15.16` headroom with ZERO `Peel2`, `100.0%` native `W4-H64` `8x` acc!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/qwen4_arch_genesis/stage3_v3_2/{architecture_v3_2.py,baselines_v3.py,tasks_v3.py,kg_validator_v3_2.py,run_stage3_v3_2_gpu.sh,vram_monitor.py}` (borrow our proven `host_resource_guard.py`, `TRITON_DEFAULT_FP_FUSION=1`, `FLA_TILELANG=0`, `G1..G6` pre-audit gate, zero-bare-assert `require()` discipline, and deterministic causal-leak FP64/BF16 oracles!)

**STRICT RULES:**
1. **CPU-ONLY right now!** (`CUDA_VISIBLE_DEVICES=""` is set — do NOT allocate GPU; RTX 3080 is reserved for `Stage-3 v3.2`.)
2. **ZERO bare `assert`s** anywhere in runtime or test Python files; `PYTHONDONTWRITEBYTECODE=1`; `WEIGHTS=0`.
3. **100% Fair Scientific Design (ZERO smuggling / ZERO weak baselines):**
   - Scale `CDQI v4` cleanly to **~1M parameters (`~963K` params, strict `<= 0.1%` parameter parity!)** matched 1:1 against **3 strong, fair baselines** (`Llama-RoPE`, `ALiBi-Transformer`, `Qwen4-Mini / Pure-HD`):
     - Same symmetric `Sqrt-Token CE` loss, same fused AdamW/LR schedule, same multi-task training/OOD length-extrapolation curriculum (`1x = 128 -> 4x = 512 -> 8x = 1024 -> 16x = 2048` + associative recall / state tracking / induction / overwrite stress where `CSOT` and `Delay-Simplex` are fairly tested against exact null controls!).
     - Multi-seed (`>= 2` deterministic seeds) + strict causal leak oracle (`0.0` exact prefix logit diff under future perturbation in both FP64 and BF16!).
   - **Hardware-Immunity Battery (evaluated live on trained weights of ALL 4 arms!):**
     1. Exact **ANE `Q15.16` `S_L1` & `RMSNorm L2` formal overflow certificate** on all `down_proj` & `out_proj` layers with **ZERO `Peel2`** (testing whether CDQI stays `0` overflow at 1M scale while baselines blow past `32,768`!).
     2. **Native Post-Training Quantization Stress (`W4-H64` + `IH-4` + `W4A4` SQNR & OOD accuracy drop)** with ZERO `Peel2` / ZERO QAT!
     3. **Exact `WD-CSD v6` Sparse Pruning Speedup & Violation Count (`0` violations required!)** at `1K` and `2K`/`4K` decode lengths on RTX 3080!
     4. **Real NVML Power & Energy Telemetry** (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`) + peak VRAM cap `< 5.5 GiB` + post-exit VRAM `< 50 MiB`.
   - **Pre-registered Kill Gates (`CDQI_1M_PREREG.md`):** Explicitly define pass/fail kill gates BEFORE running GPU (e.g., `0.0` leak, `<= 0.1%` param parity, `0` ANE `Q15.16` violations without `Peel2`, `>= 10 pp` OOD advantage at `8x`/`16x` over best baseline, `< 2%` native `W4-H64` accuracy drop, `0` `WD-CSD` violations).

**DELIVERABLES in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/arch_genesis_v4_gpu_scale/`:**
1. `CDQI_1M_PREREG.md` (preregistered hypotheses, exact param counts, kill gates).
2. Clean modular scripts: `cdqi_1m_models.py`, `cdqi_1m_eval_hardware.py`, `train_falsify_cdqi_1m.py`, `pre_audit_cdqi_1m.py`, `test_cdqi_1m_cpu.py`, `verify_cpu.sh`, `run_cdqi_1m_gpu.sh` (with mandatory `host_resource_guard.py`, `TRITON_DEFAULT_FP_FUSION=1`, `FLA_TILELANG=0`, `G4` signed blinded PASS binding!).
3. Run `verify_cpu.sh` (`3x R4`: `-I -B`, `-I -O -B`, `-I -B -W error` bit-exact SHA-256 on CPU synthetic scale + causal leak `0.0` + exact param parity check + negative/fault-injection validator tests!).
4. Generate `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS) and concise `FINDINGS_CDQI_1M_PREP.md` (`<=30L`) with exact hashes, param counts, and one-line GPU launch command (after blinded audit).
