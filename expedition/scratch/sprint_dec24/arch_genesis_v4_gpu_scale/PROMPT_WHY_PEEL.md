# Task: Forensic `SOP-25` × `SOP-27` Why-Peel of `CDQI 1M` Live RTX 3080 Run (`KILL` on `baseline_fit: false`, 8/9 Gates PASS)

You are an adversarial ML & architecture verification analyst (`vibe/mistral-5-0-flash`, CPU-only `CUDA_VISIBLE_DEVICES=""`). Perform an honest, deep, zero-handwaving `SOP-25` (Expectation-Mismatch Inversion) × `SOP-27` (T1–T4 Recursive Why-Peel) analysis of the completed live RTX 3080 `CDQI 1M` falsification run.

## Primary Inputs (Read Verbatim — Zero Summary-of-Summary!)
Working dir: `$HOME/Projects/expedition/scratch/sprint_dec24/arch_genesis_v4_gpu_scale/`
- `gpu_run_r1/cdqi_1m_gpu_results.json` (664 KB live RTX 3080 results: 6 arms × 2 seeds = 12 runs, `status: KILL`, `8/9` gates `True`, `baseline_fit: False`, `POST_EXIT_VRAM_MIB = 2`, `nvml_avg_power_w = 44.34 W`, `22.96 Wh`)
- `train_falsify_cdqi_1m.py`
- `validate_cdqi_1m.py`
- `CDQI_1M_PREREG.md`
- `LIVE_GPU_CDQI_1M_R2.log`

## Mandatory Questions to Answer with Exact Code & Numbers
1. **Why did `baseline_fit: false` fail?**
   - Extract the exact preregistered `baseline_fit` threshold from `validate_cdqi_1m.py` / `CDQI_1M_PREREG.md`.
   - Extract the full training loss & step-by-step trajectories (`training` field in `cdqi_1m_gpu_results.json`) for all 6 arms (`llama_rope`, `alibi`, `qwen4_hd`, `cdqi`, `no_csot`, `no_delay`) across both seeds `370` & `371`.
   - Diagnose the **exact root cause**: Did `llama_rope` / `alibi` / `qwen4_hd` fail to fit `L=128` because (a) insufficient training steps/tokens before induction-head grokking, (b) LR / optimizer / warmup / weight-decay mismatch, (c) multi-task gradient interference from `state` (`4`-state parity/FSM), or (d) architectural depth/head count? Check exact loss curves and gradient/step counts!
2. **Why did EVERY arm (including `CDQI`!) score `0.23–0.27` (pure 1/4 chance) on `state` (`L=128..2048`)?**
   - Inspect the exact `state` task generator in `train_falsify_cdqi_1m.py`!
   - Is `state` (a) an unlearnable/misaligned target, (b) a depth/non-commutative composition obstruction for shallow 1-hop delay+attention models, or (c) simply under-trained? Prove which one from the code and loss curves!
3. **Is the `CDQI` vs `no_csot` `1x->16x` `overwrite` win (`0.98/0.85` vs `0.16/0.29` at `L=2048`, `+82 pp / +56 pp`) AND hardware immunity (`WD-CSD 77.2%/76.0%` pruned with `0` violations vs `1.3%/3.4%` for `llama_rope`; `IH-4` `<0.78 pp` drop at `25.4 dB SQNR`; `ANE Q15.16 0/0` fails) GENUINE and CONFOUND-FREE?**
   - Check `WD-CSD` clustering method inside `train_falsify_cdqi_1m.py`: does it use key-ID clustering (the confound `orda-aska` caught on `holosphere#31`!) or key-ID-free clustering? Be 100% brutally honest!!
   - Check `IH-4` vs plain `W4`: how do both behave on `cdqi` at `L=1024` and `L=2048`?
   - Check `leaks`, `shuffled_null`, `memory`, `ane`, `ptq`, and `run_energy` verbatim.
4. **Recursive `SOP-27` Why-Peel (Layers 1 -> Bedrock with T1–T4 Sieve):**
   - Peel why `CDQI` solved `induction`/`overwrite`/`recall` to `99–100%` at `16x` OOD while `llama_rope`/`alibi`/`qwen4_hd` stayed at `10–15%` at `1x`, AND why `CDQI` failed `state` (`25%`), AND what concrete minimal experiment (`CDQI 1M R2` fair-baseline protocol) would test `CDQI` against *actually-converged* `L=128` baselines (`llama_rope`/`alibi`/`qwen4_hd` >= `0.90` at `L=128`) AND key-ID-free PCA `WD-CSD`!

## Deliverables (in `$HOME/Projects/expedition/scratch/sprint_dec24/arch_genesis_v4_gpu_scale/`)
1. `SOP27_WHY_PEEL_CDQI_1M_GPU.md` (complete forensic analysis with exact numbers, loss trajectories, `WD-CSD` confound check, T1–T4 Why-Peel, and exact R2 protocol recommendation).
2. `FINDINGS_CDQI_1M_GPU.md` (`<= 28` lines: verbatim headline table across all 6 arms × 2 seeds × `L=128/512/1024/2048`, exact gate status `8/9 PASS / baseline_fit FAIL`, exact `WD-CSD` confound audit, NVML watts/Wh/VRAM, and honest Law-4 verdict!).

Read-only on `gpu_run_r1/cdqi_1m_gpu_results.json` and `train_falsify_cdqi_1m.py` (do NOT modify sealed inputs or run GPU jobs).
