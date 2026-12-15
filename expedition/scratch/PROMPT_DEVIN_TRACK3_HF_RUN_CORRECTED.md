[FRONTIER_SCIENCE / Track 3 Wave 4b — Run Corrected l4x1 HF GPU Job (< $0.50 Authorized Ceiling, 0 Local LLM RAM!)]
Hard constraints:
- PRIV=0, H4 (0 Claude), 0 chabi/ access, WEIGHTS=0 in git/expedition.
- CRITICAL LOCAL RAM GUARD (K-06): DO NOT load any LLM checkpoint locally! Run ALL real LLM / GPU work remotely on Hugging Face Jobs (`hf jobs run`).
- Authorized spend: UP TO 2 `l4x1` HF Jobs, strictly `< $0.50` total (`--timeout 15m`, `$0.20/job` ceiling; PI explicitly pre-approved HF Jobs spend).

Mission (finish within 17 minutes):
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live/corrected_dry_run.txt`, `preview_launch.py`, and `e8p_continuous_and_qat.py` (which ALREADY passed all 3x -I local codebook & FWHT preflight checks!).
2. Launch the corrected `l4x1` HF GPU Job (with the `--` separator properly placed before the container image / command, verified via `preview_launch.py` or `hf jobs run --help`).
3. Monitor until completion. If a minor container-side package/dataset error occurs in `< 60s`, fix `e8p_continuous_and_qat.py` cleanly and run ONE corrected retry (staying strictly `< $0.50` total).
4. Fetch the full job logs + structured JSON results into:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live/hf_job_live.log`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live/hf_job_live_results.json`
5. Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live/FINDINGS.md` with:
   - Exact HF Job ID, flavor, runtime, estimated cost, and NVML metrics (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_wh_run`).
   - Full Experiment A table on continuous `HuggingFaceTB/SmolLM2-360M` (WikiText-2 test PPL + `KL(FP16 || arm)` + top-1 match across `FP16`, `Ternary+FWHT`, `Uniform INT2+FWHT`, `Rect-E8+FWHT`, `Shifted E8P16+FWHT`, `Shifted E8P16+FWHT+PC-WSC`, `Hybrid E8P16/E8P12+FWHT`, and negative control `Shifted E8P16` without FWHT).
   - Full Experiment B native QAT table from identical dense master init (`Dense BF16/FP16` vs `Ternary QAT` vs `Native Shifted E8P16+FWHT QAT` val loss, val PPL, throughput).
   - Strict Law-4 honest PASS / FALSIFY verdict on BOTH Experiment A and Experiment B.
6. Write a <=16-line summary receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track3_e8p_hf_live_w4b_receipt.txt`.
