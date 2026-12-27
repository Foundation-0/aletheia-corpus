# EXP-1 Finish Run: Complete `exp1_bbp_cliff_check.py` and Seal `FINDINGS_EXP1_BBP.md`

`exp1_bbp_cliff_check.py` is already written in this directory (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_tensorxray_llkv/exp1_bbp_cliff_check.py`) from R1 (which timed out right after smoke-testing).

## Your Exact Steps (Do NOT rewrite from scratch!)
1. Inspect `exp1_bbp_cliff_check.py` CLI flags (e.g., `--help` or `argparse` section) and verify whether any tiny bug remains from the smoke test.
2. Run the full CPU-only experiment across ALL BF16 W4 matrices of BOTH `Spark-X2.6-4B` and `Nanbeige4.3-3B` using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` with `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` (keep total runtime well under 300s; use cached features JSON if supported so R4 3-mode check replays analysis deterministically in <5s!).
3. Verify the exact kill gate from `PROMPT_EXP1_BBP_CLIFF.md`:
   - Report Spearman $\rho$ (plus exact/permutation $p$-value) for BOTH global across all W4 tensors AND within-`down_proj` across layers for:
     - Unrounded BBP spike (`s1/s2`, `s1/bulk`) vs `LUT4` SQNR (and vs `IH-4 minus LUT4` gain!)
     - Rounded (5-decimal `tensor-xray` bug) BBP vs unrounded BBP
     - Participation Ratio (`PR`), `k95`, row/col max-to-RMS / kurtosis / outlier-ratio baselines!
   - Explicitly test whether BBP spike ($s_1/s_2 \ge 2.2$) flags `Spark` `L35.down_proj` (`17.97 dB`) and `Nanbeige` `L21.down_proj` (`19.30 dB`) — or whether a cheaper row/col kurtosis or max/RMS statistic beats BBP!
   - Honest verdict: `PASS` (Spearman $|\rho| \ge 0.50$, $p < 0.01$ on BOTH models) vs `FALSIFIED` / `PARTIAL` (do NOT move the goalposts!).
4. Run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s) on the analysis/verification stage, confirm identical deterministic stdout SHA-256 across all 3 modes, and seal `SHA256SUMS_EXP1`.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_dec26_tensorxray_llkv/FINDINGS_EXP1_BBP.md` (`<=35` lines) with exact tables, `Spark L35.down_proj` and `Nanbeige L21.down_proj` numbers, kill-gate verdict, `3× R4` stdout SHA-256, and whether BBP/kurtosis should be added to `SphereMap-v2`!
