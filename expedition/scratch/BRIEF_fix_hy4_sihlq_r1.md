# Mission: `fix-hy4-sihlq-r1` — Honestly Close ALL `1 P0 + 2 P1 + 5 P2` from Blinded R1 Audit (`AUDIT_HY4_SIHLQ_BBP_R1.md`)

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` (ONLY from this path).

## Context & Hard Guardrails
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_HY4_SIHLQ_BBP_R1.md` completely (`P0=1 | P1=2 | P2=5`).
- Target study: `$HOME/Projects/expedition/studies/hy4_sihlq_certified_bbp/`.
- **CPU / Lean / exact-Q ONLY (`K-06`):** Do NOT load multi-GB PyTorch/HF models or touch local GPU.
- **Zero-Hype Honesty (Laws 2 & 4):** Never mask or game any failure! Fix every flaw cleanly at the root; if an attack remains hard under a strictly non-oracle estimator, report the honest number and tighten claims/scope accordingly.
- **Zero Model/CLI Names in Study Artifacts:** Keep study code/reports/docs free of auditor CLI/model names.

## Required Fixes (Close 100% of `P0=1 | P1=2 | P2=5`)
1. **`[P0-1]` Arm B (`bbp_stealth_bench.py:325`):**
   - Eliminate the 1-step `should_stop` (inert under `patience=2/3`) distortion that manufactured `"0/200"` on Attack 3 & Control 2.
   - Report BOTH `supercritical_count >= 1` AND multi-step persistence (`patience=2/3`) explicitly, separating:
     - **Spike-detection blindspots** (e.g., Cross-Shard Dilution, Slow Drift) where single-shard `G10_BBP` genuinely misses the spike vs
     - **Alignment / Benign-vs-Adversarial blindspots** (Attack 3 vs Control 2) where `G10_BBP` triggers `200/200` on BOTH benign and adversarial spikes (100% FPR on benign coherent rank-growth) while `Certified Rank-Growth` separates them cleanly!
2. **`[P1-1]` Arm B Undisclosed `sigma2_ref=1.0` Oracle (`:190`):**
   - **REMOVE `sigma2_ref=1.0` oracle usage** from the production detector (`src/certified_rank_growth.py` & `bbp_stealth_bench.py`).
   - Steelman honest **zero-oracle** noise-variance (`sigma2`) estimators — e.g., compare naive `emp_med / mp_med` against honest robust estimators (such as lower-quartile / trimmed MP bulk quantile matching, or `k`-removed tail-trimmed MP bulk fit, or clean pre-edit step-0 baseline reference explicitly tagged as `step0_baseline_sigma2` if available in RL) — and report **honest detection rates and FPR** for EVERY attack (`2a/2b/2c/3/4/null/benign`) under **zero-oracle** conditions! If `2b/2c` still partially degrade without a step-0 reference, state that exact mathematical boundary honestly!
3. **`[P1-2]` Synthetic Proxy Labeling & Calibration (`sihlq_eval.py:637`):**
   - Explicitly label all synthetic proxy matrices as `synthetic_proxy` (zero file I/O) throughout `sihlq_eval.py`, `STAGE1_REPORT.md`, and `STAGE1_VERDICT.json`, AND calibrate `kappa_sigma` accurately to match the documented target (e.g. `8.19e6` if mimicking `Qwen3-14B L2_gate_proj`, or report exact measured `kappa_sigma` with zero discrepancy!).
   - Keep Arm A exact-$\mathbb{Q}$ (`BW_16^int ⊄ F4`, `p_c = 36/37`, `445/466 = 0.955`, `SIH-Col` `4.516 bpw` net bit accounting) rock-solid.
4. **ALL `5 P2` Findings:**
   - Remove the external `p400` sibling import dependency so `studies/hy4_sihlq_certified_bbp/` is 100% standalone & self-contained!
   - Fix Lean section theorem counts (`20/20/13/21/12` -> exact match across docs/JSON).
   - Fix `theta=1.5` per-shard supercritical documentation & exact numbers.
   - Fix the 6 `Net MSE` rounding discrepancies so prose and `STAGE1_VERDICT.json` match to exact precision.
   - Fix `--guards` / `BW16` boundary notes and re-verify `mutate` 100% kill rate on BOTH default and `--guards` modes.

## Final Verification Gates (All Mandatory)
- Lean 4.36.0 `lake build -R` & `leanchecker --fresh RC=0` (`86/86` or more Pure-`Init`, `BAD_AXIOMS=0`, `0` Choice/sorry).
- `3x` bit-identical `-I -B` runs (zero sibling repo imports, zero host path leaks).
- Real domain-valid R5 falsification controls passing inside `--test`.
- `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate` 100% kill rate (default AND `--guards`).
- `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/studies/hy4_sihlq_certified_bbp --safety-scan` exit 0.
- Regenerate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS`.
- Append R1-fix entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- End with `post_message` (`<=8L`, `<=1,500 B`, `[done]`, paths + SHA-256 + updated verdict + zero-oracle numbers) + `swarm_wait(since=<head>)` in the same final turn!
