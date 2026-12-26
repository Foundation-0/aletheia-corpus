# Blinded Pre-Spend Read-Only Technical Audit (`EXP-SGQ4-V2B-1`)

You are an independent read-only technical auditor reviewing a pre-spend inference-only weight-space braid sweep pipeline staged in the current working directory. Do NOT modify any files.

## Files to Inspect
1. `PREREG_SGQ4_V2B1_BRAID.json` (preregistered hypothesis, 4 braid arms, geometry metric policy, budget cap `<= $4.50`, `KG-V2B1` kill gates)
2. `modal_sgq4_v2b1_braid.py` (adapter preflight, geometry diagnostic, BF16 8-shard delta-merge, shared RO `.olean` prefix cache view, spawn-isolated vLLM evaluator, NVML telemetry, paired stats, kill gates, Modal runner, local re-verifier)
3. `test_sgq4_v2b1_braid.py` (offline CPU test suite)
4. `artifacts/v2b1_dry_run_plan.json`, `artifacts/v2b1_test_report.json`, `artifacts/modal_spend_ledger.json`
5. Reference context modules in CWD: `PROPOSAL_V2B_BRAID_AND_SCALE.md`, `FINDINGS_V2_BASE_RLVR.md`, `sgq4_common.py`, `sgq4_stage1.py`, `sgq4_v2_base_rlvr.py`, `modal_sgq4_v2_base_rlvr.py`

## Mandatory Audit Checklist
Check rigorously for bugs, edge cases, silent failures, or protocol violations across:
1. **Braid Mathematics & Numerical Precision:**
   - Exactness of low-rank inner product `compute_lora_pair_inner_product`, thin-QR `norm_v_perp`, per-module projection `c_m = <V_m, U_m> / ||U_m||^2`, global orthogonality `<V^perp, U> = 0`, `catastrophic_cancellation_kappa` formulas, zero-norm/collinear edge cases, and float64->BF16 shard merge (`ple_shards_modified == 0`, untouched shards symlinked bit-exact).
   - Runtime check for persisted `G_dual` files and clean documented fallback to exact Frobenius inner product (`G = I`).
2. **Pre-vLLM Fail-Fast & Checkpoint Isolation:**
   - Mount-safe leaf reads (`O_NOFOLLOW` + `fstat(S_ISREG)`) + SHA-256 verification of both read-only source adapters BEFORE loading any 35B weights.
   - Strict write isolation under `/checkpoints/v2b1_braid/` (zero writes to sealed sibling subdirs).
3. **Zero-Colocation GPU Lifecycle, Wall-Time Budget, & Parity:**
   - Zero CUDA context in parent, clean `spawn` subprocess teardown verified via `pynvml` (`<= 2.0 GiB`), `SharedOleanPrefixCache` built once in parent and shared read-only via `ReadOnlyOleanPrefixCacheView` without breaking `sgq4_lean_verifier.py` contracts.
   - Exact `A0/A2/A3B/A4` evaluation parity (sampling params, prompt formatting, TJI jets, `repair3` seed offset `+1600`, `B4` inline `repair3` if winner vs dedicated subprocess, resume checkpointing, strict JSON `-0.0` / finite-float hygiene).
   - Hard budget cap `<= $4.50` conservative (`timeout=2310s`, `$6.90/hr` all-in bound = `$4.4275 <= $4.50`), cumulative spend ledger guard, zero active Modal apps pre/post, Modal RPC payload size & `serialized=False` pickling safety.
4. **Telemetry, Statistics, Kill Gates, & Local Re-Verification:**
   - Real sustained NVML completeness (`telemetry_complete=True`, `pwr_fail_cnt=0`, `pwr_valid_ratio=1.0`, valid token accounting per arm and aggregate).
   - Exact 4-baseline (`A0/A2/A3B/A4`) SHA-pinned vector alignment, 2-sided McNemar + 2,000-rep paired bootstrap CI, `KG-V2B1` gate logic, and Phase-4 `workers=1` local `leanchecker --fresh` re-verifier.
5. **Security & Code Hygiene:**
   - Zero bare `assert`s, zero host-path literals, zero secrets, strict JSON parsing, cryptographic clearance receipt binding across all runtime modules + prereg + 4 sealed baselines.

## Required Output Format
Provide a concise technical review ending with:
- Severity counts: `P0=<int> | P1=<int> | P2=<int> | P3=<int>` (where P0=Critical blocker/crash/corruption/spend-overrun, P1=High/Medium correctness/parity/soundness bug that must be fixed before spend, P2=Low improvement, P3=Nit)
- For EVERY P0/P1 finding (if any), give exact `file:line`, concrete failure mechanism, and minimal fix.
- Final single-line verdict: either `VERDICT: CLEAR_FOR_LIVE_SPEND (0|0)` (only if P0==0 and P1==0) or `VERDICT: HOLD (<P0>|<P1>)`.
