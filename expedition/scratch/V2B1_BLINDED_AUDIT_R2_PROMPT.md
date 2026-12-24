# Blinded Pre-Spend Read-Only Technical Audit — Round 2 (`EXP-SGQ4-V2B-1`)

You are an independent read-only technical auditor reviewing a pre-spend inference-only weight-space braid sweep pipeline staged in the current working directory. Do NOT modify any files.

## Files Staged in CWD (All Imported Runtime Modules Included)
1. `PREREG_SGQ4_V2B1_BRAID.json` (preregistered hypothesis, 4 braid arms, decoupled architecture, explicit 360s winner repair3 reserve, budget cap `<= $4.50`, `KG-V2B1` kill gates)
2. `modal_sgq4_v2b1_braid.py` (pre-vLLM mount-safe adapter read & recursive fail-closed `G_dual` check, float64 braid geometry with independent rank-2r orth residual, measured `ple_shards_modified` BF16 8-shard delta-merge, `ReadOnlyOleanPrefixCacheView`, decoupled 4-arm GPU-only `pass8_gen` + unified cross-arm deduplicated `verify_proofs_batch` + guaranteed winner `repair3`, bounded `proc.join`, `-0.0` sanitizer, NVML telemetry, 4-baseline paired stats, kill gates, Modal runner, local re-verifier)
3. `test_sgq4_v2b1_braid.py` (offline CPU test suite including real Lean 4.36.0 `leanchecker --fresh` through `ReadOnlyOleanPrefixCacheView`, mixed-PLE shard rejection, recursive `G_dual` fail-closed test, ledger update, `-0.0` sanitizer, ranked-remaining `repair3`, and resume path)
4. `artifacts/v2b1_dry_run_plan.json`, `artifacts/v2b1_test_report.json`, `artifacts/modal_spend_ledger.json`
5. Full imported context modules in CWD: `sgq4_common.py`, `sgq4_dataset.py`, `sgq4_lean_verifier.py`, `modal_sgq4_stage01.py`, `sgq4_stage1.py`, `sgq4_v2_base_rlvr.py`, `modal_sgq4_v2_base_rlvr.py`, `PROPOSAL_V2B_BRAID_AND_SCALE.md`, `FINDINGS_V2_BASE_RLVR.md`

## Mandatory Audit Checklist
Verify rigorously for any remaining P0 (Critical blocker/crash/corruption/spend-overrun) or P1 (High/Medium correctness/parity/soundness bug that must be fixed before live spend):
1. **Wall-Time Feasibility & Reserve Enforcement:** Verify decoupled 4-arm GPU-only `pass8_gen` (~872s measured from V2 `iter_summaries`: ~150s cold / ~58s warm load + ~122s gen per 1,600 prompts + 15s merge) + unified cross-arm deduplicated `verify_proofs_batch` (~400s on 14 CPUs) + guaranteed `winner_repair3_reserve_seconds=360s` (~253s winner repair3) fits comfortably inside `timeout=2310s` (`$4.4275 <= $4.50` conservative cap) with per-arm wall slices and bounded `proc.join(timeout=...)`.
2. **Braid Math, Numerical Precision, & Metric Discipline:** Verify exactness of low-rank inner product, reduced-QR norm, independent rank-2r orthogonality residual, fail-closed `ERR_V2B1_G_DUAL_PRESENT_UNSUPPORTED` on recursive scan, measured `ple_shards_modified` on rewritten shard keys, and BF16 merge bit-exactness.
3. **Evaluation Parity & Verifier Contract:** Verify `pass8_gen` exact 256-prompt batching & seed parity (`20261206..20262805`), `repair3` seed offset (`+1600`), `build_pass8_eval_from_verdicts` schema parity with `run_pass_at_k_eval_loop`, and `ReadOnlyOleanPrefixCacheView` full interface parity against `sgq4_lean_verifier.py`.
4. **Governance, Telemetry, Statistics, & Hygiene:** Verify mount-safe leaf reads (`O_NOFOLLOW`), strict `/checkpoints/v2b1_braid/` write isolation, H4 8-module + 4-baseline SHA binding, recursive `-0.0` sanitization, real NVML completeness, 4-baseline (`A0/A2/A3B/A4`) paired stats, `KG-V2B1` logic, `run_local_reverify_v2b1` adapter SHA re-verification, zero bare `assert`s, zero host-path literals.

## Required Output Format
Provide a concise technical review ending with:
- Severity counts: `P0=<int> | P1=<int> | P2=<int> | P3=<int>`
- For EVERY P0/P1 finding (if any), give exact `file:line`, concrete failure mechanism, and minimal fix.
- Final single-line verdict: either `VERDICT: CLEAR_FOR_LIVE_SPEND (0|0)` (only if P0==0 and P1==0) or `VERDICT: HOLD (<P0>|<P1>)`.
