Work strictly as ONE agent; NEVER invoke workflow/subagent tools.

# Task: Independent Read-Only Adversarial Audit — M1 (`aletheia-homing-cx`)

Read the following 5 files in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m1_homing_cx/`:
1. `STAGE_M1_REPORT.md` (executive summary, metrics table, honest ablation)
2. `STAGE_M1_VERDICT.json` (verdict schema, multi-seed stats, kill gates KG-1..KG-3)
3. `homing_infer.py` (pure-stdlib INT8 inference engine, SO(2) math, SHA-256 verification, footer stripping)
4. `train_homing_cx.py` (train-only standardization, chronological splits, 4-model comparison, quantization export)
5. `test_homing_cx.py` (R5 negative controls: shuffled labels, corrupted SHA, prefix causality, `-I -S -B` isolation)

## Adversarial Audit Checklist
1. **Zero Data Leakage & Causality:** Confirm feature scalers and thresholds were fit strictly on `train`/`val` only, splits are strictly chronological, and `homing_infer.py` strips terminal footers before computing causal prefix features.
2. **Honest Ablation & Metric Consistency:** Cross-check `STAGE_M1_REPORT.md` numbers against `STAGE_M1_VERDICT.json` across `B0_heur`, `B1_logreg`, `B2_gru`, `CX_homing` (`t=8`, `t=20`, `STALL_TIMEOUT`). Flag any discrepancy, cherry-picking, or index misalignment.
3. **SO(2) & INT8 Math Parity:** Check `CX_homing` block-2×2 `SO(2)` rotation & INT8 dequantization in `homing_infer.py` vs `train_homing_cx.py`, zero third-party imports, zero bare `assert`s, `O_NOFOLLOW` + SHA-256 fail-closed loading.
4. **R5 Control Strength & Hygiene:** Verify all R5 controls actually hit the real verifier/inference path (no fake self-throws or tautologies), zero raw `/home/` paths.

## Required Output (<= 15 terse lines)
End with:
- `AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- Exact 4-model summary (`t=8`, `t=20` AUROC/F1, `STALL_TIMEOUT` slice) + promoted size/latency/parity
- Explicit list of defects (P0/P1/P2 + file:line) or `DEFECTS: NONE`.
