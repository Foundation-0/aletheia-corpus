# Task: Blinded Independent Adversarial Audit — M1 (`aletheia-homing-cx`)

Use ONLY parallel `read_file` calls (never bash/write tools). Read the following files in `$HOME/Projects/expedition/track-s254-aletheia-micromodels/m1_homing_cx/`:
1. `STAGE_M1_REPORT.md`
2. `STAGE_M1_VERDICT.json`
3. `homing_infer.py`
4. `train_homing_cx.py`
5. `test_homing_cx.py`

## Adversarial Audit Checklist
1. **Zero Data Leakage & Causality:** Verify `mean`/`std` & thresholds were fit strictly on `train`/`val` ONLY (zero `test` peeking), splits are strictly chronological, and `homing_infer.py` strips terminal footers before computing causal prefix features.
2. **Honest Law-3 Ablation:** Check all 4 models (`B0_heur`, `B1_logreg`, `B2_gru`, `CX_homing`) at `t=8` and `t=20` plus unseen `STALL_TIMEOUT` slice — confirm the promoted winner genuinely won on `val` with zero cherry-picking or metric misalignment.
3. **SO(2) & INT8 Math Correctness:** Inspect `CX_homing` block-2×2 `SO(2)` rotation equations in `train_homing_cx.py` and verify pure-stdlib INT8 dequantization + step equations in `homing_infer.py` match exactly (and contain ZERO third-party imports, ZERO bare `assert`s, proper `O_NOFOLLOW` + SHA-256 verification).
4. **R5 Negative Controls & Hygiene:** Confirm `test_homing_cx.py` contains genuine domain-valid R5 controls (shuffled-label null, 1-byte corrupted checkpoint SHA fail-closed, prefix-causality invariance, `-I -S -B` isolation) — no tautologies or fake self-throws, zero raw `/home/` paths.

## Required Final Output (<= 15 terse lines)
End your response with a clean <=15-line block:
- `AUDIT_VERDICT: PASS | CONDITIONAL | FAIL`
- Exact 4-model test summary (`t=8` and `t=20` AUROC/F1 + `STALL_TIMEOUT` slice) + promoted model size/latency/parity
- Explicit list of ALL defects found (severity P0/P1/P2 + file:line), or `DEFECTS: NONE` if clean.
