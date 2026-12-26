# TRANSFER_HARNESS_RECEIPT.md
Direction-2 Whitebox Specializer Transfer — CPU-only verification (CUDA_VISIBLE_DEVICES="").

## Script
- `whitebox_specializer_transfer.py`: 1857 lines, SHA-256 `f45fd7b7ee2d1457bf49b66bd946754d5fc2c115042e196b456af925045dd7b2`, 0 bare `assert` (AST-verified).

## 3x R4 `--self-test` — byte-identical across `-I -B` / `-I -O -B` / `-I -B -W error`
- Output SHA-256: `77f42467d85892bd65ec26c9589b734ca1b8f3c5b9c2de65364936758736d7a0`; canonical `SELF_TEST_SHA256`: `eb3a5450314658e69398c79e6e0883537d1d2a4953c2d874667d6943597a0fbf`; all 7 checks pass.

## `--smoke-e2e` PASS (CPU, HF_HUB_OFFLINE=1, clean stderr)
- Verdict `NULL_NO_DIFFERENCE`; 0 base-weight drift (6/6 checksums); exact param parity Uniform 10752 / Inkling 10784 / Inverted 10752 = planned (0.000%); unfloored+floored deltas present; paired Wilcoxon/boot/McNemar clean; FINDINGS_DIR2_TRANSFER.md 34L (<=35); group overlaps 0/0/0.
- `smoke_e2e_check/TRANSFER_VERDICT.json` SHA-256: `831df13f186d2fbe64245ca980b46524b31ee510fc7dfb467136446f4b3bae79`

## `--dry-run-plan` Qwen2.5-0.5B (24 layers, 96 attn modules, r_uniform=8, target 1,081,344)
- All 3 arms trainable = 1,081,344 (0.000% parity); Spearman rho -0.9946; GSM8K I_train=256 / I_val=64 / I_test=128, all group + qnorm overlaps 0.

## Ready-to-execute GPU command
```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/tomographic_specializer && \
HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B whitebox_specializer_transfer.py \
  --blueprint full_run/INKLING2_SPECIALIZATION_BLUEPRINT.json \
  --n-train 256 --n-val 64 --n-test 128 --steps 80 --batch-size 4 --grad-accum 2 --lr 2e-4 --max-len 384 \
  --seeds 42,137,2026 --grad-ckpt --out-dir full_run_dir2
```
