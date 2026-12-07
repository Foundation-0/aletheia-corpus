# STAGE M1 REPORT — aletheia-homing-cx (Track S254 / EXP-Q122, Stage M1-v2)

Date: 2026-12-01 · CPU-only (`CUDA_VISIBLE_DEVICES=""`, torch threads=4) · elapsed 22.05s · peak RAM 1.0356 GiB · seeds [42, 137, 2026]

## M1-v2 repair (supersedes M1b/M1d)
- P0: neural test path now uses train-fit STANDARDIZED features (raw-X bug fixed); B2/CX test tables, per-seed, and KG-2 regenerated.
- P1: shuffled-label null is arch-matched to the promoted model (train-fit scaler); per-feature null selected on VAL (no test peeking).
- P0: INT8/FP32 + parity refs re-exported against the live clipped engine; probability parity <= 0.015, INT8-ref reproduction <= 1e-5.
- KG-3: clean C11 kernel via stdlib ctypes (SHA-pinned, O_NOFOLLOW), bit-identical pure-Python fallback; ASan+UBSan self-test PASS.
- P2: strict chronological `<` gap; real recall@FPR-cap test; B0 Platt-calibrated Brier; all verdict metrics re-derived from `test_predictions_aligned.jsonl`.

## Data (frozen, builder untouched)
- `trajectories_v2.jsonl` used as-is: {'train': 5448, 'val': 1257, 'test': 1677} runs (train positives 1528, test stalls 20).
- Chronological leak-free split verified (ts-ordered, run_id disjoint); feature mean/std fit on train ONLY.

## Promotion (Law-3)
- Promoted **gru** seed 2026 (20481 params): val mean AUROC 0.7259, val t=8 0.7044.
- CX t=8 AUROC seed-mean 0.6865±0.0232; GRU 0.7309±0.0029. All four reported below.

## Held-out test table (chronological test, 1677 runs)

| model | t=8 AUROC | t=8 PR-AUC | t=8 F1 | t=8 Brier | t=20 AUROC | t=20 PR-AUC | t=20 F1 | t=20 Brier |
|---|---|---|---|---|---|---|---|---|
| B0_heur | 0.3410 | 0.1840 | 0.3821 | 0.1886 | 0.7304 | 0.4151 | 0.5109 | 0.1866 |
| B1_logreg | 0.6211 | 0.3668 | 0.3775 | 0.1794 | 0.6741 | 0.4283 | 0.4494 | 0.1750 |
| B2_gru | 0.7288 | 0.5243 | 0.5115 | 0.1582 | 0.7918 | 0.5831 | 0.5469 | 0.1470 |
| CX_homing | 0.7135 | 0.4979 | 0.4463 | 0.1623 | 0.7592 | 0.5500 | 0.4261 | 0.1561 |

### Unseen STALL_TIMEOUT slice (20 test runs; 0 in val)

| model | recall@t20 | recall@t8 | mean p@t20 | stall-vs-rest AUROC@t20 |
|---|---|---|---|---|
| B0_heur | 0.850 | 0.450 | 0.240 | 0.7789 |
| B1_logreg | 0.650 | 0.450 | 0.488 | 0.7431 |
| B2_gru | 0.000 | 0.100 | 0.226 | 0.5301 |
| CX_homing | 0.050 | 0.250 | 0.324 | 0.5775 |

## Kill gates
- KG-1 PASS: 8382 runs / 1528 train positives >= 30 floor; ts-ordered disjoint splits
- KG-2 PASS: early lift t4 +0.0662, t8 +0.1000 vs null (gate >= +0.05).
- KG-3 PASS: INT8 0.0845 MiB (total export 0.1656 MiB); C11+ctypes pure-stdlib full-20 p50/p95/p99 0.202/0.206/0.210 ms, single-step p99 0.019 ms; probability parity 0.00439 (<= 0.015).
- KG-4 PASS: advisory only; Tier-0 timeout/turn guards authoritative
- Shuffled-label null (gru seed 2026, arch-matched) AUROC t8 0.4655 (collapses < 0.58: True).

## Calibration (val-only) + test state distribution
- Abstention band p∈[0.3, 0.7] (val acc outside 0.8881, abstain 0.1543); homing thresholds s_hi=0.6872, s_lo=-0.7119.
  - CONVERGING: n=619, OK-rate=0.9208, fail-rate=0.0792
  - ORBITING: n=683, OK-rate=0.795, fail-rate=0.205
  - DRIFTING: n=27, OK-rate=0.037, fail-rate=0.963
  - UNCERTAIN: n=348, OK-rate=0.4282, fail-rate=0.5718

## Export / verification
- INT8 `homing_cx_int8.json` sha256 `1bcfc3b47e791d02380849a121733a57ccde6310c9a57b0ef807d70713e96b10` (88651 bytes).
- FP32 reference `homing_cx_fp32.pt` sha256 `ab290d339e65fc1b7e4716f018a2387e4b969c17d2640489cd22a8f995a64d50`.
- C11 kernel `libhoming_cx.so` sha256 `c4dcb50d54ff7020be0c777d176c6296cfcf9a367ca510e340285512df27dbe4` (`-std=c11 -O3 -Wall -Wextra -Werror`); ASan+UBSan self-test PASS (stderr empty).
- Parity (n=50): FP32-vs-INT8 probability max_abs_err 0.004388 (<= 0.015), score 0.008775 (<= 0.03); C11-vs-Python fallback 2.22e-16 (<= 1e-06).
- B0 Brier uses val-only per-horizon Platt calibration (monotone; AUROC/PR-AUC unchanged).
- Weights + `.so` under `$HOME/hf-releases/aletheia-micromodels/m1-homing-cx/` (WEIGHTS=0, zero ELF in expedition).
- Pure-stdlib `homing_infer.py` (`python3 -I -S -B`, zero torch/numpy); test suite `test_homing_cx.py` 3x -I + R5 + `aletheia audit-check --safety-scan`; verdict metrics re-derived from `test_predictions_aligned.jsonl` (<= 1e-4).
- Advisory only: Tier-0 timeout/turn guards and symbolic gates remain the accept authority.

## Finisher verification (2026-12-01, post-regeneration)
- Execute fix: intermediate `SHA256SUMS` pin written right after kernel build so `load_model`'s fail-closed SHA check sees the fresh `.so` (ordering bug; no check weakened). Report `$HOME` wording fixes CYA-GAP-05.
- `test_homing_cx.py`: 15/15 OK ×3 (`-I -B`, `-I -O -B`, `-I -B -W error`).
- ASan+UBSan self-test (`-fsanitize=address,undefined -fno-sanitize-recover=all`): `SELFTEST PASS`, stderr 0 bytes; `/tmp/test_homing_c11` deleted.
- CLI `python3 -I -S -B homing_infer.py --log scratch/M2A_VACUITY_CORPUS_qwen.log`: valid JSON, latency 0.2502 ms (< 2.0), state ORBITING, p=0.27244.
- `sha256sum -c SHA256SUMS`: 10/10 OK (incl. `libhoming_cx.so`).
- `aletheia audit-check --safety-scan`: PASS (0 ELF, 0 bare asserts, 0 leaks, 0 safety findings).
- Honest weakness: promoted GRU recall@t20 on unseen STALL_TIMEOUT slice = 0.000 (B0 heuristic 0.850); stall detection stays with Tier-0 guards — model is advisory only.
