# Strike 5 Round 2 Summary: SOCA + Viterbi Continual Adapters (Wrap & Ship)

## Verdicts (honest, preregistered gates)
- Track A (toy random 3L Transformer, 4 tasks, 5 seeds 17/29/43/71/101): **FAIL**. Gate1 forgetting reduction 1.23x vs seq_lora (needs >=3x); Gate2 0/5 paired wins vs selected ewc_diag (lambda 5) on final avg loss; Gate3 5/5 vs rand_subspace PASS; Gate4 retention 0.94 PASS. Cosine collapsed 0.0393 -> 0.0001 but forgetting barely moved (dense high-rank activation overlap in a tiny random model leaves little free subspace).
- Track B (Qwen2.5-0.5B BF16, Lean->GSM8K->CPython, 3 seeds 17/29/43): Gates 1-3 **PASS**, Gate4 **FAIL**, overall **FAIL**. Gate1 43.12x forgetting reduction vs seq_lora (0.2630->0.0061); vs selected ewc_5000 (ewc_diag_lora lambda 5000): 12.81x (0.0782->0.0061). GSM8K BWT +0.0210 (seq_lora -0.0166). Cosine 0.0215->0.0003. Gate4 failed: seq_lora final-task gain -0.0776 (negative denominator), soca -0.0388; ewc_5000 best final Python loss 2.3300 vs soca 2.3862.

## Track B multi-seed mean +/- sd (n=3), forgetting / final avg loss / cosine
| Arm | Forget (pos) | Final avg loss | Cosine |
|---|---|---|---|
| seq_lora | 0.2630+/-0.0481 | 1.8476+/-0.0404 | 0.0215+/-0.0062 |
| rand_subspace | 0.2690+/-0.0424 | 1.8586+/-0.0372 | 0.0257+/-0.0074 |
| soca_viterbi | 0.0061+/-0.0012 | 1.6591+/-0.0124 | 0.0003+/-0.0001 |
| soca_uniform | 0.0056+/-0.0013 | 1.6610+/-0.0108 | 0.0002+/-0.0001 |
| soca_tail_max | 0.0057+/-0.0013 | 1.6631+/-0.0114 | 0.0002+/-0.0001 |
| ewc_5 / ewc_50 / ewc_500 | 0.2628 / 0.2379 / 0.1730 | 1.8461 / 1.8296 / 1.7786 | 0.0214 / 0.0201 / 0.0173 |
| ewc_5000 (selected) | 0.0782+/-0.0179 | 1.6916+/-0.0146 | 0.0168+/-0.0032 |

## NVML (RTX 3080 Laptop)
- Track A: 14,953 samples, 755.2 s, 64.22 W avg, 48,499.9 J (13.47 Wh), peak alloc 198.0 MiB, exit 0 B.
- Track B: 60,000 samples, 3,049.6 s, 77.89 W avg, 237,542.1 J (65.98 Wh), peak alloc 4,110.2 MiB, exit 0 B.

## Exact-Q R4 receipt
47/47 PASS re-verified live CPU-only; modes `-I -B`, `-I -O -B`, `-I -B -W error` all exit 0, 0 stderr bytes, bit-identical stdout SHA-256 `74fcc8ec56202923e1c73254e0a264837d57162a59834f773e3b683256793678`.

## Ship receipt
- PR: https://github.com/Moissanite-Labs/weft/pull/519 (OPEN, MERGEABLE), branch `feat/soca-viterbi-continual-adapters`, commit `4effb8a442b1de9923c53b6e2ba70db74636287f`.
- Files: `experiments/soca-continual-adapters/` (README.md, SOCA_THEORY.md, verify_soca_exact_q.py, gpu_bench_soca_continual.py, RESULTS.json, SUMMARY.json, receipts/ 5 files, SHA256SUMS). Zero conflict with #517/#518. Hygiene: 0 em dashes, 0 internal IDs, 0 /home paths, 0 secrets, WEIGHTS=0; apros gate exit 0 on README, SOCA_THEORY, PR body, comment.
- SHA256SUMS: `sha256sum -c` PASS (11/11 OK) pre-push; `py_compile` PASS both scripts; bench script SHA `87da130f...` matches `script_sha256` in RESULTS.json; NVML CSV SHAs match `telemetry.sha256`.
- quant#140 comment: https://github.com/Moissanite-Labs/quant/issues/140#issuecomment-8018105096 (posted text re-fetched, matches, gate 0 failures).
- `/tmp/wt_strike5_soca_weft` deleted.