VERDICT: FAIL

**GPU launch blocked.** Two reproducible certificate/validation failures and experimental-integrity gaps remain.

### Blocking findings
- **P0 — KG-V3-3 accepts impossible pruning evidence.** `harness/kg_validator.py:540–580`, `harness/finalizer.py:159–178`. A mutation with 32,768 cluster evaluations, 32,000 dropped, maximum cluster size 4,096 and 1,320,709 dropped tokens passes both validators.
- Only six clusters are retained per step, requiring at least two single-cluster heads. Those heads alone must retain 1,048,576 tokens, exceeding the reported 776,443 retained tokens. Enforce per-head retention capacity.
- **P0 — FP64 enclosure violation.** `harness/architecture_v3.py:514–543,546–571,1270–1276,1650–1658`. Both producer and independent verifier underflow normalized products identically.
- Reproduced with zero-padded `q=(2²⁰,2⁻⁵²⁰,0)`, `k=(0,2⁴⁶⁰,2¹⁰⁰⁰)`. Exact dot = `8.673617e-19`, certified upper bound ≈ `8.0103e-307`. Verification incorrectly passes. This counterexample concerns the advertised FP64 domain.
- **P1 — Equal-time bias.** `harness/train_and_falsify_stage3.py:836–847,884–911`, `harness/architecture_v3.py:203–216,428–436`. Llama receives an untimed forward/backward warm-up while FC can pay first-use Triton compilation inside its timed slot.
- **P1 — Executed-FLOP parity remains unproven.** `harness/baselines_v3.py:893–897`, `harness/kg_validator.py:266–290`. The validator compares an ideal triangular Flash model against itself. Recorded CUDA profiler FLOPs never enter the parity gate.
- **P1 — Query magnitude guard mismatch.** `harness/architecture_v3.py:1462–1464,1525–1535,1604–1610`. CPU reference certification accepts `|q|=2²¹` across BF16/FP32/FP64. The padded Triton kernel poisons that input (`fused_sparse_gather_attn.py:264,304`).

### Verified checks
- **Primary dispatch:** The configured 4K sparse path reaches the fused hook without an all-zero-slope restriction. `harness/architecture_v3.py:1143,1544–1578,2197–2206`, `harness/run_stage3_gpu.sh:127–129`. Actual CUDA execution remains unverified.
- **Precision:** Strict C=32, IEEE FP32 WY, GQA expansion and Hopper guard present. `fused_householder_delta.py:21–24,102–103,177–190,394–396`.
- **Sparse:** FP32 logits, contiguous query conversion, FP32 bias support and guarded all-masked reductions present. `fused_sparse_gather_attn.py:247–251,290–304,308–332`.
- **Causality:** Both seeds, all six CPU arms showed zero FP64/BF16 leakage. All 4,000 sampled copy sequences passed alignment checks. `harness/tasks_v3.py:98–136`, `harness/architecture_v3.py:1852–1868,2533–2606`, `harness/baselines_v3.py:671–720`.
- **WD-CSD:** Built-in implementation, no separate calibrator supplied. Synthetic 4K CPU reference produced 0/128 certificate failures, inverse residual `1.526e-14`, condition `3.0724`. `harness/architecture_v3.py:965–1085`.
- **Resources:** 5,632/6,144 MiB caps, graph release in `finally`, and exit threshold `<50 MiB` present. `harness/vram_monitor.py:23–26`, `harness/train_and_falsify_stage3.py:786–789,1037–1039`, `harness/run_stage3_gpu.sh:69–106`. Physical behavior remains unverified.
- **Integrity:** Parameter parity passes. KG-V3-1..4 implemented (`harness/kg_validator.py:242–732`). AST scan found zero bare asserts across all 15 Python files.
- CPU G1–G3/G5–G6 passed using read-only runtime accommodations. G4 skipped. No GPU execution or file modifications.

**Verified manifests — 21/21 entries matched**
`7b04dd9e29aa8548dd2f6d97d6ccb8e0b9897666ca3eac1af1d1d6dadbbe8af6  SHA256SUMS`
`4c827886888e384513af8124fc1b8b2511ccd646cdf6b93445b8b36f91ba729a  harness/SHA256SUMS`
