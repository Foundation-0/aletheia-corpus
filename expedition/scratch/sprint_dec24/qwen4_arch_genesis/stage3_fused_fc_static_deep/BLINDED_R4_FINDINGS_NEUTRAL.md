VERDICT: FAIL

**Hold the GPU launch.** Three reproducible correctness and experimental-integrity blockers remain. All harness filenames below are relative to `harness/`.

### Blocking findings

- **P0 — Executed-FLOP parity is false.** `baselines_v3.py:129–145,863–868`, `architecture_v3.py:2404–2407`. CPU operator profiling measured 5,734,400 forward and 12,288,000 backward MACs per Qwen GDN layer. The ledger assumes backward costs exactly twice forward. Correcting this alone adds 4,915,200 FLOPs/sequence, putting Qwen EqW **+0.4118%** over budget versus the preregistered 0.05% tolerance (`FC_NET_V3_PREREG.md:25`).
- **P0 — Public certificate underbounds mixed-precision output.** `architecture_v3.py:1176–1185,1501–1521`. FP32 archive, BF16 query, constant value 1.00390625, δ=0.001 produced error **0.00390625 > 0.00200815** default bound. The bound uses archive dtype despite the final BF16 cast. Reproduced without a kernel override.
- **P0 — KG-V3-3 accepts impossible pruning evidence.** `kg_validator.py:512–543`, `finalizer.py:159–178`. Changing only `max_cluster_size` to 32 in `test_harness_v3_cpu.py:154–164,254–284` passed all four gates and finalization. With 4096 tokens and 128 clusters, every cluster must contain 32 tokens. Dropping 42,598 clusters requires 1,363,136 dropped tokens, contradicting the accepted 1,320,709. Validate retained capacity too.

### Additional findings

- **P1 — FP64 sparse precision misattestation.** `architecture_v3.py:1505,1519,1666–1668`, `../fused_sparse_gather_attn.py:357–362`. FP64 queries advertise FP64 accumulation while explicitly requesting FP32. CPU simulation at q=2²⁰, k=8 reproduced **31.21×** certificate violation.
- **P1 — WD-CSD calibration uses incorrect activations.** `train_and_falsify_stage3.py:453–460`, `architecture_v3.py:1935–1949`. Calibration restarts the last 64 tokens and skips the attention block’s own convolution and HD preprocessing. Measured 55.96% relative L2 deviation from actual prefill queries.
- **P1 — Backend attestation samples only the last step per repeat.** `train_and_falsify_stage3.py:486–505,541–547`. Record every dispatch to exclude intermittent fallback.
- **P1 — Stale kernel receipt.** `../STAGE3_KERNEL_ASTRA_RECEIPT.md:6` cites `c154d324…` for CPU_RESULTS.json, whereas verified `../SHA256SUMS:7` records `20ca7604…`.
- **Operational — Default output is unwritable in this snapshot.** `run_stage3_gpu.sh:18,45–53`. Supply a writable external results destination for the eventual launch.

### Verified checks

- HD C=32 lock, IEEE FP32 WY, causal triangle, GQA expansion and Hopper guard present (`../fused_householder_delta.py:10–24,99–103,176–219,384–394`).
- Sparse `safe_m`, FP32 accumulation, contiguous queries and magnitude/NaN poisoning present (`../fused_sparse_gather_attn.py:248–251,263–304,307–332`).
- Primary CUDA dispatch is structurally reachable with active ALiBi and no mandatory override (`architecture_v3.py:1492–1525`, `train_and_falsify_stage3.py:951–957`).
- CPU G1/G2/G3/G5/G6 component checks passed. All six arms showed zero tested FP64/BF16 leakage (`pre_audit_cpu_gate.py:100–129,408–428,431–585`).
- Built-in WD-CSD replaces the absent standalone calibrator. Synthetic 4K BF16 CPU simulation produced **0/128 violations**, inverse residual 1.54e−14 (`architecture_v3.py:967–1048,1233–1251`, `test_harness_v3_cpu.py:549–556`).
- Parameter parity passed. Graph cleanup, 5632/6144 MiB caps and strict post-exit <50 MiB checks are present (`train_and_falsify_stage3.py:781–784,1005–1026`, `vram_monitor.py:23–26`, `run_stage3_gpu.sh:85–105`).
- AST audit found zero bare asserts across all 15 Python files. GPU execution, physical VRAM and teardown remain unmeasured.

### Verified manifest digests — 21/21 entries matched

`SHA256SUMS` — `40f2daee9084f9fa9c7f0b23d82f3692291970e4405d22b1c2e1429ce7c0759d`
`harness/SHA256SUMS` — `4c94d592e170d624f40802fdffff873d4a7715a6c5dfa44535bd7de93dac4e71`

Read-only CPU audit completed. No files modified. No GPU workload executed.
