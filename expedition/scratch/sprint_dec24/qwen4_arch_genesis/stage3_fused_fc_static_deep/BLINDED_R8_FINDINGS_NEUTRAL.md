VERDICT: FAIL

**Blinded referee report — Stage-3, sm_86, 8 GiB. Hold GPU launch.**
Read-only CPU audit completed with `CUDA_VISIBLE_DEVICES=""`. No GPU execution or file modifications.

**Blocking findings**

1. **P0 — KG-V3-3 accepts impossible pruning evidence.** With 4,096 tokens, 128 nonempty clusters and maximum size 3,969, the remaining 127 clusters must be singletons. Consequently `(pruned_tokens − pruned_clusters) % 3968 == 0` is mandatory.
   Setting every maximum to 3,969 produced remainders `[2088,2087,2088,2088]`. Both validator and finalizer returned PASS.
   `harness/kg_validator.py:630–666`, `harness/test_harness_v3_cpu.py:285–299`, `harness/finalizer.py:159–168`.

2. **P0 — KG-V3-1 accepts contradictory profiler evidence.** Mutating Llama `(mm,fwd,bwd)` to `(1721334009,1024,2560)` preserves the adjusted total while making SDPA work impossible. Validator and finalizer both returned PASS. Validate individual components against expected dimensions.
   `harness/kg_validator.py:291–310`, `harness/test_harness_v3_cpu.py:209–212`.

3. **P1 — Executed-compute parity remains unproven.** FlashAttention diagonal-tile work is explicitly excluded. Runtime profiling covers only Llama and reapplies the ideal triangular adjustment. The claimed ≤0.05% physical executed-work parity is therefore unsupported.
   `harness/baselines_v3.py:893–897`, `harness/train_and_falsify_stage3.py:868–891`, `harness/FC_NET_V3_PREREG.md:25`.

4. **P1 — Finite BF16 values can overflow sparse accumulation.** Reproduced with zero Q/K, 96 values of `2^125`, slope `1/16`, three chronological clusters. Output was `+inf` while preliminary certification remained true and the reported bound finite. Independent verification correctly rejected it.
   `fused_sparse_gather_attn.py:290–304`, `harness/architecture_v3.py:1359–1367,1552,1621–1629`.

5. **P1 — VRAM monitoring coverage gap.** Warm-up and profiling precede monitor startup and peak reset. A 140-second record containing only 140 samples also passed validation and finalization despite the continuous 50 Hz requirement.
   `harness/train_and_falsify_stage3.py:858–895,912–915`, `harness/kg_validator.py:435–439`, `harness/FC_NET_V3_PREREG.md:27`.

**Verified controls**

- C=32, IEEE FP32 WY, GQA replication and Hopper guards confirmed. `fused_householder_delta.py:21–24,102–103,176–190,394–405`.
- FP32 logits, BF16 storage, `safe_m`, strided queries and magnitude poisoning passed CPU interpretation. `fused_sparse_gather_attn.py:262–265,290–332,376`.
- Primary CUDA dispatch is wired without a zero-slope blocker. `harness/architecture_v3.py:1561–1595,2474–2482`.
- All six arms showed zero tested FP64/BF16 leakage. Variable-lag G1 passed. `harness/tasks_v3.py:99–136`, `harness/architecture_v3.py:1875–1891,2556–2629`.
- Built-in WD-CSD achieved `1.53e-14` inverse residual and zero violations on two interpreted 4K queries. `harness/architecture_v3.py:975–1006,1014–1095`.
- Parameter deviation ≤0.0303%, graph release and strict exit-VRAM checks confirmed. `harness/train_and_falsify_stage3.py:802–805,1099–1102`, `harness/run_stage3_gpu.sh:89–99`.
- Supplied harness passed 37/37 mutations. Sparse interpreter passed 100 seeds, 112 heads, zero violations. Independent AST scan found zero bare asserts across 15 Python files. G4 unsigned audit approval withheld.

**Verified manifests — 21/21 entries matched**
`SHA256SUMS` `7b04dd9e29aa8548dd2f6d97d6ccb8e0b9897666ca3eac1af1d1d6dadbbe8af6`
`harness/SHA256SUMS` `35dd520f8d26a0f918006f21c7afb9fa959c4915bada3d122930e6b12c990f82`
