VERDICT: FAIL

**Block GPU launch.** CPU-only, read-only audit. All references below are relative to the snapshot, with harness filenames under `harness/`.

**P0 — Launch and numerical correctness**
- **Broken registry.** `harness/SHA256SUMS` is absent. `HARNESS_FINDINGS.md` hashes to `a97b73e0…`, preregistered as `9a006f26…`. G3 fails. (`run_stage3_gpu.sh:34–38`, `pre_audit_cpu_gate.py:209–210`, `FC_NET_V3_PREREG.md:39`)
- **Reproduced future-token leakage on all four FC arms.** BF16 positional indices collapse 256 and 257. Changing token 257 altered primary logits at 256 by **0.04296875**. The 4K mask admits 20,045 future pairs per head. Use integer indices before bias conversion. (`architecture_v3.py:1438–1446,1489–1490`)
- **G5 misses this defect.** Only short FP64 sequences and seven cut points are tested. NaN differences also incorrectly return zero leakage, reproduced independently. (`architecture_v3.py:2049–2065`, `pre_audit_cpu_gate.py:287–303`)
- **Reproduced ALiBi certificate violation.** At distances 512/514, slope 1/16, BF16 rounds both biases to −32. The G6c FP32 gather simulation returned zero versus FP64 −0.062419, exceeding the 0.024097 bound by **2.59×**. Preserve FP32 biases. (`architecture_v3.py:1053,1183–1185,1315–1324`, `pre_audit_cpu_gate.py:375–392`)
- **Silent fallback remains.** Primary ALiBi dispatch is reachable without an override, but missing kernels silently select reference attention even with `triton` requested. Reported backend and precision are inferred. G6c uses a spy. (`architecture_v3.py:1167–1196`, `train_and_falsify_stage3.py:604–608`, `pre_audit_cpu_gate.py:394–400`)
- **WD-CSD bound unsound for accepted matrices.** Reproduced accepted inverse residual `9e-12` yielding upper bound `0.9999999999920886` for exact dot 1. Residual compensation is missing. (`architecture_v3.py:786–792,990–996`)

**P1 — Experimental integrity**
- WD-CSD loads an external path, permits identity fallback, and is disabled by the launcher. Local calibrator independently passed sampled dot invariance. (`architecture_v3.py:817–840`, `train_and_falsify_stage3.py:1137`, `run_stage3_gpu.sh:108–120`)
- Six arms are preregistered, four launched. Stage-2 baselines reside outside the authorized snapshot, preventing independent baseline parity and causality verification. (`FC_NET_V3_PREREG.md:12–20`, `run_stage3_gpu.sh:111`, `architecture_v3.py:1939–1949`)
- KG-V3-1/3/4 accepted a mutated synthetic fixture with 1 µs EqT, reference sparse mode, FP64 precision labels and one physical-memory sample. (`kg_validator.py:252–254,297–304,370–374,534–535,609`)
- G3 accepts a manifest containing only the preregistration document. G4 is optional, and the five-second deadline is unenforced. (`pre_audit_cpu_gate.py:242–257,431–440`)
- HD dispatcher enforces C≤32, but the public kernel accepts C=64 through tensor fallback. GQA expansion exists in the fused implementation, while the harness reference failed a 2→4-head CPU probe. (`fused_householder_delta.py:102–103,380–386`, `architecture_v3.py:264–268,319`)
- Graph release occurs only on successful completion. Physical monitoring pauses during capture. (`train_and_falsify_stage3.py:661–673,748–750`)

**Verified controls**
- FP32 IEEE WY, triangular causality, sparse `safe_m`, contiguous queries, query poisoning and Hopper guards are present. (`fused_householder_delta.py:21–24,176–179,202–219`, `fused_sparse_gather_attn.py:24–36,225–227,263–264,295–308,368`)
- Variable-lag copy passed both seeds, minimum σ/L **0.188**, minimum 52 unique lags. FC parameter counts match preregistration. AST scan found zero bare assertions across 15 Python files. (`tasks_v3.py:77–136,307–331`, `architecture_v3.py:1958–2007`, `test_harness_v3_cpu.py:285–291`)
- Allocator/physical limits, zero-byte teardown and strict post-exit `<50 MiB` checks exist. Actual GPU memory consumption and execution remain unverified. (`vram_monitor.py:23–26,87–102`, `train_and_falsify_stage3.py:1022–1029`, `run_stage3_gpu.sh:65–90`)

**Disposition — NO-GO.** Repair the causal mask, certificate arithmetic, dispatch attestation and preregistration seal before allocating GPU time.
