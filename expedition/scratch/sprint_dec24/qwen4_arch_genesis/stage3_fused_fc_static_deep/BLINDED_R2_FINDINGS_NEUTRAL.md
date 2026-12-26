VERDICT: FAIL

**GPU launch blocked. Three reproducible integrity failures require correction.**  
Read-only CPU audit completed with CUDA hidden. All paths below are relative to the snapshot.

**P0 — Launch blockers**
- **ALiBi certificate violation.** CPU Triton interpreter, 4K archive, 128 clusters, WD-CSD enabled, δ=10⁻³. Accepted `q=2²⁰`, `k=8`, opposite unit values at distances 1 and 3 produce FP32 logit ties. Observed error `0.062419` exceeds bound `0.024097` by **2.5903×**.
- The independent verifier correctly rejects this result. The bound omits FP32 logit rounding error. `fused_sparse_gather_attn.py:263–264,290–299`, `harness/architecture_v3.py:1041–1049,1421–1428`.
- **KG-V3-4 fails open.** Injecting `trained_bf16_520_causal_leak=1.0` into the passing fixture still yields PASS, including transactional finalization. The validator trusts `leak_ok` without validating the BF16 measurement. `harness/kg_validator.py:623–635`, `harness/finalizer.py:159–168`.
- **G4 accepts unsigned evidence.** Reproduced PASS using `harness/SHA256SUMS` itself as the PASS report. Only timestamps are checked, excluding parent kernels. `harness/pre_audit_cpu_gate.py:313–327`, `harness/run_stage3_gpu.sh:33–39`.

**P1 — Experimental integrity**
- **Archive causality is caller-dependent.** With `query_pos=0` and a future-only value at position 2, interpreter output was `0.25`, certificate PASS. Normal chronological streaming avoids this, but arbitrary-position queries lack masking. `harness/architecture_v3.py:1102–1104,1116–1147,1346,1860–1864`.
- **WD-CSD evidence is unenforced.** Built-in calibration replaces the named external module. Residual compensation exists, but injecting `invariance_err_fp64=1.0` still passes KG and finalization. `harness/architecture_v3.py:827–840,1072–1085`, `harness/kg_validator.py:533–570`.
- **VRAM monitoring deviates from preregistration.** CUDA fallback monitoring pauses during graph capture and remains eligible for PASS. `harness/train_and_falsify_stage3.py:693–708`, `harness/kg_validator.py:370–375`, `harness/FC_NET_V3_PREREG.md:27`.
- **Executed compute is undercounted.** HD training ledger charges `1.101G` versus documented fused GEMM work `3.590G` FLOPs/batch. `harness/architecture_v3.py:2145–2159`, `harness/train_and_falsify_stage3.py:893`, `KERNEL_DESIGN_AND_PROOFS.md:126–128`.
- **Sparse timing includes specialization overhead.** Growing base length is a Triton constexpr, potentially generating 128 specializations. Full padded K/V are recast each step. `fused_sparse_gather_attn.py:256,310,329–331`, `harness/architecture_v3.py:1275–1282`.
- **G2 baseline coverage is vacuous.** Llama and Qwen return empty head reports and NaN entropy statistics while passing. `harness/pre_audit_cpu_gate.py:134–151,187–195`.
- **G3 kernel manifest is optional.** Missing parent manifest silently bypasses kernel verification. `harness/pre_audit_cpu_gate.py:256–272`.

**Verified survivors**
- G1–G3 and G5–G6 passed through CPU probes in `2.40s` internally. All six arms showed zero FP64/BF16 leakage at tested boundaries and every cut at L=32. `harness/pre_audit_cpu_gate.py:330–350,510–537`.
- Variable-lag copy passed, minimum `std/L=0.2133`, minimum 53 unique lags. `harness/tasks_v3.py:99–136`.
- HD C=32 IEEE lock, GQA, causal WY and zero future gradients passed interpreter checks. `fused_householder_delta.py:99–103,176–190,213–219,384–394`.
- Sparse FP32 biases/logits, BF16 output, `safe_m`, strided queries, invalid-query poisoning and Hopper guards passed CPU checks. `fused_sparse_gather_attn.py:24–36,247–251,263–264,293–308,354–362`.
- Primary CUDA dispatch is structurally reachable without a zero-slope or override requirement. `harness/architecture_v3.py:1261–1288,2114–2123`, `harness/train_and_falsify_stage3.py:950–956`.
- Parameter parity passed, maximum deviation `0.0303%`. Algorithmic EqW maximum deviation `0.00432%`. KG-V3-1/2 negative mutations rejected. `harness/train_and_falsify_stage3.py:1017–1023`, `harness/kg_validator.py:238–323`.
- Graph cleanup, 5632/6144 MiB caps and strict exit threshold are present. Synthetic 49 MiB passed and 50 MiB failed. `harness/train_and_falsify_stage3.py:783–786,1005–1008,1058–1065`, `harness/run_stage3_gpu.sh:81–90`.
- All 21 manifest digests matched. AST inspection found zero bare assertions across 15 Python files. `SHA256SUMS:1–9`, `harness/SHA256SUMS:1–12`.

**Disposition:** Correct the certificate, validator and audit-seal failures before launch. Actual sm_86 execution, peak VRAM, graph replay and post-exit memory remain unverified. No files were modified.
