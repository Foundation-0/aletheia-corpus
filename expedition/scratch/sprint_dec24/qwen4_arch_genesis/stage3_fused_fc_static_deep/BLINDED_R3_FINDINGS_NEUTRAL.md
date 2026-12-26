VERDICT: FAIL

**Block GPU launch pending correction and re-audit.** Read-only CPU audit completed with `CUDA_VISIBLE_DEVICES=""`. No files modified.

### P0 — Reproduced correctness blockers
- **Future-key leakage.** Cluster enclosures incorporate future keys before causal masking. Changing only key 23 changed the BF16 output at query 22 from `0` to `3.174e-6`. Both certificates passed with WD-CSD enabled. `harness/architecture_v3.py:826–848,1161–1192,1340–1348`.
- **Unsound public error bound.** The existing `q=2²⁰, k=8` ALiBi fixture produced error `0.062419` against default bound `0.024097`. Omitting optional `q_scaled` silently removes FP32 rounding slack. `harness/architecture_v3.py:1108–1116,1134–1145`.
- **Mixed-precision certificate violation.** FP32 prefill keys with BF16 archive storage produced `2.565×` the certified bound. Enclosures precede the lossy storage conversion. `harness/architecture_v3.py:850–854,1007–1008,1030–1034,1373–1385`.
- **False certificate rejection at launch dimensions.** CPU Triton interpretation with 4,096 tokens, 128 clusters, four heads, WD-CSD and entirely zero values returned `(False, inf)`. Different reduction layouts produced an `8.88e-16` lower-bound discrepancy. `harness/architecture_v3.py:1301–1304,1491–1496`.

### P1 — Experimental integrity and launch risks
- **G6 false positive.** The primary dispatch spy recorded `ok=False`, then the second fixture overwrote it with `True`. G6 passed. `harness/pre_audit_cpu_gate.py:490–499,512–517,545–555`.
- **KG-V3-3 accepts impossible evidence.** Mutating the passing fixture to claim 1,320,709 pruned token evaluations from one dropped cluster still passed all four gates. `harness/kg_validator.py:509–530`.
- **NVML v2 requirement unenforced.** Missing or failed v2 calls silently use v1 under the accepted `nvml` label. `harness/vram_monitor.py:142–157,187–191`, `harness/kg_validator.py:371–377`.
- **Teardown evidence gap.** A mutated record retaining 600 MiB reserved memory passed KG-V3-4. Only allocated bytes must reach zero. `harness/kg_validator.py:614–623`.
- **Compute parity is algorithmic only.** Confirmatory EqW executed FLOPs are 10.371T Llama, 11.970T Qwen and 12.144T primary. Primary receives 17.09% more executed work. `harness/kg_validator.py:190–197,260–270`.
- **Precision exposure.** Global TF32 is enabled despite FP32 attention and baseline WY claims. `harness/train_and_falsify_stage3.py:1006`, `harness/architecture_v3.py:1708–1726`, `harness/baselines_v3.py:124–145`.
- **Relative VRAM risk.** CPU tensor-lifetime tracing observed approximately 928 MiB FC versus 721 MiB Qwen prefill peaks. The dense mask alone creates three simultaneous 256 MiB tensors. `harness/architecture_v3.py:1667–1678`, `harness/kg_validator.py:600–602`.
- **G4 lacks signature authentication.** Verdict text, digests and timestamps suffice. `harness/pre_audit_cpu_gate.py:335–356`.

### Verified controls
- HD CPU interpreter passed forward/backward, GQA, causal perturbations and C=64 rejection. IEEE FP32 is explicit. `fused_householder_delta.py:102–103,176–190,202–219,384–386`.
- Sparse CPU interpreter passed 112 heads with zero packed-certificate violations, strided queries, `safe_m`, overflow poisoning and FP32 ALiBi. `fused_sparse_gather_attn.py:247–251,263–264,290–308,354–357`.
- Primary 4K sparse dispatch is reachable without a NoPE-only or mandatory override gate. Actual CUDA execution remains unverified. `harness/architecture_v3.py:1360–1390`, `harness/train_and_falsify_stage3.py:947–953`.
- All six reference arms showed exactly zero leakage at every tested suffix cut, FP64 L=32 and BF16 L=520. Variable-lag G1 passed. `harness/architecture_v3.py:2300–2373`, `harness/tasks_v3.py:99–136`.
- Built-in WD-CSD provides residual compensation, with no separate calibrator file. `harness/architecture_v3.py:903–917,925–998,1169–1181`.
- Parameter parity, graph release, allocator ceiling, Hopper pin and post-exit `<50 MiB` checks are present. Hardware outcomes remain unmeasured. `harness/train_and_falsify_stage3.py:779–782,1003–1020`, `harness/run_stage3_gpu.sh:13,65–102`.
- Zero bare asserts across all 15 Python files. Both manifests verified completely, 9/9 and 12/12.

### Verified manifest SHA-256
`40f2daee9084f9fa9c7f0b23d82f3692291970e4405d22b1c2e1429ce7c0759d  SHA256SUMS`  
`918ab3b7c512e35a041e8e3f9169418edeeaedeb2c41fbb0289acb316f35507a  harness/SHA256SUMS`
