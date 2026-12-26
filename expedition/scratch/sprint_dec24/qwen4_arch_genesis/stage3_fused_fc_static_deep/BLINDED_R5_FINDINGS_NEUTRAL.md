VERDICT: FAIL

**Launch blocked.** Three independently reproduced integrity failures remain.

**P0 — Executed-FLOP parity is unsound.**
- `harness/baselines_v3.py:268–274,851–852,879–881` charges Llama triangular attention irrespective of the selected SDPA backend.
- CPU math-SDPA profiling measured **1,929,904,128 versus 1,679,228,928 charged FLOPs/sequence (+14.928%)**. CUDA backend costs remain unattested.
- `harness/kg_validator.py:262–273` reuses that formula, so KG-V3-1 cannot establish the preregistered 0.05% executed-work parity.

**P0 — Certificate counterexample survives WD-CSD.**
- `harness/architecture_v3.py:1187–1220,1654–1688` omits magnitude-dependent FP64 logit rounding slack.
- Reproduced with D=32, δ=0.001, slope=1/16, six singleton clusters, query position 5, four clusters pruned.
- Set q=(2²⁰ ×17, 1 ×15), null/final keys=(2²⁰ ×17, ∓2⁻⁹ ×15), opposing unit values, remaining KV zero.
- Exact error is tanh(15/512)=**0.029288496**. FP64 returned zero, bound **0.002000000001**, verifier **(True, 0.0)**. BF16 reference bound **0.024097087** also fails.
- This disproves universal certificate soundness. The production FP32-logit path has additional slack and did not fail this fixture.

**P0 — Impossible evidence passes KG and finalizer.**
- `harness/kg_validator.py:517–539,659–667` and `harness/finalizer.py:159–168,210–212` accepted all three independent fixture mutations.
- 65,536 cluster evaluations with maximum cluster size 4,094 is impossible. All 128 clusters per head must be nonempty, limiting maximum size to 3,969.
- 65,535 cluster evaluations is indivisible by 128 fixed-archive decode steps. HD chunk size 1 also passes despite the kernel requiring exactly 32 (`fused_householder_delta.py:102–103`).

**Additional findings**
- `harness/architecture_v3.py:408–413,1753–1755` labels HD execution before the kernel's internal fallback (`fused_householder_delta.py:380–383`). Attestation is inferred.
- `harness/architecture_v3.py:1421–1423,1484–1496` reported successful preliminary certification on NaN values. The independent verifier subsequently rejected them.

**Verified controls**
- FP32 IEEE WY, C=32, GQA and causal decay are present (`fused_householder_delta.py:94–108,176–224,384–386`).
- Sparse `safe_m`, query poisoning, contiguous conversion and FP32 accumulation are present (`fused_sparse_gather_attn.py:247–251,263–304,307–332,354–366`).
- Primary CUDA dispatch is reachable without a NoPE-only gate (`harness/architecture_v3.py:1501–1537,2408–2417`). WD-CSD is built in (`:930–1050`).
- CPU G1–G3/G5–G6 passed in 2.16s. All six arms exhibited zero sampled leakage and zero future attention at L=1024 (`harness/pre_audit_cpu_gate.py:408–427,590–624`).
- Parameter parity passed. Graph cleanup, allocator limits, Hopper pin and strict exit VRAM checks exist (`harness/train_and_falsify_stage3.py:786–789,1010–1031`; `harness/run_stage3_gpu.sh:13,63–106`).
- Zero bare asserts across 15 Python files. GPU execution, physical VRAM, G4 and external dataset dependencies remain unverified.

**Manifest verification — 9/9 kernel and 12/12 harness entries matched.**
`SHA256SUMS` `04a3c015f4b20c94bbf5dd8fc3718c46329dc49492a4c6dff9f130d297641475`
`harness/SHA256SUMS` `e3838a6007aee1121fabda55931128ee0ef80b2107815a3e6b0798e2be2ce0b2`
