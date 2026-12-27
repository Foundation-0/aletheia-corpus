# FC-Static-Deep v3.2 preregistration

This snapshot fixes the two-seed RTX 3080 protocol before the blinded review. CPU fixtures test the harness and make no prediction of live performance.

## Training and comparisons

Seeds 370 and 371 run the four arms below in forward and reverse order. Use the offline, hash-checked WikiText-2 byte splits and identical absolute-index synthetic curricula. Train for 140 seconds per arm with batch size 16 and length 256. Restore initial weights, optimizer and RNG after two warmup steps and profiling. Include data generation, synchronization and checkpoints in the clock. Discard an over-budget update using a device weight snapshot in the last two seconds. An earlier unexpected overrun aborts.

All arms weight supervised row means by the square root of the target count. AdamW uses betas (0.9, 0.95), decay 0.1 on matrices and zero on lower ranks, and gradient clipping at 1. The learning rate is 0.0025 times the 64-update linear warmup factor and the slot cosine with a 10% floor. Each 16-example block has 8 uniform copies, 5 LM rows, one binary arithmetic row and two rotating tasks for the first 24,000 examples. Later blocks have 3 copies, 8 LM rows, one binary arithmetic row and four rotating tasks. Partial batches preserve the sample stream.

Both FC models use width 128, four pre-norm layers, four 32-dimensional HD heads per layer, C=32 and one attention module at block index 3. The primary has two ALiBi and two NoPE heads, Conv2-K and SwiGLU widths 368/368/368/357. H2 starts with Q copied into K, residual Conv2-K coefficients (1, −1) and log temperature −0.45. The control has four NoPE heads, no Conv2-K and final width 358. H2 is exempt from the entropy penalty on both. The other heads ramp from zero at 98 seconds to 0.005 at 140 seconds. Both require BF16 efficient SDPA with the aligned causal mask during training. Llama requires Flash training and FP32 math SDPA for incremental decode.

| Arm | Parameters | Algorithmic FLOPs/seq | Executed FLOPs/seq before entropy | Equal-work examples |
|---|---:|---:|---:|---:|
| llama | 962944 | 1679228928 | 1721335808 | 6176 |
| qwen4_mini | 962944 | 1023602688 | 1186332672 | 8961 |
| fc_v3_nope_warm | 963044 | 1551826944 | 1904017408 | 5583 |
| fc_static_deep_v3_2 | 962916 | 1551630336 | 1903820800 | 5584 |

Snapshot at 2,048 examples, at the nearest whole example to 10,630,969,950,208 executed FLOPs, and at the last complete update within the slot. Equal-work tolerance is 0.05%. Entropy must start after equal work. Charge 6 × 96 × 256 × 257 extra FLOPs per example with active entropy. Evaluate LM and all eight tasks at 256 and 1024 tokens.

## Required evidence

Both seeds must independently pass all four gates in `kg_validator_v3_2.py`. No averaging across seeds.

1. KG-V3.2-1 requires exact parameter, curriculum, timing, training and work records, at least 12,000 uniform copies per arm, and verified profiler components. The primary must beat both Llama and Qwen by at least 0.05 nats per byte at each length under both equal-work and equal-time comparisons.
2. KG-V3.2-2 requires primary equal-time uniform copy accuracy of at least 0.90 at 256 and 0.50 at 1024, and binary arithmetic accuracy of at least 0.99 at 1024.
3. KG-V3.2-3 requires exact 4K graph throughput at least twice the faster of Llama graph and Qwen eager, with 128 decode steps and five repeats. Require exact repeats, graph/eager and sparse/dense argmax agreement of at least 0.99, maximum logit error at most 0.50, and relative decode VRAM parity. Hybrid WD-CSD must certify at least 96% token pruning with zero violations at delta 0.001. Sparse throughput is diagnostic. Enforce continuous 50 Hz nvml_v2 monitoring and allocator/physical ceilings of 5,632/6,144 MiB.
4. KG-V3.2-4 requires exact zero FP64 and BF16 causal leakage, finite weights and gradients, no dead tensors, pre-norm and fused FP32 HD on FC, zero allocated bytes after teardown and under 50 MiB reserved after teardown and used after exit. Require consistent transactional finalization.

## CPU and launch checks

Run `./verify_cpu.sh` for three isolated CPU replays including synthetic validator faults, interpreted Triton, offline sm_86 assembly and the four-arm dry run. G1 checks lag diversity, G2 initial attention health, G3 the manifest and citations, G5 causality and G6 numerical precision. The preflight deadline is five seconds. G4 is tested with fixtures on CPU. Launch requires a separate blinded PASS report binding the manifest digest and postdating every tracked file, plus an idle GPU and 12 GiB free host memory.

## G3 SHA-256 registry

The manifest covers this document and the following 18 files. The findings record the manifest hash separately to avoid a circular dependency.

```
8ee97a4ff84909f31e3f912e58c9e5bc09b11022454c53dcbc29b29398d5cc33  architecture_v3_2.py
39d72048a17b3b71ca40af9c9c419a57db81fa0837bda01534029175a07e85ca  baselines_v3.py
a23d53f05292156b2ac651cf679cd098a8dfb915fc1f21e7044b5097b3bfb15f  finalizer.py
2bc70bdd3369bb37f632ff44ef75438bbb46aa18cc0237172d85c39661c657c8  fused_bf16_alibi_decode.py
e922c33e972fd07bffdc6807a070edeba909a0559cac3340f84f5d5cbc448559  fused_householder_delta.py
b203b4483eb072499cfa50eff08ceb24ff02a67a56fe23f29cad471f4cb675d9  fused_sparse_gather_attn.py
5e5af3ab633e0d8f9d644d035959138851b8689e380a2f56a5f52a7798e13bee  kg_validator_v3_2.py
f1e3e975ba9beffb7f059cb25b6df508ef14cadae68e510f701c33fd82435e7b  pre_audit_cpu_gate.py
d49f992d0e13883b0cfb3c2b7a2703852abd3dd97f467c9184fd705b47dd8bbe  roofline.py
44fc79626742ae6d6eeb32842c7c61385869f05f3236e44bfb2ddde21e8d52f9  tasks_v3.py
2ef2cd906a75100a15d10e7cdfa145fe633b6884b58509d5d54a4fc9644542c7  test_kernel_cpu.py
c9e024bb7607d5ab7039b52abbc5b968bdad323a76e09aad0e08b670dda79239  test_kg_validator.py
e556483400c59f1b7110c339e465dc0809577f732112e577fbf3c6d264fd89a7  test_stage3_v3_2_cpu.py
cd5cc86aada02b28532a0c3cb6137a19d32d05de3dc300d8a6694518275efc0c  test_v32_proofs.py
c8920f436152ef88a3c2fbae79bb3e24c960eec1d410b878931240933f0cfb11  train_and_falsify_stage3_v3_2.py
f1488bc304d576633f4df97bc10ff8648d768dfec04d10a753490273e12dd535  vram_monitor.py
b41de791f8bc54c1673a0410853012a72f0a08b692fdde4c265b4fbca4681fac  run_stage3_v3_2_gpu.sh
3ef50931e696f7356090aca6ed4bd0ea4b333fa9f84f023bf498b9ed7c199385  verify_cpu.sh
```
