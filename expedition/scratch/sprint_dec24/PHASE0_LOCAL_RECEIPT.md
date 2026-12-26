# CrystalSpec Phase 0 · local receipt · 24 December 2026

**Gate 0B KILL · Gate 0A KILL · $0.00 cloud spend**  
Qwen2.5-1.5B base · NVIDIA GeForce RTX 3080 Laptop GPU · offline · seed 2400. [Full results](phase0_crystalspec/results.json) · [Checksums](phase0_crystalspec/SHA256SUMS)

Keep V5 W4 as the local speed and quality baseline. At B=1 Q2 was slower and used more energy. The interaction screen failed both thresholds. L0/6/10/21/22 improved C4 PPL by 29.39% over greedy k=5, so greedy was outside the 5% margin. Its measured wall ratio of 1.000833× versus greedy exceeded the strict cap. The 6 μs difference is too small to infer a stable slowdown.

## 0B · Quality and projection cost

| Arm | WikiText-2 PPL | C4 PPL | Q2 wins / 600 on C4 | Holm p |
|---|---:|---:|---:|---:|
| W4A16 g128 | 17.942234096 | 17.447864519 | 0 | 1.9279e-180 |
| Ternary + islands | 84.550187591 | 198.836658493 | 600 | 1.9279e-180 |
| Q2 + islands | 36.917252726 | 52.177222115 | — | — |
| Q2 all 28 | 45.048084335 | 74.081431677 | 599 | 2.8967e-178 |
| Q2 unrotated RTN + islands | 13538.717545883 | 19344.611813945 | 600 | 1.9279e-180 |

Q2 + islands lowered PPL versus ternary by 56.337% on WikiText-2 and 73.759% on C4. It beat both nulls and lost to W4 on every C4 window. All four WikiText-2 comparisons had raw p = 0.125 and Holm p = 0.5.

V5 train inputs 2,048, test 4 × 256. C4 validation shard 00000, first 600 documents with ≥257 tokens, first 256 next-token targets per document. Two-sided paired sign tests exclude ties. Holm families cover four comparisons per corpus. All 196 W4 and ternary code and scale hash pairs matched V5. Islands are L0, L26, L27. V5 weighted W4 RTN and H128 ternary share calibration activations with H128 Q2. Both low-bit GPTQ arms share the 1%-damped Cholesky factors. The unrotated RTN control removes both rotation and feedback. Quality uses V5’s folded FP16 weights.

Binary16 0x6400 is 1024 with unit spacing. Depositing 2c and subtracting 1027 gives −3, −1, 1, 3 exactly. All 4,096 CPU and GPU lanes matched bitwise. Worst relative L2 across 448 Q2 projections was 0.00022207086. Q2 and ternary each store two code bits plus 0.125 scale bits per bulk weight.

| B | FP16 | W4 | Q2 | W4 ms / Q2 ms |
|---:|---:|---:|---:|---:|
| 1 | 8.018621 / 79.511 / 0.6375652 | 3.800457 / 79.474 / 0.3018925 | 4.068572 / 79.364 / 0.3226036 | 0.934101× |
| 4 | 8.371384 / 79.376 / 0.1659994 | 4.822367 / 79.780 / 0.0961133 | 4.374791 / 79.780 / 0.0871524 | 1.102308× |
| 8 | 8.479761 / 80.135 / 0.0849670 | 4.971125 / 79.829 / 0.0496382 | 4.590428 / 80.011 / 0.0459103 | 1.082933× |
| 32 | 10.198988 / 79.480 / 0.0253396 | 6.333384 / 79.739 / 0.0157819 | 6.491711 / 79.394 / 0.0161272 | 0.975611× |

Cells give **ms per replay / mean W / J per token**, each the median of three rotated rounds. The graph replays all 28 layers’ QKV, O, gate/up, SwiGLU and down projections on fixed real activations. It includes Q2 activation rotations and excludes attention and the vocabulary head. Q2 uses K-major uint32, BK=128 and four warps. Unmodified V5 W4 uses K tiles of 16 for B=1 and 32 otherwise. Energy integrates NVML board power over synchronized wall time. B=1 missed 1.45× and the 1.6× stretch. Energy increased 6.860%.

## 0A · Layer interventions and selection

On 256 WikiText-2 validation positions, all 28 unary and 378 joint interventions used the same packed file as 0B. Among 66 adjacent, boundary and top-ten unary pairs, L1/L2 had max absolute I **0.028884380 nats** (minimum 0.05). Zero and cloned-identity maxima were 0. An equally sized seeded sample of other nonadjacent pairs reached 0.015467736 (limit 0.014442190). Full-grid max absolute I was 0.028884380.

| Policy | W4 layers | Wiki PPL | C4 PPL | ms | W | J/token |
|---|---|---:|---:|---:|---:|---:|
| hand, pinned3 | 0, 26, 27 | 36.91725273 | 52.17722211 | 7.300281 | 77.848 | 0.5680185 |
| greedy3 | 25, 26, 27 | 43.29333485 | 72.03536443 | 7.300445 | 77.825 | 0.5679504 |
| first3 | 0, 21, 22 | 35.35956737 | 47.32219468 | 7.305614 | 77.703 | 0.5676086 |
| free3 | 6, 21, 22 | 38.81393095 | 57.04179966 | 7.312135 | 77.814 | 0.5690429 |
| greedy5 | 1, 2, 25, 26, 27 | 38.15995378 | 57.45979001 | 7.282776 | 77.751 | 0.5660930 |
| pinned5 | 0, 6, 22, 26, 27 | 33.34683180 | 43.46708305 | 7.289218 | 77.824 | 0.5674110 |
| first5, free5 | 0, 6, 10, 21, 22 | 34.52800606 | 40.57063273 | 7.288842 | 77.834 | 0.5675719 |

| Bees | C4 gain vs hand / greedy | Wall ratio vs hand / greedy | Raw p vs hand / greedy | Holm p vs hand / greedy |
|---|---:|---:|---:|---:|
| pinned3 | +0.000% / +27.567% | 1.000000 / 0.999978 | 1 / 2.897e-178 | 1 / 2.897e-177 |
| first3 | +9.305% / +34.307% | 1.000730 / 1.000708 | 4.071e-158 / 4.82e-181 | 1.221e-157 / 5.784e-180 |
| free3 | -9.323% / +20.814% | 1.001624 / 1.001601 | 3.948e-50 / 8.69e-176 | 7.895e-50 / 6.952e-175 |
| pinned5 | +16.693% / +24.352% | 0.998485 / 1.000885 | 4.82e-181 / 2.897e-178 | 5.784e-180 / 2.897e-177 |
| first5 | +22.245% / +29.393% | 0.998433 / 1.000833 | 8.69e-176 / 1.735e-173 | 6.952e-175 / 8.676e-173 |
| free5 | +22.245% / +29.393% | 0.998433 / 1.000833 | 8.69e-176 / 1.735e-173 | 6.952e-175 / 8.676e-173 |

Hand is always L0/26/27. Greedy uses the same k as Bees. Pinned fixes all three islands, first fixes L0, free releases all pins. At k=3 pinning all three leaves one choice. Identical sets share one measurement. B=1 decode includes attention with a real 255-token KV prefix and the tied vocabulary head. A win requires ≥5% PPL gain against both, wall ratios ≤1 and paired p < 0.01. Holm covers all 12 contrasts.

The Verge adaptation shrinks stalled neighborhoods, preserves pins across restarts and remembers only rejected sets. Exact swap blame applies to the fitted pairwise KL objective on the remaining Q2 layers. Exhaustive checks covered 3,276 triples and 98,280 quintuples. Largest Bees gap to its constrained optimum was 0 nats. These optima concern the pairwise model. Only the listed sets received held-out evaluation.

## Run integrity

- 0B ran 217.338 s. NVML peaks 77 °C, 80.778 W, 4160.9375 MiB. 24 slowdown samples, zero in accepted timing windows. Exit allocation 0 B. NVML and journal Xids 0.
- 0A ran 261.523 s. NVML peaks 77 °C, 79.995 W, 7722.0625 MiB. 0 slowdown samples, zero in accepted timing windows. Exit allocation 0 B. NVML and journal Xids 0.
- Both runs used the verified guard sequentially with a 12 GiB floor, idle GPU and 600 s cap. An earlier 0B attempt stopped on a hardware slowdown flag at 68 °C before recording the exit allocation. [Its log](phase0_crystalspec/B_attempt1.log) is separate. The rerun paused for cooldown and rejected affected timing windows.
- CPU replay matched byte-for-byte under -I -B, -I -O -B and -I -B -W error. 36 kernel/logic and 12 evidence faults caught per mode. Zero bare asserts. Run `bash replay.sh` from `phase0_crystalspec/` to verify offline.

### SHA-256

```text
304b9a42bf60a0d499de924467e7d058777470d721930962360b255b5ed6f079  results.json
6317ee146d714ff42e2918c17ee332d319f002d63c6c78636d8cd52e0a1b4486  gateB.json
e89335c9ce029110abec99895aec78ea925abad819d5efa95b354dc327d34c14  gateA.json
dc3854d99a50afd77f52e00048dbd19c804c8f750d05307d08cf7e5663e99ec2  cpu.json
e3870080951c2d6827ed42e2671fc6d854ee0955eff71c5838cf43b4640aa2ef  audit.json
314f3c9ec7fb0b2cab093da75378f58b608bbbbe47cc76e4111f7204cea6d48d  packed.pt
68a8bc2a4813277716957ec9c61a0fa2e26d58c70a6bc722d5b83fd2b76d633f  audit.py
a20478dd4cf51b99458c56a7886b2387cd41f89fbdc0abbe281ddabd709bb1c2  bench.py
bea89b006d61143d3ddb3a6bc93631cf72b8da4e93e9975593ddbd6a6f39a37e  epistasis.py
d765b40b71c406f51115b721582af3069ec3c198de18a87737f57cf545eda3ef  experiment.py
51121127308836098defb2d94b6ef740f8359ca68228468412f1f750952aaf1a  kernels.py
6e2f5c21276f18dfe756280363bcd2f60ac39fbb6347741022cca7e9a4d5827b  live.py
228b78aa7501bba20f925501df6cc98fe09df38a9038cf3e925e7ec65865ae7f  logic.py
557c8137ea3eaf6682f26aff9a118c0cf28a0b07d201350dc29f6f14c49eb560  receipt.py
29315e539a00ce2f90dea62d0f56ae10a4387477d6c8b64b80a88560d963fd75  replay.sh
ff72fe9bc8a8e00e28c1f4cb46cfb2eff7cbaaf9c8169fcde25b528a504882b1  run.sh
88d41e0893342a61f7d9299179a02b42e7d355ba31c08b861a3f954177798754  search.py
6bfc233f58f75c7f3b4cbcb999c0f2a30ad6b6cd69e7605473a15a4e42c3834c  verify.py
d42545ccb4ce4bd0c5ab5da854d1a561eb3630559a08266455798778d2999c3e  verify.sh
a961db72e75d52b18e6b0c9d379e51a26973b233385e0e127fdda7d648aec796  model.safetensors
```
