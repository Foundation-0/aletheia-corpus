# ASTRA-85 / LPI-446 verification receipt

The CPU audit passed. Several scientific gates failed. The sealed sample covers synthetic scores and states on one device. It does not establish a root cause, training stability or a production fix.

## Public context and test boundaries

The starting context was sections 2 and 3 of the supplied portal map, especially strikes 1, 2, 8 and 9. The programs implement the mathematical operators independently. No upstream kernel or model weights are in the bundle.

* [NVIDIA-NeMo/RL issue 5955](https://github.com/NVIDIA-NeMo/RL/issues/5955) reports a generation and training discrepancy with MXFP8. Here generation rounds both operands and training uses the unrounded reference. The two upstream paths are not reproduced.
* [NVIDIA-NeMo/RL PR 5963](https://github.com/NVIDIA-NeMo/RL/pull/5963) describes unclipped importance ratios and a separate squared log-ratio penalty. We measured the rollout expectation of the half-square proxy and separately the true reverse KL with unit coefficients. The full distribution one-step test is an operator analogue of REINFORCE-K.
* [TransformerEngine PR 4213](https://github.com/NVIDIA/TransformerEngine/pull/4213) concerns a fused RHT and NVFP4 cast in a backward operation. [Issue 4207](https://github.com/NVIDIA/TransformerEngine/issues/4207) concerns row and column amax offsets. We simulate format grids and test indices without dereferencing invalid addresses.
* [GatedDeltaNet-2](https://github.com/NVlabs/GatedDeltaNet-2) motivates channel erase and write gates. [NVlabs/kda issue 6](https://github.com/NVlabs/kda/issues/6) requests an inverse of identity plus a positive semidefinite matrix with two products. It is a separate numerical contract from the WY solve. The inverse probe uses a small synthetic batch.
* [NVIDIA/kvpress](https://github.com/NVIDIA/kvpress) motivates the key re-rotation question. Our invariant requires a common map on both queries and keys. [RocketKV issue 4](https://github.com/NVlabs/RocketKV/issues/4) motivates the final-token deletion counterexample.

## One guarded device execution

The following command ran once from the study directory with bytecode disabled. The supervisor sampled NVML while its single worker held the device context. Reproduction requires a fresh output directory containing the experiment script and DESIGN.md, and the same guard location or equivalent resolved path. The archived output is protected against overwriting.

```sh
export PYTHONDONTWRITEBYTECODE=1
python3 -I -B ../../../../scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 300 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B gpu_validate_nvidia_convergence.py
```

GPU custody SHA-256 for `gpu_results.json`

```text
d34da1ab578dd7ea345dac8af751bd86f9f02ba72c2c18e6ddd97ca39833fc76
```

* NVIDIA GeForce RTX 3080 Laptop GPU, SM_86, 8589934592 bytes. PyTorch 2.15.0+cu132. Seeds 1729, 2718 and 3141, with width added for state streams.
* Wall time 80.646820756 s and synchronized experiment time 78.633220979 s. NVML v2 sampled 3992 times with observed peak 309329920 bytes. Peak allocated 60804096 and reserved 73400320 bytes. Both allocator and sampled peaks passed 4 GiB. Sampling cannot exclude brief intervening spikes.
* Worker live allocations returned to zero. NVML recorded 1114112 bytes before and after. A separate device status check confirmed 2 MiB and 0% utilization. No study scratch files remain in /tmp.

## Itemized exact and empirical results

1. The manuscript derives sharp rounding-cell extrema and the signed two-operand residual. Unit-scale full-block suprema are 436736 and 166. Shared-spike suprema under the specified background caps are 6509560025/67108864 and 16745/16. The device reproduced the raw self-dot errors -97 and 514. Both rotations increase the first absolute error to 98 and leave the second unchanged in the rational example.
2. Softmax equality requires a common score shift. The paper derives the optimal range-only forward and reverse KL envelopes and ratio variance. Sharp transcendental values use certified rational intervals. The binary range-factor-two example attains variance 1/8. All 150 device rows passed the bound checks. Worst spike residual log and KL factors were 1.014101 and 1.312338 for MXFP8, 1.499013 and 2.766976 for NVFP4. The factor 10 residual test passed. The factor 2 joint test failed for NVFP4. Scale-based KL factors reached 7236.158 and 2896.874, failing both tightness gates.
3. Crest reduction reaches 2 or 4 on axes. A fixed inverse alignment undoes each benefit even for signed maps. The device measured axis peaks 1/2 and 1/4 and matched peaks 1. The following means summarize the spike and inverse tests. Benefit requires lower log error and KL. Reversal requires both higher on the inverse pair.

| Grid | Width | Spike mean absolute log error, plain to signed | Spike forward KL, plain to signed | Inverse forward KL, plain to signed | Benefit / reversal |
| --- | --- | --- | --- | --- | --- |
| MXFP8 | 4 | 0.03120934 to 0.02837871 | 0.0008162786 to 0.000652151 | 0.0006706156 to 0.0008162786 | PASS / PASS |
| MXFP8 | 16 | 0.03120934 to 0.02921127 | 0.0008162786 to 0.0006732005 | 0.0006657721 to 0.0008162786 | PASS / PASS |
| NVFP4 | 4 | 0.1246099 to 0.1396082 | 0.0127696 to 0.01379884 | 0.01386924 to 0.0127696 | FAIL / FAIL |
| NVFP4 | 16 | 0.1246099 to 0.1204038 | 0.0127696 to 0.01102173 | 0.01116927 to 0.0127696 | PASS / PASS |

4. Both penalty steps reduced reverse KL relative to the free step across the 50 seed-averaged cells. Both failed zero restoration. At equality a nonconstant reward can move the logits despite zero penalty gradient.
5. The first invalid flat element count is 2147483649. At stride 8192 the first unsafe base has row index 262144 and requires 262145 rows. The integer device probe crossed from 2147475456 to -2147483648.
6. The exact characteristic polynomial handles uneven gates and zero decays. The mixed probe gave determinant 3/64 and radius about 0.8921823. The triangular factorization matched exact step prefixes through zero decay. Maximum relative WY discrepancy was 3.792863e-7 in fp32 and 0.06086777 in mixed bf16. The first passed and the second failed.
7. A unit rank-one downdate becomes singular at coefficient one. A shifted positive semidefinite system remains positive. At condition 1000 product T passed at 9.197006e-7, while J failed at 1.117953e-6.
8. Common rotation preserved attention within 1.192093e-7. Scalar recurrence error stayed within 4.411724e-7. Channel error reached at least 0.2689358 at every checkpoint. Monomial necessity concerns transport of the whole diagonal family. Repeated joint eigenspaces allow additional fixed-gate rotations. The exact gate witness 209/1000 matched the device.
9. Deleting final mass a changes a unit-bounded output by at most 2a. The equal-score two-token example gave 1 and the device gap-16 example gave 1.9999997749296758.
10. All three state drift tests failed at the 0.1 threshold. Worst relative errors were 0.2943262 for MXFP8, 3.822977e41 for upward-scale NVFP4 and 213.3262 for nearest-scale NVFP4. A CPU dry run exposed upward-scale overflow. The guarded run used double precision updates in that arm to keep the trajectory observable. The other rounded updates used single precision. Comparisons reflect the chosen scale and accumulator conventions.

The paper separates N0 background from N1_prov synthesis and claims no N2_prov result. Exact checks validate finite witnesses and enclosures. Device probes sample the claims. They cannot verify universal quantifiers. Absolute rules and decision thresholds are in DESIGN.md.

## Final CPU verification

```sh
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --write --jobs 2
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

The exact check output was

```text
R4 CHECK PASS modes=3 usage=8 mutants=176 killed=176 survivors=0 misattributions=0 asserts=0 exact_floats=0 clean=PASS PYCACHE=0
```

All 13 digest checks passed. PYCACHE=0. The two workers evaluated 176 targeted certificate, telemetry and text edits in each mode. The suite checks input corruption and attribution. It does not mutate arbitrary program source. The CPU assembly helper can regenerate the two publications and certificate from the frozen measurement. The audit never launches a device computation.

## Verbatim SHA256SUMS.txt

This receipt was written after the final manifest and is outside its own digest list.

```text
0b2afe8bb8f65cbbbac9e33533f749f631056a6c572f3388d90916a076cd15c3  DESIGN.md
4d5801eea021f348acc00403904ae4429d14efe82aa46e8dec5febd38ef69e5e  MANUSCRIPT.md
27fa53f1619f8a99b3e16dd03a0014eef35a693b605e52d394ab685e4396bce3  R4_RECEIPT.json
feaa21876004efe7929b65065393dc9d50ee63dee26e5f2e9534d1a2f1ae0cf2  STUDY_REPORT.md
03dcc8655123939c77239e4764aefebfd99431be066bbf997b09de2573d1f8d3  assemble.py
62920f0d19f4d97749725c3a6f70edff2afc6af0c4cdef6d25f5b624c52d4713  exact.py
d34da1ab578dd7ea345dac8af751bd86f9f02ba72c2c18e6ddd97ca39833fc76  gpu_results.json
9bcde7b6ad20ac34ae0c05806e4713ff9c8adfb8f1ea62efe4f33c5b9f4025e1  gpu_validate_nvidia_convergence.py
22802582cbf8c65559accd68deee018cfabfafa780cea6c1cc7a2fb7df020ba8  mutate_nvidia_convergence.py
37aa949e2144ffc542476b9aba9d5a07ea6dfdf3e06d15487afa9b24bf26cf50  nvidia_convergence_certificates.json
8581c31f529cf0a6c58b9707a6492277adc2c4ac2abdeacf658fd14e326ccee2  report.py
b4e240c5ca18fab9094b256b4ecffcbe8744d94e9a7d844ff6b110a950a7b579  run_r4.py
b4df22ea8236e34a6459a0532ea3010dad7024d1f079af69a6a8f782e1e32f8c  verify_nvidia_convergence.py
```
