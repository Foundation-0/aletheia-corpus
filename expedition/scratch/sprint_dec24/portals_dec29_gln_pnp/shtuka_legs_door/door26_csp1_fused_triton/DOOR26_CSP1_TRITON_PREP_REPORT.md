# Door 26 | Contractive quaternion scan preparation

**CPU_SMOKE_ONLY.** All 23 tests passed. Three isolated verifier runs matched byte for byte. Two independent CPU smoke runs produced identical receipts and stdout. The largest CPU forward and gradient errors were 6.374×10⁻⁶ and 9.587×10⁻⁶ respectively, rounded up. Every causal probe gave 0.0. No CUDA execution, board polling, guard invocation or Lean build took place.

**All five GPU gates remain unmeasured.** The two-update CPU fits do not establish a quality advantage. At length 1024 the Hybrid arm averaged 0.065735 bpb behind Diag and Pure averaged 0.207500 bpb behind. Pure correctly classified 2 of 12 held-out S₄ words at that length. With the correct rotations supplied, the lossless algebraic oracle classified 576 of 576. Only the trained model can earn KG-4.

[Preregistration](PREREG_DOOR26_STAGE2B.md) · [Full CPU receipt](STAGE1_VERDICT.json) · [Test log](verification/UNIT_TESTS.txt) · [Replay checks](verification/PREP_CHECKS.txt)

## What the experiment measures

Door 23 used a right action and a Hillis–Steele scan. Its recorded gaps suggest testing selective forgetting and reduced kernel traffic. Other differences, including calibration cost, projections, layout, SDPA implementation and readout scaling, can also affect the result. Door 26 measures full forward and backward throughput. The Door 23 timing cells measured inference.

The [new scan](triton_csp1_scan.py) uses one Triton launch per direction per layer. A program handles one batch/head stream, scanning parallel tiles of 128 tokens and carrying the last state into the next tile. Backward runs the conjugate adjoint and forms both input gradients in the same pass. The diagonal control has a dedicated scalar version. Live state remains four floats per quaternion head. Saved tensors for differentiation grow linearly with length. The scan has no global summary buffer or quadratic attention matrix. Execution still includes any necessary contiguous copies and the surrounding model operations.

The [models](csp1_models.py) use the original Door 23 Gram calibration and conjugate the projections to reproduce its right action. In the fixed-unitary arm the maximum absolute logit difference against the original model with identical weights was 1.192093×10⁻⁶. Diag differed by at most 7.748604×10⁻⁷. RoPE matched exactly. The additional per-head gate parameters cost five SwiGLU hidden units per block in the contractive arms.

**Interpretation limits**

- **Group identity.** [Door 8B's generator](../door8b_shtuka_reversible_gpu/run_door8b_gpu_bench.py) uses the binary tetrahedral group 2T. Its single nonidentity involution distinguishes it from S₄, which has nine. The [tasks](door26_tasks.py) run the original 8B generator separately. KG-4 uses genuine permutation products on four cube diagonals, with one quaternion lift per rotation and labels independent of lift sign. Both tasks fit the five matched arms from scratch.
- **Expressivity.** Identity rotation recovers scalar decay shared by four coordinates. The actual Diag control can select four independent decays. The unitary boundary requires α=1, supplied explicitly in the control. Nonexpansion of the homogeneous transition alone gives no uniform bound on accumulated injections.
- **Scope of a win.** KG-3 requires the same candidate for all nine language cells. Hybrid alone could clear KG-3 while Pure clears the other performance gates. The receipt separately flags `pure_all_gates`. The two domains use the same block design with separate fitted weights and task-specific input, output and FF widths.

## Exact parameter and modeled FLOP audit

Counts are trainable parameters. Forward FLOPs cover a batch of one byte sequence. A multiply-add counts as two. The maximum deviation from 139,584 across both tasks is 288 parameters, or 0.2063%.

| Arm | Byte params | Word params | FLOP 128 | FLOP 512 | FLOP 1024 | FLOP 2048 |
|---|---:|---:|---:|---:|---:|---:|
| CSp1_LogDet_Pure | 139744 | 139872 | 32286528 | 128742336 | 257350080 | 514565568 |
| CSp1_LogDet_Hybrid | 139744 | 139872 | 35592256 | 141965248 | 283795904 | 567457216 |
| Control_RoPE_Transformer | 139584 | 139712 | 40945536 | 272309760 | 834026496 | 2825680896 |
| Control_DiagLinearSSM | 139584 | 139712 | 31885184 | 127540736 | 255081472 | 510162944 |
| Control_UnitarySU2 | 139584 | 139712 | 32233024 | 128528320 | 256922048 | 513709504 |

The RoPE/Pure modeled work ratios at 128, 512, 1024 and 2048 are 1.2682, 2.1152, 3.2408 and 5.4914. The model charges one logical recurrence update per token, full-square RoPE attention and padded local tiles. Parallel scan work can exceed this recurrence count, while fused causal SDPA can skip masked work. These ratios do not predict measured speedups. The receipt records each component.

## CPU verification

The environment used Python 3.12.16, torch 2.15.0+cu132, Triton 3.9.0 and PyArrow 26.0.1, with CUDA hidden and one CPU thread. The [verifier](verify_door26_exact.py) checked 1,728 rational affine triples and 144 norm pairs, 105 model suffix perturbations, three calibration probes and 33 scan cases. Maximum calibration residual was 2.980232×10⁻⁷. The [individual results](verification/R4_BASE.json) include lengths 1 through 2051 with short, boundary and partial tiles.

| Scan | Forward | Autograd dA | Autograd dB | Explicit reverse dA | Explicit reverse dB |
|---|---:|---:|---:|---:|---:|
| Contractive | 5.810099e-7 | 2.422668e-6 | 6.075706e-7 | 3.112707e-6 | 6.079545e-7 |
| Unitary | 6.373357e-6 | 6.449751e-6 | 5.388821e-6 | 9.586165e-6 | 7.230412e-6 |
| Diagonal | 6.930087e-7 | 1.984054e-6 | 6.288529e-7 | 1.984054e-6 | 5.539450e-7 |

These are maximum absolute errors against independent sequential FP64 matrix actions and their autograd gradients. The reference used the same rounded inputs. All four kernel variants imported and lowered to verified target-independent Triton IR. Triton's CPU interpreter also ran the actual custom autograd function on CPU tensors. [Interpreter errors](verification/INTERPRETER.json) are ordered quaternion then diagonal, lengths 1, 128, 259 each. Their maximum over outputs and both derivatives was 1.6350641×10⁻⁶. The interpreter uses a sequential scan internally. CUDA lowering, warp behavior and board performance still require the hardware check.

| Evidence | Bytes each | SHA-256 |
|---|---:|---|
| [Base](verification/R4_BASE.json), [optimized](verification/R4_OPT.json), [strict](verification/R4_STRICT.json) | 11401 | `7fe4fd62f5bb2a780ea6fe432f11b7126d4c00185e5616f02d3cf69210d9244c` |
| [First receipt](verification/CPU_FIRST.json), [replay](STAGE1_VERDICT.json) | 62135 | `d1e1beccee1f24f534dea852b4870c44d8599c20b570a4f04912dd4843d7e296` |
| [First stdout](verification/CPU_STDOUT.json), [replay stdout](verification/CPU_REPLAY_STDOUT.json) | 219 | `9eab5f5303fb773bd9c3dd1bbb20692736b353f213e9700bd16f7484d50b2514` |

The runner reproduced the standalone oracle exactly. The AST audit found zero bare asserts across six Python sources. Unit tests include a synthetic gate replay, omitted-cell rejection, threshold boundaries, telemetry replay and a guard against selecting different candidates for different language cells.

## CPU smoke results

The original [Door 23 loader](../door23_shtuka_stage2_real_lm_mqar/door23_data.py) verified all three cached Salesforce WikiText-2 raw v1 parquet files. The snapshot revision is `b08601e04326c79dfdd32d625aee71d232d685c3`. The split audit found 600/60/60 disjoint articles and removed 62 overlapping training windows. Ordered digests matched for 84,778 training windows and 60 validation windows. Test articles contributed only to the exclusion audit.

All 20 speed cells completed an untimed forward, cross entropy and backward with finite gradients. All 15 language fits used two updates of two 128-byte examples. The table shows mean validation bits per byte over three seeds, each scoring the same 2,048 targets at each length. The full receipt contains all 45 values and signed control differences. Lower is better.

| Arm | L=128 | L=512 | L=1024 |
|---|---:|---:|---:|
| Pure | 7.850354 | 7.858207 | 7.859745 |
| Hybrid | 7.711406 | 7.716307 | 7.717979 |
| RoPE | 7.601519 | 7.605763 | 7.604470 |
| Diag | 7.653178 | 7.652383 | 7.652244 |
| Unitary | 7.842403 | 7.842030 | 7.842729 |

Each word fit used two updates of four training words. Each table cell reports clean / replacement hits, each out of 12 pooled examples across three seeds. This small sample checks the training and scoring paths. GPU gates will score each seed separately on all 576 examples.

| Arm | S₄ 256 | S₄ 1024 | 2T 256 | 2T 1024 |
|---|---:|---:|---:|---:|
| Pure | 0 / 0 | 2 / 1 | 0 / 0 | 0 / 0 |
| Hybrid | 0 / 2 | 1 / 0 | 0 / 1 | 1 / 0 |
| RoPE | 0 / 1 | 0 / 0 | 0 / 0 | 0 / 0 |
| Diag | 1 / 0 | 1 / 1 | 0 / 0 | 0 / 0 |
| Unitary | 1 / 0 | 0 / 0 | 0 / 0 | 0 / 0 |

The known-rotation algebraic check achieved 576/576 clean and 24/576 replacement hits for each group and length. It uses supplied transitions and a fixed decoder. None of those hits enter KG-4.

## Guarded RTX 3080 Laptop GPU launch

**Later GPU slot only.** The exact command assumes the assigned board is device 0. The flags were checked against the local guard source. Save the preregistration manifest digest independently. [PREREG_SHA256SUMS](PREREG_SHA256SUMS) seals the protocol, six sources and five original dependencies. [SHA256SUMS](SHA256SUMS) adds the evidence and this report. The live worker log and future GPU receipts are excluded.

```bash
(
  set -euo pipefail
  cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door26_csp1_fused_triton
  export CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1
  export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
  export PYTHONDONTWRITEBYTECODE=1 TRITON_DEFAULT_FP_FUSION=0
  unset TRITON_INTERPRET
  py=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
  guard=[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py
  printf '%s  PREREG_SHA256SUMS\n' 79f28fb87ba34030721e014dfd9685347fd1f09bb36254d4e6814ae0771c8fcf | sha256sum -c -
  sha256sum -c PREREG_SHA256SUMS
  sha256sum -c SHA256SUMS
  "$py" -I -B "$guard" --exec --pool heavy --min-mem-gib 12 --require-gpu-idle --timeout-seconds 535 -- \
    "$py" -I -B run_door26_gpu_bench.py --device cuda
)
```

The full run includes Step 0. For an isolated inspection only, append `--check-triton-on-gpu` to the last command inside the same guard. It writes `gpu/TRITON_CHECK.json` with the stricter 10⁻⁴ gradient diagnostic. Keep the first full receipt at `gpu/STAGE1_VERDICT.json`. Check the verdict and individual gates even when the shell exits nonzero.

The planned suite includes 20 synchronized windows, 2,880 LM updates and 7,680 word updates across both groups. The nominal timed windows and warmup use at least 40 seconds. The internal ceiling is 525 seconds and the guard limits the child to 535 seconds. The allocator cap is 3.5 GiB. Success requires measured wall time below 540 seconds, allocated, reserved and sampled board peaks below 4 GiB and exactly zero live allocator bytes at exit. The UUID-specific nvidia-smi sampler integrates whole-board watts with no idle subtraction. Polling can miss short spikes. These limits and the tok/s and tok/J targets await hardware verification.

## CPU reproduction

Run from this directory. The smoke command rewrites only the CPU receipt. The sealed first receipt remains available for comparison.

```bash
(
  set -euo pipefail
  export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 HF_DATASETS_OFFLINE=1
  export OMP_NUM_THREADS=1 MKL_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
  unset TRITON_INTERPRET
  py=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
  sha256sum -c PREREG_SHA256SUMS
  "$py" -I -B verify_door26_exact.py | cmp - verification/R4_BASE.json
  "$py" -I -O -B verify_door26_exact.py | cmp - verification/R4_OPT.json
  "$py" -I -B -W error verify_door26_exact.py | cmp - verification/R4_STRICT.json
  "$py" -I -B -W error test_door26.py
  "$py" -I -B run_door26_gpu_bench.py --device cpu --smoke | cmp - verification/CPU_STDOUT.json
  cmp STAGE1_VERDICT.json verification/CPU_FIRST.json
  sha256sum -c SHA256SUMS
)
```
