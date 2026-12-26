# CrystalSpinor-0 Stage-1 RTX 3080 ablation protocol

Hardware is the 8 GiB NVIDIA GeForce RTX 3080 Laptop GPU (SM 8.6). The latest run specification fixes seeds `0, 1, 2`, four arms, 720 seconds total GPU wall time, a 6.8 GiB VRAM ceiling, and the K-06 guard command below. The earlier 10-minute estimate is a projection. It is insufficient evidence that the reference implementation can complete the registered workload.

## Arms and training

| Arm | Configuration | Trainable parameters |
|---|---|---:|
| A1 CrystalSpinor-0 | 64 spins, 2 blocks, 4 Ewald heads, key width 32, FFN 128 spins, chunk 16, block SO(3) exit | 815,304 |
| A2 Local-LLG | A1 with Ewald disabled and FFN 270 spins. PCS-WY remains a contracting temporal scan. | 816,120 |
| A3 Looped-TF + RoPE | Width 192, 4 heads, 2 shared blocks, SwiGLU width 366, RMSNorm, untied vocabulary projection, base-10,000 RoPE | 815,808 |
| A4 zero precession | A1 with gamma projection removed and FFN 141 spins. Fit dt after training independently for each seed and task. | 815,612 |

All arms use the same data order within each task and seed, 256-byte vocabulary, batch 32, 4 training loops, AdamW (LR 3e-3, registered-horizon cosine decay, weight decay 0.01, clip 1.0), and BF16 linear projections. CrystalSpinor geometry and WY arithmetic run in FP32/complex64. Evaluation uses an FP32 reference. No weights are serialized. Round-robin training advances all 12 arm/seed rows per task in a sweep. The runner reserves evaluation time after 430 seconds and stops work at 705 seconds to leave teardown time. Incomplete training produces a partial diagnostic with the actual steps and measured thresholds. The registered gates require the registered training horizon.

| Task | Registered steps per arm and seed | Evaluation |
|---|---:|---|
| T1 Byte-LM | 600 | Length 128 training. Held-out windows of length 128, 256, and 512 at K=4, 4, and 8. Report bits per byte and 512 minus 128 drift. |
| T2 associative recall | 300 | Length 128 training, alternating 1/4/8 random distinct keys. Length 512 test with 32 examples per needle count and 32 shuffled-prefix single-needle decoys. Writes at slots from 8 to 40, read at L−8, over 16 possible values. The decoy swaps whole prefixes across samples while keeping the original target, and plants an independently drawn value for the queried key. A guess matches the original value with probability 1/16. |
| T3 modular arithmetic and parity | 350 | Nested prefix comb trees with randomized operand order. Mod-5 uses addition and multiplication, and parity uses XOR. Depth 1–4 trains at K=4. At test, score depth 1–4 and 5–8 at K=4/8/12, and check the K=1 shortcut separately at depth 4 and 5–8. Chance is 20% for Mod-5 and 50% for binary parity. |

T1 uses the two local cached WikiText-2 UTF-8 text files in `~/.cache/huggingface/s49b_eval/`. The custom training split concatenates the cached validation file, a newline, and the test-file prefix through the first newline after offset `len(test) - 131072`. The held-out split is the remaining test-file suffix. Each length uses eight held-out windows. PCG64 starts from the same seed at each length and maps the draws into that length's valid start range. The runner hashes both source files and both splits. T1/T2/T3 use separate training, evaluation, and Lyapunov fit/evaluation streams.

## Moving field and contraction

`zero_precession_moving_field` shows that gamma=0 traps nothing under the moving field H(t)=s′(t). For alpha=1 and any differentiable sphere trajectory s, s′ is tangent, so the zero-precession damping term reduces to s′. A4 compares dynamic-field phase mixing with and without precession at a matched measured contraction rate.

Estimate lambda(4→8) from the log ratio of two workspace trajectories per loop after a deterministic 0.01 radian geodesic kick at K=4. Select A4 dt from 0.25, 0.375, 0.5, 0.625, 0.75, 1.0, 1.5 on a separate calibration batch. Confirm a negative rate in both arms and an absolute gap ≤0.02 on a held-out probe. Report unmatched pairs explicitly. Measure the original/kicked trajectory differences through K=12, exit condition number and finite readout under a 2.5× dt CFL stress on T3.

## Quantization, sticking floor, and digital-register nulls

Evaluate FP32, W4A8, Q1.15 nearest-even, and Q1.15 truncation on identical inputs and trained states. W4A8 uses signed symmetric INT4 in input-axis groups of 128 per output row and signed dynamic per-tensor INT8 activations. Biases, scalar controls, and RMS gains use FP32 in W4A8. Q1.15 uses signed codes [−32768, 32767], scale 2^-15, and power-of-two per-parameter-tensor weight scaling. Hidden tensor boundaries include projected states, linear inputs and outputs, fields, gates, attention, mixer activations and the exit state. FP32/complex64 remains the arithmetic for WY solves, prefix products and the internal recurrent carries. This is an emulation of storage at the instrumented boundaries. A claim about a fully fixed-point recurrent kernel would require rounding its internal carries at each update.

For each arm and seed, report the exact maximum residual and deterministic sampled median in LSB units at instrumented sites on the first evaluation minibatch per condition. Include saturation fractions, a separate sphere saturation fraction, and the FP32 sphere crest-factor maximum and sampled histogram. Compare residuals against 0.5 LSB for nearest-even and 1 LSB for truncation in the interior. Saturation may exceed these bounds.

Test the scalar digital-register null separately on sampled learned PCS contraction factors q=exp(−dt·alpha·|H|). Under half-up, the upper sticking radius in codes is R_stick(q)=floor(1/[2(1−q)]). Half-even excludes exact boundary codes when the fixed code would be odd. Test codes 1, 2, 4, 8, 16, 32, and 64 using both rounding modes, including the q=15/16 control (8 stays 8 under nearest-even and moves to 7 under truncation). Scalar feedback on an integer code applies to both fixed Q1.15 and fixed-scale A8 lattices. Dynamic A8 can change scale between steps. Report how often the sampled scalar null fails and whether the task results change with Q1.15 rounding mode. A positive scalar fixed-code witness establishes an arithmetic sticking floor. Task-score agreement by itself cannot establish that a learned model uses an LSB register.

## Gates and verdict

Every pass requires all three seeds. Report per-seed hard-threshold flags, raw losses and counts, and sample mean ± standard deviation across seeds. Report stricter promotion targets separately from hard kills. The user's hard thresholds take precedence where this revision makes the earlier file more specific.

| Gate | Hard failure | Promotion target |
|---|---|---|
| G1 Quantization | A1 loses >0.05 bpb or >2 pp on any registered quantization mode or scored condition. | Crest ≤1.7321, zero strict clips, ≤0.01 bpb / 0.5 pp losses, Q1.15 gain over A3 ≥0.25 bpb on T1 at 4×. |
| G2 Recall | A1 single-needle 4× <85%, A1 decoy >15%, or A1 single-needle margin against Local-LLG <50 pp. | Single ≥95%, 4-needle ≥80%, Local-LLG single ≤15%, decoy ≤10%. |
| G3 LM | A1 1× tax >0.15 bpb, or A1 4× bpb > A3. | A1 1× tax ≤0.08 bpb and 4× advantage ≥0.15 bpb. |
| G4 Precession | Verified matched A4 closes the A1 mean K8/K12 OOD T3 advantage to ≤1.5 pp, including A4 wins. Unmatched pairs remain unevaluated. Record the T1 gap and match alongside T3. | Matched A1 gains ≥5 pp T3 or ≥0.03 bpb T1, with negative contraction and finite 2.5× CFL stress. |
| G5 Loop stability | K=8 or K=12 drops >3 pp from K=4 in ID or OOD T3, or evaluation has nonfinite readout. | ID drops ≤1 pp, OOD rises ≥3 pp at both depths, late workspace distances to s4 are nonincreasing, and exit kappa is unity within numerical precision. |

Use `PROMOTE_TO_STAGE2` only if the matrix and all promotion targets are verified. `KILLED` requires a registered hard failure. Use `PARTIAL_WITH_DIAGNOSIS` for truncated or unmatched comparisons and for results in the gap between kill and promotion thresholds. Truncated-training threshold flags are provisional.

## Guard and telemetry

```bash
env CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B verify_crystalspinor_invariants.py
PYTORCH_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_stage1_rtx3080.py
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_stage1_rtx3080.py --finalize
```

The finalizer queries NVML after the guarded CUDA process exits. The guarded worker samples gross NVML board power and memory every 500 ms, integrates observed power over time, and persists the verdict before releasing model state. Report sampled NVML peak, PyTorch allocated/reserved peaks, PyTorch teardown allocation, and final NVML memory and compute-process count. Teardown requires PyTorch 0 B and NVML <50 MiB with 0 compute processes. Driver-level idle memory is reported as observed. No benchmark checkpoints are written.
