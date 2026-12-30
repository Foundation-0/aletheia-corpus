# Door 30 | Door 26B calibrated quaternion observer

**CPU preparation and verification only.** The RTX 3080 experiment is pending. None of the five live gates has a verdict. The throughput, energy, memory and wall-clock targets require a live run. All build, compilation and test processes here used `CUDA_VISIBLE_DEVICES=""`. No GPU, NVML or live CUDA benchmark was used.

## One-line RTX 3080 launch

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door30_door26b_kalman_so3_triton && CUDA_VISIBLE_DEVICES=0 timeout --kill-after=3s 355s "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_door30_gpu_bench.py --device cuda
```

The command assumes the 3080 is physical index 0. It exposes a single device. The launcher checks the device name and identifies the same board in NVML by UUID. It verifies the sealed files, repeats CPU verification, runs live kernel parity and causality checks, and only then runs the paired benchmarks. The first full receipt is `gpu/STAGE1_VERDICT.json`. Subsequent attempts have separate names. The JSON contains the raw power trace, stage histories, complete per-seed grids, gate components and source hashes. Exit codes 0, 1 and 2 mean pass, kill and invalid respectively. A timeout or incomplete receipt cannot pass.

The harness checks elapsed time at 340 s. The outer timeout bounds a hung process. Allocator reservation is capped at 5 GiB and sampled whole-board memory must stay below 6 GiB. After releasing tensors, the cuBLAS workspace and the allocator cache, live allocated bytes must be zero. These safeguards bound the experiment. They cannot establish that the requested work finishes in the time or memory budget on an untested device.

## What changed

The source review covered Door 26's `triton_csp1_scan.py`, `csp1_models.py`, `door26_tasks.py` and `run_door26_gpu_bench.py`, the Door 23 controls and data path, the Door 8B generator and CLOUD-U7's `tri_arch_deconv_graph_csp1.py`. Door 26's local GPU receipt showed about 1.917 million tok/s for pure CSp(1) versus 505 thousand for RoPE at 2048. Its pure-minus-diagonal bpb gaps at 1024 were +0.07576, +0.07782 and +0.11350. Those are historical results. This directory includes all code and three pinned WikiText-2 raw parquet files needed by the new experiment.

The open-loop control preserves whitening, conjugation, learned sigmoid contraction, the inverse-square-root time factor and the original parameter initialization. Its scan source is byte-identical to Door 26. All three controls matched their original states, outputs and gradients in CPU comparisons for both adapters at lengths 1, 17 and 129. The verifier pins the original pure control state hashes for byte seed 2303 and group seed 811.

The main byte model uses two learned observers with bounded noise channels and no explicit time factor. The hybrid adds one causal window-32 attention layer. The group model uses a different learned encoder. The new model changes several features together, so the whole-arm delta cannot identify a unique cause of the old drift or chance accuracy. The two matched ablations test narrower hypotheses.

| Trainable parameters | Bytes | Words |
| --- | ---: | ---: |
| Kalman_CSp1_Adjoint | 139,680 | 139,712 |
| Kalman_CSp1_Hybrid | 139,680 | 139,712 |
| Control_Door26_OpenLoop_CSp1 | 139,744 | 139,872 |
| Control_DiagLinearSSM | 139,584 | 139,712 |
| Control_RoPE_Transformer | 139,584 | 139,712 |

The negative controls keep the corresponding candidate counts. The gain-off model still allocates the Q and R projection rows, which have zero influence on its output. The signed S4 control retains the same trainable frame and terminal linear classifier.

## Forward equations and numerical range

Use scalar-first quaternions, Hamilton product \(\otimes\), unit \(u_t\), zero initial covariance \(p_0\) and mean \(m_0\), scalar \(Q_t,R_t>0\), and \(f_t=\rho_t^2\). The observation frame is already aligned. For isotropic covariance and identity observation, the scalar Kalman gain is optimal under the assumed linear noise model. On bytes, the network learns the noise parameters. No claim of empirical statistical calibration follows from the formula alone.

\[
 v_t=f_t p_{t-1}+Q_t,\quad D_t=v_t+R_t,\quad
 \beta_t=v_t/D_t,\quad k_t=R_t/D_t=1-\beta_t,\quad
 p_t=k_t v_t=R_t\beta_t .
\]

\[
 M_t=\begin{pmatrix}R_t f_t&R_t Q_t\\f_t&Q_t+R_t\end{pmatrix},
 \quad M_t\cdot p=\frac{R_t f_t p+R_t Q_t}{f_t p+Q_t+R_t},
 \quad p_t=\frac{(M_t\cdots M_1)_{01}}{(M_t\cdots M_1)_{11}} .
\]

The determinant is \(f_t R_t^2>0\). Projective equivalence permits rescaling the whole matrix. The earlier segment comes first in the scan interface and the later matrix multiplies it on the left. Each leaf and each product removes its binary log scale by multiplying by \(2^{-\lfloor\log_2(\max_{ij} M_{ij})\rfloor}\). PyTorch uses `frexp` and `ldexp`. Triton reads the binary32 exponent. The largest entry lies in \([1,2)\).

For the documented model domain \(2^{-5}\le\rho\le1,\ 2^{-20}\le Q,R\le 2^{10}\), the top/bottom ratios within each column lie in \([2^{-21},2^{10}]\). The left/right ratios in each row lie in \([2^{-21},2^{20}]\). A positive product inherits the first bounds from the left operand and the second from the right by weighted averaging. Hence the smallest normalized entry is at least \(2^{-42}\) in real arithmetic, and the terms in a matrix product stay between \(2^{-84}\) and 4. This gives ample FP32 range independently of length. The bound concerns positive projective matrices. Arbitrarily tiny affine memory coefficients can decay to zero and floating-point products can lose determinant precision. The code never inverts a prefix. It computes the retention fraction directly to avoid subtractive cancellation.

\[
 A_t=\rho_t k_t u_t,\quad b_t=\beta_t z_t,\quad
 m_t=A_t\otimes m_{t-1}+b_t,\qquad
 (A_2,b_2)\circ(A_1,b_1)=(A_2\otimes A_1,A_2\otimes b_1+b_2).
\]

The second scan derives both fractions from the previous posterior and the current input. Its fused output is either \(m_t\) or
\[
 y_t=\frac{m_t\otimes V_t\otimes\bar m_t}{\|m_t\|^2+10^{-6}} .
\]
On imaginary probes the numerator divided by the squared norm is the SO(3) action for nonzero states. The epsilon adds scalar attenuation near zero. The four-coordinate implementation also transports the scalar component with that attenuation. Both signs of the same state give exactly the same readout. Arbitrary sign flips inside an additive observation stream need not preserve the entire trajectory.

The pair-tree CPU fallback and the Triton hierarchy both have logarithmic parallel depth. CUDA uses 128-lane tiles and one 128-lane scan of complete tile summaries. A final parallel operation applies each incoming carry. Lengths through 128 use one kernel per pass. Longer lengths through 16,384 use three kernels per pass. The reverse scans use reversed indices and shifted coefficients. There is no serial loop over tokens or tiles. CUDA supports contiguous FP32 work buffers and first-order differentiation. The CPU reference also supports FP64.

## Analytic reverse pass

Let \(g\) be the cotangent of the readout, \(s=\|m\|^2+\epsilon\), and \(\langle\ ,\ \rangle\) the Euclidean inner product of coordinates. For the sandwich,
\[
 dV=\bar m\otimes g\otimes m/s,\qquad
 d m^{\rm local}=(g\otimes m\otimes\bar V+\bar g\otimes m\otimes V
 -2m\langle g,y\rangle)/s .
\]
For a direct readout the local cotangent is \(g\). Write \(I_t=\langle\lambda_t,u_t\otimes m_{t-1}\rangle\). With zero terminal contributions and optional direct cotangents \(g_t^\beta,g_t^p\),
\[
 \lambda_t=d m_t^{\rm local}+\bar A_{t+1}\otimes\lambda_{t+1},\qquad
 B_t=g_t^\beta+\langle\lambda_t,z_t\rangle-\rho_t I_t ,
\]
\[
 G_t=g_t^p+f_{t+1}(k_{t+1}^2G_{t+1}+k_{t+1}B_{t+1}/D_{t+1}),
\quad dQ_t=k_t^2G_t+k_tB_t/D_t,\quad dR_t=\beta_t^2G_t-\beta_t B_t/D_t ,
\]
\[
 d\rho_t=k_t I_t+2\rho_t p_{t-1}dQ_t,\qquad
 du_t=\rho_t k_t(\lambda_t\otimes\bar m_{t-1}),\qquad dz_t=\beta_t\lambda_t .
\]

The two reverse recurrences are quaternion and scalar affine scans. Their gradients include the optional \((p,\beta)\) outputs and the trainable probe.

## Word order and identifiability

The data label is the product \(x_1 x_2\cdots x_L\). Conjugation reverses this order so left multiplication can implement right-factor transport. The trainable per-head matrices start near conjugation with Gaussian perturbations of standard deviation 0.05. This is a strong geometric prior. The first observation, subsequent reliability and observations, transitions, frame and classifier are learned. A more reliable first observation initializes the estimate. The generator's Cayley table, oracle product and label never enter inference.

The SO(3) quotient identifies both lifts of every cube rotation. The binary tetrahedral group has 24 signed elements but only 12 rotations after quotienting. Its central sign is indispensable. The signed task uses the Spin(4) action \(q_L\otimes V\otimes\bar q_R\) at \(V=1\), with the estimated state as the scaled left factor and a learned unit frame on the right. This preserves the sign of the state with fixed frame. Jointly negating both factors is invisible. The S4 adjoint-off control uses that same signed decoder.

Every arm trains on the same prefix lengths 4, 8, 16, 32, 64, 256 with 64, 48, 32, 32, 16, 16 steps respectively. Evaluation at 1024 is zero-shot. Each null replaces the whole word with an independent word of equal length. Every ordered pair of true and replacement products occurs exactly once. The integer oracle is separate from learned accuracy.

## R4 CPU receipt

**3/3 PASS, byte-identical stdout.** Python 3.12.16, PyTorch 2.15.0+cu132, Triton 3.9.0 and PyArrow 26.0.1. Each JSON is 2,849 bytes and has SHA-256 `e66ed3cbc845fca74b9b1b1780e1093a535b17791c4692268f4c816f6301602a`. Both `cmp` calls exited successfully. AST inspection found zero Python assertion statements across the delivered sources.

```bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
PY="$HOME/.venvs/aletheia-gpu/bin/python3"
"$PY" -I -B verify_door30_cpu.py > verification/r4_standard.json
"$PY" -I -O -B verify_door30_cpu.py > verification/r4_optimized.json
"$PY" -I -B -W error verify_door30_cpu.py > verification/r4_werror.json
cmp verification/r4_standard.json verification/r4_optimized.json
cmp verification/r4_standard.json verification/r4_werror.json
```

| Absolute maximum | CPU result |
| --- | ---: |
| FP64 Riccati posterior and gain vs sequential | 3.331e-16 |
| FP64 observer output vs dense sequential | 1.776e-15 |
| FP64 autograd vs sequential autograd | 2.0522e-15 |
| FP64 analytic reverse vs both autograd paths | 1.7764e-15 |
| FP32 forward vs FP64 sequential | 1.5780e-6 |
| FP32 gradients vs FP64 sequential | 8.5583e-7 |
| FP64 posterior error at 8193 steps | 3.331e-16 |
| Prefix and reverse leakage, byte-model leakage, adjoint sign error | 0.0 |

The exact Fraction tests exercised 64 projective triples and 576 prefixes for three starting variances, with identity, associativity, chronological order and direct update checks. Exact arithmetic used integer representatives for the irrational unit lifts so their common squared norms cancel. All 24 binary tetrahedral and 48 binary octahedral lifts gave 12 and 24 distinct rotations respectively. Every ordered pair in each 24-class table matched. The independent integer oracle scored 576/576 on each group at both lengths and 24/576 on each null. Sign corruption, reversed composition order, a bad Riccati denominator and a future peek were all rejected for the intended reason.

The long FP32 stress test alternated extreme bounded inputs for 8,193 steps. All projective entries were normal and finite. The minimum observed normalized entry was 4.550e-13. FP64 autograd comparisons include gradients with respect to both noises, retention, transition, observation and readout probe. The dense sequential reference evaluates left-action matrices and the vector cross-product form of the adjoint.

### Additional CPU evidence

```bash
CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B -W error verify_door30_kernels.py
CUDA_VISIBLE_DEVICES="" TRITON_INTERPRET=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B -W error verify_door30_kernels.py
CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B -W error run_door30_gpu_bench.py --device cpu --smoke
```

* The CPU compiler emitted 30 SM86 variants, including 21 with scan operations in Triton IR. Offline compilation uses an explicit target without a driver.
* The CPU Triton interpreter ran actual forward and reverse kernel code in four cases at lengths 17, 65, 131 and 259, covering both readouts, optional output cotangents and tile carries. The largest absolute error vs PyTorch was 7.153e-7. Interpreter scan scheduling differs from physical warp execution. Compiled CUDA parity remains a live requirement.
* The sealed CPU smoke exercised the complete arm and seed grid with reduced training budgets and evaluation subsets. The receipt has status `CPU_SMOKE_ONLY` and all gates marked `UNMEASURED_CPU`. The pinned corpus produced 84,778 training windows after 62 exclusions and 60 validation windows. Training and validation window hashes match Door 26.

## Single-seed CPU development results

These are full-step PyTorch CPU pilots, separate from both oracle checks and the GPU decision. The development seeds overlap the preregistered GPU seeds. This is preliminary evidence, with no three-seed comparison to the two learned controls yet.

The main byte arm trained at length 128 for 192 updates of 16 examples, seed 2303. On the same 61,440 validation targets it scored **2.952215**, **2.944902** and **2.943576** bpb at 128, 512 and 1024. The signed change was −0.008640 bpb. The full positive-drift comparison requires paired retraining of the open-loop and diagonal models.

The learned word models trained from seed 811 for 208 updates of 64 examples. All cells below use the full 576 paired trials per length.

| Trained arm | Group | 256 correct | 256 null | 1024 correct | 1024 null |
| --- | --- | ---: | ---: | ---: | ---: |
| Kalman_CSp1_Adjoint | S4 | 576 | 24 | 576 | 24 |
| Kalman_CSp1_Adjoint | 2T | 576 | 24 | 576 | 24 |
| Ablation_No_Adjoint | S4 | 25 | 22 | 24 | 29 |

Removing the adjoint cost **95.83 percentage points** on S4 at 1024 in this pilot. The strong transition initialization and first-observation prior are part of the model. The results do not establish that an unconstrained randomly initialized network can discover the representation or that the curriculum alone caused the improvement.

Reproduce a pilot with `CUDA_VISIBLE_DEVICES="" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B -W error verify_door30_pilot.py S4`. The other case arguments are `2T`, `no_adj` and `lm`. Full histories are in `verification/pilot_*.json`.

## Live decision rules

[PREREG_DOOR30.md](PREREG_DOOR30.md) fixes the acquisition protocol and all thresholds before GPU execution. The five gates are conjunctive, with no substitution of the hybrid or aggregation across failing seeds.

| Gate | Required live evidence |
| --- | --- |
| KG-1 | CPU receipt plus compiled CUDA FP32 parity below 1e-4, exact sign equality and zero leakage through the live boundary tests |
| KG-2 | At 2048, both throughput and tok/J at least 2.0× RoPE, valid NVML and memory telemetry, zero exit allocation and less than 360 s wall time |
| KG-3 | For every seed, positive degradation at most half the positive open-loop degradation and 1024 bpb at most diagonal + 0.02 |
| KG-4 | For both groups and each seed, at least 90% at 256 and 75% at 1024, at least 50 pp over both controls and null at most 10% |
| KG-5 | At 1024, at least 20 pp S4 loss without the adjoint on all seeds, or at least 0.02 bpb worsening without calibration on all seeds |

The positive drift is \(\max(0,\mathrm{bpb}_{1024}-\mathrm{bpb}_{128})\). A nonpositive baseline drift cannot demonstrate the requested reduction. The KG-5 effect sizes operationalize the requested qualitative negative control. The harness reports both ablation effects. The corresponding training tasks run on identical batches.

Throughput uses resident batch 8, forward, cross entropy and backward, without optimizer steps. The same 2048 window supplies token rate and energy. For elapsed time \(T\), tokens \(N\) and trapezoid-integrated NVML board power \(E\) joules, `nvml_avg_power_w` is \(E/T\), `energy_j_per_tok` is \(E/N\), `energy_tok_per_j` is \(N/E\), and `energy_wh_run` is \(E/3600\). Full-run energy includes warmup and preflight overhead from the first to last reading. Its token count is the recorded workload count, excluding warmup repetitions. The speed gate only uses the paired measurement windows.

## Integrity

The preregistration manifest SHA-256 is `63df13b72e7db1696859de1d91e713432a8141f4f983fee1e6d173e630c5cad5`. The following entries are reproduced from [PREREG_SHA256SUMS](PREREG_SHA256SUMS). [SHA256SUMS](SHA256SUMS) also covers this report, the manifest and verification receipts. Run `sha256sum -c PREREG_SHA256SUMS && sha256sum -c SHA256SUMS` from the working directory before rerunning tests that replace receipt files.

```text
9c83277611c5bab76d425e6ed9b714349561d93b3cc12d49ca4f47286010f82f  PREREG_DOOR30.md
f9cdfec57585ea8650e9df975669307fad5b406bbd19ff83b85c6b01ac06a8ae  triton_csp1_scan.py
03cd721735ee5028436ac3c866e8377325c63edf58b900561a0c959caaa6d251  triton_kalman_csp1_scan.py
caf5c4173c6fb3e252eeaee825e9415dc1fc24d92d6e97f1d17946511c3d7ffd  door30_controls.py
f22bf74e0a0b61a5f5c30f0319aec389a2f0e1bc0171550ced0fd7da34964e99  door30_models.py
23ccdd36169f78d507f64029f5a986a9749759680a4a28d2cfd5997e69db5a8e  door30_data.py
03cf30ab2d93373a9559f6c03f817581ce0e0f12ab843fbec6eaeeae3dede799  door30_groups.py
dff1ca1846711046414c2bda6722783fe1258f9e272dcc6242d1d27216d81f55  door30_exact.py
a8e61c081fd908fcba3b84a51ab18568f389ed471124ec97e208bdbd3eedee2b  door30_meter.py
f55795c3d8f6b60f1c759f6b42669aed4d3d33320b95193b9be8677443bde326  door30_tasks.py
b43379b28ef446cdcc5e451f0d925b654fc867aa0d5ba49e28c4b0e16fb34ae5  verify_door30_cpu.py
0c06b68454c5f46c12c56c6d3f1e60ce1fcb341db132bdd476b6c236c594f08c  verify_door30_kernels.py
2429cfb5e2a61733faae7235d8451f6bc96d72da911fb4e7a2fe5c1826c9b3e8  verify_door30_pilot.py
948e63a15f02816baad5086822d03eadb6eed837c558ba72bdb28b6b079dd955  run_door30_gpu_bench.py
e83889baabc497075506f91975be5fac0d45c5290b6b20582c8cd1e853d0c9f7  data/train-00000-of-00001.parquet
204929b7ff9d6184953f867dedb860e40aa69c078fc1e54b3baaa8fb28511c4c  data/validation-00000-of-00001.parquet
5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91  data/test-00000-of-00001.parquet
```
