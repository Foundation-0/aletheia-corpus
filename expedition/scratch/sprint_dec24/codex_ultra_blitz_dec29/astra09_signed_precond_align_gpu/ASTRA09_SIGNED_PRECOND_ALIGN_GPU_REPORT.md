# ASTRA-9 · Signed equilibrium solves and spinor alignment on an RTX 3080

**Decision. Advance the signed solver to an opt-in integration test. Block the alignment and boost replacements at 8× depth.** The signed solver passed even after counting map setup. An endpoint-only norm check would have approved all four FP32 sphere × cap combinations with intermediate errors above 100 million.

| Experiment | Law-4 | Decisive evidence |
|---|---|---|
| 1 · Signed preconditioner and transpose | **PASS** on the frozen linear proxy | Locked γ = −2 cleared all six held-out precision × seed gates. Setup-inclusive medians fell 27.8–77.3%. Universal acceleration is **FALSIFIED** by +3.25. |
| 2 · Alignment and retractions | **PARTIAL** | Alignment eliminated wrong-side endpoints and reduced synthetic NLL. Every alignment arm failed the depth gate. Stable unnormalized FP32 iteration of the literal aligned boost near antipodes is **FALSIFIED** for both caps. |
| 3 · Arithmetic, receipts and teardown | **PASS** | Three identical clean verifier runs, 44 semantic and 16 source mutations rejected. Both guarded exits returned to 2 MiB. |

[Locked design](PREREGISTRATION.json) · [Linear results](LINEAR.csv) · [Spin results](SPIN.csv) · [Exact paired intervals](BOOTSTRAP.csv) · [Receipt digests](receipts/SHA256) · [Full manifest](SHA256SUMS)

## Evidence boundary

The SHA-256 of the preregistration is `f99d280829ac5254096d92aefbff07c7ed5d0cbb8a40d5c40a7f9de39a968e10`. The file was sealed at 04:49:49 UTC on 2026-12-30, before the first guard admission at 04:51:29. Local time was the evening of December 29. [Input hashes](INPUT_SHA256SUMS) bind the ASTRA-8 report, pilot, verifier, audit correction and K-06 guard. Source manifests precede each run. The hashes and logs provide a local chronology without an independent timestamp authority.

Two sequential K-06 heavy admissions used the same **NVIDIA GeForce RTX 3080 Laptop GPU**, driver 615.78.08, PyTorch 2.15.0+cu132, CUDA 13.2, NumPy 2.5.5. Both required at least 10 GiB available host RAM, an idle device under 50 MiB, no compute clients and a Lean exclusion check. TF32 off, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, allocator fraction 0.795. No Lean builds, GitHub writes, trained parameters, release loads or weight changes. **WEIGHTS=0.** The pilot uses a constructed four-dimensional operator. The sequence layer has a fixed synthetic readout. No released model was evaluated.

## 1 · Which sign buys time?

For each seed the [GPU implementation](linear.py) draws 4,096 independent lower-left Gaussian perturbations with standard deviation 0.15, then the ASTRA-8 right-hand sides. Diagonal blocks stay fixed. The output cotangent is a detached copy of the RHS. With two copies of $J_2=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ and $B=I+\gamma J$, the two equations are

$$
 x'=B(r-Kx),\qquad y'=B^T(g-K^T y).
$$

For $z'=f-Az$, solve $(I+\Delta t A/2)[M,c]=[I-\Delta t A/2,\Delta t f]$ once at Δt = 0.125 and iterate $z\gets Mz+c$ from zero. Both GPU setup and recurrence use the stated precision. NumPy FP64 solves independently supply the two targets. The explicit control lifts each coordinate pair divided by eight to S², uses the pushed-forward velocity in tangent Cayley at γ = 0, then returns to the chart.

**Selection.** Minimize total censored paths, worst tick, sum of worst ticks, |γ|, then γ across calibration seeds 17–18 in both precisions. The worst ticks for −2, −3.25, +2, +3.25 were 56, 57, 113 and >384. [Calibration](receipts/calibration.json) SHA-256 `5f28850643646aa411af090fc8da1063be4d5d8b568abe06223de0a9b186a193` locked −2 before generating [seeds 19–21](receipts/test.json). Every control was retained. The [CPU audit](receipts/inputs.txt) replayed all randomized orders.

### Six held-out decisions

Each pair shows zero → −2. One tick follows the last relative L2 error above 10⁻⁹ in FP64 or 10⁻⁵ in FP32. Take the maximum over 8,192 primal and adjoint paths. Tick 385 encodes censoring at 384. **Zero paths censored** for either arm below.

| Seed | FP | Worst ticks | Recurrent median ms | With setup ms | Wall reduction |
|---|---|---|---|---|---|
| 19 | 64 | 165 → 56 | 8.163 → 2.970 | 8.851 → 4.319 | 51.2% |
| 19 | 32 | 93 → 32 | 4.770 → 1.684 | 7.492 → 2.660 | 64.5% |
| 20 | 64 | 165 → 56 | 5.164 → 2.890 | 6.338 → 4.575 | 27.8% |
| 20 | 32 | 93 → 32 | 4.159 → 2.057 | 10.539 → 2.391 | 77.3% |
| 21 | 64 | 165 → 56 | 8.700 → 2.831 | 7.301 → 4.163 | 43.0% |
| 21 | 32 | 93 → 32 | 4.284 → 1.700 | 5.311 → 2.678 | 49.6% |

The worst tick fell **66.1% / 65.6%** in FP64 / FP32. Both the user screen and ASTRA-8's stronger ≥20% setup-inclusive gate passed. Recurrent time is the median of nine synchronized CUDA event measurements after trajectory warmup. The separate wall median covers the first nine synchronized passes after a setup warmup, including B, map solve, zero state and recurrence on resident data. It excludes input generation, copies, oracle, trajectory recording, gradient validation and online stop detection. The budget comes from the offline trajectory. Independent timing windows and host dispatch noise can make one wall median smaller than its recurrent median. Never subtract these columns to infer setup time.

**Opposite sign.** +2 also beat zero on ticks at 113 / 63, but took about twice the −2 budget. The actual slowdown relative to zero appeared at +3.25. Every FP64 test system and 12,286 of 12,288 FP32 systems had at least one censored path. The −3.25 control settled in 57 / 33. The explicit chart took 155 / 86 ticks and 54.9–62.3 / 30.4–35.8 ms recurrent. The selected arm's maximum state norm relative to its target reached 1.449 vs 1.007 at zero. This is a real transient cost. These tick ratios need not reproduce continuous-exponential ratios.

### Full VJP and the printed integral

For $g^Tx_*$, the gradient row is $(y_*,-y_*x_*^T)$ with $x_*=K^{-1}r$, $y_*=K^{-T}g$. At tick 384 compare all 20 coordinates per system against the direct result, autograd through 2,048 midpoint steps including setup, and FP64 centered differences with step 10⁻⁵ on every coordinate. The explicit control uses 512-step BPTT on the first 64 systems only. Below are maxima of per-system relative L2 errors on test seeds. Scaled residual divides each equation defect by its own RHS norm.

| FP | γ | Direct | BPTT | Differences | Scaled residual |
|---|---|---|---|---|---|
| 64 | 0 | 4.64e−15 | 2.85e−15 | 1.05e−10 | 2.93e−15 |
| 64 | −2 | 1.68e−15 | 1.80e−15 | 1.05e−10 | 1.36e−15 |
| 32 | 0 | 2.45e−6 | 1.31e−6 | 2.45e−6 | 1.66e−6 |
| 32 | −2 | 6.22e−7 | 9.91e−7 | 6.22e−7 | 4.32e−7 |

The corrected sign gives the transpose of the **finite response**. The printed variant uses $B$ in place of $B^T$ in the adjoint alone. At −2 and the corrected stop, its worst gradient error was 3.38–3.43e−5 vs 7.15–7.60e−10 in FP64 and 2.90–2.99e−3 vs 5.56–6.00e−6 in FP32. It needed 113 / 63 ticks. **Lag, no divergence at −2.** Both limits equal the implicit inverse when both generators decay. For −3.25 the printed adjoint was still censored at 384. Even the correct sign at +3.25 missed the FP64 VJP bound at that horizon (4.90e−4). Algebraic correctness alone gives no finite-budget guarantee.

## 2 · A cured plateau can still fail depth extrapolation

The [spinor layer](spin.py) processes 32 × 128 tokens with 16 spins each. Each symbol left-multiplies by a ±90° x, y or z rotation. Prefixes act on a unit vector in S² or by Hamilton multiplication on a unit quaternion in S³. The independent [input audit](audit_inputs.py) checked 256 distinct sequences and all 65,536 prefix labels. The two spheres share sequences. The target is the signed largest coordinate of the clean causal prefix. Fields are noisy normalized copies of that prefix with independent Gaussian noise σ = 0.08. Logits concatenate four times the mean spin and its negative. **This is a denoising probe.** The field already contains the signal needed for classification. There is no prediction of future tokens, optimizer or learned sequence model here.

At each token, 14 channels start isotropically and two start at normalized $-H+\delta v$ with unit tangent v and δ = 10⁻⁵ or 0.01. All arms and precisions share the FP64 fixtures. Exact poles and zero field are separate tests. ASTRA-8's [audit correction](../astra08_evaccorp_spinor_hexode/WEFT_SPINOR_AUDIT_PR_RECEIPT.md) gives **51/105 and 56/105**, including nine adversarial starts. Its isotropic counts were 42/96 and 47/96.

The loss definitions use the Gram determinant in both dimensions. For unit s and fixed H,

$$
R_0=\|H\|^2-(s^T H)^2,\quad
R_+=R_0+\max(0,-s^T H)^2,\quad
\mathcal L_{\rm align}=\|H\|\left(1-\frac{s^T H}{\sqrt{H^T H+10^{-12}}}\right).
$$

For fixed fields, $t=s^TH$ and $P_sH=H-ts/(s^Ts)$. The three descent forces multiply $P_sH$ by $2t$, $2\max(t,0)$, or $\|H\|/\sqrt{H^TH+10^{-12}}$ for the smooth tilt (α = 1). The Gram identity on a unit sphere gives $R_+=\|H\|^2-\max(t,0)^2$. Its entire negative hemisphere is stationary. At the exact antipode even the smooth force vanishes.

Cross all three losses with tangent Cayley, zero-temperature BAOAB and the two literal boosts. Use h = 0.8, zero extra rotation, no state renormalization or early exit. BAOAB uses half projected kicks, half exact geodesic drifts and full drag exp(−h) from rest. It evolves a kinetic system, so the comparison is at matched steps. On alignment arms, use R+ only for the diagnostic stop (≤10⁻⁸, t positive, field norm >10⁻⁶). The extra aligned `safe40` control uses the radius-preserving formula below.

### Matched Cayley results

NLL is in nats per token. Drift is RMS logit change between steps 16 and 128, averaged over batches. FP32 results follow. FP64 gives the same K=128 counts. [SPIN.csv](SPIN.csv) covers both precisions and all depths.

| Sphere | Loss | Wrong at 128 | NLL 16 | NLL 32 | NLL 128 | Drift | Max defect at 128 |
|---|---|---|---|---|---|---|---|
| S² | R₀ | 56.267% | 2.401489 | 2.401488 | 2.401488 | 0.0001413 | 1.02e-05 |
| S² | R₊ | 56.267% | 1.619379 | 1.619379 | 1.619379 | 0.0001051 | 8.71e-06 |
| S² | Tilt | 0.000% | 0.306309 | 0.240058 | 0.240058 | 0.2881438 | 2.62e-06 |
| S³ | R₀ | 56.178% | 2.600635 | 2.600636 | 2.600636 | 0.0001430 | 1.8e-05 |
| S³ | R₊ | 56.178% | 1.803892 | 1.803893 | 1.803893 | 0.0001034 | 8.06e-06 |
| S³ | Tilt | 0.000% | 0.569180 | 0.486206 | 0.486206 | 0.2495399 | 2.86e-06 |

R₀ and R₊ left 294,999 / 524,288 and 294,533 / 524,288 spins on the wrong side on S² and S³, including **all** near-antipodes. The wrong rate among ordinary starts was 50.019% and 49.917%. Tilt with Cayley still had all 10⁻⁵ starts on the wrong side at 16 (6.25% overall). By 32 all cleared and by 128 all passed the positive R₊ stop. The large logit change is a consequence of late correction. Low drift alone rewards stationary errors.

**Exact paired 95% intervals.** Eight disjoint batches supply eight paired differences per comparison. All 8⁸ ordered bootstrap resamples are represented by 6,435 count vectors with their multinomial multiplicities. The verifier uses exact binary-rational differences and integer ranks at 1/40 and 39/40 of the mass. These are marginal percentile intervals with exact enumeration. Coverage remains a statistical approximation with eight batches. No pooling across seeds, spins, tokens, spheres or precisions. The [3,864 interval rows](BOOTSTRAP.csv) include absolute results and changes vs both Cayley anchors and matched loss controls. FP32 tilt minus R₀ with Cayley follows.

| Sphere | Δ wrong fraction | Δ NLL | Δ drift |
|---|---|---|---|
| S² | [−0.563360, −0.561785] | [−2.167003, −2.154533] | [+0.287993, +0.288012] |
| S³ | [−0.562820, −0.560682] | [−2.123024, −2.106050] | [+0.249380, +0.249411] |

Against R₊, the wrong-side intervals are identical. Δ NLL intervals are [−1.383887, −1.373901] and [−1.322523, −1.313245]. All 16 sphere × precision × matched-integrator contrasts clear the plateau test against **both** loss controls. Those are endpoint results. They cannot rescue a numerically invalid trajectory.

### The rational boost fails between checkpoints

![FP32 endpoint and trajectory norm defects](norm_defects.svg)

Let $u=\operatorname{clip}_{\rm norm}(hcH/2,\mathrm{cap})$, where c is the loss coefficient, $q=u^Tu$, $z=s^Tu$. The literal map is $M=N/d$ with $N=(1-q)s+2(1+z)u$, $d=1+2z+q$. This conformal action needs no square root once u is supplied. Field preparation and clipping can require square roots. There is no benchmark of a complete spin group implementation.

$$
 \|M\|^2-1=\frac{(1-q)^2}{d^2}(\|s\|^2-1).
$$

Thus roundoff in the radius can amplify by **49/9 per step** at the opposite pole for cap 0.4. The denominator bound d ≥ 0.36 assumes a unit input. Once the state leaves the sphere the bound can disappear. The observed large intermediate errors agree with this mechanism. On S² with cap 0.4, even the FP32 K=16 defect reached about 3,400. All states remained finite. One-step FP64 error against the inversion formula was ≤4.45e−16, including exact poles and zero field. Joint tangent-state and field JVP error vs centered differences was ≤2.82e−11 away from cap kinks.

| Sphere | Aligned step | Peak defect FP64 | Peak defect FP32 | End FP32 | Drift FP64 / FP32 |
|---|---|---|---|---|---|
| S² | Cayley | 6.55e-15 | 2.62e-06 | 2.62e-06 | 0.28814 / 0.28814 |
| S² | BAOAB | 1.34e-14 | 5.18e-06 | 5.18e-06 | 0.29313 / 0.29313 |
| S² | Möbius .2 | 7.91e-06 | 9.96e+08 | 4.51e-07 | 0.32322 / 0.31951 |
| S² | Möbius .4 | 6.16e-06 | 2.15e+09 | 3.92e-07 | 0.07239 / 0.02561 |
| S² | Radius .4 | 6.77e-15 | 3.34e-06 | 3.34e-06 | 0.07239 / 0.07240 |
| S³ | Cayley | 7.99e-15 | 2.86e-06 | 2.86e-06 | 0.24954 / 0.24954 |
| S³ | BAOAB | 1.47e-14 | 4.78e-06 | 4.78e-06 | 0.25384 / 0.25384 |
| S³ | Möbius .2 | 7.25e-06 | 5.84e+08 | 4.93e-07 | 0.27965 / 0.27649 |
| S³ | Möbius .4 | 6.02e-06 | 6.59e+08 | 4e-07 | 0.06270 / 0.02792 |
| S³ | Radius .4 | 7.11e-15 | 3.23e-06 | 3.13e-06 | 0.06270 / 0.06270 |

The preregistered secondary extension uses $r=s^Ts,\ v=2(ru-zs)/(1+z),\ a=v^Tv/(4r)$ and returns $s+(v-2as)/(1+a)$. It equals the same boost on unit inputs and preserves the incoming radius algebraically. It held FP32 peak defect below 3.34e−6 on both spheres. Drift still exceeded 0.05. The S³ FP32 mean NLL change vs aligned Cayley was +3.71e−10, with interval [−1.00e−10, +7.60e−10]. The strict no-loss gate flags that tiny sign without establishing a meaningful regression.

**Gate accounting.** Both precisions must remain finite with max absolute squared-norm defect <10⁻⁵ at every step. Mean drift must be ≤0.05 and lower than R₀-Cayley with upper paired bound below zero. K=128 NLL cannot rise. Replacing aligned Cayley also requires lower drift and no higher NLL against it. R₊-Cayley cleared the numerical screen on both spheres and R₊-Möbius .4 on S² only. Both retain the plateau. Even R₀-Cayley crossed the FP32 norm limit. No tested replacement met both the plateau and deployment goals. Appendix C keeps the failed controls.

## Power, throughput and VRAM

[Common measurement code](common.py) calls NVML directly for board mW and used bytes with monotonic timestamps, synchronized endpoints and a nominal 10 ms poll. Energy is the trapezoidal sum of adjacent mW readings times elapsed ns divided by 10¹². Average W = J/s, Wh = J/3,600. Divide J by 4,096 times completed passes for J per paired solve or per token. Take the reciprocal for units/J. Divide spin J by passes × K for J per batched step. Window throughput uses actual elapsed wall seconds. One spin benchmark pass advances all 65,536 spins through K on resident inputs, including field preparation inside the layer, excluding generation, scoring and history. Each window starts after warmup and repeats for at least 0.5 s.

| Metered work | Windows | Polls | Seconds | Mean W | Wh | Peak timed torch MiB | Peak sampled board MiB |
|---|---|---|---|---|---|---|---|
| Calibration | 40 | 1,967 | 20.330 | 40.254 | 0.227322 | 22.29 | 1,023.19 |
| Held-out linear | 60 | 2,974 | 30.624 | 40.021 | 0.340442 | 22.29 | 1,023.19 |
| Spin layer | 156 | 7,980 | 79.213 | 69.042 | 1.519174 | 18.03 | 525.19 |

**Hardware limitation.** Only 1–3 distinct mW values appeared per window, typically two, despite 12,921 total polls. Largest polling gap was 19.29 ms. NVML can lag into the next arm. Unknown thermal and clock state, display overhead, host dispatch and sensor averaging limit attribution. No idle subtraction. The 2.086938 Wh sum covers the metered intervals only. It excludes host power, unmetered calibration work, checks and warmups. Treat per-arm energy as estimates. No energy ranking is established. Torch peaks are allocated bytes after resetting peak stats for the timed region. Board values include context and caching and can miss short peaks. Appendices A and B list every window. The [linear](receipts/test.json) and [spin](receipts/spin.json) JSON files and [calibration](receipts/calibration.json) preserve all samples.

## 3 · Exact verification and clean exit

The [standard-library verifier](verify_astra09_signed_spinor.py) checks exact rational finite midpoint transpose responses, the inverse cancellation, a signed wall, the full implicit VJP, Gram residuals and gradients, stereographic control, rational boost and off-sphere identity. It verifies SHA-256 before replaying the selection, the compressed per-path ticks, tolerance gates, paired intervals and energy computations. Empirical FP errors are receipt checks. The exact arithmetic does not certify all CUDA instructions.

| Mode | Exit | stdout bytes | stderr bytes |
|---|---|---|---|
| `-I -B` | 0 | 491 | 0 |
| `-I -O -B` | 0 | 491 | 0 |
| `-I -B -W error` | 0 | 491 | 0 |

[Parity record](receipts/r4.txt) · common stdout SHA-256 `c89c619d886be8529b904261126edc33ca8c88e13f64cb868686047061945160`. All 44 semantic receipt mutations and 16 in-memory algebra edits were rejected. The GPU log has a Triton default FP-fusion warning, separate from these CPU modes. The [linear](receipts/linear.host.json) and [spin](receipts/spin.host.json) processes both measured zero allocated and reserved bytes after collection, synchronization and cache release. Post-exit [linear](receipts/linear.exit.json) and [spin](receipts/spin.exit.json) checks each showed 2 MiB and zero compute clients inside the guard.

## Transfer patch specification

These are proposed, default-off changes. No repository was patched or pushed. Local source anchors identify the inspected versions. Require fresh held-out data before any integration claim.

### Moissanite-Labs/kernels

* At local snapshot `bd079573ad6e`, add `studies/signed-equilibrium/{reference.py,test_vjp.py,bench.py}`. Export `prepare(K, gamma=0., dt=.125) -> (M, P, Mt, Pt)` on contiguous real tensors [N,4,4]. Use two batched solves with multiple RHS. For (A,W) = (BK,B) and (BᵀKᵀ,Bᵀ), solve `(I+dt*A/2)[M,P]=[I-dt*A/2,dt*W]`. Retain a separate printed-sign test fixture. The second map acts on effective adjoints, so simply transposing M is insufficient.
* `solve(K,r,gamma,budget) -> x` uses `x=M@x+P@r` from zero, with [N,4,1] r. In an **implicit root** backward, reuse frozen K, compute `y=Mt@y+Pt@g` and return `(-y@x.mT, y, None, None)` in argument order. For finite-depth objectives differentiate the unroll instead. For matrix-free ports use the actual Kᵀ VJP, including reverse causal couplings. Freeze directed pins and rate parameters inside the solve. Use a residual check on both solves and fall back to a direct solve for finite nonsingular small systems that miss tolerance. Reject singular inputs.
* Preserve FP64 and FP32, no TF32. Start γ at zero on every new operator family. Recalibrate signs on separate data with positive-stability checks. Keep ±2 and ±3.25 stress tests, all 20 VJP entries, peak amplification and ≥20% **setup-inclusive** savings on every test cell. The 56/32 budgets apply only to this proxy. No compiled kernel speedup was measured.

### Moissanite-Labs/holosphere

* In `cuda/v6_silisphere/modeling_silisphere_v2.py` at local `d9a421b6058b`, add an optional `cell_exit="current"` to `HoloSphereV6Block.forward`. Switch only the `x_mid` calculation around lines 818–820. Keep `_feature_space_v_ring`, the recurrent cell, FFN, `CayleyWoodburyR4`, state dict and output tuple unchanged. Add `tests/test_cell_exit_boost.py`.
* Let x = h_gen, H = h_cell, and δ = abs(alpha_cell) ⊙ (H−x). The gate is a **vector**. For a test scale λ use s = x/‖x‖ and u = clip_norm(λδ/(2‖x‖), cap). This matches the derivative of normalize(x+λδ) at zero, including the vector gate. Preserve the current path for zero-norm inputs. Compare disabled (s), current, tangent Cayley with v = λPₛδ/‖x‖, literal caps .2/.4 as failure fixtures and the radius continuation at .4. Accumulate in FP32, cast back only at exit. No new learned weights.
* Differentiate through s, δ, H, the cap and the field network. Test zero field, both poles, near-antipodes, cap boundaries, JVPs and every intermediate norm. Block the literal FP32 boost. Reopen the radius option only after actual model tests clear both drift and NLL gates with disjoint sequences. The present fixed-field probe does not test this vector-gated cell.

### Moissanite-Labs/weft-loom

* Use the [ASTRA-4 study receipt](../astra04_hybrid_graph_difflr_deconv_gpu/WEFTLOOM_ASTRA04_PR_RECEIPT.md) at `665ae7f` and the [operator audit receipt](../astra08_evaccorp_spinor_hexode/WEFT_SPINOR_AUDIT_PR_RECEIPT.md) at `96b8966e59e1` as anchors. Add `studies/typed-order-router-difflr-deconv/spinor_probe.py` beside `race.py`. Wrap `Branch.update(x,h)` around lines 96–106 in a separate study entry point. Leave the default two tied calls and exact graph/Zeeman lanes untouched.
* For the 64-wide branch reshape the existing state and the causal update into 16 four-vectors per token. For S² use the first three coordinates of each group and bypass the fourth. Freeze the field inside each inner solve, recompute only at the next outer update and preserve the gradient path back to its producer. Store incoming radii separately and restore them at readout. Handle zero radii with the unchanged branch. Implement `equilibrium_loss(s,H,mode,eps=1e-6)` with the three formulas in §2, plus `stop=(Rplus<=1e-8) & (t>0) & (normH>1e-6)`. Count exact antipodes as timeouts. Keep R₊ diagnostic-only for the tilt.
* Compare cold reset, isolated parents, tied twice, parameter-matched untied A→B and B→A feedback. Pair initialization, windows, token budget, optimizer, serialization and precision. Retain copy accuracy, held-out reserialization, warm/cold discrepancy, norm amplification and NLL at 128/256. Reject future leakage, exact-copy loss or a missed depth gate. No default training change follows from this probe.

## Local replay

From this directory the CPU replay requires Python 3.11+ and the distributed receipts. The recorded Python was 3.14.8. The separate fixture audit needs NumPy. Use a fresh copy for timing runs to preserve the sealed measurements. The guarded launcher requires the original host, ASTRA-8 inputs, local guard and GPU environment. Reruns produce different timing hashes.

```bash
sha256sum -c SHA256SUMS
CUDA_VISIBLE_DEVICES='' python3 -I -B verify_astra09_signed_spinor.py
CUDA_VISIBLE_DEVICES='' python3 -I -B run_r4.py
CUDA_VISIBLE_DEVICES='' "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B audit_inputs.py
```

For a new exclusive window run `bash guard.sh linear` then `bash guard.sh spin` in the fresh directory. Use `python3 -I -B analyze.py` for CPU summaries. Use `python3 -I -B tables.py` to regenerate the appendices and figure from the receipts. The immutable verifier pins the original measurements. A new run needs its own receipt manifest and independent decision review.

<!-- generated appendices -->

## Appendix A · All 100 linear NVML windows

One solve covers both directions for one system. Times are medians in ms. A dagger means censored at 384. Cost there is per attempt. Levels counts distinct sampled power values. MiB columns show allocated and sampled board peaks during timing.

<details>
<summary>Calibration · seed 17 · 20 windows</summary>

| FP | Arm | γ | Ticks | CUDA | Wall | Runs | Polls | Levels | s | W | J | Wh | J/solve | Solves/J | Solves/s | MiB | Board MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 64 | chart | 0 | 155 | 57.0593 | 62.8392 | 9 | 58 | 2 | 0.5888 | 24.574 | 14.47028 | 0.0040195 | 0.000392531 | 2547.57 | 62604 | 12.63 | 827.19 |
| 64 | true | 0 | 165 | 7.3523 | 9.2458 | 55 | 49 | 2 | 0.5054 | 27.977 | 14.13926 | 0.0039276 | 6.2763e-05 | 15932.95 | 445753 | 17.29 | 827.19 |
| 64 | true | -3.25 | 57 | 2.5160 | 3.8203 | 128 | 49 | 2 | 0.5038 | 35.903 | 18.08792 | 0.0050244 | 3.45e-05 | 28985.53 | 1040671 | 17.91 | 827.19 |
| 64 | printed | 3.25 | 384† | 18.8764 | 20.6225 | 25 | 49 | 2 | 0.5130 | 48.016 | 24.63138 | 0.0068420 | 0.000240541 | 4157.30 | 199618 | 18.54 | 827.19 |
| 64 | printed | 2 | 113 | 4.9971 | 6.1032 | 81 | 49 | 2 | 0.5024 | 49.166 | 24.70211 | 0.0068617 | 7.44542e-05 | 13431.08 | 660346 | 19.16 | 829.19 |
| 64 | true | 3.25 | 384† | 16.6532 | 17.3049 | 26 | 50 | 2 | 0.5129 | 50.411 | 25.85336 | 0.0071815 | 0.000242764 | 4119.23 | 207655 | 19.79 | 829.19 |
| 64 | true | -2 | 56 | 2.6941 | 3.7296 | 120 | 49 | 2 | 0.5026 | 50.705 | 25.48329 | 0.0070787 | 5.18459e-05 | 19287.94 | 978000 | 20.41 | 829.19 |
| 64 | true | 2 | 113 | 5.7324 | 7.0639 | 76 | 49 | 2 | 0.5003 | 48.755 | 24.39242 | 0.0067757 | 7.83576e-05 | 12762.00 | 622214 | 21.04 | 831.19 |
| 64 | printed | -2 | 113 | 5.5665 | 7.5129 | 74 | 48 | 2 | 0.5001 | 48.702 | 24.35687 | 0.0067658 | 8.03581e-05 | 12444.29 | 606059 | 21.66 | 831.19 |
| 64 | printed | -3.25 | 384† | 16.9502 | 18.4121 | 25 | 49 | 2 | 0.5035 | 49.747 | 25.04670 | 0.0069574 | 0.000244597 | 4088.36 | 203384 | 22.29 | 831.19 |
| 32 | printed | -3.25 | 384† | 27.2957 | 21.5692 | 23 | 50 | 2 | 0.5079 | 22.818 | 11.58818 | 0.0032189 | 0.000123006 | 8129.67 | 185502 | 13.47 | 1023.19 |
| 32 | true | 3.25 | 384† | 16.4575 | 17.4319 | 25 | 49 | 2 | 0.5068 | 29.866 | 15.13667 | 0.0042046 | 0.000147819 | 6765.03 | 202041 | 14.10 | 1023.19 |
| 32 | printed | 2 | 63 | 2.7904 | 3.8790 | 129 | 49 | 2 | 0.5040 | 36.722 | 18.50898 | 0.0051414 | 3.50294e-05 | 28547.44 | 1048309 | 14.72 | 1023.19 |
| 32 | printed | -2 | 63 | 2.8109 | 3.8031 | 126 | 48 | 2 | 0.5018 | 40.890 | 20.51715 | 0.0056992 | 3.97545e-05 | 25154.37 | 1028559 | 15.35 | 1023.19 |
| 32 | true | -2 | 32 | 1.6271 | 2.2684 | 207 | 48 | 2 | 0.5017 | 40.901 | 20.51852 | 0.0056996 | 2.42e-05 | 41322.27 | 1690130 | 15.97 | 1023.19 |
| 32 | chart | 0 | 86 | 34.6870 | 38.3965 | 14 | 50 | 2 | 0.5224 | 40.377 | 21.09461 | 0.0058596 | 0.000367861 | 2718.42 | 109761 | 14.44 | 1023.19 |
| 32 | true | -3.25 | 33 | 2.1586 | 3.1471 | 142 | 48 | 2 | 0.5001 | 36.568 | 18.28815 | 0.0050800 | 3.14428e-05 | 31803.76 | 1162993 | 17.22 | 1023.19 |
| 32 | true | 2 | 63 | 3.3917 | 4.7978 | 106 | 49 | 2 | 0.5042 | 37.864 | 19.09241 | 0.0053034 | 4.39739e-05 | 22740.76 | 861046 | 17.85 | 1023.19 |
| 32 | printed | 3.25 | 384† | 18.4566 | 21.0262 | 20 | 49 | 2 | 0.5105 | 40.101 | 20.47071 | 0.0056863 | 0.000249887 | 4001.81 | 160477 | 18.47 | 1023.19 |
| 32 | true | 0 | 93 | 4.7103 | 6.3414 | 78 | 48 | 2 | 0.5022 | 39.064 | 19.61721 | 0.0054492 | 6.1402e-05 | 16286.11 | 636205 | 19.10 | 1023.19 |

</details>

<details>
<summary>Calibration · seed 18 · 20 windows</summary>

| FP | Arm | γ | Ticks | CUDA | Wall | Runs | Polls | Levels | s | W | J | Wh | J/solve | Solves/J | Solves/s | MiB | Board MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 64 | chart | 0 | 155 | 55.3564 | 58.4360 | 9 | 52 | 2 | 0.5283 | 25.600 | 13.52354 | 0.0037565 | 0.000366849 | 2725.91 | 69784 | 12.63 | 1023.19 |
| 64 | printed | -3.25 | 384† | 16.8376 | 17.7806 | 21 | 48 | 2 | 0.5055 | 31.251 | 15.79646 | 0.0043879 | 0.000183646 | 5445.27 | 170169 | 17.29 | 1023.19 |
| 64 | true | 2 | 113 | 4.9450 | 6.3186 | 77 | 49 | 2 | 0.5016 | 41.421 | 20.77573 | 0.0057710 | 6.58727e-05 | 15180.79 | 628806 | 17.91 | 1023.19 |
| 64 | true | 3.25 | 384† | 16.7414 | 18.4238 | 24 | 50 | 2 | 0.5217 | 49.474 | 25.81107 | 0.0071697 | 0.000262564 | 3808.60 | 188426 | 18.54 | 1023.19 |
| 64 | printed | -2 | 113 | 5.6535 | 7.5952 | 53 | 49 | 2 | 0.5037 | 48.917 | 24.64053 | 0.0068446 | 0.000113505 | 8810.20 | 430967 | 19.16 | 1023.19 |
| 64 | true | -3.25 | 57 | 2.7331 | 4.1040 | 114 | 48 | 2 | 0.5045 | 45.488 | 22.94882 | 0.0063747 | 4.91468e-05 | 20347.19 | 925555 | 19.79 | 1023.19 |
| 64 | printed | 2 | 113 | 5.1405 | 6.9300 | 65 | 49 | 2 | 0.5038 | 45.662 | 23.00488 | 0.0063902 | 8.64065e-05 | 11573.20 | 528450 | 20.41 | 1023.19 |
| 64 | true | -2 | 56 | 2.9204 | 4.2628 | 113 | 48 | 2 | 0.5018 | 46.735 | 23.45287 | 0.0065147 | 5.06708e-05 | 19735.24 | 922330 | 21.04 | 1023.19 |
| 64 | true | 0 | 165 | 8.3763 | 12.3445 | 47 | 48 | 2 | 0.5024 | 46.419 | 23.32347 | 0.0064787 | 0.000121153 | 8254.00 | 383147 | 21.66 | 1023.19 |
| 64 | printed | 3.25 | 384† | 20.1636 | 30.0715 | 19 | 48 | 2 | 0.5070 | 47.745 | 24.20742 | 0.0067243 | 0.000311053 | 3214.88 | 153496 | 22.29 | 1023.19 |
| 32 | true | 0 | 93 | 4.0684 | 5.2170 | 91 | 49 | 2 | 0.5034 | 23.352 | 11.75537 | 0.0032654 | 3.15381e-05 | 31707.72 | 740453 | 13.47 | 1023.19 |
| 32 | chart | 0 | 86 | 31.3856 | 34.3025 | 15 | 50 | 2 | 0.5138 | 33.764 | 17.34757 | 0.0048188 | 0.00028235 | 3541.71 | 119582 | 11.94 | 1023.19 |
| 32 | printed | -2 | 63 | 3.2205 | 4.4078 | 106 | 49 | 2 | 0.5021 | 35.538 | 17.84281 | 0.0049563 | 4.10958e-05 | 24333.38 | 864757 | 14.72 | 1023.19 |
| 32 | printed | -3.25 | 384† | 17.5452 | 18.9543 | 26 | 49 | 2 | 0.5057 | 37.205 | 18.81621 | 0.0052267 | 0.000176685 | 5659.80 | 210573 | 15.35 | 1023.19 |
| 32 | true | -3.25 | 33 | 1.4705 | 2.3819 | 217 | 50 | 2 | 0.5001 | 37.877 | 18.94186 | 0.0052616 | 2.1311e-05 | 46924.23 | 1777334 | 15.97 | 1023.19 |
| 32 | true | 2 | 63 | 2.7228 | 3.4706 | 125 | 49 | 2 | 0.5036 | 42.481 | 21.39272 | 0.0059424 | 4.17826e-05 | 23933.38 | 1016718 | 16.60 | 1023.19 |
| 32 | printed | 3.25 | 384† | 16.5305 | 18.3309 | 28 | 51 | 2 | 0.5157 | 45.611 | 23.52283 | 0.0065341 | 0.000205103 | 4875.60 | 222379 | 17.22 | 1023.19 |
| 32 | true | 3.25 | 384† | 16.7281 | 20.4652 | 25 | 49 | 2 | 0.5067 | 43.828 | 22.20604 | 0.0061683 | 0.000216856 | 4611.36 | 202106 | 17.85 | 1023.19 |
| 32 | true | -2 | 32 | 1.4449 | 6.5543 | 177 | 48 | 2 | 0.5021 | 42.863 | 21.52366 | 0.0059788 | 2.96881e-05 | 33683.49 | 1443789 | 18.47 | 1023.19 |
| 32 | printed | 2 | 63 | 2.7955 | 3.9632 | 106 | 47 | 2 | 0.5021 | 42.877 | 21.52755 | 0.0059799 | 4.95825e-05 | 20168.39 | 864753 | 19.10 | 1023.19 |

</details>

<details>
<summary>Test · seed 19 · 20 windows</summary>

| FP | Arm | γ | Ticks | CUDA | Wall | Runs | Polls | Levels | s | W | J | Wh | J/solve | Solves/J | Solves/s | MiB | Board MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 64 | printed | 3.25 | 384† | 20.3448 | 19.8721 | 26 | 50 | 2 | 0.5208 | 25.525 | 13.29316 | 0.0036925 | 0.000124823 | 8011.34 | 204486 | 16.66 | 1023.19 |
| 64 | true | -2 | 56 | 2.9696 | 4.3190 | 129 | 49 | 2 | 0.5087 | 38.351 | 19.50774 | 0.0054188 | 3.69196e-05 | 27085.87 | 1038776 | 17.29 | 1023.19 |
| 64 | chart | 0 | 155 | 62.3421 | 65.9327 | 9 | 59 | 2 | 0.6050 | 38.950 | 23.56520 | 0.0065459 | 0.000639247 | 1564.34 | 60931 | 13.88 | 1023.19 |
| 64 | true | 3.25 | 384† | 20.4892 | 22.7113 | 24 | 51 | 2 | 0.5168 | 38.809 | 20.05807 | 0.0055717 | 0.000204041 | 4900.97 | 190201 | 18.54 | 1023.19 |
| 64 | printed | -3.25 | 384† | 18.8170 | 20.9625 | 24 | 50 | 2 | 0.5095 | 46.901 | 23.89696 | 0.0066380 | 0.000243092 | 4113.66 | 192936 | 19.16 | 1023.19 |
| 64 | printed | 2 | 113 | 12.4426 | 13.7599 | 63 | 49 | 2 | 0.5051 | 48.490 | 24.49484 | 0.0068041 | 9.49236e-05 | 10534.79 | 510836 | 19.79 | 1023.19 |
| 64 | true | -3.25 | 57 | 2.9285 | 4.2976 | 120 | 49 | 2 | 0.5029 | 47.194 | 23.73388 | 0.0065927 | 4.82867e-05 | 20709.64 | 977378 | 20.41 | 1023.19 |
| 64 | printed | -2 | 113 | 5.6320 | 4.5368 | 63 | 49 | 2 | 0.5073 | 46.993 | 23.83990 | 0.0066222 | 9.23855e-05 | 10824.21 | 508661 | 21.04 | 1023.19 |
| 64 | true | 0 | 165 | 8.1633 | 8.8512 | 57 | 50 | 2 | 0.5057 | 47.669 | 24.10513 | 0.0066959 | 0.000103246 | 9685.57 | 461697 | 21.66 | 1023.19 |
| 64 | true | 2 | 113 | 4.9725 | 6.3034 | 71 | 49 | 2 | 0.5057 | 49.149 | 24.85360 | 0.0069038 | 8.54616e-05 | 11701.16 | 575099 | 22.29 | 1023.19 |
| 32 | true | -2 | 32 | 1.6845 | 2.6600 | 193 | 49 | 2 | 0.5006 | 23.267 | 11.64852 | 0.0032357 | 1.47351e-05 | 67865.12 | 1579006 | 13.47 | 1023.19 |
| 32 | printed | -3.25 | 384† | 15.7749 | 22.1960 | 23 | 50 | 2 | 0.5196 | 32.900 | 17.09619 | 0.0047489 | 0.000181473 | 5510.47 | 181297 | 14.10 | 1023.19 |
| 32 | true | -3.25 | 33 | 1.7388 | 2.7713 | 183 | 49 | 2 | 0.5014 | 40.513 | 20.31328 | 0.0056426 | 2.71e-05 | 36900.39 | 1494946 | 14.72 | 1023.19 |
| 32 | true | 2 | 63 | 3.2932 | 4.4744 | 113 | 48 | 2 | 0.5008 | 42.923 | 21.49774 | 0.0059716 | 4.64467e-05 | 21530.07 | 924136 | 15.35 | 1023.19 |
| 32 | printed | 2 | 63 | 3.3906 | 6.4680 | 105 | 49 | 2 | 0.5007 | 42.917 | 21.48940 | 0.0059693 | 4.9966e-05 | 20013.59 | 858915 | 15.97 | 1023.19 |
| 32 | printed | 3.25 | 384† | 19.1498 | 20.6712 | 23 | 51 | 2 | 0.5248 | 40.736 | 21.37906 | 0.0059386 | 0.000226935 | 4406.56 | 179506 | 16.60 | 1023.19 |
| 32 | chart | 0 | 86 | 31.3252 | 32.7062 | 16 | 51 | 2 | 0.5252 | 35.797 | 18.79991 | 0.0052222 | 0.000286864 | 3485.97 | 124786 | 15.07 | 1023.19 |
| 32 | true | 3.25 | 384† | 16.7495 | 19.1774 | 23 | 48 | 2 | 0.5034 | 30.994 | 15.60232 | 0.0043340 | 0.000165616 | 6038.08 | 187144 | 17.85 | 1023.19 |
| 32 | true | 0 | 93 | 4.7698 | 7.4916 | 78 | 49 | 2 | 0.5054 | 35.970 | 18.17811 | 0.0050495 | 5.68976e-05 | 17575.43 | 632188 | 18.47 | 1023.19 |
| 32 | printed | -2 | 63 | 3.2248 | 4.4852 | 102 | 49 | 2 | 0.5061 | 40.868 | 20.68395 | 0.0057455 | 4.95078e-05 | 20198.85 | 825480 | 19.10 | 1023.19 |

</details>

<details>
<summary>Test · seed 20 · 20 windows</summary>

| FP | Arm | γ | Ticks | CUDA | Wall | Runs | Polls | Levels | s | W | J | Wh | J/solve | Solves/J | Solves/s | MiB | Board MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 64 | true | -2 | 56 | 2.8897 | 4.5749 | 114 | 49 | 2 | 0.5041 | 23.549 | 11.87017 | 0.0032973 | 2.5421e-05 | 39337.61 | 926380 | 16.66 | 1023.19 |
| 64 | true | 2 | 113 | 5.2654 | 9.4883 | 63 | 50 | 2 | 0.5075 | 33.309 | 16.90261 | 0.0046952 | 6.55018e-05 | 15266.76 | 508517 | 17.29 | 1023.19 |
| 64 | printed | -2 | 113 | 5.6617 | 7.1076 | 69 | 49 | 2 | 0.5058 | 44.635 | 22.57697 | 0.0062714 | 7.98834e-05 | 12518.24 | 558756 | 17.91 | 1023.19 |
| 64 | true | 0 | 165 | 5.1640 | 6.3385 | 42 | 48 | 2 | 0.5103 | 48.521 | 24.75959 | 0.0068777 | 0.000143924 | 6948.10 | 337130 | 18.54 | 1023.19 |
| 64 | true | -3.25 | 57 | 2.9962 | 4.4131 | 111 | 49 | 2 | 0.5028 | 47.528 | 23.89873 | 0.0066385 | 5.25644e-05 | 19024.27 | 904186 | 19.16 | 1023.19 |
| 64 | printed | 2 | 113 | 5.6556 | 6.3165 | 80 | 49 | 2 | 0.5050 | 47.771 | 24.12441 | 0.0067012 | 7.36219e-05 | 13582.92 | 648868 | 19.79 | 1023.19 |
| 64 | chart | 0 | 155 | 56.0814 | 59.9139 | 9 | 53 | 2 | 0.5458 | 41.920 | 22.88040 | 0.0063557 | 0.000620671 | 1611.16 | 67539 | 16.38 | 1023.19 |
| 64 | printed | 3.25 | 384† | 17.8637 | 20.8654 | 25 | 48 | 2 | 0.5016 | 39.727 | 19.92789 | 0.0055355 | 0.000194608 | 5138.53 | 204138 | 21.04 | 1023.19 |
| 64 | printed | -3.25 | 384† | 16.9216 | 18.3497 | 28 | 50 | 2 | 0.5126 | 48.879 | 25.05606 | 0.0069600 | 0.000218472 | 4577.26 | 223731 | 21.66 | 1023.19 |
| 64 | true | 3.25 | 384† | 18.7575 | 21.4722 | 23 | 50 | 2 | 0.5132 | 52.593 | 26.99130 | 0.0074976 | 0.000286508 | 3490.31 | 183565 | 22.29 | 1023.19 |
| 32 | printed | 2 | 63 | 2.7853 | 3.7282 | 121 | 49 | 2 | 0.5025 | 23.507 | 11.81300 | 0.0032814 | 2.3835e-05 | 41955.13 | 986219 | 13.47 | 1023.19 |
| 32 | true | -3.25 | 33 | 1.6579 | 2.8313 | 178 | 49 | 3 | 0.5016 | 27.958 | 14.02395 | 0.0038955 | 1.92349e-05 | 51988.77 | 1453521 | 14.10 | 1023.19 |
| 32 | true | 2 | 63 | 3.2748 | 4.4255 | 117 | 50 | 2 | 0.5024 | 36.637 | 18.40621 | 0.0051128 | 3.84077e-05 | 26036.43 | 953888 | 14.72 | 1023.19 |
| 32 | printed | -3.25 | 384† | 18.8508 | 20.8799 | 23 | 49 | 2 | 0.5098 | 40.398 | 20.59624 | 0.0057212 | 0.000218625 | 4574.04 | 184780 | 15.35 | 1023.19 |
| 32 | printed | 3.25 | 384† | 17.5114 | 19.2041 | 26 | 50 | 2 | 0.5074 | 41.815 | 21.21625 | 0.0058934 | 0.000199221 | 5019.55 | 209890 | 15.97 | 1023.19 |
| 32 | true | -2 | 32 | 2.0572 | 2.3914 | 187 | 49 | 2 | 0.5005 | 42.285 | 21.16204 | 0.0058783 | 2.76284e-05 | 36194.62 | 1530493 | 16.60 | 1023.19 |
| 32 | true | 3.25 | 384† | 16.9974 | 18.9778 | 27 | 50 | 2 | 0.5168 | 43.854 | 22.66273 | 0.0062952 | 0.000204922 | 4879.91 | 214001 | 17.22 | 1023.19 |
| 32 | printed | -2 | 63 | 2.8426 | 3.6250 | 94 | 48 | 2 | 0.5043 | 44.359 | 22.36976 | 0.0062138 | 5.80996e-05 | 17211.81 | 763505 | 17.85 | 1023.19 |
| 32 | chart | 0 | 86 | 35.7744 | 33.1414 | 17 | 51 | 2 | 0.5228 | 35.317 | 18.46208 | 0.0051284 | 0.000265138 | 3771.62 | 133201 | 16.32 | 1023.19 |
| 32 | true | 0 | 93 | 4.1595 | 10.5387 | 75 | 48 | 2 | 0.5023 | 34.230 | 17.19464 | 0.0047763 | 5.59721e-05 | 17866.03 | 611561 | 19.10 | 1023.19 |

</details>

<details>
<summary>Test · seed 21 · 20 windows</summary>

| FP | Arm | γ | Ticks | CUDA | Wall | Runs | Polls | Levels | s | W | J | Wh | J/solve | Solves/J | Solves/s | MiB | Board MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 64 | true | 0 | 165 | 8.6999 | 7.3011 | 40 | 48 | 2 | 0.5019 | 24.191 | 12.14223 | 0.0033728 | 7.41103e-05 | 13493.40 | 326423 | 16.66 | 1023.19 |
| 64 | true | -2 | 56 | 2.8314 | 4.1631 | 130 | 50 | 2 | 0.5018 | 33.085 | 16.60062 | 0.0046113 | 3.1176e-05 | 32075.91 | 1061227 | 17.29 | 1023.19 |
| 64 | printed | 2 | 113 | 5.0819 | 6.1953 | 81 | 49 | 2 | 0.5022 | 44.999 | 22.59777 | 0.0062772 | 6.81115e-05 | 14681.80 | 660669 | 17.91 | 1023.19 |
| 64 | printed | -2 | 113 | 4.8927 | 10.1822 | 56 | 49 | 2 | 0.5051 | 50.318 | 25.41722 | 0.0070603 | 0.00011081 | 9024.43 | 454087 | 18.54 | 1023.19 |
| 64 | printed | 3.25 | 384† | 19.0700 | 22.8656 | 23 | 50 | 2 | 0.5171 | 47.745 | 24.68968 | 0.0068582 | 0.000262076 | 3815.68 | 182178 | 19.16 | 1023.19 |
| 64 | true | -3.25 | 57 | 2.9430 | 4.9748 | 118 | 48 | 2 | 0.5011 | 47.902 | 24.00246 | 0.0066674 | 4.96608e-05 | 20136.60 | 964575 | 19.79 | 1023.19 |
| 64 | chart | 0 | 155 | 54.9180 | 59.2911 | 9 | 53 | 2 | 0.5462 | 41.863 | 22.86674 | 0.0063519 | 0.0006203 | 1612.12 | 67488 | 16.38 | 1023.19 |
| 64 | true | 3.25 | 384† | 16.3902 | 19.0624 | 28 | 51 | 2 | 0.5167 | 40.815 | 21.08865 | 0.0058580 | 0.000183878 | 5438.37 | 221965 | 21.04 | 1023.19 |
| 64 | printed | -3.25 | 384† | 16.3748 | 17.7369 | 25 | 50 | 2 | 0.5139 | 50.103 | 25.74928 | 0.0071526 | 0.000251458 | 3976.81 | 199250 | 21.66 | 1023.19 |
| 64 | true | 2 | 113 | 5.7610 | 7.2808 | 65 | 49 | 2 | 0.5012 | 51.505 | 25.81594 | 0.0071711 | 9.69649e-05 | 10313.01 | 531174 | 22.29 | 1023.19 |
| 32 | true | 3.25 | 384† | 18.9542 | 25.6732 | 20 | 48 | 2 | 0.5035 | 23.515 | 11.83880 | 0.0032886 | 0.000144517 | 6919.62 | 162716 | 13.47 | 1023.19 |
| 32 | true | 2 | 63 | 3.2676 | 4.5056 | 110 | 49 | 2 | 0.5032 | 31.521 | 15.86154 | 0.0044060 | 3.52041e-05 | 28405.82 | 895387 | 14.10 | 1023.19 |
| 32 | printed | -3.25 | 384† | 18.9839 | 18.1024 | 22 | 49 | 2 | 0.5048 | 40.137 | 20.26304 | 0.0056286 | 0.000224865 | 4447.11 | 178495 | 14.72 | 1023.19 |
| 32 | true | -2 | 32 | 1.6998 | 2.6779 | 187 | 49 | 2 | 0.5003 | 40.463 | 20.24561 | 0.0056238 | 2.6432e-05 | 37832.99 | 1530834 | 15.35 | 1023.19 |
| 32 | printed | -2 | 63 | 3.3567 | 4.3974 | 127 | 50 | 3 | 0.5049 | 41.458 | 20.93422 | 0.0058151 | 4.02433e-05 | 24848.89 | 1030191 | 15.97 | 1023.19 |
| 32 | true | -3.25 | 33 | 1.4053 | 5.5623 | 134 | 48 | 2 | 0.5024 | 41.669 | 20.93404 | 0.0058150 | 3.81407e-05 | 26218.73 | 1092496 | 16.60 | 1023.19 |
| 32 | true | 0 | 93 | 4.2844 | 5.3112 | 88 | 49 | 2 | 0.5029 | 40.810 | 20.52175 | 0.0057005 | 5.6934e-05 | 17564.19 | 716793 | 17.22 | 1023.19 |
| 32 | chart | 0 | 86 | 30.3544 | 38.6533 | 11 | 49 | 2 | 0.5198 | 39.778 | 20.67850 | 0.0057440 | 0.000458951 | 2178.88 | 86672 | 15.69 | 1023.19 |
| 32 | printed | 2 | 63 | 3.3772 | 4.9118 | 115 | 49 | 2 | 0.5010 | 36.301 | 18.18610 | 0.0050517 | 3.86084e-05 | 25901.10 | 940231 | 18.47 | 1023.19 |
| 32 | printed | 3.25 | 384† | 16.9697 | 18.1972 | 28 | 51 | 2 | 0.5190 | 38.973 | 20.22603 | 0.0056183 | 0.000176357 | 5670.32 | 220991 | 19.10 | 1023.19 |

</details>

## Appendix B · All 156 spin NVML windows

A step advances all 65,536 spins. A token includes 16 channels through the listed depth. Each window replays batch 0 from its paired initial state.

<details>
<summary>S2 · FP64 · 39 windows</summary>

| Arm | K | Runs | Polls | Levels | s | W | J | Wh | J/step | J/token | Tokens/J | Tokens/s | MiB | Board MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| R0-baoab | 16 | 63 | 51 | 2 | 0.5024 | 74.609 | 37.48433 | 0.0104123 | 0.0371868 | 0.000145261 | 6884.16 | 513621 | 13.53 | 523.19 |
| R0-baoab | 32 | 32 | 51 | 2 | 0.5074 | 76.081 | 38.60571 | 0.0107238 | 0.0377009 | 0.000294538 | 3395.15 | 258307 | 13.53 | 523.19 |
| R0-baoab | 128 | 8 | 51 | 2 | 0.5060 | 73.804 | 37.34595 | 0.0103739 | 0.0364707 | 0.00113971 | 877.42 | 64757 | 13.53 | 523.19 |
| R0-cayley | 16 | 222 | 51 | 2 | 0.5018 | 75.734 | 38.00022 | 0.0105556 | 0.0106983 | 4.17901e-05 | 23929.13 | 1812247 | 10.53 | 523.19 |
| R0-cayley | 32 | 111 | 51 | 2 | 0.5006 | 76.328 | 38.20782 | 0.0106133 | 0.0107567 | 8.40368e-05 | 11899.55 | 908272 | 10.53 | 523.19 |
| R0-cayley | 128 | 28 | 51 | 2 | 0.5019 | 72.911 | 36.59676 | 0.0101658 | 0.0102111 | 0.000319098 | 3133.83 | 228492 | 10.53 | 523.19 |
| R0-mob20 | 16 | 179 | 50 | 2 | 0.5011 | 72.809 | 36.48589 | 0.0101350 | 0.0127395 | 4.97636e-05 | 20095.00 | 1463088 | 11.53 | 523.19 |
| R0-mob20 | 32 | 90 | 51 | 2 | 0.5048 | 74.126 | 37.41690 | 0.0103936 | 0.012992 | 0.0001015 | 9852.23 | 730302 | 11.53 | 523.19 |
| R0-mob20 | 128 | 23 | 52 | 2 | 0.5110 | 76.912 | 39.30524 | 0.0109181 | 0.013351 | 0.000417218 | 2396.83 | 184346 | 11.53 | 523.19 |
| R0-mob40 | 16 | 180 | 51 | 2 | 0.5021 | 73.990 | 37.15360 | 0.0103204 | 0.0129006 | 5.03928e-05 | 19844.11 | 1468266 | 11.53 | 523.19 |
| R0-mob40 | 32 | 90 | 51 | 2 | 0.5032 | 76.769 | 38.63118 | 0.0107309 | 0.0134136 | 0.000104794 | 9542.55 | 732571 | 11.53 | 523.19 |
| R0-mob40 | 128 | 23 | 52 | 2 | 0.5092 | 77.200 | 39.31094 | 0.0109197 | 0.0133529 | 0.000417278 | 2396.48 | 185007 | 11.53 | 523.19 |
| Rplus-baoab | 16 | 62 | 51 | 2 | 0.5023 | 74.491 | 37.42036 | 0.0103945 | 0.0377221 | 0.000147352 | 6786.47 | 505529 | 13.53 | 523.19 |
| Rplus-baoab | 32 | 31 | 51 | 2 | 0.5030 | 74.263 | 37.35760 | 0.0103771 | 0.0376589 | 0.00029421 | 3398.93 | 252413 | 13.53 | 523.19 |
| Rplus-baoab | 128 | 8 | 52 | 2 | 0.5178 | 72.644 | 37.61803 | 0.0104495 | 0.0367364 | 0.00114801 | 871.07 | 63278 | 13.53 | 523.19 |
| Rplus-cayley | 16 | 217 | 51 | 2 | 0.5015 | 73.819 | 37.01713 | 0.0102825 | 0.0106616 | 4.16469e-05 | 24011.37 | 1772486 | 10.53 | 523.19 |
| Rplus-cayley | 32 | 103 | 50 | 2 | 0.5000 | 65.470 | 32.73711 | 0.0090936 | 0.00993238 | 7.75967e-05 | 12887.15 | 843717 | 10.53 | 523.19 |
| Rplus-cayley | 128 | 28 | 52 | 2 | 0.5142 | 74.003 | 38.05077 | 0.0105697 | 0.0106168 | 0.000331776 | 3014.08 | 223052 | 10.53 | 523.19 |
| Rplus-mob20 | 16 | 172 | 51 | 2 | 0.5025 | 74.627 | 37.50373 | 0.0104177 | 0.0136278 | 5.32336e-05 | 18785.12 | 1401876 | 11.53 | 523.19 |
| Rplus-mob20 | 32 | 84 | 50 | 2 | 0.5019 | 76.165 | 38.22499 | 0.0106181 | 0.0142206 | 0.000111098 | 9001.02 | 685566 | 11.53 | 523.19 |
| Rplus-mob20 | 128 | 22 | 52 | 2 | 0.5103 | 73.870 | 37.69887 | 0.0104719 | 0.0133874 | 0.000418356 | 2390.31 | 176571 | 11.53 | 523.19 |
| Rplus-mob40 | 16 | 171 | 50 | 2 | 0.5004 | 73.210 | 36.63770 | 0.0101771 | 0.013391 | 5.23085e-05 | 19117.36 | 1399581 | 11.53 | 523.19 |
| Rplus-mob40 | 32 | 86 | 51 | 2 | 0.5014 | 74.995 | 37.60198 | 0.0104450 | 0.0136635 | 0.000106746 | 9368.02 | 702559 | 11.53 | 523.19 |
| Rplus-mob40 | 128 | 22 | 52 | 2 | 0.5126 | 75.125 | 38.51164 | 0.0106977 | 0.013676 | 0.000427375 | 2339.86 | 175782 | 11.53 | 523.19 |
| align-baoab | 16 | 64 | 50 | 2 | 0.5029 | 77.259 | 38.85364 | 0.0107927 | 0.037943 | 0.000148215 | 6746.96 | 521267 | 14.03 | 523.19 |
| align-baoab | 32 | 33 | 52 | 2 | 0.5132 | 75.442 | 38.71648 | 0.0107546 | 0.0366633 | 0.000286432 | 3491.23 | 263383 | 14.03 | 523.19 |
| align-baoab | 128 | 9 | 56 | 2 | 0.5595 | 75.864 | 42.44819 | 0.0117912 | 0.0368474 | 0.00115148 | 868.45 | 65884 | 14.03 | 523.19 |
| align-cayley | 16 | 226 | 51 | 2 | 0.5009 | 76.911 | 38.52821 | 0.0107023 | 0.0106549 | 4.16208e-05 | 24026.45 | 1847890 | 10.53 | 523.19 |
| align-cayley | 32 | 112 | 50 | 2 | 0.5003 | 74.907 | 37.47922 | 0.0104109 | 0.0104574 | 8.16982e-05 | 12240.17 | 916869 | 10.53 | 523.19 |
| align-cayley | 128 | 29 | 51 | 2 | 0.5044 | 74.127 | 37.39147 | 0.0103865 | 0.0100731 | 0.000314785 | 3176.77 | 235483 | 10.53 | 523.19 |
| align-mob20 | 16 | 285 | 50 | 2 | 0.5007 | 75.220 | 37.66155 | 0.0104615 | 0.00825911 | 3.22622e-05 | 30996.07 | 2331521 | 12.03 | 523.19 |
| align-mob20 | 32 | 147 | 51 | 2 | 0.5034 | 60.621 | 30.51402 | 0.0084761 | 0.00648682 | 5.06783e-05 | 19732.30 | 1196186 | 12.03 | 523.19 |
| align-mob20 | 128 | 38 | 51 | 2 | 0.5049 | 74.773 | 37.75428 | 0.0104873 | 0.00776198 | 0.000242562 | 4122.66 | 308264 | 12.03 | 523.19 |
| align-mob40 | 16 | 285 | 51 | 2 | 0.5009 | 75.417 | 37.77829 | 0.0104940 | 0.00828471 | 3.23622e-05 | 30900.28 | 2330393 | 12.03 | 523.19 |
| align-mob40 | 32 | 147 | 51 | 2 | 0.5013 | 77.811 | 39.00979 | 0.0108361 | 0.0082929 | 6.47883e-05 | 15434.89 | 1201009 | 12.03 | 523.19 |
| align-mob40 | 128 | 38 | 51 | 2 | 0.5073 | 73.165 | 37.11852 | 0.0103107 | 0.00763128 | 0.000238477 | 4193.27 | 306800 | 12.03 | 523.19 |
| align-safe40 | 16 | 176 | 50 | 2 | 0.5010 | 77.858 | 39.00429 | 0.0108345 | 0.013851 | 5.41053e-05 | 18482.48 | 1439017 | 13.03 | 523.19 |
| align-safe40 | 32 | 91 | 51 | 2 | 0.5050 | 75.438 | 38.09832 | 0.0105829 | 0.0130832 | 0.000102213 | 9783.53 | 738047 | 13.03 | 523.19 |
| align-safe40 | 128 | 20 | 51 | 2 | 0.5037 | 76.204 | 38.38368 | 0.0106621 | 0.0149936 | 0.000468551 | 2134.24 | 162638 | 13.03 | 523.19 |

</details>

<details>
<summary>S2 · FP32 · 39 windows</summary>

| Arm | K | Runs | Polls | Levels | s | W | J | Wh | J/step | J/token | Tokens/J | Tokens/s | MiB | Board MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| R0-baoab | 16 | 109 | 51 | 2 | 0.5034 | 61.099 | 30.75870 | 0.0085441 | 0.0176369 | 6.8894e-05 | 14515.05 | 886862 | 6.78 | 523.19 |
| R0-baoab | 32 | 54 | 51 | 2 | 0.5013 | 61.216 | 30.68680 | 0.0085241 | 0.0177586 | 0.000138739 | 7207.79 | 441229 | 6.78 | 523.19 |
| R0-baoab | 128 | 14 | 53 | 2 | 0.5298 | 63.002 | 33.37833 | 0.0092718 | 0.0186263 | 0.000582072 | 1718.00 | 108238 | 6.78 | 523.19 |
| R0-cayley | 16 | 299 | 51 | 2 | 0.5015 | 61.056 | 30.62020 | 0.0085056 | 0.00640054 | 2.50021e-05 | 39996.61 | 2442026 | 5.28 | 523.19 |
| R0-cayley | 32 | 150 | 51 | 2 | 0.5029 | 60.755 | 30.55097 | 0.0084864 | 0.00636479 | 4.97249e-05 | 20110.65 | 1221820 | 5.28 | 523.19 |
| R0-cayley | 128 | 38 | 52 | 2 | 0.5098 | 67.646 | 34.48740 | 0.0095798 | 0.00709034 | 0.000221573 | 4513.18 | 305299 | 5.28 | 523.19 |
| R0-mob20 | 16 | 215 | 51 | 2 | 0.5015 | 61.870 | 31.02698 | 0.0086186 | 0.00901947 | 3.52323e-05 | 28383.04 | 1756064 | 5.78 | 523.19 |
| R0-mob20 | 32 | 109 | 51 | 2 | 0.5038 | 63.419 | 31.95024 | 0.0088751 | 0.00916005 | 7.15629e-05 | 13973.73 | 886205 | 5.78 | 523.19 |
| R0-mob20 | 128 | 27 | 51 | 2 | 0.5026 | 60.824 | 30.56913 | 0.0084914 | 0.00884523 | 0.000276414 | 3617.77 | 220048 | 5.78 | 523.19 |
| R0-mob40 | 16 | 224 | 51 | 2 | 0.5007 | 62.309 | 31.20110 | 0.0086670 | 0.00870566 | 3.40065e-05 | 29406.14 | 1832278 | 5.78 | 523.19 |
| R0-mob40 | 32 | 108 | 51 | 2 | 0.5023 | 63.365 | 31.82549 | 0.0088404 | 0.00920876 | 7.19435e-05 | 13899.80 | 880758 | 5.78 | 523.19 |
| R0-mob40 | 128 | 29 | 52 | 2 | 0.5138 | 59.981 | 30.81665 | 0.0085602 | 0.0083019 | 0.000259434 | 3854.54 | 231200 | 5.78 | 523.19 |
| Rplus-baoab | 16 | 107 | 51 | 2 | 0.5011 | 62.021 | 31.08148 | 0.0086337 | 0.0181551 | 7.09182e-05 | 14100.74 | 874541 | 6.78 | 523.19 |
| Rplus-baoab | 32 | 52 | 51 | 2 | 0.5004 | 60.521 | 30.28688 | 0.0084130 | 0.0182013 | 0.000142197 | 7032.48 | 425612 | 6.78 | 523.19 |
| Rplus-baoab | 128 | 14 | 54 | 2 | 0.5296 | 61.095 | 32.35801 | 0.0089883 | 0.0180569 | 0.000564279 | 1772.17 | 108271 | 6.78 | 523.19 |
| Rplus-cayley | 16 | 282 | 51 | 2 | 0.5004 | 62.658 | 31.35219 | 0.0087089 | 0.00694862 | 2.71431e-05 | 36841.83 | 2308452 | 5.28 | 523.19 |
| Rplus-cayley | 32 | 144 | 50 | 2 | 0.5002 | 61.403 | 30.71673 | 0.0085324 | 0.00666596 | 5.20778e-05 | 19202.04 | 1179071 | 5.28 | 523.19 |
| Rplus-cayley | 128 | 36 | 51 | 2 | 0.5069 | 62.657 | 31.76384 | 0.0088233 | 0.00689319 | 0.000215412 | 4642.26 | 290871 | 5.28 | 523.19 |
| Rplus-mob20 | 16 | 207 | 51 | 2 | 0.5024 | 61.243 | 30.77004 | 0.0085472 | 0.00929047 | 3.62909e-05 | 27555.11 | 1687570 | 5.78 | 523.19 |
| Rplus-mob20 | 32 | 109 | 51 | 2 | 0.5032 | 61.536 | 30.96219 | 0.0086006 | 0.00887678 | 6.93498e-05 | 14419.65 | 887326 | 5.78 | 523.19 |
| Rplus-mob20 | 128 | 26 | 50 | 2 | 0.5009 | 62.698 | 31.40255 | 0.0087229 | 0.00943586 | 0.000294871 | 3391.32 | 212630 | 5.78 | 523.19 |
| Rplus-mob40 | 16 | 214 | 51 | 2 | 0.5015 | 60.724 | 30.45478 | 0.0084597 | 0.0088945 | 3.47442e-05 | 28781.82 | 1747735 | 5.78 | 523.19 |
| Rplus-mob40 | 32 | 105 | 51 | 2 | 0.5045 | 62.797 | 31.68167 | 0.0088005 | 0.00942907 | 7.36646e-05 | 13575.04 | 852470 | 5.78 | 523.19 |
| Rplus-mob40 | 128 | 28 | 52 | 2 | 0.5158 | 61.355 | 31.64538 | 0.0087904 | 0.00882963 | 0.000275926 | 3624.16 | 222361 | 5.78 | 523.19 |
| align-baoab | 16 | 110 | 51 | 2 | 0.5011 | 63.027 | 31.58027 | 0.0087723 | 0.0179433 | 7.00911e-05 | 14267.14 | 899209 | 7.03 | 523.19 |
| align-baoab | 32 | 59 | 51 | 2 | 0.5008 | 62.245 | 31.16969 | 0.0086582 | 0.0165094 | 0.000128979 | 7753.17 | 482597 | 7.03 | 523.19 |
| align-baoab | 128 | 13 | 54 | 2 | 0.5324 | 73.806 | 39.29561 | 0.0109154 | 0.0236152 | 0.000737973 | 1355.06 | 100012 | 7.03 | 523.19 |
| align-cayley | 16 | 314 | 51 | 2 | 0.5009 | 61.726 | 30.91963 | 0.0085888 | 0.00615438 | 2.40406e-05 | 41596.36 | 2567576 | 5.28 | 523.19 |
| align-cayley | 32 | 165 | 51 | 2 | 0.5029 | 60.002 | 30.17731 | 0.0083826 | 0.0057154 | 4.46516e-05 | 22395.63 | 1343786 | 5.28 | 523.19 |
| align-cayley | 128 | 42 | 51 | 2 | 0.5051 | 61.692 | 31.15825 | 0.0086551 | 0.00579581 | 0.000181119 | 5521.23 | 340615 | 5.28 | 523.19 |
| align-mob20 | 16 | 378 | 50 | 2 | 0.5002 | 61.697 | 30.86360 | 0.0085732 | 0.00510311 | 1.9934e-05 | 50165.50 | 3095048 | 6.03 | 523.19 |
| align-mob20 | 32 | 194 | 51 | 2 | 0.5024 | 62.359 | 31.32937 | 0.0087026 | 0.00504661 | 3.94267e-05 | 25363.55 | 1581650 | 6.03 | 523.19 |
| align-mob20 | 128 | 50 | 51 | 2 | 0.5035 | 62.148 | 31.29152 | 0.0086921 | 0.0048893 | 0.000152791 | 6544.90 | 406750 | 6.03 | 523.19 |
| align-mob40 | 16 | 377 | 51 | 2 | 0.5010 | 60.979 | 30.54819 | 0.0084856 | 0.00506435 | 1.97826e-05 | 50549.38 | 3082451 | 6.03 | 523.19 |
| align-mob40 | 32 | 188 | 51 | 2 | 0.5005 | 62.436 | 31.24968 | 0.0086805 | 0.00519443 | 4.05815e-05 | 24641.78 | 1538541 | 6.03 | 523.19 |
| align-mob40 | 128 | 49 | 51 | 2 | 0.5060 | 62.460 | 31.60250 | 0.0087785 | 0.00503866 | 0.000157458 | 6350.89 | 396679 | 6.03 | 523.19 |
| align-safe40 | 16 | 267 | 51 | 2 | 0.5004 | 59.870 | 29.95997 | 0.0083222 | 0.0070131 | 2.73949e-05 | 36503.11 | 2185454 | 6.53 | 523.19 |
| align-safe40 | 32 | 132 | 50 | 2 | 0.5016 | 60.861 | 30.52933 | 0.0084804 | 0.00722759 | 5.64655e-05 | 17709.92 | 1077849 | 6.53 | 523.19 |
| align-safe40 | 128 | 35 | 51 | 2 | 0.5025 | 63.485 | 31.90421 | 0.0088623 | 0.00712148 | 0.000222546 | 4493.45 | 285268 | 6.53 | 523.19 |

</details>

<details>
<summary>S3 · FP64 · 39 windows</summary>

| Arm | K | Runs | Polls | Levels | s | W | J | Wh | J/step | J/token | Tokens/J | Tokens/s | MiB | Board MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| R0-baoab | 16 | 50 | 51 | 2 | 0.5010 | 78.557 | 39.35438 | 0.0109318 | 0.049193 | 0.00019216 | 5203.99 | 408812 | 17.53 | 525.19 |
| R0-baoab | 32 | 25 | 51 | 2 | 0.5017 | 79.733 | 40.00215 | 0.0111117 | 0.0500027 | 0.000390646 | 2559.86 | 204105 | 17.53 | 525.19 |
| R0-baoab | 128 | 7 | 56 | 2 | 0.5593 | 77.962 | 43.60080 | 0.0121113 | 0.0486616 | 0.00152068 | 657.60 | 51268 | 17.53 | 525.19 |
| R0-cayley | 16 | 165 | 50 | 2 | 0.5019 | 79.790 | 40.04797 | 0.0111244 | 0.0151697 | 5.92566e-05 | 16875.76 | 1346516 | 13.53 | 525.19 |
| R0-cayley | 32 | 84 | 51 | 2 | 0.5013 | 79.201 | 39.70190 | 0.0110283 | 0.0147701 | 0.000115391 | 8666.18 | 686373 | 13.53 | 525.19 |
| R0-cayley | 128 | 22 | 53 | 2 | 0.5203 | 78.933 | 41.06808 | 0.0114078 | 0.0145838 | 0.000455745 | 2194.21 | 173196 | 13.53 | 525.19 |
| R0-mob20 | 16 | 129 | 50 | 2 | 0.5042 | 78.766 | 39.71078 | 0.0110308 | 0.0192397 | 7.51551e-05 | 13305.81 | 1048042 | 15.03 | 525.19 |
| R0-mob20 | 32 | 67 | 51 | 2 | 0.5027 | 77.743 | 39.07789 | 0.0108550 | 0.0182266 | 0.000142396 | 7022.69 | 545964 | 15.03 | 525.19 |
| R0-mob20 | 128 | 17 | 51 | 2 | 0.5091 | 79.016 | 40.22834 | 0.0111745 | 0.0184873 | 0.000577728 | 1730.92 | 136771 | 15.03 | 525.19 |
| R0-mob40 | 16 | 134 | 51 | 2 | 0.5011 | 70.566 | 35.36013 | 0.0098223 | 0.0164926 | 6.44242e-05 | 15522.12 | 1095333 | 15.03 | 525.19 |
| R0-mob40 | 32 | 67 | 51 | 2 | 0.5012 | 79.078 | 39.63742 | 0.0110104 | 0.0184876 | 0.000144434 | 6923.56 | 547499 | 15.03 | 525.19 |
| R0-mob40 | 128 | 17 | 52 | 2 | 0.5100 | 78.805 | 40.19285 | 0.0111647 | 0.018471 | 0.000577218 | 1732.45 | 136525 | 15.03 | 525.19 |
| Rplus-baoab | 16 | 49 | 51 | 2 | 0.5065 | 79.058 | 40.04157 | 0.0111227 | 0.0510734 | 0.000199506 | 5012.39 | 396270 | 17.53 | 525.19 |
| Rplus-baoab | 32 | 25 | 52 | 2 | 0.5152 | 79.531 | 40.97388 | 0.0113816 | 0.0512173 | 0.000400136 | 2499.15 | 198760 | 17.53 | 525.19 |
| Rplus-baoab | 128 | 7 | 58 | 2 | 0.5763 | 79.044 | 45.54980 | 0.0126527 | 0.0508368 | 0.00158865 | 629.46 | 49756 | 17.53 | 525.19 |
| Rplus-cayley | 16 | 165 | 51 | 2 | 0.5027 | 78.999 | 39.70910 | 0.0110303 | 0.0150413 | 5.87552e-05 | 17019.78 | 1344546 | 13.53 | 525.19 |
| Rplus-cayley | 32 | 83 | 51 | 2 | 0.5023 | 78.292 | 39.32334 | 0.0109232 | 0.0148055 | 0.000115668 | 8645.45 | 676866 | 13.53 | 525.19 |
| Rplus-cayley | 128 | 21 | 51 | 2 | 0.5086 | 73.412 | 37.33696 | 0.0103714 | 0.0138902 | 0.00043407 | 2303.78 | 169124 | 13.53 | 525.19 |
| Rplus-mob20 | 16 | 129 | 51 | 2 | 0.5012 | 79.800 | 39.99662 | 0.0111102 | 0.0193782 | 7.56961e-05 | 13210.72 | 1054221 | 15.03 | 525.19 |
| Rplus-mob20 | 32 | 65 | 51 | 2 | 0.5024 | 79.693 | 40.03738 | 0.0111215 | 0.0192487 | 0.000150381 | 6649.79 | 529944 | 15.03 | 525.19 |
| Rplus-mob20 | 128 | 17 | 53 | 2 | 0.5248 | 79.371 | 41.65214 | 0.0115700 | 0.0191416 | 0.000598175 | 1671.75 | 132689 | 15.03 | 525.19 |
| Rplus-mob40 | 16 | 129 | 51 | 2 | 0.5012 | 78.857 | 39.52068 | 0.0109780 | 0.0191476 | 7.47954e-05 | 13369.81 | 1054306 | 15.03 | 525.19 |
| Rplus-mob40 | 32 | 65 | 51 | 1 | 0.5030 | 79.850 | 40.16264 | 0.0111563 | 0.019309 | 0.000150851 | 6629.05 | 529329 | 15.03 | 525.19 |
| Rplus-mob40 | 128 | 17 | 53 | 2 | 0.5267 | 79.454 | 41.84578 | 0.0116238 | 0.0192306 | 0.000600956 | 1664.01 | 132213 | 15.03 | 525.19 |
| align-baoab | 16 | 50 | 51 | 2 | 0.5033 | 79.522 | 40.02556 | 0.0111182 | 0.050032 | 0.000195437 | 5116.73 | 406892 | 18.03 | 525.19 |
| align-baoab | 32 | 26 | 52 | 2 | 0.5177 | 78.880 | 40.83364 | 0.0113427 | 0.0490789 | 0.000383429 | 2608.05 | 205722 | 18.03 | 525.19 |
| align-baoab | 128 | 7 | 56 | 2 | 0.5562 | 79.367 | 44.14160 | 0.0122616 | 0.0492652 | 0.00153954 | 649.55 | 51552 | 18.03 | 525.19 |
| align-cayley | 16 | 168 | 51 | 2 | 0.5023 | 78.111 | 39.23258 | 0.0108979 | 0.0145955 | 5.70135e-05 | 17539.71 | 1370042 | 13.53 | 525.19 |
| align-cayley | 32 | 85 | 51 | 2 | 0.5034 | 79.705 | 40.12447 | 0.0111457 | 0.0147516 | 0.000115247 | 8677.00 | 691602 | 13.53 | 525.19 |
| align-cayley | 128 | 22 | 51 | 2 | 0.5083 | 78.316 | 39.80525 | 0.0110570 | 0.0141354 | 0.000441731 | 2263.82 | 177293 | 13.53 | 525.19 |
| align-mob20 | 16 | 218 | 51 | 2 | 0.5009 | 79.415 | 39.77975 | 0.0110499 | 0.0114047 | 4.45498e-05 | 22446.80 | 1782622 | 15.53 | 525.19 |
| align-mob20 | 32 | 113 | 51 | 2 | 0.5036 | 79.143 | 39.85351 | 0.0110704 | 0.0110214 | 8.6105e-05 | 11613.73 | 919151 | 15.53 | 525.19 |
| align-mob20 | 128 | 29 | 51 | 2 | 0.5055 | 79.446 | 40.16338 | 0.0111565 | 0.0108199 | 0.000338121 | 2957.52 | 234962 | 15.53 | 525.19 |
| align-mob40 | 16 | 219 | 51 | 2 | 0.5002 | 79.834 | 39.93555 | 0.0110932 | 0.0113971 | 4.45201e-05 | 22461.79 | 1793211 | 15.53 | 525.19 |
| align-mob40 | 32 | 112 | 51 | 2 | 0.5000 | 79.481 | 39.74344 | 0.0110398 | 0.0110891 | 8.66338e-05 | 11542.84 | 917437 | 15.53 | 525.19 |
| align-mob40 | 128 | 29 | 51 | 2 | 0.5057 | 79.176 | 40.03914 | 0.0111220 | 0.0107864 | 0.000337075 | 2966.70 | 234893 | 15.53 | 525.19 |
| align-safe40 | 16 | 134 | 51 | 2 | 0.5031 | 79.241 | 39.86838 | 0.0110745 | 0.0185953 | 7.2638e-05 | 13766.90 | 1090899 | 16.53 | 525.19 |
| align-safe40 | 32 | 69 | 51 | 2 | 0.5013 | 78.064 | 39.13301 | 0.0108703 | 0.0177233 | 0.000138463 | 7222.14 | 563792 | 16.53 | 525.19 |
| align-safe40 | 128 | 16 | 53 | 2 | 0.5244 | 79.384 | 41.63121 | 0.0115642 | 0.0203277 | 0.000635242 | 1574.20 | 124967 | 16.53 | 525.19 |

</details>

<details>
<summary>S3 · FP32 · 39 windows</summary>

| Arm | K | Runs | Polls | Levels | s | W | J | Wh | J/step | J/token | Tokens/J | Tokens/s | MiB | Board MiB |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| R0-baoab | 16 | 57 | 49 | 2 | 0.5002 | 55.430 | 27.72339 | 0.0077009 | 0.0303985 | 0.000118744 | 8421.48 | 466801 | 8.78 | 525.19 |
| R0-baoab | 32 | 30 | 51 | 2 | 0.5043 | 64.535 | 32.54537 | 0.0090404 | 0.0339014 | 0.000264855 | 3775.65 | 243661 | 8.78 | 525.19 |
| R0-baoab | 128 | 8 | 52 | 2 | 0.5259 | 57.920 | 30.45826 | 0.0084606 | 0.0297444 | 0.000929512 | 1075.83 | 62312 | 8.78 | 525.19 |
| R0-cayley | 16 | 173 | 50 | 2 | 0.5021 | 58.279 | 29.26339 | 0.0081287 | 0.010572 | 4.1297e-05 | 24214.83 | 1411214 | 6.78 | 525.19 |
| R0-cayley | 32 | 117 | 51 | 2 | 0.5038 | 68.825 | 34.67730 | 0.0096326 | 0.0092621 | 7.23602e-05 | 13819.76 | 951149 | 6.78 | 525.19 |
| R0-cayley | 128 | 22 | 50 | 2 | 0.5113 | 58.489 | 29.90690 | 0.0083075 | 0.0106203 | 0.000331886 | 3013.08 | 176233 | 6.78 | 525.19 |
| R0-mob20 | 16 | 123 | 50 | 2 | 0.5032 | 56.054 | 28.20630 | 0.0078351 | 0.0143325 | 5.59862e-05 | 17861.54 | 1001213 | 7.53 | 525.19 |
| R0-mob20 | 32 | 61 | 50 | 2 | 0.5036 | 55.474 | 27.93753 | 0.0077604 | 0.0143123 | 0.000111815 | 8943.38 | 496126 | 7.53 | 525.19 |
| R0-mob20 | 128 | 16 | 52 | 2 | 0.5301 | 61.939 | 32.83354 | 0.0091204 | 0.016032 | 0.000501 | 1996.01 | 123631 | 7.53 | 525.19 |
| R0-mob40 | 16 | 171 | 50 | 2 | 0.5017 | 64.489 | 32.35396 | 0.0089872 | 0.0118253 | 4.61925e-05 | 21648.54 | 1396099 | 7.53 | 525.19 |
| R0-mob40 | 32 | 63 | 50 | 2 | 0.5042 | 58.373 | 29.42883 | 0.0081747 | 0.0145976 | 0.000114044 | 8768.54 | 511844 | 7.53 | 525.19 |
| R0-mob40 | 128 | 16 | 52 | 2 | 0.5286 | 55.669 | 29.42952 | 0.0081749 | 0.0143699 | 0.000449059 | 2226.88 | 123969 | 7.53 | 525.19 |
| Rplus-baoab | 16 | 56 | 50 | 2 | 0.5084 | 55.888 | 28.41198 | 0.0078922 | 0.0317098 | 0.000123866 | 8073.21 | 451199 | 8.78 | 525.19 |
| Rplus-baoab | 32 | 45 | 51 | 2 | 0.5002 | 72.335 | 36.18000 | 0.0100500 | 0.025125 | 0.000196289 | 5094.53 | 368511 | 8.78 | 525.19 |
| Rplus-baoab | 128 | 8 | 54 | 2 | 0.5510 | 57.668 | 31.77429 | 0.0088262 | 0.0310296 | 0.000969674 | 1031.27 | 59472 | 8.78 | 525.19 |
| Rplus-cayley | 16 | 261 | 51 | 2 | 0.5000 | 68.669 | 34.33567 | 0.0095377 | 0.00822214 | 3.21177e-05 | 31135.43 | 2138033 | 6.78 | 525.19 |
| Rplus-cayley | 32 | 80 | 50 | 2 | 0.5057 | 56.149 | 28.39247 | 0.0078868 | 0.0110908 | 8.6647e-05 | 11541.09 | 648020 | 6.78 | 525.19 |
| Rplus-cayley | 128 | 21 | 50 | 2 | 0.5077 | 57.348 | 29.11356 | 0.0080871 | 0.0108309 | 0.000338467 | 2954.50 | 169436 | 6.78 | 525.19 |
| Rplus-mob20 | 16 | 121 | 50 | 2 | 0.5000 | 59.272 | 29.63852 | 0.0082329 | 0.0153092 | 5.98014e-05 | 16722.02 | 991144 | 7.53 | 525.19 |
| Rplus-mob20 | 32 | 91 | 51 | 2 | 0.5031 | 67.663 | 34.03920 | 0.0094553 | 0.0116893 | 9.13225e-05 | 10950.20 | 740922 | 7.53 | 525.19 |
| Rplus-mob20 | 128 | 24 | 52 | 2 | 0.5159 | 78.005 | 40.24222 | 0.0111784 | 0.0130997 | 0.000409365 | 2442.81 | 190551 | 7.53 | 525.19 |
| Rplus-mob40 | 16 | 169 | 50 | 2 | 0.5025 | 62.816 | 31.56737 | 0.0087687 | 0.0116743 | 4.56028e-05 | 21928.47 | 1377461 | 7.53 | 525.19 |
| Rplus-mob40 | 32 | 96 | 51 | 2 | 0.5023 | 67.598 | 33.95588 | 0.0094322 | 0.0110533 | 8.63543e-05 | 11580.20 | 782795 | 7.53 | 525.19 |
| Rplus-mob40 | 128 | 21 | 53 | 2 | 0.5242 | 67.221 | 35.23481 | 0.0097874 | 0.0131082 | 0.000409631 | 2441.22 | 164102 | 7.53 | 525.19 |
| align-baoab | 16 | 64 | 50 | 3 | 0.5065 | 56.164 | 28.44946 | 0.0079026 | 0.0277827 | 0.000108526 | 9214.37 | 517513 | 9.03 | 525.19 |
| align-baoab | 32 | 32 | 51 | 2 | 0.5104 | 56.109 | 28.63710 | 0.0079548 | 0.0279659 | 0.000218484 | 4577.00 | 256809 | 9.03 | 525.19 |
| align-baoab | 128 | 9 | 55 | 2 | 0.5532 | 58.390 | 32.30095 | 0.0089725 | 0.028039 | 0.000876219 | 1141.27 | 66639 | 9.03 | 525.19 |
| align-cayley | 16 | 286 | 51 | 2 | 0.5012 | 67.310 | 33.73753 | 0.0093715 | 0.00737271 | 2.87997e-05 | 34722.64 | 2337187 | 6.78 | 525.19 |
| align-cayley | 32 | 89 | 49 | 2 | 0.5019 | 57.332 | 28.77570 | 0.0079933 | 0.0101038 | 7.89362e-05 | 12668.47 | 726305 | 6.78 | 525.19 |
| align-cayley | 128 | 33 | 52 | 2 | 0.5218 | 63.185 | 32.96946 | 0.0091582 | 0.00780527 | 0.000243915 | 4099.79 | 259045 | 6.78 | 525.19 |
| align-mob20 | 16 | 205 | 49 | 2 | 0.5015 | 57.640 | 28.90930 | 0.0080304 | 0.00881381 | 3.44289e-05 | 29045.33 | 1674173 | 7.78 | 525.19 |
| align-mob20 | 32 | 164 | 50 | 2 | 0.5006 | 68.523 | 34.30229 | 0.0095284 | 0.00653626 | 5.10645e-05 | 19583.07 | 1341882 | 7.78 | 525.19 |
| align-mob20 | 128 | 28 | 50 | 2 | 0.5035 | 56.529 | 28.46110 | 0.0079059 | 0.00794115 | 0.000248161 | 4029.64 | 227791 | 7.78 | 525.19 |
| align-mob40 | 16 | 208 | 50 | 2 | 0.5008 | 56.148 | 28.12047 | 0.0078112 | 0.00844966 | 3.30065e-05 | 30297.07 | 1701134 | 7.78 | 525.19 |
| align-mob40 | 32 | 109 | 50 | 2 | 0.5015 | 57.014 | 28.59108 | 0.0079420 | 0.00819698 | 6.40389e-05 | 15615.50 | 890303 | 7.78 | 525.19 |
| align-mob40 | 128 | 27 | 51 | 2 | 0.5113 | 56.148 | 28.70941 | 0.0079748 | 0.00830712 | 0.000259598 | 3852.12 | 216290 | 7.78 | 525.19 |
| align-safe40 | 16 | 151 | 50 | 2 | 0.5016 | 56.348 | 28.26342 | 0.0078509 | 0.0116984 | 4.5697e-05 | 21883.27 | 1233087 | 8.28 | 525.19 |
| align-safe40 | 32 | 74 | 49 | 2 | 0.5049 | 58.175 | 29.37000 | 0.0081583 | 0.0124029 | 9.68974e-05 | 10320.19 | 600381 | 8.28 | 525.19 |
| align-safe40 | 128 | 20 | 49 | 2 | 0.5011 | 55.368 | 27.74572 | 0.0077071 | 0.0108382 | 0.000338693 | 2952.53 | 163476 | 8.28 | 525.19 |

</details>

## Appendix C · Every depth decision

Each row shows the K=128 mean NLL, mean drift from K=16, peak and endpoint norm errors. Failure reasons use the exact unrounded values. A dash indicates no failed numerical gate for that precision. Plateau compares against both matched controls.

<details>
<summary>S2 · 26 decisions</summary>

| FP | Arm | Wrong % | NLL | Drift | Peak defect | End defect | Plateau cured | Failed gates |
|---|---|---|---|---|---|---|---|---|
| 32 | R0-baoab | 56.26659 | 2.40148832 | 0.002405879 | 1.1355e-05 | 1.119e-05 | — | norm, drift vs R0-cayley |
| 32 | R0-cayley | 56.26659 | 2.40148847 | 0.0001413449 | 1.0245e-05 | 1.0244e-05 | — | norm |
| 32 | R0-mob20 | 56.26659 | 2.40148873 | 0.001736676 | 7.9407e-07 | 4.3618e-07 | — | NLL vs R0-cayley, drift vs R0-cayley |
| 32 | R0-mob40 | 56.26659 | 2.40148875 | 9.021086e-05 | 7.9407e-07 | 3.7853e-07 | — | NLL vs R0-cayley |
| 32 | Rplus-baoab | 56.26659 | 1.61937908 | 0.001803707 | 1.1355e-05 | 1.119e-05 | — | norm, drift vs R0-cayley |
| 32 | Rplus-cayley | 56.26659 | 1.61937882 | 0.0001051462 | 8.9415e-06 | 8.7135e-06 | — | — |
| 32 | Rplus-mob20 | 56.26659 | 1.61937829 | 0.001240993 | 7.5393e-07 | 4.1303e-07 | — | drift vs R0-cayley |
| 32 | Rplus-mob40 | 56.26659 | 1.61937825 | 6.633917e-05 | 7.5393e-07 | 3.7853e-07 | — | — |
| 32 | align-baoab | 0.00000 | 0.240057691 | 0.2931257 | 5.181e-06 | 5.181e-06 | yes | absolute drift, drift vs R0-cayley, NLL vs align-cayley, drift vs align-cayley |
| 32 | align-cayley | 0.00000 | 0.240057601 | 0.2881438 | 2.6212e-06 | 2.6212e-06 | yes | absolute drift, drift vs R0-cayley |
| 32 | align-mob20 | 0.00000 | 0.240057565 | 0.3195104 | 9.9602e+08 | 4.514e-07 | yes | norm, absolute drift, drift vs R0-cayley, drift vs align-cayley |
| 32 | align-mob40 | 0.00000 | 0.240057551 | 0.02560906 | 2.1464e+09 | 3.9153e-07 | yes | norm, drift vs R0-cayley |
| 32 | align-safe40 | 0.00000 | 0.24005759 | 0.07239593 | 3.338e-06 | 3.338e-06 | — | absolute drift, drift vs R0-cayley |
| 64 | R0-baoab | 56.26659 | 2.40148871 | 0.002404527 | 3.3196e-14 | 3.3196e-14 | — | drift vs R0-cayley |
| 64 | R0-cayley | 56.26659 | 2.40148871 | 0.0001411775 | 3.0198e-14 | 3.0198e-14 | — | — |
| 64 | R0-mob20 | 56.26659 | 2.40148871 | 0.001736596 | 1.5543e-15 | 1.1102e-15 | — | NLL vs R0-cayley, drift vs R0-cayley |
| 64 | R0-mob40 | 56.26659 | 2.40148871 | 9.003937e-05 | 1.5543e-15 | 6.6613e-16 | — | NLL vs R0-cayley |
| 64 | Rplus-baoab | 56.26659 | 1.61937832 | 0.001802056 | 2.8755e-14 | 2.8533e-14 | — | drift vs R0-cayley |
| 64 | Rplus-cayley | 56.26659 | 1.61937832 | 0.0001049143 | 2.7311e-14 | 2.7311e-14 | — | — |
| 64 | Rplus-mob20 | 56.26659 | 1.61937832 | 0.00124086 | 1.5543e-15 | 1.1102e-15 | — | drift vs R0-cayley |
| 64 | Rplus-mob40 | 56.26659 | 1.61937832 | 6.615156e-05 | 1.5543e-15 | 6.6613e-16 | — | — |
| 64 | align-baoab | 0.00000 | 0.240057575 | 0.2931262 | 1.3434e-14 | 1.3434e-14 | yes | absolute drift, drift vs R0-cayley, NLL vs align-cayley, drift vs align-cayley |
| 64 | align-cayley | 0.00000 | 0.240057575 | 0.2881438 | 6.5503e-15 | 6.5503e-15 | yes | absolute drift, drift vs R0-cayley |
| 64 | align-mob20 | 0.00000 | 0.240057575 | 0.3232217 | 7.9135e-06 | 1.1102e-15 | yes | absolute drift, drift vs R0-cayley, drift vs align-cayley |
| 64 | align-mob40 | 0.00000 | 0.240057575 | 0.07239485 | 6.162e-06 | 6.6613e-16 | yes | absolute drift, drift vs R0-cayley |
| 64 | align-safe40 | 0.00000 | 0.240057575 | 0.07239481 | 6.7724e-15 | 6.3283e-15 | — | absolute drift, drift vs R0-cayley |

</details>

<details>
<summary>S3 · 26 decisions</summary>

| FP | Arm | Wrong % | NLL | Drift | Peak defect | End defect | Plateau cured | Failed gates |
|---|---|---|---|---|---|---|---|---|
| 32 | R0-baoab | 56.17771 | 2.60063546 | 0.00238398 | 1.8042e-05 | 1.7922e-05 | — | norm, drift vs R0-cayley |
| 32 | R0-cayley | 56.17771 | 2.60063558 | 0.0001430367 | 1.8042e-05 | 1.8042e-05 | — | norm |
| 32 | R0-mob20 | 56.17771 | 2.60063578 | 0.001678987 | 9.3045e-07 | 4.6221e-07 | — | NLL vs R0-cayley, drift vs R0-cayley |
| 32 | R0-mob40 | 56.17771 | 2.6006358 | 0.0001525746 | 9.3045e-07 | 3.8947e-07 | — | NLL vs R0-cayley, drift vs R0-cayley |
| 32 | Rplus-baoab | 56.17771 | 1.80389338 | 0.001761295 | 1.2399e-05 | 1.239e-05 | — | norm, drift vs R0-cayley |
| 32 | Rplus-cayley | 56.17771 | 1.80389314 | 0.0001033552 | 8.1217e-06 | 8.0624e-06 | — | — |
| 32 | Rplus-mob20 | 56.17771 | 1.80389269 | 0.001213095 | 9.3045e-07 | 4.6221e-07 | — | drift vs R0-cayley |
| 32 | Rplus-mob40 | 56.17771 | 1.80389266 | 0.00013628 | 9.3045e-07 | 3.8947e-07 | — | drift vs R0-cayley |
| 32 | align-baoab | 0.00000 | 0.486205855 | 0.253842 | 4.7761e-06 | 4.7761e-06 | yes | absolute drift, drift vs R0-cayley, NLL vs align-cayley, drift vs align-cayley |
| 32 | align-cayley | 0.00000 | 0.486205734 | 0.2495399 | 2.8621e-06 | 2.8621e-06 | yes | absolute drift, drift vs R0-cayley |
| 32 | align-mob20 | 0.00000 | 0.486205699 | 0.2764877 | 5.8358e+08 | 4.9308e-07 | yes | norm, absolute drift, drift vs R0-cayley, drift vs align-cayley |
| 32 | align-mob40 | 0.00000 | 0.486205675 | 0.02792184 | 6.5914e+08 | 3.9984e-07 | yes | norm, drift vs R0-cayley |
| 32 | align-safe40 | 0.00000 | 0.486205735 | 0.06269525 | 3.2318e-06 | 3.1278e-06 | — | absolute drift, drift vs R0-cayley, NLL vs align-cayley |
| 64 | R0-baoab | 56.17771 | 2.60063577 | 0.002384949 | 3.3529e-14 | 3.3529e-14 | — | drift vs R0-cayley |
| 64 | R0-cayley | 56.17771 | 2.60063577 | 0.0001409502 | 3.364e-14 | 3.364e-14 | — | — |
| 64 | R0-mob20 | 56.17771 | 2.60063577 | 0.001679833 | 2.2204e-15 | 1.1102e-15 | — | NLL vs R0-cayley, drift vs R0-cayley |
| 64 | R0-mob40 | 56.17771 | 2.60063577 | 0.0001545336 | 2.2204e-15 | 7.7716e-16 | — | NLL vs R0-cayley, drift vs R0-cayley |
| 64 | Rplus-baoab | 56.17771 | 1.80389271 | 0.001762197 | 3.1086e-14 | 3.1086e-14 | — | drift vs R0-cayley |
| 64 | Rplus-cayley | 56.17771 | 1.80389271 | 0.000100755 | 2.3759e-14 | 2.3759e-14 | — | — |
| 64 | Rplus-mob20 | 56.17771 | 1.80389271 | 0.00121415 | 1.4433e-15 | 1.1102e-15 | — | drift vs R0-cayley |
| 64 | Rplus-mob40 | 56.17771 | 1.80389271 | 0.0001382362 | 1.4433e-15 | 6.6613e-16 | — | drift vs R0-cayley |
| 64 | align-baoab | 0.00000 | 0.486205707 | 0.2538424 | 1.4655e-14 | 1.4655e-14 | yes | absolute drift, drift vs R0-cayley, NLL vs align-cayley, drift vs align-cayley |
| 64 | align-cayley | 0.00000 | 0.486205707 | 0.2495399 | 7.9936e-15 | 7.9936e-15 | yes | absolute drift, drift vs R0-cayley |
| 64 | align-mob20 | 0.00000 | 0.486205707 | 0.2796459 | 7.2523e-06 | 1.2212e-15 | yes | absolute drift, drift vs R0-cayley, drift vs align-cayley |
| 64 | align-mob40 | 0.00000 | 0.486205707 | 0.06269524 | 6.0157e-06 | 6.6613e-16 | yes | absolute drift, drift vs R0-cayley |
| 64 | align-safe40 | 0.00000 | 0.486205707 | 0.06269521 | 7.1054e-15 | 7.1054e-15 | — | absolute drift, drift vs R0-cayley |

</details>
