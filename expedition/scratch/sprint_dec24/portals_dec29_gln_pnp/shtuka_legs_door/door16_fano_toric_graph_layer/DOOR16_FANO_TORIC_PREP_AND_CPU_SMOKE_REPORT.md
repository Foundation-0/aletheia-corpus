# Door 16 · Sparse Fano messages and a contracting residual

**The preregistration and CPU harness are ready. Stage 1 remains unproven.** The exact three-form separated every held-out T1 pair. The fitted candidate's lowest T1 accuracy after four updates was 43.75%, below the required 95%. On the graph task the candidate tied attention and random triples. The [CPU receipt](STAGE1_VERDICT.json) records `CPU_SMOKE_ONLY` and `stage1_pass=false`.

No GPU, NVML device query or Lean build was used. The full schedule, CUDA replay, memory cleanup, speed, power and energy measurements remain unverified.

## Exact certificates

[The verifier](verify_door16_fano_toric_exact.py) uses integers and rational arithmetic. It expands all polynomial coefficients using the [Door 9 coframe](../door9_logdet_g2_unification/DOOR9_LOGDET_G2_UNIFICATION_REPORT.md). The seven positive ordered triples in one-based notation are 123, 145, 167, 246, 275, 374 and 365. Each contributes all three cyclic output coordinates. Each output sums three two-by-two minors, giving 42 signed product contributions and 35 additions or subtractions per block.

Write \(C_{ij}=e_i\times e_j\). Antisymmetry holds on all 49 ordered basis pairs. The verifier groups equal commutative monomials in both orthogonality identities and in the quartic norm identity. All 196 coefficients in each cubic and all 784 in the quartic vanish. For the quartic it collects

\[
\langle C_{ij},C_{kl}\rangle-\delta_{ik}\delta_{jl}+\delta_{ij}\delta_{kl}
\]

against \(u_i v_j u_k v_l\). Bilinearity then proves the identities on all rational seven-vectors. Another 96 rational pairs at each of 1, 2 and 6 blocks check the implementation. On multiple blocks, orthogonality and antisymmetry persist, and

\[
\|u\times v\|^2=\sum_b(\|u_b\|^2\|v_b\|^2-\langle u_b,v_b\rangle^2).
\]

The unrestricted 14-dimensional identity is false. For \(u=e_1,v=e_8\) the left side is zero while the determinant of the global two-vector Gram is one.

### What equal Grams hide

Use role-ordered vertices \(A=(e_1,e_4,e_5)\) and \(B=(-e_1,e_4,e_5)\). The ambient transformation flips axes 1 and 2, so its determinant is +1. Both row Grams are \(I_3\). The single-pass scores \(\langle u\times v,w\rangle\) are +1 and −1. The signed margin is one and the gap is two. [The exact receipt](r4-default.json) supplies analogous pairs on all seven supports.

Any deterministic function of the same Gram and the same role or edge information gives the same answer. This covers a Gram-only attention readout and refinement initialized solely from such data. General multi-head attention can project raw coordinates, and 2-WL can receive richer colors. The equality of Grams gives no universal impossibility for either model. The learned A and B controls receive the same raw inputs as F.

### Fixed-message apex and drift

Set \(a=2/63\), \(\chi=61/63\), and \(N=aE_{12}\) in each block. This choice uses the reciprocal of the sharp [Door 8A tariff](../door8_tariff_and_saturation/DOOR8_TARIFF_AND_SATURATION_REPORT.md) and a complementary pair of weights. The neural update is a design choice. Door 8A's complementary saturation hypotheses concern cap equalities.

Since \(N^2=0\), \((I+N)^kv=v+kNv\), so drift is linear whenever \(Nv\ne0\). The all-ones witness has infinity norm \(1+ka\), reaching \(319/63\) at 128. Vectors in the kernel remain fixed. For the affine recurrence \(T_m(x)=\chi(I+N)x+a m\), the matrix \(I-(\chi/a)N\) has inverse \(I+(\chi/a)N\). Hence the unique fixed point is \(x_*=m+(\chi/a)Nm\). For all initial states,

\[
T_m^k(x)-x_*=\chi^k(I+kN)(x-x_*),\qquad
\|\chi^k(I+kN)\|_\infty=\chi^k(1+ka)\le (3965/3969)^k.
\]

The maximum row sum gives equality for the operator norm. The exact asymptotic root rate is \(61/63\). Twelve rational trajectories check steps 0 through 128, including equality witnesses. This proves convergence for fixed forcing. In the learned model the message depends on state and inputs. The certificate gives no general convergence or extrapolation theorem for that feedback loop.

## Matched experiment

The [layer](fano_toric_layer.py) exposes the parameter-free cross product, the gate and an optional parallel message. The sparse core is linear in width and equivariant under the blockwise orthogonal stabilizer of the form. The shear and dense learned wrapper are outside that symmetry claim. The benchmark uses ordered two-token local updates and learns projections in every arm. Its dense wrapper has quadratic cost in width. The graph rollout uses one successor per node per step, with N steps for N nodes.

The [preregistration](PREREG_DOOR16_STAGE1.md) specifies the [data](door16_tasks.py), [five gates](door16_protocol.py), [execution engine](door16_engine.py) and [runner](run_door16_gpu_bench.py). All five arms had exactly equal trainable counts per task. Across the 18 train and evaluation shapes the largest modeled forward FLOP spread was 1.218%. Each cell uses 24,696 dense MACs. Including nonlinearities and residuals gives 51,018 scalar operations for F, C and D, 50,548 for A and 50,404 for B. These are forward estimates. Hardware performance requires the timed GPU comparison.

| Endpoint | Parameters per arm | F, C, D forward FLOPs | A forward FLOPs | B forward FLOPs |
|---|---:|---:|---:|---:|
| T1, 3 vertices | 19,698 | 56,693 | 56,223 | 56,079 |
| T2, 32 symbols | 19,386 | 1,677,794 | 1,662,754 | 1,658,146 |
| T2, 64 symbols | 19,386 | 3,353,378 | 3,323,298 | 3,314,082 |
| T2, 128 symbols | 19,386 | 6,704,546 | 6,644,386 | 6,625,954 |
| T3, 32 vertices | 17,938 | 52,254,954 | 51,773,674 | 51,626,218 |

## CPU observations

The smoke uses seeds 1601 and 1607, batch 24, four training updates and 48 held-out examples per seed and length. Each cell below gives the sum of the two per-seed minimum hit counts across four relabelings, out of 96. Relabelings do not count as additional seeds.

| Outcome | F Fano | A MHA | B SwiGLU | C random triples | D unipotent |
|---|---:|---:|---:|---:|---:|
| T1 learned orientation | 43 | 34 | 35 | 42 | 43 |
| T2 S4 at 32 | 2 | 3 | 4 | 3 | 2 |
| T2 S4 at 64 | 4 | 3 | 3 | 3 | 4 |
| T2 S4 at 128 | 4 | 3 | 4 | 2 | 4 |
| T3 joint at 32 | 28 | 28 | 24 | 28 | 27 |
| T3 reachability | 56 | 56 | 48 | 61 | 53 |
| T3 source-cycle parity | 47 | 49 | 46 | 43 | 48 |

On the same 128-symbol rollouts, final state RMS divided by step-12 RMS was 1.95 and 3.00 for F, 9.65 and 10.59 for D, and 1.51 and 1.68 for C. Reduced growth did not yield better accuracy against D. The comparison with C also precludes attributing lower growth to the Fano signs.

| Gate | CPU diagnostic | Interpretation |
|---|---|---|
| KG-1 | PASS | R4 3/3, matched budgets, finite training and deterministic replay. |
| KG-2 | KILL | The fixed core scored 48/48 and Gram-only attention 24/48 in every seed and view. Minimum absolute core score was 6. Learned F reached only 21/48 in its weakest view. |
| KG-3 | SMOKE_ONLY | No significant win. The scrambled A control on T1 reached 54.6875%, outside the ±3 point band. The other 24 arm and endpoint nulls were within tolerance. Sampling noise is possible at this size. |
| KG-4 | SMOKE_ONLY | The T3 tie triggers the diagnostic FANO_SPECIFICITY_FALSIFIED. There is no evidence here for Fano specificity. Generic sparse products remain a hypothesis. |
| KG-5 | UNMEASURED_CPU | Power, energy and CUDA memory fields are null. CPU times cannot pass this gate. |

The full design has eight paired seeds and 12 one-sided comparisons corrected at familywise 0.05. Each requires an improvement above two accuracy points on all eight seeds. The full schedule retains the same gates regardless of these abbreviated observations.

## Verification and handoff

The isolated aletheia-gpu Python 3.12.16 interpreter ran PyTorch 2.15.0+cu132 on CPU with CUDA hidden. The receipt confirms CUDA remained uninitialized. The [ten CPU tests](TESTS.txt) include exact-source checks, differentiability, active projection costs, ablation initialization, group and graph oracles, the hybrid gate, rejected seal changes, injected nonfinite data and synthetic gate failures. Hardware fixtures in those tests are decision checks only.

The exact verifier produced byte-identical [plain](r4-default.json), [optimized](r4-optimized.json) and [warnings-as-errors](r4-warnings.json) outputs. Two separate launches of the sealed runner exited 0 and each replayed the entire grid twice. Each grid produced 30 fitted models and 50 arm, seed and endpoint records. All reported losses, gradient norms, parameters, states and logits were finite. Both the [stdout](cpu-default.txt) and [replayed stdout](cpu-replay.txt) matched, and the [first receipt hash](cpu-first.sha256) verified the second full receipt. CPU timings are excluded from the receipt after validation.

| Evidence | SHA-256 |
|---|---|
| Exact output, all modes | `ab25563929f9d045195fe8ee09d75fb5eb9d105c43e934fcaaf612e474e145d2` |
| [Frozen preregistration manifest](PREREG_SHA256SUMS) | `5a7057e8dbcbe65c39c3550974c61122f8d95f0a9f8a38838ac18121fb8d5431` |
| Training and evaluation payload, all four grids | `6ebf58172ece5c4cb2aee249a2090e4c17adff3869656d55b1307507b75ccf5c` |
| CPU verdict file, both launches | `4d0e50b944d9dee1ea038ca06563603382146a9f3548ec4a8b381ece0e1db534` |

Reproduce from this directory with the following commands.

```bash
export CUDA_VISIBLE_DEVICES=""
py="$HOME/.venvs/aletheia-gpu/bin/python3"
"$py" -I -B verify_door16_fano_toric_exact.py | cmp - r4-default.json
"$py" -I -O -B verify_door16_fano_toric_exact.py | cmp - r4-optimized.json
"$py" -I -B -W error verify_door16_fano_toric_exact.py | cmp - r4-warnings.json
"$py" -I -B -W error test_door16.py
"$py" -I -B run_door16_gpu_bench.py --device cpu --smoke
sha256sum -c PREREG_SHA256SUMS
sha256sum -c SHA256SUMS
```

[SHA256SUMS](SHA256SUMS) covers every delivered file other than itself. The pre-existing live orchestration log is external to this seal. The [preregistered CUDA command](PREREG_DOOR16_STAGE1.md#reproduction-and-fail-closed-behavior) is reserved for the later GPU window. It checks both seals and writes a distinct GPU receipt. Any claim about full training, deployment throughput, or a Fano-specific advantage awaits that evidence.

# VERDICT: DOOR16_PREREG_AND_CPU_SMOKE_READY_FOR_GPU
