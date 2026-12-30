# ASTRA-18 GPU study

**Promote HoloGraph-Router for its tested grammar. Use the analytic inverse for paired skew when throughput is the priority. Keep the fused solve as a numerically verified optimization with two speed misses.**

| Preregistered question | Verdict | Evidence |
|---|---|---|
| E1 · Triton numerical correctness | **PASS** | 24/24 configurations. Worst forward error 1.80e−7 and worst VJP error 3.49e−7. |
| E1 · Triton training promotion | **FALSIFIED** | 10/12 speed passes, 12/12 energy passes, 12/12 NLL matches. |
| E1 · Multi-scale beats matched attention on all four measures | **FALSIFIED** | Multi-scale won 12/12 test NLL comparisons. Attention won 12/12 each on training time, energy efficiency and decode time. |
| E2 · Strict adaptive repair | **FALSIFIED** | Fewer ticks on all seeds. Absolute NLL drift exceeded .005 on every seed. |
| E2 · Direct paired inverse | **PASS** for speed · **FALSIFIED** for parity | Zero iterative ticks. Faster and more tokens/J than strict adaptive on 3/3 seeds. |
| E2 · Coupled skew | **FALSIFIED** | More ticks, lower tokens/J and excessive drift on all three seeds. |
| E3a · Pure text | **PASS**, including stretch | 177,664,000 bitwise matches. Pooled overhead −0.173%. |
| E3b · Typed queries | **PASS** | 1,120/1,120 certified, 0/840 flips, 560/560 contrasts. Lift +75.45 pp. |
| E3c · Malformed and degenerate inputs | **PASS** | 512/512 handled. Zero false intercepts and zero invalid witnesses. |

[Preregistration](PREREGISTRATION.json) sealed on 2026-12-30 at 08:33:16.885 UTC. First guarded GPU worker entered at 08:34:37.260 UTC. SHA-256 `973a49793203341ffda38835990cb7f6fdaf7a774ed5de4a0dad3e86af4c270e`. All four processes succeeded on their first attempt. [Decisions](VERDICTS.json) use unrounded paired observations. No incomplete cells or reselection.

## E1 · A fast triangular solve inside a slower model

The [Triton function](triton_dilated_solve.py) assigns one warp to each lane and residue modulo $d$. A link maps $u\mapsto wu+v$, with $w=cb_t/(1+ca_t)$ and $v=y_t/(1+ca_t)$. Composing affine maps is associative. Each warp scans tiles of up to 128 links and carries the last value in registers. Grounded boundaries zero the first multiplier. The reverse scan reads **$b_{t+d}$**. Given $z=(I+cL^\top)^{-1}g$, its stores are

$$\bar y_t=z_t,\qquad \bar a_t=-c z_t x_t,\qquad \bar b_t=c z_t x_{t-d}.$$

One forward launch and one backward launch for contiguous FP32 inputs and cotangent, fixed $c,d$, linear work, no intermediate HBM scan. A noncontiguous incoming cotangent is made contiguous first. The [dense FP64 test](numeric.py) differentiates an explicit triangular matrix. CPU replay separately reconstructs the two recurrences and all three gradients from the seeded inputs.

| Across 4 lanes × 4 lengths × 6 dilations | Forward | VJP y | VJP a | VJP b |
|---|---:|---:|---:|---:|
| Maximum relative infinity error | 1.7981e−7 | 1.9254e−7 | 3.4872e−7 | 2.7714e−7 |
| Strict limit | 1e−5 | 1e−4 | 1e−4 | 1e−4 |

Each error divides the largest absolute difference by the largest absolute reference value in that lane. All 48 [compiled directions](NUM.json) reported zero spills and zero shared-memory bytes. The tested grid was $T=64,128,256,512$ and $d=1,2,4,8,16,32$.

### Matched training and decode

[Per-run results](E1.csv) use three fresh seeds, 18013, 18041 and 18077. Each of 48 independent runs trained a 464,384-parameter model for 128 updates on 2,048 WikiText-2 bytes per update. Each length has its own model. Within each seed and length the four arms shared initial tensor hashes and training, validation and test batches. WikiText-2 raw UTF-8 nonblank lines were newline-joined **within split**. Uniform byte offsets supplied 32 validation and 64 test windows per cell. No checkpoint selection.

| T | Arm | Test NLL ↓ | ms/step ↓ | Train tok/J ↑ | Decode ms/byte ↓ |
|---:|---|---:|---:|---:|---:|
| 64 | Diff PyTorch | 2.12840 | 46.54 | 796 | 19.62 |
| 64 | Diff Triton | 2.12840 | 21.55 | 1,793 | 6.73 |
| 64 | Multi-scale Triton | 2.12322 | 25.25 | 1,494 | 8.05 |
| 64 | Causal attention | 2.14901 | 10.16 | 4,223 | 2.30 |
| 128 | Diff PyTorch | 2.14497 | 68.92 | 625 | 32.55 |
| 128 | Diff Triton | 2.14497 | 29.70 | 1,703 | 5.91 |
| 128 | Multi-scale Triton | 2.14081 | 27.49 | 1,511 | 10.31 |
| 128 | Causal attention | 2.16533 | 11.07 | 4,183 | 2.60 |
| 256 | Diff PyTorch | 2.20804 | 87.64 | 537 | 40.36 |
| 256 | Diff Triton | 2.20804 | 32.90 | 1,416 | 9.77 |
| 256 | Multi-scale Triton | 2.20989 | 39.58 | 1,505 | 12.88 |
| 256 | Causal attention | 2.25939 | 14.84 | 3,742 | 3.31 |
| 512 | Diff PyTorch | 2.23883 | 64.20 | 508 | 29.08 |
| 512 | Diff Triton | 2.23883 | 19.65 | 1,599 | 6.51 |
| 512 | Multi-scale Triton | 2.23709 | 24.79 | 1,312 | 8.48 |
| 512 | Causal attention | 2.30621 | 10.41 | 3,218 | 2.54 |

NLL is nats per byte. Times and losses are seed means. Training tok/J pools tokens and joules. Batch-one greedy decode recomputed a rolling length-$T$ prefix for 16 bytes, repeating whole blocks for timing. CPU load and timing varied, particularly at 128 and 256. These are single training runs per cell on a shared host.

| T | Training speedup by seed | Training tok/J ratio by seed | Max absolute test Δ |
|---:|---|---|---:|
| 64 | **1.821** / 2.464 / 2.237 | 2.132 / 2.312 / 2.295 | 4.27e−7 |
| 128 | 2.550 / 3.437 / **1.886** | 2.824 / 3.161 / 2.370 | 2.83e−7 |
| 256 | 2.123 / 3.304 / 2.712 | 2.588 / 2.572 / 2.776 | 1.58e−7 |
| 512 | 3.296 / 2.968 / 3.595 | 3.332 / 2.690 / 3.560 | 1.49e−7 |

Promotion required ≥2× speed, ≥1.8× tok/J and absolute drift <.005 **in every cell**. Mean speedups conceal the two bold misses. Multi-scale lowered mean NLL versus attention by .02580 / .02452 / .04950 / .06912 nats. Adding the two large delays gave no consistent improvement over four-delay Triton.

**Scope.** All [four-layer models](e1.py) use width 128, four heads and RoPE. The dilated arms retain ASTRA-16 causal attention as context. The comparator uses a standard pre-norm causal Transformer with a width-128 SiLU MLP. Multi-scale splits the last two layers into equal channel groups with delays (4,8) and (16,32). The two Diff versions use 1,2,4,8. The PyTorch arm reuses shift-doubling factors. Triton folds the RHS and subtraction into each Crank–Nicolson step, $x^+=(I+cL)^{-1}(2x+2cr)-x$, $c=.325$. The outer equilibrium uses 24 steps per direction with an implicit transpose VJP. The single-launch claim applies to **each triangular solve**. Layout copies, repeated steps and model work are included. Fixed ticks and Wiki-only length-specific training differ from ASTRA-16, so speed ratios use the new paired baseline.

## E2 · Tight residuals reduce drift but do not restore parity

The [paired study](e2.py) replicated the ASTRA-16 high-skew parameterization and 471,584-parameter architecture. Every seed trained six arms for 512 steps, with 16 Wiki windows and 16 mod-32 oscillators at length 64 per update. The two mean cross-entropies were added. Four shuffled epochs used the 2,048 archived Wiki train windows. Test counts were 256/64/64 Wiki and 512 oscillator sequences per length. [All scores and direct rescoring](E2.csv) are available by seed.

ASTRA-16 already measured the true residual. Here Base and Loose stop below $10^{-4}$, Strict below $10^{-6}$, on $\|r-Kx\|_F/\|r\|_F$ in both directions, replacing $K$ by $K^\top$ for the adjoint. The same rule applies during evaluation. All iterative solves exited within 64 ticks. The largest strict residual was $9.9984\times10^{-7}$. Whole-batch stopping can depend on other positions. Direct rescoring controls for this at evaluation.

For $K=aI+bJ$, $J^2=-I$, the preconditioner is $I+\gamma^*J$ with $u=1+1/[c^2(a^2+b^2)]$ and $\gamma^*=-bu/(a+\sqrt{a^2+b^2u})$. Direct uses $(aI-bJ)/(a^2+b^2)$ with the opposite sign in the adjoint. The paired arms' mean measured $b/a$ ranged from 1.624 to 1.628.

| Arm | Train ticks F / adjoint | ms/step | tok/J | Wiki 64 / 128 / 256 | Oscillator 64 / 128 / 256 |
|---|---:|---:|---:|---|---|
| H Base | 131,938 / 132,558 | 21.16 | 1,678 | 2.42912 / 2.44817 / 2.46109 | .04257 / .04858 / .29764 |
| H Adaptive Loose | 42,890 / 42,814 | 15.69 | 2,262 | 2.42519 / 2.44628 / 2.45750 | .04171 / .06188 / .45727 |
| H Adaptive Strict | 67,118 / 66,843 | 17.45 | 2,021 | 2.42604 / 2.44682 / 2.45963 | .04142 / .04612 / .33430 |
| H Direct | 0 / 0 | 9.83 | 3,424 | 2.42432 / 2.44581 / 2.45833 | .04125 / .05540 / .40723 |
| Coupled Base | 104,450 / 105,839 | 25.33 | 1,200 | 2.42821 / 2.44481 / 2.45991 | .05634 / .10463 / .44067 |
| Coupled Adaptive | 121,293 / 119,551 | 27.48 | 1,072 | 2.43156 / 2.44677 / 2.46178 | .04610 / .06281 / .36716 |

Ticks are sums over seeds. The table below shows ratios for Strict/Base and maximum absolute NLL differences versus each operator's own Base across both tasks and all lengths.

| Seed | Strict ticks / time / tok/J | Loose Δ | Strict Δ | Direct Δ | Coupled Δ |
|---:|---|---:|---:|---:|---:|
| 18013 | .507 / .841 / 1.136 | .21472 | .03070 | .01360 | .01352 |
| 18041 | .505 / .798 / 1.261 | .08524 | .07363 | .08907 | .01473 |
| 18077 | .507 / .835 / 1.219 | .17894 | .00649 | .22608 | .23182 |

**Diagnosis.** Strict cut ticks about 49%. Only 18041 passed both the ≤.80 time and ≥1.20 efficiency ratios. Strict's largest misses were oscillator 256, 256 and 128 respectively. Wiki 64 also moved −.00554 on 18041. Tightening helped on each seed. Direct inversion of the *same frozen trained states* changed any paired arm's reported mean NLL by at most .000089, and Strict by at most .00000021. The larger discrepancies therefore arose along different training trajectories. These data do not identify a unique optimizer mechanism. Direct beat Strict by 39.6–48.7% in time and 63.6–77.4% in tok/J, but independently trained Direct also missed .005 versus Base.

**Coupled boundary.** A symmetric-in-time neighbor dependency would expose future tokens. The grounded skew $(S_1-S_1^\top)/2$ instead acts across 128 hidden channels per token. A phase-adjusted sine transform diagonalizes it with eigenvalues $-i\cos(k\pi/129)$. We charged both dense basis transforms, applied the formula per signed mode, and checked exit residuals in physical coordinates. Adaptive used 14.1–14.8% more ticks and 10.1–11.5% fewer tok/J. This comparison changes tolerance as well as preconditioning. A supplementary [CPU fixed-RHS check](modal_check.py) at $a=1,b=1.63$ took 17/26 Base and 12/18 adaptive ticks at $10^{-4}/10^{-6}$. Equal-tolerance modal improvement can coexist with a loss at the registered unequal tolerances. The coupled problem also admits a tridiagonal solve. No irreducibility claim follows.

## E3 · Live LFM3 and host routing

[Live loader](live.py) streamed all 286 BF16 tensors of `LiquidAI/LFM3-1.7B` from local snapshot `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. There were 1,728,801,536 parameters with tied embeddings. Native Transformers 5.24.0 used SDPA, the checkpoint's zero-tail partial RoPE and the native gate projection name. The optional optimized causal convolution was unavailable, so the model used its PyTorch reference path. Both text arms used the same resident backbone.

### 3a · Text preservation

| Corpus | BF16 logits checked | Mismatches | Base ms/batch | Routed ms/batch | Overhead |
|---|---:|---:|---:|---:|---:|
| WikiText-2 | 71,680,000 | 0 | 22.118 | 22.128 | +.045% |
| MBPP code | 105,984,000 | 0 | 24.835 | 24.744 | −.367% |

The first 32 archived test windows per corpus were batched by four. Separate paired calls compared every BF16 bit including padding, with finiteness checks and full output hashes. Timing used 16 alternating AB/BA pairs per corpus and 48 forwards per block after warmup. Resident token IDs exclude common encoding. The wrapper checks original host bytes before model dispatch. Total time was 36.0595 s standalone and 35.9972 s routed. The small negative overhead is compatible with timing noise.

### 3b · Structured reasoning

| System | Correct | Flips | Both contrast answers correct | ms/query | GPU J/query | Queries/GPU Wh |
|---|---:|---:|---:|---:|---:|---:|
| LFM3, greedy two-shot | 275/1,120 (24.55%) | 53/840 (6.31%) | 2/560 | 152.594 | 12.13983 | 296.5 |
| LFM3 + HoloGraph-Router | 1,120/1,120 (100%) | 0/840 | 560/560 | .07221 | .002135 | 1,686,433 |

The [router](router.py) intercepts only a complete, bounded, typed record starting at byte zero. The CPU solves and certifies typed inputs before any model read. [Independent replay](certificates.py) verified **1,120/1,120 witnesses** by path or closed cut, Bellman–Ford distances and potentials, cycle or topological order, and separate image tracing through $S_4$. Base prompts requested answers alone, so base witness verification is inapplicable.

| Class | Base correct at depths 4 / 8 / 16 / 32 / 64, each out of 56 | Base invalid | Routed verified |
|---|---|---:|---:|
| Reachability | 28 / 28 / 27 / 28 / 27 | 3 | 280/280 |
| Weighted distance | 0 / 0 / 0 / 0 / 0 | 234 | 280/280 |
| Directed cycle | 28 / 28 / 28 / 25 / 28 | 7 | 280/280 |
| $S_4$ composition | 0 / 0 / 0 / 0 / 0 | 280 | 280/280 |

[Fixtures](fixtures.py) contain 140 contrast pairs, 280 distinct instances and four renderings each. Degree-preserving rewiring kept the weight multiset. Adjacent word swaps changed the product. Canonical, shuffled, relabeled and interleaved base scores were 70, 70, 69 and 66 out of 280. Flips compare canonical with each alternative. Permutation and relabeling alone produced 35/560 base flips and zero routed flips. See [class and depth scores](E3.csv).

**Interpretation.** The same records went to a two-example chat prompt with thinking disabled, batch-one greedy cached decoding, and a 12-token, newline or EOS stop. Exact parsing rejected 524 answers, including every $S_4$ output. Invalid predictions share one null symbol for flips. Among 422 pairs with two parsed predictions, 13 flipped. This result is specific to that answer budget and grammar. The accuracy lift reflects deterministic host execution and the base model's format failures. It says little about longer deliberation or general prose reasoning.

**Energy scope.** The measured ratio was **5,686.95×** in GPU-board joules per query. Base included prompt encoding, generation and parsing. The routed interval included parsing, solving and certificate checks, with seven full suite repetitions and a resident idle GPU after a two-second settling period. Its 29 readings span .566 s. This large ratio excludes CPU electricity, other system power and wall losses. It cannot establish a whole-system energy ratio.

### 3c · Fuzzing

[All 512 payloads](E3.json) were distinct. Sixteen families covered truncated records, negative/zero/high IDs, bad weights, $10^9$ nodes, embedded prose/comments/strings, NUL, invalid UTF-8, controls, duplicate keys, invalid words, zero edges and loops. All 448 rejected inputs reached the live model with **0/1,927,168,000** differing BF16 elements. The 96 embedded-header cases accounted for 466,944,000 of those elements. Invalid UTF-8 used replacement decoding on both paths. All 64 valid empty/loop cases emitted valid witnesses. No unhandled exception or invalid witness occurred.

## Measurement and offline verification

A single RTX 3080 Laptop GPU ran PyTorch 2.15.0+cu132 and Triton 3.9.0, TF32 off. Both training studies used FP32, math SDPA, fused AdamW at .002, weight decay .01, global clip 1, four discarded updates, fresh initialization and rotated arm order. Wall time includes solver, backward and optimizer work. Setup, data staging and evaluation were outside training intervals.

| Metered work | Intervals | Readings | Wall s | Mean W | GPU Wh |
|---|---:|---:|---:|---:|---:|
| E1 training | 48 | 24,435 | 205.333 | 49.70 | 2.83449 |
| E1 decode | 48 | 2,462 | 19.875 | 53.44 | .29501 |
| E2 training | 18 | 21,819 | 179.628 | 62.90 | 3.13834 |
| E3 text, standalone | 32 | 4,464 | 36.059 | 79.67 | .79800 |
| E3 text, routed | 32 | 4,453 | 35.997 | 79.79 | .79782 |
| E3 queries, base | 1 | 20,864 | 170.905 | 79.56 | 3.77683 |
| E3 queries, routed | 1 | 29 | .566 | 29.56 | .00465 |

[Power ledger](POWER.csv) totals **180 intervals, 78,526 readings, 11.64514 GPU Wh**. The shortest interval was 320.64 ms and the fewest readings were 29. Synchronized endpoints and background NVML samples were integrated by trapezoids in monotonic nanoseconds and milliwatts. Hardware-averaged samples may repeat. Correctness probes, warmups, evaluation and fuzzing are excluded from metered totals.

| Guarded run | Peak host RSS GiB | Peak board GiB | Peak reserved GiB | Allocated after cleanup, bytes | Post-exit MiB |
|---|---:|---:|---:|---:|---:|
| [Numerics](NUM.1.run.json) | 1.016 | .484 | .002 | 0 | 2 |
| [E1](E1.1.run.json) | 1.708 | .755 | .209 | 0 | 2 |
| [E2](E2.1.run.json) | 1.650 | .775 | .227 | 0 | 2 |
| [E3](E3.1.run.json) | 1.899 | 3.968 | 3.445 | 0 | 2 |

[Guard](guard.sh) used `--exec --min-mem-gib 8 --require-gpu-idle --timeout-seconds 900` for every process. [Worker](worker.py) unwinds the study frame, clears exception frames on error, synchronizes, purges the CUDA cache and records allocated bytes in `finally`. Each `.post_mib` records exit time, return code and `nvidia-smi` memory. Local files only, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `WEIGHTS=0`. No network requests, Lean calls or saved model weights.

**CPU replay PASS.** [run_r4.py](run_r4.py) checks the [receipt ledger](RECEIPTS.sha256), local inputs, trial chronology, batch fingerprints, dense references, stopping records, all metered integrals, CSV fields, generated token decoding, graph proofs, adversarial dispatch and decisions. It checks stored logit hashes and mismatch counts without rerunning the GPU. [Negative controls](mutations.py) killed **304/304**, zero survivors. All three modes `-I -B`, `-I -O -B` and `-I -B -W error` produced byte-identical [stdout](r4/standard.stdout) with SHA-256 `7380156e7984247f02b605753214802b19f83349d3b8054d6753904b384b5655`.

Run `./verify.sh` in this directory for CPU parity with the local environment and cached inputs. Run `sha256sum -c SHA256SUMS` for the [artifact manifest](SHA256SUMS). The manifest excludes itself and the still-changing external session log.
