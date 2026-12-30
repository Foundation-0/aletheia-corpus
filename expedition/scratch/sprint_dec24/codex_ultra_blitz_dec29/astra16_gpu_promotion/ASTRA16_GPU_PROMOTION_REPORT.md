# ASTRA-16 GPU promotion study

**Promote the typed router for the tested query grammar. Retain the dilated operator as the sequence baseline.** Critical inertia and adaptive skew preconditioning both missed their full promotion gates.

| Question | Law-4 result | Decisive evidence |
|---|---|---|
| Where does the NLL gain come from? | **Operator PASS · Inertia PARTIAL** | At 256, diffusion gained .33560 nats over BlockBase. Critical inertia added .01030 on average. |
| Does optimal skew deliver end-to-end gains? | **FALSIFIED** | All high-skew speed and energy gates passed. Test NLL drift exceeded .005. |
| Does pre-sync mixed routing work? | **PASS** | 4,608/4,608 verified answers, all text logits identical, worst pure-text overhead +2.94%. |

[Protocol](PREREGISTRATION.json) sealed at 2026-12-30 08:11:36.801 UTC, before the fault probe entered at 08:11:38.167 UTC. SHA-256 `860f36c7c41f94bae254f97582e08fcd73d7746d65be2ab0d9d02e14aee1e7d6`. Decisions use the unrounded per-seed results under the [sealed gates](law.py). Seeds 16007, 16033 and 16061 are fresh. The byte windows are the previously benchmarked ASTRA-14 splits. All six WikiText-2 and MBPP splits matched ASTRA-6 parquet hashes. The ASTRA-14 windows were checked at their original byte offsets.

## E1 · The dilated operator carries most of the NLL gain

| Arm | Wiki NLL at 64 / 128 / 256 | Forward / adjoint ticks | ms/step | Decode ms/byte | Train tok/J | Train Wh |
|---|---|---:|---:|---:|---:|---:|
| BlockBase | 2.41346 / 2.44270 / 2.45820 | 88,745 / 88,087 | 20.25 | 8.88 | 1,952 | 0.448 |
| DilatedDiff | 2.16220 / 2.14315 / 2.12260 | 110,627 / 106,641 | 50.58 | 19.11 | 714 | 1.225 |
| DilatedInertial | 2.15120 / 2.13219 / 2.11230 | 137,199 / 133,043 | 41.33 | 15.90 | 864 | 1.012 |
| DilatedUnderdamped | 2.15825 / 2.13807 / 2.11891 | 147,610 / 150,020 | 41.99 | 16.81 | 833 | 1.049 |

NLL is in nats per UTF-8 byte. Tables give seed means for losses and times, sums for training ticks and Wh, and pooled tokens divided by joules. Each length uses the same windows across arms, with 256 / 64 / 64 windows respectively. Different windows at different lengths limit within-arm length comparisons.

| Seed | Δ operator at 128 / 256 | Δ inertia at 128 / 256 | Inertia parity gain, pp | Tick change | Time change |
|---|---|---|---|---:|---:|
| 16007 | −.30315 / −.33106 | −.00804 / −.01307 | +.20 / .00 | +24.49% | −23.02% |
| 16033 | −.29466 / −.33690 | −.00113 / +.00382 | −.20 / .00 | +24.52% | −3.80% |
| 16061 | −.30086 / −.33884 | −.02368 / −.02165 | −1.17 / .00 | +24.13% | −24.10% |

Diffusion minus BlockBase averaged **−.25125 / −.29956 / −.33560**. Critical BAOAB minus diffusion averaged **−.01100 / −.01095 / −.01030**. The latter cleared .02 at both long lengths on 1/3 seeds, +5 pp terminal parity on 0/3, 15% fewer ticks on 0/3 and 15% lower time on 2/3. Seed 16061 prevents the registered all-seed predictive-match falsification. **Inertia remains PARTIAL.** BAOAB was faster on every seed despite more ticks. A midpoint tick performs several weighted shifts, so tick cost depends on the implementation.

| Terminal accuracy, % | Unmarked parity 64 / 128 / 256 | Delayed chain 64 / 128 / 256 |
|---|---|---|
| BlockBase | 50.72 / 48.31 / 48.11 | 49.15 / 48.76 / 51.37 |
| DilatedDiff | 52.28 / 52.67 / 49.67 | 50.98 / 49.22 / 50.39 |
| DilatedInertial | 51.63 / 52.28 / 49.67 | 50.98 / 48.18 / 50.52 |
| DilatedUnderdamped | 52.21 / 51.95 / 50.20 | 51.76 / 47.59 / 51.76 |

All positions received targets. Bernoulli(.1) flips drive cumulative XOR. Bernoulli(.25) flips drive eight interleaved chains $y_t=x_t\oplus y_{t-8}$ with zero history. There are 512 trials per task, seed and length. Diffusion's all-position parity accuracy declined from 70.82% to 55.43%. Terminal accuracy was near chance. None established robust long-range parity propagation.

**Matched dynamics.** Four 128-wide, four-head causal blocks use 464,130 parameters per arm. BlockBase uses $K=aI+bJ$, $J(x,y)=(-y,x)$. The three dilated arms share the parameterization $L=aI-\operatorname{diag}(b)S_d$ with grounded delays $1,2,4,8$, first-token $a=1+.05\tanh u$ and current-token $b=.19+.07\tanh v$. Weights diverge during independent training. With $c=.325$ the exact Crank–Nicolson step is

$$x^+=(I+cL)^{-1}(2x+2cr)-x.$$

Writing $I+cL=D(I-P)$ gives a nilpotent weighted shift $P$. The finite inverse uses $\prod_{2^j<T}(I+P^{2^j})D^{-1}$. BAOAB uses unit mass, $v\gets v+c(r-Lx)$, $x\gets x+cv$, $v\gets e^{-2c\eta}v$, the second drift and a fresh half kick. The drag is $2\sqrt a$ or $1.4\sqrt a$. Both converge to the same mathematical equilibrium for identical coefficients. Finite residuals and training trajectories can still differ. This follow-up changed the training budget and synthetic task from ASTRA-14.

## E2 · Optimal modal contraction

For $a,c>0$ define $q=c^2(a^2+b^2)$, $U=1+q+q\gamma^2$ and $A=a-b\gamma$. The midpoint iteration uses $B=I+\gamma J$ and $M=(I-cBK)(I+cBK)^{-1}$. Its squared modulus and derivative are

$$\rho_\gamma^2=\frac{U-2cA}{U+2cA},\qquad
\frac{d\rho_\gamma^2}{d\gamma}=\frac{4c(2q\gamma A+bU)}{(U+2cA)^2}.$$

The denominator $U+2cA=(1+cA)^2+c^2(b+a\gamma)^2$ is positive. For $A\le0$ the modulus is at least one. On $A>0$ minimizing $U/A$ gives $bq\gamma^2-2aq\gamma-b(1+q)=0$. Put $u=(1+q)/q$, $D=a^2+b^2u$. Only one root has $A_*=\sqrt D>0$.

$$\boxed{\gamma^*=\frac{a-\sqrt D}{b}=\frac{-bu}{a+\sqrt D}}$$

The rightmost expression extends smoothly to zero at $b=0$ and has sign opposite to $b$. For every real $z$, stationarity gives $U(z)A_*-A(z)U_*=qA_*(z-\gamma^*)^2$. Thus the minimum is unique. Taking $z=0$ proves $\rho_*^2<\rho_0^2$ for every nonzero skew. No fitted coefficient is needed. [Exact checks](common.py) represent $x+y\sqrt D$ with two Fractions across 144 nonzero and 16 zero-skew cases. This result optimizes a mode. It does not bound end-to-end runtime.


Each arm has 471,584 parameters and trains on WikiText-2 plus next-phase prediction of mod-32 oscillators with random initial phase and odd frequency 1 to 15. Regime L retains the original low skew. H sets $b/a=1.55+.95\tanh v$. Modal columns are means across layers and seeds on the first 64-byte Wiki test batch.

| Regime / arm | $b/a$ | $\gamma$ | $\rho$ | Train ticks | ms/step | tok/J | Wh | Wiki 256 | Oscillator 256 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| L Base | .192 | 0 | .515 | 177,929 | 23.35 | 1,794 | .487 | 2.47034 | .34496 |
| L Fixed | .192 | −2 | .517 | 184,375 | 20.81 | 1,871 | .467 | 2.46532 | .33159 |
| L Adaptive | .192 | −.897 | .473 | 159,744 | 20.72 | 1,903 | .459 | 2.46411 | .57703 |
| L WrongSign | .192 | +.897 | .623 | 290,698 | 30.84 | 1,318 | .663 | 2.47212 | .39550 |
| H Base | 1.627 | 0 | .607 | 264,135 | 26.58 | 1,485 | .588 | 2.45295 | .51474 |
| H Fixed | 1.631 | −2 | .246 | 96,946 | 17.12 | 2,378 | .367 | 2.45918 | .30908 |
| H Adaptive | 1.625 | −1.402 | .170 | 85,730 | 16.35 | 2,361 | .370 | 2.46268 | .46405 |
| H WrongSign | 1.630 | +1.401 | 1.411 | rejected | — | — | — | — | — |

**WrongSign boundary.** In H, 96.63% of sampled modes had $\rho\ge1$. Reversing the sign loses positive damping when $a-\gamma b\le0$. The preregistered diagnostic applied one raw step followed by a direct residual correction $x\gets x+K^{-1}(r-Kx)$, with the transpose analog for gradients. All 16,128 such solves are marked as rescued. The [diagnostic rows](E2.csv) describe the corrected control only. There is no converged H WrongSign speed or NLL claim.

| Seed | L time | H ticks | H time | H tok/J | H Wiki Δ at 64 / 128 / 256 | H maximum absolute drift |
|---|---:|---:|---:|---:|---|---:|
| 16007 | −1.65% | −67.71% | −38.10% | +58.75% | +.00248 / +.00280 / +.00416 | .01345 |
| 16033 | −25.29% | −67.39% | −37.35% | +55.91% | +.02088 / +.01918 / +.02491 | .32149 |
| 16061 | −1.77% | −67.53% | −39.95% | +62.26% | +.00129 / +.00225 / +.00012 | .18285 |

Adaptive cleared all six time comparisons and all three H energy comparisons. The absolute .005-nat limit included both tasks and all lengths. The largest shifts were oscillator 256, signed −.01345, −.32149 and +.18285 respectively. Even a Wiki-only gate fails seed 16033. **Adaptive promotion is FALSIFIED.** L removes the measured time regression but increases mean oscillator NLL at 256. Fixed also ran faster in L here despite using more ticks. The earlier fixed-sign timing regression did not replicate under this training mix.

## E3 · Pre-sync routing and mixed queries

The selection rule chose DilatedInertial by mean Wiki validation NLL (2.10823 vs 2.11380 underdamped and 2.11873 diffusion). Each seed retrains in memory and must match E1's weight hash, losses and tick profile. The host examines typed headers before any GPU cue read. A mixed slab shuffles 48 WikiText-2 and 48 MBPP code rows with 32 reachability, 32 shortest-distance and 32 $S_4$ queries. The layer groups rows by type and layout, sends only text through the model and scatters logits, answers, verification flags and witnesses to the original positions.

Sparse Bellman–Ford uses unit costs for reachability. Feasible distance potentials plus tight incoming edges certify shortest paths by positive-cost descent. The word executor checks a unique chain and reverses the product using inverses. CPU replay regenerates all rows, checks endpoint degrees, weights and full token histograms, and independently verifies answers and witnesses. Path pairs switch two critical edge destinations. Word pairs swap adjacent noncommuting factors. BagPool selects the closest canonical training histogram by intersection, with deterministic ties. Identical bags force equal predictions on opposite labels.

| Seed | Standalone ms/batch | Routed ms/batch | Overhead | Structured correct | Both answers correct on path pairs |
|---|---:|---:|---:|---:|---:|
| 16007 | 15.972 | 16.442 | +2.94% | 1,536/1,536 | 512/512 |
| 16033 | 15.842 | 15.440 | −2.54% | 1,536/1,536 | 512/512 |
| 16061 | 16.244 | 15.789 | −2.80% | 1,536/1,536 | 512/512 |

**PASS.** Each of S_perm, S_relabel, S_interleave and S_mixed_batch scored 1,152/1,152. BagPool got 234/1,152 (20.31%) on each, at most 50% in any cell. The 384 distinct path pairs yielded 1,536/1,536 correct two-answer contrasts over four renderings. All 768 word contrasts passed too. Mixed queries combine all three serialization changes. The suite spans depths 4, 8, 16 and 32 in constructed lane and chain families. General parsing and adversarial malformed inputs remain untested.

All 34,603,008 FP32 logit values across 960 pure and 1,152 mixed text rows matched standalone byte-for-byte using the same text subbatch order. Each seed passed the strict 5% cap over eight alternating paired blocks of 80 calls with 32 × 64 resident inputs. Host dispatch is timed, common packing is excluded. Small negative differences are compatible with timing noise. The backbone changed since ASTRA-14, so this is no direct estimate of synchronization cost alone.

## Measurement and audit

| Metered phase | Mean W | J/token | Tokens/J | Wh |
|---|---:|---:|---:|---:|
| E1 training | 56.76 | .001068 | 936.29 | 3.7331 |
| E1 decode | 42.36 | .642730 | 1.56 | .5485 |
| E2 training incl. corrected control | 51.33 | .000530 | 1,887.62 | 3.7033 |
| E2 decode incl. corrected control | 50.05 | .380197 | 2.63 | .6489 |
| E3 standalone | 70.18 | .000549 | 1,821.72 | .5996 |
| E3 routed text | 69.30 | .000538 | 1,859.74 | .5873 |
| E3 structured | 33.81 | .0000166 | 60,279.18 | .0507 |
| E3 mixed | 72.04 | .000173 | 5,764.66 | .3404 |

**Hardware scope.** One NVIDIA GeForce RTX 3080 Laptop GPU, PyTorch 2.15.0+cu132, CUDA 13.2, TF32 off. NVML board telemetry can repeat hardware-averaged values. Trapezoids include board idle draw and exclude CPU, other system power and wall losses. Metered phases consumed an estimated 10.212 Wh. Continuous E1–E3 traces including warmup, evaluation and E3 retraining integrate to 13.218 Wh. Units differ across training positions, greedy bytes, pure-text payloads and serialized graph/mixed tokens including headers and excluding padding. Graph power aggregates 36 repeats per suite. Accuracy counts one rendering per case.

Each training arm includes fresh model and optimizer setup after four discarded updates, 512 AdamW steps at .002, weight decay .01 and norm clipping at 1. Each step adds mean cross-entropies for 16 Wiki and 16 synthetic length-64 sequences. Data staging is excluded. The implicit VJP solves the transpose system. Training and four greedy 64-byte decodes use whole-batch relative Frobenius residual below 1e−4 by tick 64. Decoding recomputes prefixes. Teacher-forced evaluation fixes 32 ticks to remove future-dependent stopping, except the rejected control. The maximum state/RHS ratio was 1.348. CPU FP64 relative VJP error peaked at .000212. Dense cross-checks passed in all 24 forward and transpose configurations.

K-06 wrapped every launch. The injected cyclic traceback held a 16 MiB tensor. The fault probe and all three studies flushed stage receipts before teardown, freed all allocated CUDA bytes and returned to 2 MiB board use after process exit. Peak observed board memory was 765.19 MiB. Across 126 metered intervals, zero failed, with 67,600 samples, minimum 91 samples and shortest duration .892 s. No pretrained weights, checkpoint files, network access, Lean builds or external writes were required.

[CPU replay](R4.json) rejected 100/100 mutations (81 semantic and 19 source). The three isolated modes produced identical stdout SHA-256 `7cfe50a2f8aed0f57ba5794deaa05c1df42144a8f037f8099bb6bba7f162e29b`. Replay verifies evidence and gates without rerunning GPU training. Run `sha256sum -c SHA256SUMS` and `"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_r4.py` in this directory.

## Promotion recommendations

- **Moissanite-Labs/weft-loom** — Adopt the dilated operator benchmark and keep a matched diffusion control. Withhold any claim that inertia is necessary for the NLL improvement.
- **Moissanite-Labs/kernels** — Keep the rationalized analytic root as an experimental preconditioner. Compare against direct paired division and tighten the residual study before promoting it. Test a fused triangular scan to separate midpoint implementation cost from dynamics.
- **Moissanite-Labs/holosphere** — Promote host dispatch and certificate checks for the tested grammar. Retain mixed logit hashes, all path contrasts and the per-seed latency ceiling as regression tests. Validate malformed headers and general graph topologies before expanding support.

[Verdict](STAGE1_VERDICT.json) · [Wave](E1.csv) · [Skew](E2.csv) · [Graph](E3.csv) · [Energy](ENERGY.csv) · [Telemetry](NVML_TELEMETRY.json) · [Checksums](SHA256SUMS)
