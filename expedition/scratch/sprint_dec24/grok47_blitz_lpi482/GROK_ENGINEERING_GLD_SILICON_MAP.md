# LPI-482 Phase-1 Discovery Map — G3 × GL(d) / RoPE-C* / Silicon

Source lock: `bench_results.json` (79,724 bytes, seed `482`, `elapsed_s = 48.48051139299059`, `cuda_available_after_mask = false`, `fp8_grid_ok = true`). No re-execution. Scores are row-softmax of `Q K^T / sqrt(d)`. Gauge law: `Q' = Q G`, `K' = K G^{-T}`. Gate in `safe_gate`: accept iff `κ_g < 0.5 κ_id` and certified softmax-L1 does not rise and pre-round score rel `< 1e-6`; else `G = I` (`regime_c_floor`). `Γ_skew = ||Q||_F ||K||_F / ||QK^T||_*`. Centering adds a per-row score shift (softmax-exact, Frobenius-visible). Router = argmax interval overlap; repair = 3-limb GEMM on masked rows (Ozaki arithmetic `k=2`, `T=3`). Dyadic-stride tomography `48 log2(N)` is absent from this JSON.

Tags: `[SURVIVED]` measured as claimed. `[FALSIFIED]` the quoted trigger or endpoint fails on this seed. `[PARTIAL/FRAGILE]` mechanism holds on a subset, or the certificate is conservative / format-fragile.

## 1. Scoreboard

### 1.1 Commutant (32 planes, 32 distinct frequencies)

| probe | value | tag |
|---|---:|---|
| `commutator_rel_sim` | `[0, 0, 0, 0]` | `[SURVIVED]` |
| `prerope_score_rel_sim` | `3.2186549228283755e-16` | `[SURVIVED]` |
| `nope_score_rel_gl` | `3.629633190692286e-14` | `[SURVIVED]` |
| `commutator_rel_gl` | `[0.3594633063586028, 1.1092582656275412, 1.340668102584022, 1.4134490126276047]` | `[SURVIVED]` obstruction |
| `prerope_score_rel_gl` | `1.0010060273477792` | `[SURVIVED]` full `GL(d)` is not a RoPE fold |

### 1.2 Where the skew sits (`κ` closed forms; achieved = product of norms after a real `G`)

| ensemble | `κ_raw` | `κ_sim` | `κ_diag` | achieved `gl` | `Γ` | tag |
|---|---:|---:|---:|---:|---:|---|
| uniform | 8.024583 | 8.018078 | 8.011286 | 7.506995 | 2.443293 | `[SURVIVED]` no headroom |
| interplane_scale | 479610.473 | 7.963771 | 7.957971 | 7.491381 | 13.614929 | `[SURVIVED]` similitude |
| intraplane_axis | 3970.550 | 3963.658 | 7.975304 | 7.487883 | 3.300206 | `[FALSIFIED]` for similitude; diag would, and diag is outside the commutant |
| channel_aligned | 62.046370 | 7.960825 | 7.954988 | 7.491721 | 6.081362 | `[SURVIVED]` similitude |
| channel_mixed | 61.954197 | 60.190949 | 57.768070 | 7.502034 | 6.145129 | `[FALSIFIED]` for every RoPE-legal group tested |

Literature constants `κ: 2.06e6 → 3.73` and `96.9% → 0.00%` are a different draw. This seed's Regime A gate is `κ_id = 1401779.9440552704 → κ_g = 5.2792981148660845` at `Γ = 26.845985280374062`. `[PARTIAL/FRAGILE]` on the quoted constants; the collapse shape holds.

### 1.3 Regime top-1 flip (quantized scores vs exact uncentered softmax)

`N=128`, `d=32`. `p` = router row fraction. `r1` = top-1 after the 3-limb repair.

| regime | gate raw → after center | arm | BF16 flip / L1 / p / r1 | FP16 flip | E4M3 flip | E5M2 flip |
|---|---|---|---|---:|---:|---:|
| A off-axis | accept `Γ=26.846` → accept `Γ=24.126` | baseline | 0.984375 / 1.94956 / 1 / 0.7890625 | 1.0 | 0.96875 | 0.9921875 |
| A | | blind GL | 0.0234375 / 5.936e-5 / 0.2578125 / 0 | 0.0 | 0.0859375 | 0.140625 |
| A | | center only | 1.0 / 1.95367 / 1 / 0.765625 | 0.9921875 | 0.9765625 | 0.984375 |
| A | | gated = center+legal G | 0.0078125 / 5.974e-5 / 0.265625 / 0 | 0.0 | 0.078125 | 0.1796875 |
| A | | Hadamard | 1.0 / 1.95401 / 1 / 0.8046875 | 0.984375 | 0.984375 | 1.0 |
| B sink | reject `Γ=21.720`, `κ=1.000497` → accept `Γ=9.119`, `κ 5.426591 → 1.155771` | baseline | 0.984375 / 0.656456 / 1 / 0.0078125 | 0.125 | 0.9765625 | 0.953125 |
| B | | blind GL | 0.9609375 / 0.519618 / 1 / 0.03125 | 0.9453125 | 0.9609375 | 0.96875 |
| B | | center only | 0.0 / 0.00142101 / 0.4375 / 0 | 0.0 | 0.2265625 | 0.03125 |
| B | | gated | 0.0 / 0.00150036 / 0.2109375 / 0 | 0.0 | 0.2734375 | 0.28125 |
| B | | Hadamard | 0.632812 / 1.22082 / 1 / 0.0078125 | 0.9609375 | 0.984375 | 1.0 |
| C indef | reject `Γ=1.939597` → reject `Γ=45.360200` (`κ` stays 1.41422) | baseline | 0.445312 / 0.99183 / 1 / 0.015625 | 0.421875 | 1.0 | 1.0 |
| C indef | | blind GL | 0.984375 / 1.88787 / 1 / 0 | 0.445312 | 1.0 | 1.0 |
| C indef | | gated (= center, `G=I`) | 0.445312 / 0.773188 / 1 / 0.0078125 | 0.445312 | 1.0 | 1.0 |
| C indef | | center+blind | 1.0 / 1.70384 / 1 / 0.0234375 | 0.421875 | 1.0 | 1.0 |
| C indef | | Hadamard | 0.578125 / 1.7034 / 1 / 0.015625 | 0.0234375 | 1.0 | 1.0 |
| C uniform | reject `Γ=2.440870`, `κ=5.621325` → reject `Γ=2.441996` | baseline | 0.015625 / 5.832e-5 / 0.25 / 0 | 0.0 | 0.0703125 | 0.1484375 |
| C uniform | | blind GL | 0.0078125 / 6.258e-5 / 0.265625 / 0 | 0.0078125 | 0.0625 | 0.125 |
| C uniform | | gated | 0.0078125 / 5.853e-5 / 0.25 / 0 | 0.0078125 | 0.0703125 | 0.140625 |

Exact softmax drift of every accepted gauge and of centering stays `≤ 3.5e-12`. Center on A moves Frobenius by `score_frob_rel = 0.08923195083956027` and still has exact softmax L1 `6.609504542526116e-13`.

Verdicts: Regime A nuclear fold `[SURVIVED]` on BF16/FP16 (FP16 hits 0; BF16 stops at `1/128`, E4M3/E5M2 stay open). Hadamard `[FALSIFIED]` as a fix for A. `Γ >> 1` as the gate `[FALSIFIED]` (B rejects at `Γ=21.72`). Blind GL on B `[FALSIFIED]` as safe (FP16 `0.125 → 0.9453125`). Key-centering is the B lever `[SURVIVED]` for BF16/FP16; E4M3 remains `[PARTIAL/FRAGILE]` (`0.2265625`). Regime C gate hold `[SURVIVED]` (no regression vs center). Regime C repair `[FALSIFIED]` (`p=1`, BF16 flip stays `0.445312`). FP16 Hadamard on C (`0.421875 → 0.0234375`) is a one-cell accident, `[PARTIAL/FRAGILE]`.

### 1.4 RoPE heads, pre-fold then post-RoPE (BF16 unless noted)

| head | legal sim BF16 flip (base → sim) | sim E4M3 flip | illegal GL BF16 flip | illegal exact softmax L1 | post-RoPE GL gate |
|---|---|---:|---:|---:|---|
| inter-plane | 0.0234375 → 0.015625; E4M3 0.7109375 → 0.0546875 | 0.0546875 | 0.9609375 | 0.028249044349101294 | accept, `Γ=3.307858561187809`, `κ 5720.480767 → 5.301104812`, post flip 0.015625, `p=0.2890625`, `r1=0` |
| intra-plane | 0.015625 → 0.0; L1 stays 0.00736352 → 0.00727147 | 0.0625 → 0.078125 | 0.984375 | 1.9716839720841404 | reject `regime_c_floor`, `Γ=2.8719308170888147`, `κ=7.912195925797642` |
| cross-plane | 0.0078125 → 0.0078125; E4M3 L1 0.144141 → 0.126275 | 0.0703125 → 0.078125 | 0.9140625 | 1.8313601523278136 | reject, `Γ=3.78584454774916`, `κ=5.829555785565662` |

Similitude score rel is `~2e-16` on all three. Illegal GL score rel is `1.190533` (inter), `0.99999995` (intra), `1.206531` (cross). The commutant crash `[SURVIVED]`. The quoted landing "6.2% remaining" `[FALSIFIED]` as a number: remaining top-1 accuracy is `0.0390625`, `0.015625`, `0.0859375`.

### 1.5 MLA, GQA, QK-Norm

MLA gate rejects: `Γ=1.128196639227498`, `κ_id=κ_g=1.45594566110103`, reason `regime_c_floor`. Cache MSE ratio is `1.0` on BF16, FP16, E4M3, E5M2 (BF16 MSE `1.2294247640414342e-05` both ways; E4M3 top-1 `0.06640625`; E5M2 top-1 `0.14713541666666666`). Free KV-cache shrink on this draw `[FALSIFIED]` because the gate returned `I`.

Separate hybrid algebra: `hybrid_kappa_raw = 482.8441595998624 → hybrid_kappa_g = 5.545410709939316`, `hybrid_prerope_score_rel = 1.274718583106798e-15`. Block law `GL(d_nope) × similitude` `[SURVIVED]` as an identity. It was not the cache experiment.

GQA BF16, 4 query heads, one shared `K` (`gqa_bf16`):

| head | baseline flip | private `G0` | shared `G` | shared score rel |
|---:|---:|---:|---:|---:|
| 0 | 1.0 | 0.0 | 0.0 | 1.2008636112399567e-10 |
| 1 | 0.9895833333333334 | 0.010416666666666666 | 0.010416666666666666 | 1.2730085547602698e-10 |
| 2 | 0.9895833333333334 | 0.0 | 0.0 | 1.2893116537255324e-10 |
| 3 | 1.0 | 0.0 | 0.0 | 1.2175215677645391e-10 |

Shared KV gauge `[SURVIVED]` (head 1 keeps `1/96`).

QK-Norm BF16, exact softmax L1 vs the post-norm reference:

| placement | exact L1 | BF16 flip | BF16 L1 |
|---|---:|---:|---:|
| baseline post-norm | 0 | 0.03125 | 0.0018511324304425437 |
| Hadamard before RMS | 2.7210764023954948e-16 | 0.020833333333333332 | 0.0017567053635469392 |
| diag before RMS | 0.007219110379967089 | 0.15625 | 0.0076803016359315275 |
| GL before RMS | 0.7204155793910716 | 0.23958333333333334 | 0.7203396474031313 |
| diag absorbed into γ after RMS | 1.2573131193590234e-16 | 0.052083333333333336 | 0.001799336521320782 |

RMS kills `GL(d)` and pre-norm diag `[SURVIVED]`. Post-norm γ-absorb is exact-safe and a small BF16 regression `[PARTIAL/FRAGILE]`.

### 1.6 Needle (`d=64`, `α=2500`, BF16). `needle_exact = false` at `N ∈ {256, 1024, 4096}` for every arm.

| N | arm | plain flip | center flip | center+router flip | needle hit (all stages) | router `p` | recall on flips | boundary rank of needle |
|---:|---|---:|---:|---:|---|---:|---:|---:|
| 256 | baseline | 0.0703125 | 0.0 | 0.0 | false | 0.75390625 | 0.0 (no flips left, mask still on) | 36 |
| 256 | sim | 0.0703125 | 0.01171875 | 0.0 | false | 0.8671875 | 1.0 | 37 |
| 256 | illegal GL | 0.98828125 | 0.98828125 | 0.99609375 | false | 1.0 | 1.0 | 118 |
| 1024 | baseline | 0.107421875 | 0.00390625 | 0.0 | false | 0.810546875 | 1.0 | 144 |
| 4096 | baseline | 0.216064453125 | 0.01025390625 | 0.0 | false | 0.846435546875 | 1.0 | 622 |
| 4096 | sim | 0.21728515625 | 0.032470703125 | 0.0 | false | 0.940185546875 | 1.0 | 620 |
| 4096 | illegal GL | 0.998779296875 | 0.998779296875 | 0.9990234375 | false | 1.0 | 1.0 | 266 |

Long-context collapse of ordinary top-1 is real (`0.216` plain at `N=4096` → `0` after center+router) `[SURVIVED]` as a precision effect. Needle retrieval recovery `[FALSIFIED]`: the planted key is never the exact argmax (`boundary_rank` 622 of 4096). Claimed router rate `~2–5%` `[FALSIFIED]`. `p*_median = 0.28125`. Measured fracs: `[0.265625, 0.2109375, 1.0, 0.25, 0.2890625, 0.2734375, 0.234375, 0.8671875, 0.9150390625, 0.940185546875]`. FP16 Regime A gated `p=0.0546875` is the only cell near that band.

### 1.7 Rank cliff, scale invariance, roofline

Rank cliff `[SURVIVED]`: `exact_imag = 1.0`, `naive_fp16 = 1.0`, `karatsuba_fp16 = 0.0`, abs err `0` vs `1`. Note in JSON: `ulp(64) = 0.0625`, `2^{-6} = 0.015625` falls inside half an ulp, so `(a+b)` rounds to 64.

`ssmax`: `flips_unscaled = flips_scaled = 0.03125`, `equal = true`. A positive row scale does not change this flip rate.

Roofline at `N=4096`, `d=128`, `B_r=64`. FA: `flops = 8589934592`, `bytes = 136314880`, AI `63.01538461538462`. Ozaki-21: `flops = 180388626432` (21×), online bytes `19922944`.

| p | 3-tier flops | flop ratio Ozaki/3-tier | SM86 BF16 speedup vs Ozaki | SM86 BF16 slowdown vs FA | SM90 FP8 speedup vs Ozaki |
|---:|---:|---:|---:|---:|---:|
| 0 | 8589934592 | 21.0 | 16.64222799035026 | 1.0153846153846153 | 2.2062578383766924 |
| 0.02 | 8933531975.68 | 20.19230769230769 | 16.63466677817836 | 1.015846153846154 | 2.205255449535994 |
| 0.05 | 9448928051.2 | 19.09090909090909 | 16.62333783372103 | 1.0165384615384616 | 2.203753572952882 |
| 0.20 | 12025908428.8 | 15.0 | 15.0 | 1.1265508178083252 | 2.1962747712347164 |
| 0.28125 | 13421772800 | 13.44 | 13.44 | 1.2573111805896489 | 2.192244909269148 |
| 1 | 25769803776 | 7.0 | 7.0 | 2.414037466732126 | 2.1572298864127655 |

`7×–20×` vs Ozaki `[SURVIVED]` as a FLOP ratio on SM86 BF16 across `p ∈ [0,1]` (time ratio equals the flop ratio once `p` pushes SM86 BF16 onto the compute roof: ridge `78.31119295015125` flop/byte). The same claim on SM90 FP8 `[FALSIFIED]` (time ratio stays `~2.16–2.21`; ridge `590.7164179104477`, so FA and the 3-tier stay bandwidth-bound while Ozaki's lighter online bytes hide part of the 21×).

## 2. Cross-check of the 3-tier commutant dichotomy

**Tier 1 — NoPE / MLA, 0-FLOP `GL(d)`, gated on `Γ_skew >> 1`.** Algebra `[SURVIVED]`: NoPE score rel `3.63e-14`; Regime A `κ` falls `1.401780e6 → 5.279` with exact softmax drift `2.53e-12` (blind) / `3.40e-12` (gated). The gate that actually fired is the κ-and-certificate predicate, not `Γ`. B has `Γ=21.72` and is rejected because `κ` is already `1.000497`. C-indef after centering has `Γ=45.36` and is still rejected (`κ` stuck at `1.414`). MLA's latent head is the same story at `Γ=1.13`. Hybrid `GL(d_nope)` balancing is real (`482.84 → 5.545`) and did not move cache MSE. GQA may share one `G` across heads. QK-Norm sits outside Tier 1: GL-before-RMS exact L1 `0.720`.

**Tier 2 — RoPE commutant `(R_{>0} × SO(2))^{d/2}`.** `[SURVIVED]` as the maximal 0-FLOP fold this bench can see. Implementation used the `R_{>0}` factor only (`SO(2)` fixed, correctly: a plane rotation does not change the per-plane Gram). Inter-plane scale is the regime it owns (`κ 479610 → 7.964`, E4M3 flip `0.711 → 0.055`). Intra-plane axis and channel-mixed skew live outside it (`κ_sim` stuck at `3963.658` and `60.191`). Full `GL(d)` folded before RoPE is an equivariance break, not a gauge. A post-RoPE `GL(d)` fit is a different object (per-position, not a weight fold). It helped only the inter ensemble, where a similitude already existed.

**Tier 3 — key-centering + Ozaki-`k=2` + certified interval guard + `48 log2(N)` tomography.** Centering `[SURVIVED]` as a softmax-exact row shift and as the Regime B quant fix. The interval guard `[SURVIVED]` as a conservative mask: on A/B BF16, `router_top1_flip = 0` while raw flips are positive; on the needle, recall on remaining flips is `1.0` at `N=1024` and `N=4096`. Ozaki-`k=2` repair `[PARTIAL/FRAGILE]`: it erases residual top-1 on A, B, and the needle center path, and it does nothing for C-indef once every row is already inside the repair (`p=1`, flip unchanged at `0.445312`). The `2–5%` fire rate `[FALSIFIED]` by `p*_median=0.28125` and by needle `p∈[0.75, 0.94]`. `48 log2(N)` dyadic tomography `[FALSIFIED]` as a delivered tier: the key does not occur in the script or the JSON, so no stride-sparse graph signal was measured. Boundary mass is reported (needle `N=4096` baseline top-4 counts `[1864, 1043, 1024, 1024]`, needle rank `622`) and is a dense certificate, not a `O(log N)` sketch.

## 3. Recursive why-peel

**W1. `Γ >> 1` and the sink still refuse the fold.**
T1. B raw: `Γ=21.720466159828256`, `κ_id=κ_g=1.0004968341585623`, reason `regime_c_floor`. Blind GL then raises FP16 flip `0.125 → 0.9453125`.
T2. `Γ` is `||Q||_F||K||_F / ||S||_*`. A rank-1 sink inflates the nuclear denominator's complement and the Frobenius numerator together; `κ_F = ||Q||_F||K||_F / ||S||_F` can already sit on its floor near 1. The 2× κ cut never triggers, so the accepted `G` is `I`. Forcing the nuclear `G` anyway redistributes a mean that BF16/FP16 were representing as one large coordinate.
T3. A sound Regime-C safeguard is the one the code ran: `κ` cut, certificate monotone, score identity. `Γ` is a skew witness, not a permit.
T4. Re-enter only to split `Γ` into a sink component (mean energy) and a traceless component. Ship the predicate already measured.

**W2. Key-centering alone detonates Regime A, and saves Regime B.**
T1. A center-only BF16 flip `1.0` with exact softmax L1 `6.61e-13` and Frobenius rel `0.08923`. B center-only BF16/FP16 flip `0.0`. After the center, B's gate opens (`κ 5.427 → 1.156`).
T2. Subtracting `k̄` subtracts `q_i · k̄` from row `i`. Softmax ignores that constant. Quantization does not: on A the off-axis factors remain, the residual coordinates sit at a worse scale, and BF16 of `K - 1 k̄^T` is a different rounding problem. On B the sink *is* the mean, so the subtraction is the whole repair.
T3. Centering is legal iff it is paired with a gauge when `κ` of the raw head is large, and it is the first move when `κ≈1` and a large mean is present.
T4. Hold the order: center, then re-gate. A center-then-GL path is what `gated` already is on A (`BF16 flip 0.0078125`).

**W3. Intraplane axis is invisible to the RoPE commutant.**
T1. `frac_interplane_scale = 0.002490227` vs `frac_intraplane_gl2 = 1.364289`. `κ_sim=3963.658` against `κ_raw=3970.550`. `κ_diag=7.975304`. Illegal pre-RoPE GL exact softmax L1 `1.971684`.
T2. Similitude scales both axes of a plane by the same `α_m`. An opposite-axis stretch (`Q` even up, `K` odd up) is invisible to `||Q^{(m)}||_F` and is moved by RoPE from position to position, so a single `G` cannot cancel it at every `t-s`. Coordinate diag would balance the static Gram and would fail the commutator test the GL probe already failed (`commutator_rel_gl` up to `1.413`).
T3. "Most real RoPE skew is inter-plane" is an ensemble statement. On this seed it is true for `interplane_scale` and `channel_aligned`, false for `intraplane_axis` and `channel_mixed`.
T4. Re-enter with a plane-wise measurement on a real checkpoint before any fold claim. Weight-foldable group stays the similitude.

**W4. The needle was never the argmax, and the certificate fires on a quarter to almost all rows.**
T1. `needle_exact=false` at every length. Rank of the needle on the boundary list: 36, 144, 622. Baseline `N=4096` plain flip `0.216064453125` → center `0.01025390625` → router `0`. Router `p=0.846435546875`. C-indef `p=1` and flip unchanged.
T2. Interval overlap uses `ε_ij = 2 u ||q_i|| ||k_j|| / sqrt(d)` with `u_bf16=0.00390625`. That bound scales with the largest key norm. Sinks and the `α=2500` skew keep many keys inside the top-1 slab, so the mask is a dense net. The 3-limb repair re-quantizes the same product; it cannot invent a margin the exact softmax does not have, which is why C-indef and the planted needle stay lost. `48 log2(N)` would be a different estimator (stride probes). It was not run, so the graph-routing bonus is unmeasured. Column counts of size `O(N)` show the certificate is not sparse.
T3. kernels#103 can treat the mask as a sink/collision flag only after the bound is tightened (per-key, not `||k||_max` in `certified_eps`) or replaced by a dyadic probe the bench does not contain. Using today's mask as a sparse router would select most rows.
T4. Re-enter the certificate, not the fold. Separately, plant a needle that wins in fp64 before quoting retrieval recovery.

**W5. QK-Norm and the SM90 FP8 roofline are different objects from the fold.**
T1. GL-before-RMS exact L1 `0.7204155793910716`. Hadamard-before-RMS exact L1 `2.72e-16`. SM90 FP8 speedup vs Ozaki at `p=0` is `2.2062578383766924` while the flop ratio is `21`.
T2. RMS projects onto the sphere, so a non-orthogonal `G` is not absorbed by the following norm; an orthogonal factor is. The roofline gap is the ridge: SM90 FP8 does `590.7` flop/byte against FA's AI of `63.0`, so extra Ozaki flops are partly free and the 3-tier's extra `K`,`V` read is not.
T3. Any QK-Norm head gets Hadamard or nothing before the norm, and only a γ-side diag after it, and that diag still cost a BF16 flip increase `0.03125 → 0.0520833`. Silicon claims have to be per-chip. SM86 BF16 at the measured `p*=0.28125` is a `13.44×` Ozaki win and a `1.257×` FA loss.
T4. Hold the kernel. The FLOP model is enough to keep Ozaki off the default path on SM86; it is not enough to claim a 7–20× wall-time win on SM90 FP8.

## 4. Phase-1 dispositions

`ESCALATE_TO_PROVER`
- Commutant identity: similitude score rel `3.2186549228283755e-16` and commutator rel `0`; full GL pre-RoPE score rel `1.0010060273477792`.
- NoPE GL score identity `3.629633190692286e-14`, and hybrid `GL(d_nope)×similitude` score rel `1.274718583106798e-15` with `κ 482.8441595998624 → 5.545410709939316`.
- Gate soundness as coded: reject ⇒ `G=I` ⇒ no softmax regression. Witnesses: C-indef, C-uniform, MLA cache ratio `1.0`, intra/cross post-RoPE.
- Key-centering is a per-row score shift (exact softmax L1 `~1e-12` beside Frobenius rel `0.08923` on A, and `1.0000015757111653` on B).
- FP16 pre-addition cliff: Karatsuba imag part `1 → 0` on `(64, 2^{-6})`.
- GQA shared-`G` score rel `~1.2e-10` with flip collapse `~1 → 0` on 3 of 4 heads.

`RE_ENTER_PORTAL_GATE`
- Replace the Tier-1 slogan `Γ_skew >> 1` with the measured predicate. B and post-center C are the counterexamples (`Γ` 21.72 and 45.36, both rejected).

`RE_ENTER_PORTAL_INTRAPLANE`
- Intra-plane and channel-mixed ensembles are outside `(R_{>0}×SO(2))^{d/2}`. A checkpoint histogram of inter- vs intra-plane energy is required before a RoPE fold is declared useful.

`RE_ENTER_PORTAL_CERTIFICATE`
- Tighten `certified_eps` (the `||k||_max` slab). `p*_median=0.28125`, needle `p` up to `0.940185546875`, C-indef `p=1` with flip `0.445312` unchanged. Add the missing `48 log2(N)` probe as a separate experiment. Re-plant the needle so `needle_exact` can be true.

`RE_ENTER_PORTAL_QKNORM`
- GL-before-RMS and diag-before-RMS change the exact softmax. Orthogonal-before-RMS does not.

`HOLD_NO_PR`
- No CUDA/Triton prototype and no kernels PR from this map. The 2–5% repair fraction is not the measured operating point, the needle is not retrieved, MLA cache MSE did not move, Ozaki-`k=2` does not repair Regime C, and the SM90 FP8 time ratio is about `2.2×` at every tabulated `p`. SM86 BF16 math (`13.44×` at `p*=0.28125`, `7×` at `p=1`) can sit in the prover packet as a roofline identity, not as a kernel to land.

## 5. What this seed actually licenses

Ship-shaped facts are algebraic: the commutant, the identity-on-reject gate, the row-shift of centering, the shared GQA gauge, the FP16 pre-addition cliff. The engineering win that is numerically real is narrow: NoPE Regime A nuclear fold, RoPE inter-plane similitude, and key-centering on sinks, all judged by BF16/FP16 top-1, with a 3-limb repair that cleans residuals only when the exact margin already exists. Everything about a 0-FLOP universal stack, a 2–5% router, dyadic tomography, free MLA-cache bits, and a 7–20× Hopper-FP8 win waits on another portal.
