# VERDICT: M3_WHYPEEL_COMPLETE

SOP-25 / SOP-27 why-peel of LPI-421 M3 Stage-2 (`STOP_KILL_GATE_TRIPPED`) on Qwen2.5-1.5B-Instruct. Both surprises peeled to bedrock: Mismatch A terminates at a fundamental rate-distortion obstruction (T4); Mismatch B terminates at architecture-specific deep-block operator geometry (T3) under a heuristic threshold (T1). Recommendation: **CLOSE_M3_WITH_OBSTRUCTION_THEOREM**.

## 1. Receipts

**Checksum integrity.** `sha256sum -c SHA256SUMS` run before any analysis and again after all writes: 5/5 OK both times (`build_manifest.py`, `m3_codec_and_stats.py`, `run_m3_stage2_qwen.py`, `manifest_128_docs.json`, `PREREG_M3_STAGE2.md`). The five locked files were opened read-only; no protected file was modified. `STAGE2_M3_VERDICT.json` SHA-256 independently recomputed as `24caf46ea10321129b8bf004954bd1d174483bc0c4f31afda00272bebfa9dcbe`, matching the receipt.

**Audit script R4 3/3.** `whypeel_analysis/peel_m3_verdict.py` (pure stdlib, zero shared code with the runner and codec module, CPU-only, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`):

| Mode | Exit | Output |
|---|---|---|
| `python3 -I -B` | 0 | byte-identical |
| `python3 -I -O -B` | 0 | byte-identical |
| `python3 -I -B -W error` | 0 | byte-identical |

Zero bare `assert` statements (grep-verified; all 124 checks are explicit `check()` calls raising `SystemExit`), zero `__pycache__`, zero stderr in all three modes. **124/124 checks passed.**

The script reimplements from the preregistration text: per-arm distributions, byte budgets, the exact binomial sign test, the 10,000-resample paired bootstrap, Holm step-down, gate logic, medians, and the crossover algebra. The bootstrap index stream reproduces NumPy `default_rng(421).integers(0, 96, (10000, 96))` **bit-exactly** via a pure-Python reimplementation of SeedSequence + PCG64 (XSL-RR 128/64, advance-then-output) + the buffered-uint32 Lemire bounded-integer path, validated bit-exactly against NumPy 2.5.5 on the full 960,000-value array before use and guarded at runtime by a stream-prefix check. All five contrasts (KL ratio, bootstrap CI95, sign p, Holm p, W/L/T, NLL upper bound) reproduce the receipt within 1e-9 relative tolerance; the seven recorded failures and the `STOP_KILL_GATE_TRIPPED` verdict are reproduced exactly.

## 2. Exact data audit (all numbers recomputed from `STAGE2_M3_VERDICT.json`)

### 2.1 Per-arm KL distributions (96 held-out documents, nats/token)

| Arm | B/tok | mean KL | std | min | median | max | p05 | p95 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| teacher | 3072 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 | 0.000000 |
| proj_only | 3072 | 0.064458 | 0.024081 | 0.030885 | 0.060700 | 0.191875 | 0.038939 | 0.098561 |
| single_slot_8bit_h64_gain | 1564 | 0.064623 | 0.024529 | 0.030838 | 0.060450 | 0.193980 | 0.039422 | 0.097713 |
| h64_only | 864 | 0.085812 | 0.024037 | 0.046060 | 0.094349 | 0.133057 | 0.048744 | 0.122513 |
| mz1_h64_lut4 | 1656 | 0.134521 | 0.036260 | 0.071686 | 0.133896 | 0.278133 | 0.080391 | 0.193116 |
| markov_h64_lut4 | 1656 | 0.148218 | 0.040412 | 0.077983 | 0.151720 | 0.304424 | 0.091357 | 0.209489 |
| scalar_gain_h64_lut4 | 1656 | 0.152658 | 0.043274 | 0.081780 | 0.151445 | 0.330311 | 0.093064 | 0.219513 |
| current_ridge_64x64 | 1656 | 0.169791 | 0.051965 | 0.094179 | 0.164914 | 0.426403 | 0.106258 | 0.239682 |
| shuffled_lag_422 | 1656 | 0.212732 | 0.073607 | 0.099374 | 0.208057 | 0.588439 | 0.124628 | 0.315949 |

Per-corpus half-means match the published report table exactly for every arm (first 48 docs = prose corpus, last 48 = code corpus). All published aggregate KL/NLL/MSE values reproduce to 1e-9.

### 2.2 Distortion-rate decomposition: projection floor vs quantization excess

`excess = KL_arm - KL_proj_only` per document, then averaged; `floor = 0.064458` (pure H=64 retained-subspace truncation error, no quantization). Variance identity `Var(KL_arm) = Var(floor) + Var(excess) + 2·Cov(floor, excess)` verified per arm to <1e-12.

| Arm | B/tok | KL | floor share | excess | excess/floor | Var(KL) | Var(floor) | Var(excess) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| single_slot_8bit_h64_gain | 1564 | 0.064623 | 99.75% | 0.000165 | 0.0026 | 6.017e-04 | 5.799e-04 | 7.67e-07 |
| h64_only | 864 | 0.085812 | 75.12% | 0.021354 | 0.3313 | 5.778e-04 | 5.799e-04 | 4.97e-04 |
| mz1_h64_lut4 | 1656 | 0.134521 | 47.92% | 0.070063 | 1.0869 | 1.315e-03 | 5.799e-04 | 4.51e-04 |
| markov_h64_lut4 | 1656 | 0.148218 | 43.49% | 0.083760 | 1.2994 | 1.633e-03 | 5.799e-04 | 5.19e-04 |
| scalar_gain_h64_lut4 | 1656 | 0.152658 | 42.22% | 0.088200 | 1.3683 | 1.873e-03 | 5.799e-04 | 6.50e-04 |
| current_ridge_64x64 | 1656 | 0.169791 | 37.96% | 0.105333 | 1.6341 | 2.700e-03 | 5.799e-04 | 1.03e-03 |
| shuffled_lag_422 | 1656 | 0.212732 | 30.30% | 0.148273 | 2.3003 | 5.418e-03 | 5.799e-04 | 2.72e-03 |

Reading: at 8 bits the quantization excess is 0.000165 nats (0.26% of the floor) and 99.75% of the remaining error is subspace truncation; per-document KL variance of the 8-bit arm is 96.4% projection-floor variance. At 4 bits two-slot, the quantization excess (0.070-0.148) exceeds the floor itself. `h64_only` (full width, one 4-bit slot, 864 B/tok) beats every two-slot arm at half the bytes, and its per-doc KL is anti-correlated with the projection floor (Cov = -2.50e-04) because it drops no channels.

### 2.3 Contrasts (independently recomputed, matching the receipt)

| Control | KL ratio | CI95 | sign p | Holm p | W/L/T | NLL upper95 | Gates |
|---|---:|---|---:|---:|---|---:|---|
| current_ridge_64x64 | 0.7923 | [0.7696, 0.8137] | 1.26e-29 | 6.31e-29 | 96/0/0 | -0.0212 | all pass |
| markov_h64_lut4 | 0.9076 | [0.8957, 0.9179] | 1.22e-27 | 3.67e-27 | 95/1/0 | -0.0074 | all pass |
| scalar_gain_h64_lut4 | 0.8812 | [0.8689, 0.8913] | 1.22e-27 | 3.67e-27 | 95/1/0 | -0.0126 | all pass |
| shuffled_lag_422 | 0.6324 | [0.6127, 0.6498] | 1.26e-29 | 6.31e-29 | 96/0/0 | -0.0668 | all pass |
| single_slot_8bit_h64_gain | 2.0816 | [1.9918, 2.1717] | 1.0 | 1.0 | 0/96/0 | +0.0540 | all four fail |

Timing reproduced: medians 0.082936 s (mz1) vs 0.078538 s (markov), overhead 5.6003% (ceiling 20%). Energy counter: 402.591 J over 15,360 measured tokens. Calibration: dropped group 23 confirmed as argmin of the 24 group energies (min 3.1538); 8-bit scalar gains 1.00010-1.00049 (codec calibrated, no systematic bias); LUT4 gains 0.9876-0.9880 (mild shrinkage only); ridge CV chose the smallest lambda (0.0001) on all four blocks, i.e. the most flexible correction, and still lost.

## 3. SOP-25 Mismatch A: precision vs temporal lag (rate-distortion crossover)

**Model.** Scalar quantization with `b` bits per dimension has MSE `D(b) = c·σ²·2^(-2b)`. At equal total byte budget `B` bits per dimension:

- Single slot, all `B` bits on the current state: `D1 = c·σ²·2^(-2B)`.
- Two slots, `B/2 + B/2`, predictive: the state is only ever held at `B/2`-bit precision, and the lag slot can at best remove the predictable fraction `ρ²` of variance from what still must be quantized: `D2 ≈ c·(1-ρ²)·σ²·2^(-B)`.

**Crossover equation.** `D2 < D1 ⟺ (1-ρ²) < 2^(-B) ⟺ ρ > ρ*(B) = sqrt(1 - 2^(-B))`, equivalently `B < b*(ρ) = -log2(1-ρ²)`. Splitting `B` bits across two `B/2`-bit slots explodes the quantization floor by `2^B` (256x at B=8) unless the lag-1 innovation variance collapses by more than `2^B`.

| Total bits B | 2 | 3 | 4 | 6 | 8 | 16 |
|---|---:|---:|---:|---:|---:|---:|
| required ρ*(B) | 0.8660 | 0.9354 | 0.9682 | 0.9922 | 0.99804 | 0.99999 |

**Measured values (from the audit):**

- Effective ordered-lag correlation, isolated by the mz1-vs-markov gap at fixed 4+4 bits: `ρ²_eff = 1 - 0.070063/0.083760 = 0.1635`, so `ρ_eff = 0.4044`. The ordered lag term removes 16.4% of the quantization excess; the shuffled lag term adds 77% (excess 0.1483 vs markov 0.0838), confirming the signal is temporal order, not bytes.
- Crossover bit budget at measured correlation: `b*(0.4044) = 0.258 bits`. Two-slot predictive coding wins only below a quarter of one bit per dimension; no integer hardware width qualifies.
- Required at the actual equal-byte comparison (B=8, 1564 vs 1656 B/tok): `ρ ≥ 0.99804`, i.e. innovation variance collapse > 256x. Measured `ρ_eff = 0.40` misses by ~2.5x in correlation and by ~630x in variance terms ((1-ρ²) = 0.836 vs required < 0.0039).
- Measured floor explosion: mz1 excess / 8-bit excess = **425.4x**; markov / 8-bit = **508.6x**. Theory: `2^8 = 256x` floor, `256·(1-ρ²_eff) = 214x` with the measured correlation. The measured 425x is the same order (the LUT4 codebook is nonuniform and KL is not exactly MSE), confirming the obstruction is the bit-split itself, not an implementation defect.

**Per-layer ρ* check (evidence boundary).** The receipt records fast-memory transport ratios only for blocks 21-23; per-block cross-block lag correlation `ρ_b` is not recorded anywhere in the verdict, so a literal per-layer ρ* crossing test cannot be run from this receipt. What can be said: the global effective `ρ_eff = 0.40` is far below even the most permissive threshold `ρ*(B=2) = 0.866`, and the mz1-vs-markov gap that defines `ρ_eff` pools all four probed boundaries, so no probed block can individually exceed the pool average by enough to reach 0.866 (that would require the other blocks to contribute negative predictable variance, contradicted by mz1 beating markov on 95/96 documents). Honest classification: the per-layer check is **not directly measurable from the frozen receipt**; the global check fails by a wide margin.

## 4. SOP-25 Mismatch B: slow-bath breakdown in deep blocks 21-23

**Telemetry (recomputed; only blocks 21-23 carry ratio telemetry, blocks 0-20 and 24-27 ran uncompressed per the preregistration):**

| Block | RMS(Q[F(y+u) - F(y)]) | RMS(u) | ratio | gate (<= 0.20) |
|---|---:|---:|---:|---|
| 21 | 0.5715 | 0.6955 | 0.8216 | fail (4.11x over) |
| 22 | 0.8141 | 0.9223 | 0.8827 | fail (4.41x over) |
| 23 | 1.0395 | 1.1069 | 0.9391 | fail (4.70x over) |

The ratio climbs monotonically; RMS(u) grows 1.59x and RMS(difference) grows 1.82x from block 21 to 23. The trend points at ratio > 1 (amplification) if extended toward the unembedding.

**Operator explanation.** The preregistered criterion `RMS(Q[Fᵢ(yᵢ+uᵢ) - Fᵢ(yᵢ)])/RMS(uᵢ) <= 0.20` is a fast-bath / memory-kernel-decay condition: it assumes the discarded (fast) coordinates equilibrate quickly, so an injected lag direction is scattered into orthogonal fluctuations and its effect on the discarded output stays small. The measurements show the opposite geometry in the deep window:

1. Late transformer blocks are near-identity residual transports. The residual stream accumulates across blocks and each block adds a comparatively small update, so an injected direction passes through a deep block almost unattenuated (ratio -> 1 means 1:1 transport into the discarded coordinates, not dissipation).
2. The late residual stream is organized along a coherent, low-dimensional next-token readout direction (the tied unembedding reads out a slow macroscopic coordinate). The lag input `uᵢ = Q Fᵢ₋₁(yᵢ₋₁)` is recomputed from the previous block's discarded coordinates and aligns with this slow manifold, so its effect lands in the discarded coordinates at near-unit ratio instead of decaying.
3. There is no fluctuation-dissipation separation in this window: the "fast" orthogonal fluctuations and the "slow" readout coordinates are not scale-separated, both the lag magnitude and its transported effect grow with depth, and the memory kernel norm does not decay. A Mori-Zwanzig promotion criterion premised on an ergodic thermal bath cannot be satisfied by a coherent slow manifold.

## 5. SOP-27 recursive why-peel ladder (T1-T4 sieve)

**Mismatch A ladder (why did 4+4 two-slot lose to 8-bit single-slot at equal bytes?):**

- **Why 1.** mz1 KL 0.1345 vs single-slot 8-bit 0.0646 at 1656 vs 1564 B/tok. Because the two-slot arms hold the state at 4-bit precision while the 8-bit arm holds it at 8-bit.
- **Why 2.** Why does one bit-halving cost 425x in excess KL? Because scalar quantization MSE scales as `2^(-2b)`; halving per-slot bits multiplies the floor by `2^8 = 256`.
- **Why 3.** Why doesn't the lag slot's predictive information compensate? It removes only the predictable fraction `ρ²` of variance; measured `ρ²_eff = 0.164` (16.4% of excess removed vs Markov), a compensation factor of 0.836 against the required < 1/256.
- **Why 4 (bedrock).** The crossover `(1-ρ²) < 2^(-B)` is a **T4 fundamental rate-distortion inequality**: at equal total bits, predictive two-slot coding with per-slot precision B/2 cannot beat single-slot B-bit scalar quantization unless lag-1 innovation variance collapses by more than `2^B`. Model-independent; follows from `D ∝ σ²2^(-2b)` alone.
- **T3 check.** The specific value `ρ_eff = 0.40` is architecture-specific (a property of this model's cross-block residual dynamics), but the obstruction inequality is not.
- **T2 check (implementation artifact).** Excluded: the 8-bit arm uses the same H64 transform and codec family with fitted gains 1.0001-1.0005 (calibrated); LUT4 gains 0.988 show mild shrinkage, not a 425x effect; the shuffled control isolates order; ridge CV chose its most flexible setting and still lost.
- **T1 check (heuristic).** The `<= 0.95` KL-ratio gate is a preregistered heuristic, but the underlying 2.08x distortion gap sits far outside any heuristic boundary; the stop decision does not depend on threshold choice.

**Mismatch B ladder (why did the directional ratio climb to 0.94 instead of decaying like a bath?):**

- **Why 1.** Ratios 0.82/0.88/0.94 >> 0.20: the discarded output changes almost as much as the injected lag input.
- **Why 2.** Because deep blocks are near-identity residual transports; an injected direction persists coherently through the block.
- **Why 3.** Because the late residual stream is organized along a coherent next-token readout direction and `uᵢ` aligns with that slow manifold, so its effect lands in the discarded coordinates at ~1:1 ratio.
- **Why 4 (bedrock).** Both RMS(u) and RMS(difference) grow monotonically with depth (1.59x, 1.82x): the memory kernel does not decay, and no fluctuation-dissipation separation exists between fast orthogonal fluctuations and slow readout coordinates in this window. Classification: the non-decay is **T3 architecture-specific** operator geometry of late transformer blocks (a near-identity residual transport cannot dissipate an injected direction within one block; dissipation requires contractive mixing that late attention/MLP blocks do not provide); the general claim "residual streams near the readout are coherent slow manifolds, not ergodic baths" is the closest approach to a **T4 operator limit**. The `<= 0.20` threshold itself is **T1 heuristic** borrowed from physical bath assumptions.

## 6. Future-back inversion and Law-2b transformational steelman

**Future-back inversion.** Start from the desired future (promote ordered lag-1 MZ memory to a decode study) and ask what must be true: (a) the fast-bath criterion must hold in the compressed window (kernel decays, ratio <= 0.20); (b) two-slot must beat single-slot at equal bytes, requiring `ρ > 0.998` at B=8. Both required conditions fail by large margins (0.82-0.94 vs 0.20; 0.40 vs 0.998), so the future-back chain terminates at the obstruction, not at a fixable implementation gap. No retrodictive path from the desired future reaches the measured present.

**Strongest surviving theorem/mechanism (Law 2b steelman):**

1. **Rate-Distortion Obstruction to naive bit-splitting (T4, survives intact).** At equal total bits B per dimension, two-slot predictive coding at B/2 bits per slot cannot beat single-slot B-bit scalar quantization unless `(1-ρ²) < 2^(-B)`. Quantified crossover table in §3. This kills naive 2-slot bit-splitting for KV/state caches at moderate precision (>= 4 b/dim) as a general strategy. This is Option 1 of the brief, and it survives the peel fully.
2. **Ordered lag-1 memory carries real, order-dependent signal within a fixed low-bit budget (T3 empirical, survives).** mz1 beat all four matched 4-bit controls on 95-96/96 documents (Holm p <= 3.67e-27, -9.24% vs Markov); the shuffled control being actively harmful proves the gain is temporal order. Where it could still help: regimes where per-slot bits are already at hardware minimum (sub-4-bit/ternary, B <= 3, requiring `ρ >= 0.87-0.97`) or where slots are free in memory so the byte budget does not bind (cross-layer state transport). Measured `ρ_eff = 0.40` crosses neither, and the fast-bath violation (0.82-0.94) independently blocks MZ-style promotion in the deep window.
3. **Projection-floor dominance (Option 2 of the brief, confirmed).** Once 8-bit scalar quantization achieves 0.000165 excess KL (0.26% of the 0.0645 floor), the H=64 retained-subspace truncation is the dominant bottleneck: 99.75% of the 8-bit arm's remaining KL is projection error, and 96.4% of its per-document KL variance is floor variance. Further bit refinement has ~zero expected value; only subspace enlargement (more retained groups/channels) reduces error. The bottleneck hierarchy is: subspace truncation >> 4-bit quantization >> 8-bit quantization >> fitted corrections.

## 7. Recommendation

**CLOSE_M3_WITH_OBSTRUCTION_THEOREM.** No high-EV salvage survives the math:

- The only candidate salvage regime (sub-3-bit two-slot) requires `ρ >= 0.866-0.935` against a measured effective `ρ = 0.40`; the required correlation is more than 2x the measured value, and the deep-block kernel telemetry (ratios 0.82-0.94, monotonically climbing, both RMS quantities growing) contradicts the fast-bath precondition independently.
- The single remaining falsifiable check, if the team wants one kill-gated experiment: measure per-block cross-block lag correlation `ρ_b` directly on the frozen calibration split (cheap, calibration-only, no test-set contact), with promotion gated on **both** `ρ_b >= sqrt(1-2^(-B))` for the target byte budget B <= 3 **and** fast-bath ratio <= 0.20 at the same block. Expected value is negative: the global effective estimate (0.40) and the existing transport telemetry already contradict both gates, so this is recorded as an optional residual check, not a recommendation to spend a run.

The honest scientific outcome of M3 Stage-2 stands: ordered lag-1 memory is real signal inside a fixed 4-bit budget (it beat every matched control), but the equilibrium fast-bath hypothesis fails on deep transformer layers, and equal-byte 8-bit single-slot coding dominates because bit-splitting pays a `2^B` rate-distortion floor that lag-1 prediction at measured correlation cannot repay.

## 8. External report candidate gate

`whypeel_analysis/ML_BRIDGE_REPORT_CANDIDATE.md` (drafted for `Foundation-0/continuum#103`, `analysis/ml_bridge/REPORT_CANDIDATE.md`) passed the apros prose gate:

```
$ python3 -I -B .../verify_apros_gate.py ML_BRIDGE_REPORT_CANDIDATE.md --dupes --strict
PASS ML_BRIDGE_REPORT_CANDIDATE.md
summary: 0 failure(s), 0 warning(s)
```

**0/0 (zero failures, zero warnings)** under `--dupes --strict`. The candidate contains zero model/vendor/CLI names, zero host paths, zero internal IDs, zero em dashes, and states both what worked (ordered lag-1 memory beat all four matched 4-bit controls on 95-96/96 documents) and why the fast-bath hypothesis failed on deep layers and lost to equal-byte 8-bit single-slot coding. It is a staged draft; posting to the external tracker is a separate action requiring explicit approval.

## 9. Post-analysis integrity

`sha256sum -c SHA256SUMS` re-run after all writes: **5/5 OK**, identical to the pre-analysis run. All new files (`peel_m3_verdict.py`, `r4_a.json`, `r4_b.json`, `r4_c.json`, `ML_BRIDGE_REPORT_CANDIDATE.md`, this document) live exclusively inside `whypeel_analysis/`; no protected file was modified; zero `__pycache__`; zero GPU use; zero Lean builds.
