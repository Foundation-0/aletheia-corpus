# EXP-LPI21-HONE-E8-SPHERICAL-2 | What the two inversions actually bought

**The 2 KiB shifted E8P passes the strict Gaussian shaping gate. The 1.5 bpw version buys a smaller core and lower MSE than ternary on three of four distributions, not all four. The Woodbury readout passes 3x without sacrificing any long-prefix predictions, provided the query is routed.** These are separate results; they do not make the original combined Stage-1 promotion decision a pass.

## A. Same samples, different shapes

Positive percentages here mean *less* distortion: `cut = 1 - MSE_arm/MSE_ternary`. The historical `991/1920` is a modelled cut, not a universal lower bound on what finite codebooks must achieve. The empirical comparison is exact for these samples.

| Codec | Decoder LUT | Gaussian MSE | Outlier MSE | Same outliers, H16 MSE | SmolLM2 Q-proj MSE |
|---|---:|---:|---:|---:|---:|
| Ternary | scalar | .19179031 | 1.36069517 | .71906831 | .00706393 |
| Uniform INT2 | scalar | .12009732 | 1.15737102 | .48440559 | .00624241 |
| Stage-1 rectangular E8, 16 bits | 524,288 B | .10847213 | 1.03927506 | **.44436300** | .00524470 |
| Pure E8 shells, 16 bits | 524,288 B | **.09162808** | **.72493371** | .56838008 | **.00404956** |
| Shifted E8P, 16 bits | **2,048 B** | .09201608 | .76136697 | .55535132 | .00410630 |
| Pure E8 shells, 12 bits | 32,768 B | .17734747 | 1.03699824 | .78828595 | .00634190 |
| Shifted E8P, 12 bits | **128 B** | .18213932 | 1.07136852 | .80218291 | .00627781 |

| Exact MSE ratio to ternary | Gaussian | Outlier | H16 | Trained Q-proj |
|---|---:|---:|---:|---:|
| Pure16 | 3843160401/8044268705 | 30405923573/57071691989 | 23839588501/30159910845 | 11672061502526853331/20360391291714932947 |
| E8P16 | 350857651/731297155 | 31934045141/57071691989 | 23293122533/30159910845 | 11835595965818474707/20360391291714932947 |
| Pure12 | 676226563/731297155 | 43494858533/57071691989 | 33063109333/30159910845 | 18279274673120219347/20360391291714932947 |
| E8P12 | 1527895357/1608853741 | 44936452693/57071691989 | 11215329943/10053303615 | 18094546491600802003/20360391291714932947 |

Pure16 cuts Gaussian MSE by **52.2249%**; E8P16 by **52.0226%**, versus **43.4423%** for rectangular E8. Both ratios are strictly below `929/1920 < 1/2`; only E8P16 also passes the 8 KiB decode-LUT gate in these implementations (256x smaller than Stage 1). The old table was 524,288 **bytes**, i.e. 512 KiB. The E8P16 advantage over ternary is 44.0457% on unrotated outliers and 41.8695% on the pretrained layer. Rotation changes the ordering: both 16-bit spherical shapes lose to INT2 **and** rectangular E8 on H16. Three scalar baselines, three synthetic laws: all nine fitted steps and all nine test MSE fractions match the frozen Stage-1 oracle exactly.

**What was encoded.** `shaping.py` enumerates both glue cosets using doubled coordinates of uniform parity with sum divisible by four. The numbers of points of squared norm 0, 2, 4, 6, 8, 10, 12 are exactly `1, 240, 2160, 6720, 17520, 30240, 60480`. Pure16 keeps 56,881 inner points and 8,655 boundary points; Pure12 keeps 2,401 and 1,695. Boundary selection is by minimum infinity norm, with deterministic SHA-256 tie order on antipodal pairs. Each odd-sized boundary leaves one unmatched point. A direct pure-shell decoder is a useful shape control, not an impossibility result about compact shell unranking.

The shifted coset cannot satisfy the literal requirement of equivariance to **all eight independent sign flips**: flipping only the first component of `(1/4,...,1/4)` and subtracting the shift leaves `(-1/2,0,...,0)`, which is not in E8. The [QuIP# E8P codebook](https://github.com/Cornell-RelaxML/quip-sharp/blob/1d8f873e9a2a8b86b12bb1064c312c5689b77d98/lib/codebook/latticee8_padded12.py) instead uses 227 absolute half-grid vectors through squared norm 10 plus 29 specified norm-12 vectors. Choose signs to land in `D8 + 1/2`, then add either uniform quarter shift. That is **128 parity-compatible signs x 2 shifts x 256 centroids**. The 12-bit analogue uses 16 centroids: the smallest, all eight single `3/2`s, and seven adjacent pairs of `3/2`s. Both books have exactly zero vector sum, verified membership and no duplicates. This is zero *codebook* mean, not a claim of zero reconstruction bias for every input distribution. Our word order is not QuIP# binary compatibility.

For the literal free-sign interpretation we also evaluated a separate, centrally symmetric product code: retain the lowest-norm distinct magnitudes from the shifted book, then close under all 256 signs. Only 512/65,536 (32/4,096) resulting points are in the shifted coset. Its 16-bit Gaussian cut is 45.6817%; its 12-bit Gaussian MSE is *higher* than ternary. `shaping.json` includes both controls, all fitted steps, exact MSEs, exact cuts and ratios to **both** scalar baselines.

**Measurement.** For every arm, fit on 1,024 blocks and evaluate on 10,000 other blocks; one shared scale per distribution, never fitted on test. Synthetic calibration/test are Stage 1's `samples(71511,1024)` and `samples(71512,10000)` with its full 153-point scale grid and exact `H16/4`. For real weights we read only the original BF16 bytes of `model.layers.0.self_attn.q_proj.weight` (960x960) from `HuggingFaceTB/SmolLM2-360M` revision `f8027fd0eaeea54caa13c31d31b9fdc459c38b49`. Sample contiguous eight-weight blocks without replacement, selecting test IDs from the calibration complement. The same relative grid uses a calibration-derived power-of-two reference of `1/8`. No fake Gaussian fit, extra rounding of BF16, model download, or calibration on already-ternarized Hone weights. Tensor and split hashes are in the JSON. This is one tensor, not a model-wide distortion or PPL result.

For quarter-integer codeword `b/4`, source `x/u` and positive step `s/u`, the scaled squared error is `16||x||^2 + s*(s||b||^2 - 8 x.b)`. Maximise the dot over *every* point in a shell once, then minimise across occupied norms for each step. The bounded integer dot products are exact in FP32/FP64 as selected by a checked absolute-sum bound. The norm/minimum sums have checked `int64` bounds; the final SSE uses unbounded integers and `Fraction`. There is no approximate nearest-neighbour search.

## B. Why the original readout lost, and what fixes it

Stage 1 measured logical **query-side reads of retained records**, not bytes per appended token, cache lines or DRAM traffic. With `S=4` disjoint address subspaces, `d=c=8`, FP32 element width `f=4`, and one byte per stored label, its dense `W @ lifted` reads `S*c*d*f = 1024 B`. Numerical zeros in a dense GEMV do not eliminate loads. Routed `W[d] @ q` reads `c*d*f = 256 B`. In contrast the 512 B/skill H2O buffer fits 13 records of `8*4 + 4 + 1 = 37 B`; the mass is used for eviction, **not queried**. H2O reads `13*(8*4+1) = 429 B`, fixed window `15*33 = 495 B`, full KV `(T/4)*33`. The 3x H2O threshold is thus at most **143 B/query**. Neither 1,024 nor 256 qualifies. Lower update rank alone cannot change either read equation.

| Serving representation | Bytes/query | H2O / bytes | Needle hits at 8192 / 16384, each /96 |
|---|---:|---:|---:|
| Dense FP32 (Stage 1) | 1,024 | 0.419x | 46 / 46 |
| Routed FP32 | 256 | 1.676x | 46 / 46 |
| Routed FP16 readout | 128 | **3.352x** | **46 / 46** |
| Routed INT8 readout + FP32 scale | 68 | 6.309x | 44 / 46 |
| Routed INT8 M and P, two scales | 136 | 3.154x | 2 / 3 |
| Routed rank-1 FP32 SVD, two 8-vectors | 64 | 6.703x | 1 / 1 |
| Unrouted dense INT4, shared FP32 scale | 132 | 3.250x | 43 / 44 |
| Routed online INT12 readout + FP32 scale | **100** | **4.290x** | **46 / 46** |
| H2O / window / shuffled-address control | 429 / 495 / 256 | - | 27 / 27; 0 / 0; 8 / 8 |

`traffic.py` replays the same six seeds, four skills, rank-at-most-four updates, four prefixes, projected keys and causal H2O evictions. Stage-1 dense, solo, window, H2O and shuffled needle **and** distractor counts match at every prefix. The features intentionally remain Stage-1 rectangular E8: changing the keys would not isolate traffic inversion. At both long prefixes FP16 and online INT12 preserve **all 192 individual predictions** (96 needles plus 96 distractors per prefix), not just the 46 hits. Both retain all 96 distractors, exactly `+19/96` over H2O on needles, and zero measured four-patch unload residual. The test is of disjoint, known addresses; it says nothing about routing cost when the skill is unknown, arbitrary overlapping patches, or LM recall.

FP16 serializes **the fitted readout**, not both ill-conditioned compiler factors. It can replace the compiler on freeze; retaining a separate FP16 snapshot *alongside* both full FP32 matrices would exceed the 512 B budget. The online arm avoids that substitution: its actual `bytearray(512)` contains 36 FP32 upper-triangle coefficients of symmetrised P (144 B), dense FP32 M (256 B), 64 signed 12-bit coefficients of W packed in 96 B, one 4 B scale and 12 B slack. It keeps updating from its own state, not a shadow Stage-1 compiler. The temporary solve and unpack arrays are scratch. All four persistent arenas total 2,048 B, same as H2O. A query reads only `96+4` bytes of the addressed patch. `traffic.json` records prediction hashes and changes relative to dense, including a one-prediction change for online INT12 at the shortest prefix.

This 4.29x is **not** a claim about update-plus-query traffic or wall time. Publishing the snapshot reads 400 B and writes 100 B of persistent state per skill, apart from the rank updates themselves. If charged to `n` reads per publish, that is `100 + 500/n` B/read, so at least 12 reads are needed for 3x vs 429 B on that accounting. The experiment asks just eight distinct queries per skill/prefix. H2O updates also cost traffic; neither total stream traffic nor a DRAM speedup is inferred. Fitting a rank-one readout or coarsely quantizing P and M did meet the byte bound, but destroyed the signal it was meant to preserve.

## C. What fits in the laptop

The often-quoted `22.90 MiB` payload for 1.5 bpw mixes decimal and binary units: **22,904,832 B is 21.843750 MiB**. The accounting below uses all 49 trained Hone matrices (122,159,104 weights), not a tiny proxy layer. Every row width permits two 12-bit IDs to share exactly three bytes. Serving needs the one centroid table for both GEMV and sparse gathers; the enumerated Python encoder book is not a serving LUT.

| Actual representation | Payload B | FP32 scales B | LUT B | Core + LUT MiB | Inside 24 MiB capacity? |
|---|---:|---:|---:|---:|---|
| Original packed ternary core (including row padding) | 24,499,392 | 478,976 | not counted | 23.8212 | yes, core |
| E8P12 | 22,904,832 | 478,976 | 128 | **22.3007** | yes, 1,781,888 B spare |
| E8P16 | 30,539,776 | 478,976 | 2,048 | **29.5837** | no, 5,854,976 B over |

The physical Stage-1 ternary comparator is `24,978,368 B` (1.6358 bpw with side information), not a fictitious `1.67/8` byte charge per weight. Even including its LUT, E8P12 saves 1,594,432 B against that core. Pure12 with a direct 32 KiB dictionary also fits (22.3318 MiB). E8P12 cuts MSE by **5.0321% Gaussian**, **21.2631% outlier**, **11.1287% on the real Q-proj**, but **adds 11.5587%** on H16. The lower-rate double win is real on those three distributions, not on the fourth. The whole Hone model is a different working set: add 8,421,376 embedding bytes and 239,760 auxiliary bytes and even E8P12 reaches 30.5606 MiB before activations, code or context.

**Native measurements.** Single-thread Core i9-11900H, 48 KiB L1d per core, 24 MiB shared L3, GCC 16.2.1. `core.py` verifies the original manifest and the upstream loader verifies the trained binary digest `457ae4e378a3f498f470a1fe2105ffe5817772c3c797161cfa2d29138c0b13ad`. It transcodes the projections and sparse value bank *in memory*, from the deployed ternary weights at inherited row scales; there is no dense Hone master. The decoder reads four packed groups at a time and applies sign, parity and quarter shift before the integer dot. It never expands a serving weight matrix or looks up a 65,536-entry vector table. Reconstruction of every wire word and a trained Wq GEMV agree with Python.

| Build, wire | Warm 49-matrix sweep (median of 7) | Logical payload+scale GB/s | Full-depth greedy tok/s, 16 measured tokens |
|---|---:|---:|---:|
| `-O3 -march=native` VNNI, 12 | 22.988 ms | 1.017 | 5.296 |
| `-O3 -march=native` VNNI, 16 | 16.536 ms | 1.876 | 6.569 |
| Same optimization + ASan/UBSan, 12 | 67.576 ms | .346 | 3.829 |
| Same optimization + ASan/UBSan, 16 | 67.842 ms | .457 | 4.278 |

**The L1-size LUT is not a speed win here.** The historical rectangular run was 7.407 ms/sweep and 6.776 tok/s; these are not interleaved, clock-controlled timings. The pretrained-layer MSE result also does not predict the effect of transcoding a *ternarized* source with inherited steps. Relative added weight SSE is .206110 (12) and .162744 (16), versus Stage 1's .108485. After one warm-up token the new 12-bit model generated ID 355 sixteen times; 16-bit generated `355,355,384,1,298,357,241,241,241,311,357,241,241,241,241,241`. Neither reproduces the rectangular model's repeated ID 346. Native/sanitized parity is for the **same** codec, not a promise that different weights have identical logits or useful generation.

**Residency evidence, not a residency certificate.** In the actual native sweeps we counted per-thread, user-space Linux PMU `LL / READ / ACCESS` and `MISS`. After touching a separate 64 MiB buffer the 12-bit sweep recorded 2,061 misses on 2,632 counted LLC reads; on seven immediate warm sweeps the medians were 750 misses and 2,303 reads. The 16-bit comparator gave 2,070/3,361 displaced and median 1,125/3,249 warm. Raw per-pass counts plus scheduling times are in `core.json`. These are not reads of every 64-byte line: streaming prefetch, private caches, other threads sharing L3 and Python/native bookkeeping affect them. The experiment establishes exact capacity fit for the 12-bit core and some warm reuse, **not** locked or 100% physical LLC residency during decode. No DRAM byte count was inferred from these events.

## D. Stage 2 admission

The explicitly requested *shaping* condition (`MSE ratio < 929/1920` **and** `decoder LUT <= 8192 B`) passes on E8P16. That is why there is a new spherical worker **dry run**. The old *combined* Stage-1 condition does not pass: neither a smaller LUT nor the Woodbury result makes E8P16 fit 24 MiB or beat INT2 on H16. No old gate, receipt, launcher or training script was changed. Wave 2 intentionally has **no submit option**.

`hf_stage2.py` assembles the SHA-checked original paired QAT pilot with `stage2_projection.py` in place of the rectangular projector; both arms warm-start from the same already-ternarized Hone #6 package. The new projector folds into an absolute orthant for each quarter shift and evaluates the parity-compatible representatives plus one-sign repairs. The assembled worker, SHA-256 `6d163fa414fdb8a987f8288dbb73ee3b1156b94c8a40057012d9669c9757b314`, passed all 65,536 CPU Torch round trips against the local book digest and 64 exhaustive finite nearest-neighbour probes. The same check is mandatory on a future GPU before training. The pilot retains 32 paired steps per arm, held-out WT103/FineWeb-Edu checks, checkpoint/data digest checks, telemetry, a read-only mount, one attempt, and a 45-minute service timeout.

Both actual HF CLI resolutions returned **Job not submitted**: RTX PRO 6000 guarded compute bound **$2.112167**, H200 **$3.837167**, each below $4, not a budget for purchasing both. `dry_rtx.json` and `dry_h200.json` contain the exact decimal bounds. **Spend $0; no model upload, GPU run, LM-quality result or energy claim.** A verified dry run checks service configuration, not remote kernel performance or whether both arms would finish before timeout.

## Reproduction

From this Wave-2 directory, use a Python with NumPy for the CPU experiments; the full isolated verifier also needs CPU PyTorch. The pinned model/tensor, checkpoint directory and upstream Git commit must be locally available (`SMOL_MODEL`, `HONE_STAGE_DIR`, `HONE_REPO` can override paths). `verify.py` compares against the captured JSONs without rewriting them. Native compilation uses GCC on x86 with AVX2; the primary shared library targets the build host.

```sh
export PY=[REDACTED_SECRET:unix_home_path]/Projects/hone-v3/.venv/bin/python
export CUDA_VISIBLE_DEVICES='' OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
sh native.sh
"$PY" -I -B verify.py
"$PY" -I -B gates.py
# Optional: benchmark the instrumented kernel, not just the sanitizer selftest.
LD_PRELOAD="$(gcc -print-file-name=libasan.so):$(gcc -print-file-name=libubsan.so)" \
  ASAN_OPTIONS=detect_leaks=0:halt_on_error=1 UBSAN_OPTIONS=halt_on_error=1 \
  "$PY" -I -B core.py --sanitized
# Optional: resolve the spherical GPU pilot again; never submits.
"$PY" -I -B hf_stage2.py --dry-run --flavor rtx-pro-6000
```
