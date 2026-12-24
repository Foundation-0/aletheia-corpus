# Hone-0 Scale-3: the lattice gain survives; the local cache claim does not

**Stage 1: FALSIFY the combined promotion claim. Stage 2: do not submit.** A 16-bit E8 block beats both scalar controls on all three input laws. That does not make the finite codec achieve the rate-distortion prediction, and a core that fits a 32 MiB capacity budget is not resident in a 24 MiB LLC. The long-context experiment also separates a retrieval win from a traffic win.

## Which engine and which prediction?

Read-only upstream audit, 2026-12-15 UTC. Public origin `https://github.com/Moissanite-Labs/hone.git`, default `main` at `14b99ef60533ead3ab5c4f231462c88742a66fbe`. The Scale-2 checkout is on `feat/hone-0-scale2-braided` at `cf694419922de13ee5b3de15b2230e5af15d3508`, **five commits behind** PR #6 at `831c08dee7f186323389fd70d6a515c87de7b116` (base `feat/hone-engine-scale1-prototype`). The runtime and remote training script use the latter pinned revision, including the SRAM decode fixes; no checkout, PR or upstream branch was changed. The live audit found 22 branches and nine open PRs: #1, #6, #11, #12, #16, #17, #18, #19, #23. There was no named Scale-3 E8 branch.

The separate C11 port (`f2eadcc626e8`, `feat/cleanroom-c11-bpe-edge-runtime`) contains the ternary SRAM kernel plus BPE runtime. The v3 checkout (`19cc8ad019ee`, `feat/hone-x-v3`) and v2 stream study (`fddb18ec71be`, local `main`) are different model families, not a substitute for the trained braided checkpoint. The W3C E8 study (`e18d6b502f7c`, local `master`) supplied the biased-byte packed-dot design; its **15-bit** shell dictionary has 31,361 entries, 1.90625 bpw on full scale groups and a separate 250,888-byte runtime LUT. We do not relabel that codec as 16-bit. The public Hone-v2 600-cell checkpoint is also a different architecture. This experiment extends the original #6 SRAM package and the `WoodburyContextCompiler` equation, not either sibling checkpoint.

`studies/triad_portfolio_fusion_s1/TriadFusionCert.lean` lines 161-178, 208-219 and companion `triad_fusion_oracle.py` distinguish three claims:

- The integer inequality `2 * (929 * v) < 1920 * v`, for positive `v`, is exact. The reference **model** multiplies the normalized-second-moment ratio `929/1080` by the entropy-rate factor `9/16`. The resulting MSE cut is `991/1920 = 51.614583...%`; a finite shaped quantizer on a particular weight distribution is not a hypothesis of that theorem.
- The certified 2-bpw **core** is `30,539,776 + 546,547 = 31,086,323 B` (29.646228 MiB), strictly below **32** MiB. The 24 MiB theorem is for **1.5** bpw. The 546,547 B inherited term includes old packing overhead, not just serialized float scales.
- The ~54.7% LM PPL-gap closure is an extrapolation in the companion oracle. We did not measure it. Recall-task perplexity below is not WikiText perplexity. This audit inspected the certificate; it was not a new Lean proof run.

## Exact geometry and distortion

`oracle.py` has two distinct decoders: unbounded Conway-Sloane via the nearest even-sum integer vector in each glue coset, and nearest point in a **bounded** E8 constellation for the 16-bit wire. Within either coset, start from the coordinatewise nearest representative. If parity is wrong, change the one feasible coordinate with least extra squared cost. Then choose the cheaper coset. At a shaping boundary the unbounded answer need not be encodable.

On 10,000 fixed-point inputs (including ties and both cosets), all **2,400,000** exact root half-space inequalities hold, including equality. The 240 distinct minimal roots comprise 112 signed coordinate pairs and 128 even-parity half-signs, each with squared norm two. The oracle also independently enumerates the finite dictionary: 65,536 distinct round trips and 64 probes against exhaustive nearest-code search. The C decoder is tested against every Python codeword; there is no shared LUT or encoder code.

Wire convention: a little-endian `uint16`; seven base-4 digits, one high bit of the last digit, and one coset bit. Parity determines the missing low bit. Each coset has **four levels per coordinate**: `{-1,0,1,2}` or `{-1.5,-0.5,0.5,1.5}`, restricted to even digit sum. This rectangular shaping is asymmetric, not an optimal 65,536-point spherical code. Row scales are not free.

Each law has 1,024 calibration blocks (seed 71511) and 10,000 disjoint test blocks (seed 71512). Each arm independently fits a scale on the same grid using calibration SSE, never test SSE. The Gaussian and 2.5%-contaminated Gaussian (outlier standard deviation 8) are rounded to units of 1/1024; the *realised samples and distortions*, not the continuous distributions, are exact. Applying orthonormal `H16/4` to pairs of outlier blocks keeps the rotated inputs rational and preserves total energy. These are layer-like synthetic outliers, not a sample of unquantized trained weights.

| Test law | E8 MSE | Ternary MSE | Uniform INT2 MSE | E8 cut vs ternary | E8 cut vs INT2 |
|---|---:|---:|---:|---:|---:|
| Gaussian | 0.108472 | 0.191790 | 0.120097 | 43.4423% | 9.6798% |
| Outlier | 1.039275 | 1.360695 | 1.157371 | 23.6218% | 10.2038% |
| Same outliers, H16 | 0.444363 | 0.719068 | 0.484406 | 38.2030% | 8.2663% |

Exact `MSE_E8/MSE_ternary`: **413604627/731297155**, **43590355573/57071691989**, **18637935061/30159910845** respectively. `oracle.json` contains every exact MSE, INT2 ratio and fitted scale. The Gaussian ratio exceeds `929/1920`; the empirical target fails on this codec. The ternary control is the three-level alphabet (five trits/byte before side information), not Shannon entropy billed as storage.

## Trained core and native decode

`cpu_decode.py` loads the SHA-checked, externally staged Scale-2 `.hsram` into the pinned `HoneCpuSramRuntime`. It transcodes every packed projection **and** the sparse value bank in small chunks; no requantized weights are written anywhere. All `3^8` source patterns have exact nearest-code assignments at their inherited row scale. Sparse row gathers, INT8 activations for dense GEMVs, and the original tied INT8 embedding/head feed an actual autoregressive decode. This is requantization **from ternary**, not recovery of lost FP32 information or evidence of LM quality.

| What is counted | Bytes | MiB |
|---|---:|---:|
| 122,159,104 core weights, exactly 2 payload bpw | 30,539,776 | 29.125000 |
| Payload + 119,744 FP32 row scales | 31,018,752 | 29.581787 |
| Same + native shared decoder LUT | 31,543,040 | 30.081787 |
| Same + separate Python sparse-gather LUT in this harness | 32,067,328 | 30.581787 |
| Whole serialized tensor data including INT8 embeddings + auxiliary data, excluding runtime LUTs | 39,679,888 | 37.841690 |

Thus **the serialized core passes the literal 29.6 MiB gate**, at 2.031367 bpw with scales. That gate covers 49 matrices, not all 130,654,692 parameters. Omitting old ternary row padding saves 67,571 B relative to the certificate's conservative estimate. **Local L3 residency fails even for payload alone** (`24 MiB = 25,165,824 B`). A 32 MiB cache has enough nominal capacity for the core and LUTs, not for the full model. No LLC residency/hit-rate measurement is inferred from capacity. Working RSS additionally includes the original package, decoder state, activations and benchmark workspace.

The Core i9-11900H executed native VNNI packed GEMVs, one thread, full refinement depth, tied-head logits and greedy feedback: **16 tokens in 2.361267 s = 6.7760 tok/s** after one untimed token. All 16 greedy outputs were ID 346. This is a timing measurement, not useful generation evidence; no causal attribution for repetition was tested. Relative weight SSE against the *already ternarized* source is 0.1084851. This is an added error, not a 10.85% improvement. The historical 35.07 tok/s ternary run used adaptive exit and different warm-up; it is not a paired speedup comparison.

The separate full 49-matrix sweep, including the normally sparse memory bank, took 7.407407 ms (median of five post-warm-up sweeps), or **4.18753 logical GB/s** for payload plus scales. End-to-end decode and a dense bank sweep have different denominators. Native `e8_gemv` never expands a dense FP weight matrix. RAPL package `energy_uj` is not readable by the run user: **`UNAVAILABLE_PACKAGE_ENERGY_UJ`, J/tok = null**. No TDP estimate was substituted. The primary decode peaked at **135,368 KiB RSS**, CPU only.

## Four patches and the eviction null

`recall.py` uses the original H8 update `P' = P - P K' (I + K P K')^-1 K P`, `M' = M + V'K`, ridge 1/4, in FP32 chunks of four. Six seeds (17,61,103,149,211,313) each have four tagged skills, four early singleton needles and four repeatedly presented distractors per skill. The query is withheld; the first 32 records contain all needles. There are 96 needle queries per prefix, paired across arms, **not** 96 independent trained models. The synthetic projection weights use the same E8 wire, not the trained language model. The ternary arm gets the same projection dimensions and scale budget: 52 B of five-trit codes padded to the same 64 B as E8; the unused bits are explicit.

Each policy gets a 2,048-byte persistent **numeric** state budget, 512 B per skill (excluding common parameters, transient arithmetic, test-stream fixtures and interpreter overhead). Woodbury uses two FP32 8x8 matrices; the sliding ring holds 15 FP32 keys + byte labels; the H2O-style ring holds 13 keys + labels + FP32 cumulative attention masses, retaining the recent half and evicting a low-mass older item. The latter two include cursor/count and slack in their 512-byte arenas. Both receive the same normalized projected keys, routing information and values as E8. Full KV is reported separately, **unmatched**. Composed queries read a sealed 8x32 matrix; additional copies made to evaluate alternative arms/snapshots are not a proposed deployment layout.

Four tagged, disjoint address patches are added, queried together, compared to each solo skill, then unloaded in reverse. This is a test of additive composition on orthogonal supports **by construction**; it does not establish that four independently learned LM adapters have orthogonal supports. The naive-sum control discards the domain separation. The scrambled negative permutes singleton query addresses only, within skill and frequency cohort, without moving the associated values; a joint key/operator basis permutation correctly leaves the prediction unchanged. These are controlled operator tests, not a claim that this low-entropy stream requires a neural memory. A key-deduplicating dictionary would be a useful stronger application-specific null.

The common probability head maps each eight-class score vector to masses `1 + max(0, round(256 * score_j))`. `recall.json` records rational true-label likelihood products `L`, not a confidence inferred from hit count: **NLL = -ln(L)/96**, **PPL = L^(-1/96)**. For every comparison `dNLL = -ln(L_E8/L_null)/96` exactly; `dPPL = L_E8^(-1/96) - L_null^(-1/96)`. The JSON stores the exact inputs to these logarithms and algebraic powers, all recall fractions, and numerical deltas. They are not rational-valued language-model losses.

| T | E8 hits /96 | Ternary | Window | H2O | Full KV | Scrambled | Naive sum | E8 NLL / PPL | E8 minus H2O NLL / PPL |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 2,048 | 48 | 46 | 0 | 27 | 75 | 9 | 15 | 1.24602 / 3.47649 | -2.73424 / -50.05449 |
| 4,096 | 47 | 46 | 0 | 26 | 71 | 8 | 15 | 1.27019 / 3.56154 | -2.76775 / -53.14782 |
| 8,192 | 46 | 45 | 0 | 27 | 63 | 8 | 15 | 1.28260 / 3.60600 | -2.75032 / -52.81940 |
| 16,384 | 46 | 45 | 0 | 27 | 56 | 8 | 15 | 1.29110 / 3.63680 | -2.74636 / -53.04549 |

At both long prefixes E8 gains exactly **19/96** recall over H2O and **1/96** over matched-allocation ternary. The latter is not a general quality win: ternary has *lower* NLL, by 0.022612 and 0.024227 nats respectively. E8 retrieves all 96 distractors at both lengths. Solo and composed E8 agree on every tested score vector to `atol=1e-6`; reverse unload returns exactly zero. The largest FP32 incremental-vs-direct FP64 coefficient error grows from 0.000171 at 2,048 to **0.013866** at 16,384. Exact unload on disjoint supports does not imply exact floating-point inversion over long streams.

| T | E8 composed query (us) | Fixed window | H2O | Full KV |
|---:|---:|---:|---:|---:|
| 2,048 | 1.017 | 6.111 | 5.892 | 8.213 |
| 4,096 | 1.017 | 6.198 | 5.915 | 9.698 |
| 8,192 | 1.065 | 6.327 | 5.972 | 12.944 |
| 16,384 | 1.061 | 6.208 | 5.918 | 18.820 |

Single-thread NumPy, readout only; median over 24 seed/skill cells, 12 calls per cell. At fixed dimensions Woodbury and **both capped eviction nulls** are O(1) per query in T. Only full KV scans O(T) retained records. Stream construction costs O(T), not O(1). The dense composed readout reads 1,024 coefficient bytes vs 495 window and 429 H2O key/label bytes. Even a routed solo read (256 B) misses the 3x target. These are logical input bytes, not DRAM counters. At 16,384 the unmatched full scan reads 135,168 B per queried skill. Under the H8 preregistration, the >5 pp degradation/unload kill does **not** fire, but the joint +5 pp/**3x** promotion gate does **not** pass. The 4-patch noninterference clause passes on this constructed operator only; this is not the H14 implicit-training experiment.

## Bounded Stage 2

`hf_stage2_hone_e8_scale3.py` is a paired LM fine-tuning pilot, not a repeat of the original multi-hour training. Both arms warm-start from the same deployed Scale-2 package, train the same 122,159,104 shadow core weights with fixed inherited row scales and an STE, and keep embeddings/auxiliary weights fixed. Each gets 32 updates of 4 x 256 tokens and eight matched held-out batches per domain. This tests recovery from an already-ternary starting point; there is no pristine dense master. The pinned upstream loader reproduces the train-only BPE and disjoint WikiText-103/FineWeb-Edu streams; both reference validation digests must match. The GPU verifies every finite word and runs independent exhaustive nearest-code probes before QAT. No local GPU was used.

The launcher resolves the **existing** Scale-2 training-job input mount read-only. It checks the two input sizes before submission; the worker checks both SHA-256s before loading. No local weights sync, new storage bucket, checkpoint publication, forwarded token, automatic retry or worker write to that mount. The image is digest pinned. A 100 Hz target NVML sampler integrates timestamped power during the paired model runs, records actual sampling rate, temperature and throttle bits, and counts processed train/eval target tokens, **not generated tokens**. No GPU energy numbers exist yet. Failure to reproduce the data, finish both arms or obtain telemetry cannot yield a pass. The final JSON is written inside the job and emitted in the logs; the launcher captures it to `stage2_metrics.json` locally. Stage-2 `PILOT_PASS` requires lower held-out NLL on **both** domains and valid telemetry; one seed is not confirmatory science.

From this experiment directory:

```sh
./launch_hf_stage2.sh --dry-run --flavor rtx-pro-6000
# Coordinator command for a future verified PASS; refused on this receipt:
./launch_hf_stage2.sh --submit --flavor rtx-pro-6000
```

The launcher rechecks the live HF tariff and enforces one attempt and a **server-side 45m timeout** plus a 2,470 s worker alarm. At $2.75/h RTX costs at most $2.0625 nominally for 45 min; at $5/h H200 costs $3.75 nominally. Admission reserves an extra billing minute and rate-display rounding and requires a strict **<$4** compute upper bound. The GPU path can still fail at runtime (dependency/data availability, queue, digest mismatch, or deadline); a CLI dry run is not a paid end-to-end validation.

Both actual `hf jobs run --dry-run` resolutions returned **Job not submitted**, with the same worker SHA-256 `72d203533d5538582bef3f44362f2af851e570a4a033fd85d83df33e3c223155`. `dry_rtx.json` / `dry_h200.json` record conservative bounds of **$2.112167 / $3.837167** (rounded here). Actual new spend: **$0**.

## Verification receipts

- C11 `-O3 -march=native`, AVX2-only and scalar builds passed. Native and sanitized tests exercised scalar, AVX2 and VNNI; the AVX-VNNI-without-AVX512 variant was compile-checked, not executed. ASan+UBSan ran with `-fno-sanitize-recover=all` and passed. Source SHA-256 `c67472b7606102163ec46be87b80f6a1d38bd6de828255045a908df970820e92`; flags and cases in `verify_native.sh` / `native_receipt.txt`.
- Python 3.12.16: **3/3 PASS** under `-I -B`, `-I -O -B`, `-I -B -W error`. The oracle, recall predictions, trained CPU tokens/accounting, gate decisions and GPU worker plan had identical semantic digests in all modes. Timings, RSS and energy observations are deliberately not bit-identity gates. `verification.json` records every digest, including `5080fa9a...` (exact oracle) and `af2720df...` (recall).
- Local measurement used `CUDA_VISIBLE_DEVICES=""`, one BLAS/OMP thread, no local PyTorch or GPU model, no new weight files. Verification enforced 850,000 KiB process address space for Python and recorded **136,144 KiB** peak self/child RSS. The Python AST scan found zero bare `assert`s. ASan used its normal virtual shadow mapping, not that Python address-space limit.
- `stage1_verdict.json` distinguishes mathematical/software checks, literal serialized size, hardware capacity, empirical distortion, H8 kill, H8 promotion and constructed patch noninterference. **FALSIFY** is a result of this tested configuration, not a refutation of E8 geometry or of the Lean integer statements. The next discriminating CPU experiment would change finite shaping while holding all three test laws and scalar calibrations fixed; do not spend on LM training on the strength of the theorem alone.

To repeat verification without changing the frozen primary JSONs, set `PY` to a NumPy-enabled Python, `HONE_REPO` to the public checkout containing the pinned commit, and `HONE_STAGE_DIR` to the original external checkpoint directory:

```sh
export CUDA_VISIBLE_DEVICES='' OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
./verify_native.sh
"$PY" -I -B verify.py "$HONE_REPO" "$HONE_STAGE_DIR"
```
