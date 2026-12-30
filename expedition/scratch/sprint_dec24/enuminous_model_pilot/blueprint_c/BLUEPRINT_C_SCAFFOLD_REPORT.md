# STATUS: READY_FOR_STAGE1_GPU

CPU-only verification is complete. The Stage-1 GPU run, hardware measurements, held-out model scores, and promotion decision are pending. The scaffold uses the pinned BF16 LiquidAI/LFM3-1.7B teacher and quantizes the FFN down projections in layers 20–23. The snapshot, four 2048×7680 projections, 16 angle coordinates, input partitions, and acceptance gates are recorded in [stage1_c.json](stage1_c.json). The license and attribution files are listed in [NOTICES.md](NOTICES.md).

## Rotation, quantization, and search

For row vectors, apply `T = blockdiag(Rθ) D blockdiag(H64/8)` on the right. Each adjacent pair uses `Rθ = [[cos θ, −sin θ], [sin θ, cos θ]]`. Pair `k` uses coordinate `k mod 4` within its layer, with angles in `{−2, −1, 0, 1, 2}π/16`. A PCG64(421) stream draws the fixed diagonal signs for successive layers. The Sylvester matrix starts at `H1 = [1]` and doubles as `[[H,H],[H,−H]]`, so `H64ᵀH64 = 64I`. The three factors are orthogonal, giving `(xT)(WT)ᵀ = xTTᵀWᵀ = xWᵀ` in exact arithmetic.

The NumPy fixture measured `‖TᵀT − I‖∞ = 3.426e−16` against the strict `1e−6` bound. The dyadic zero-angle FP32 case had zero error. Nonzero-angle FP32 measured `2.861e−6` max absolute error and `2.222e−7` normalized error from finite-precision rounding, within the preregistered `1e−5` tolerance.

For each 64-element transformed weight block, divide by `max(RMS, 1e−20)` for Gaussian16 index assignment with lower midpoint ties. Fit one FP16 scale `s = fp16(〈w,c〉/〈c,c〉)` to the selected centroids. Store the first index in the low nibble and decode with `fp16(fp32(s) × fp32(c))`. Stage 1 accumulates the linear output in FP32 and returns BF16. The fixture's transformed weight MSE was `0.0034397835843`.

Both rotated arms score the all-zero angle vector and 64 proposals on the same 256-row WikiText calibration slice `[7936,8192)`, minimizing token-weighted teacher-to-arm forward KL. RSI mutates one incumbent coordinate to a different grid value. The random arm proposes independent uniform full-grid vectors. Both accept only a KL reduction greater than `1e−12`. Unrotated LUT4 uses `T=I` and the same quantizer. Synthetic KL in nats was `0.02838468847` for RSI, `0.02971584448` for random, and `0.04289905424` for unrotated LUT4.

For any `π ∈ S₁₆`, replacing `q` by `π(q)` and storing `L′[π(i)] = L[i]` preserves every selected centroid. The fixture used `π(i)=(5i+3) mod 16`, checked all 256 packed byte values against scalar decode, and got byte-identical decoded weights and synthetic logits with `max_abs_diff = 0.0` for both. Changing a used centroid or scale changed the decoded bytes. The zero block exercised all 64 lower midpoint ties.

Each study uses 2,000 paired PCG64 row resamples, with the same draws for both controls and the zero-based sorted index 49 used as the lower bound. The positive GSM8K fixture gave lower bounds of `0.00103125` versus random and `0.00139375` versus unrotated. Across the 8,192 selected WikiText-2 train windows and the A, B, and C partitions on GSM8K, ARC-C, and C4 en, the raw 64-byte fragment intersection was empty for every pair of partitions. Each C study contains 96 locked rows. The Post156 fixtures also exercised alias, unresolved-premise, duplicate-vote, zero-gain, negative-veto, and NLL-regression cases. [Dry-run receipt](checks/normal.json), [Zoo fixture receipt](checks/zoo_normal.json).

## Offline folding and runtime overhead

The runner precomputes and packs `WT` offline for the selected angles. It decodes each active arm's LUT4 tensors once into an FP32 compute cache. A dense offline fold is mathematically available after decode. If `Q` is the decoded rotated matrix, set `W_fold = Q Tᵀ` and use `x W_foldᵀ` to obtain the same linear map as `(xT)Qᵀ` before rounding. A dense fold drops the packed compute representation. Quantizing the folded matrix again would add another quantization error.

The selected LFM3 down projections read the output of `SiLU(w1(h)) ⊙ w3(h)`. The Givens and Hadamard mixing cannot generally be absorbed into those upstream linear matrices across the elementwise nonlinearity and product. The Stage-1 math gate measures the dense inverse-fold error and tests a SwiGLU noncommutation example. The preregistered packed-weight path therefore applies the activation-side transform online for the four projections. Its FP32 work includes the Givens operations, fixed signs, six Hadamard butterfly stages, and normalization.

Stage 1 interleaves all arms for synchronized batch-1, length-128 forwards and cached one-token decode steps, using 10 warmups and 30 samples per arm per mode. Both rotated arms must reach at least 95% of unrotated median forward throughput. Cached decode overhead is reported as the rotated-to-unrotated median latency ratio.

## RTX 3080 Laptop GPU budget

The expected device is an 8 GiB RTX 3080 Laptop GPU. The entry point requires exactly one visible CUDA device with at least 7 GiB of total memory. It prints the actual device name and records it in the freeze and decision receipts. The measured peak PyTorch reserved memory across Stage 1 and its GPU study subprocesses must be at most 6.5 GiB.

The pinned BF16 checkpoint is approximately 3.22 GiB on disk. Each arm's four FP32 expanded matrices occupy 0.2344 GiB, so holding all three while timing takes about 0.70 GiB. The three packed code and scale sets add about 0.093 GiB. That gives an approximate 4.01 GiB subtotal and about 2.49 GiB within the gate for transient packing buffers, logits, activations, KV caches, and allocator reservations. These figures are budget estimates. The 6.5 GiB gate is checked against the actual run.

The elapsed gate is strictly under 2,100 seconds (35 minutes), including input checks, loading, packing and search, timing, and three held-out subprocesses. Search alone runs 130 calibration sweeps × 64 batches = 8,320 arm forwards at batch size 4. If the entire budget went to search, it would allow about 252 ms per batch. The baseline, teacher reference pass, timing, and held-out work reduce the available search time.

Promotion also requires a macro worst-control KL gain of at least `0.0002`, positive per-study gains and bootstrap lower bounds against both controls, and nonnegative NLL gains. The real Post156 and lineage gates require TURTLE score at least `0.18`, at least three positive groups, zero vetoes, `supported`, and `accepted` lineage. Finite state, zero overlap, orthogonality, FP32 identity, foldability, and bitwise S₁₆ cold-reload checks also gate the decision.

## R4 CPU verification

All Python runs used `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`. An additional guarded run of each entry point rejected any Torch import and reproduced the same receipt. The numerical dry-run uses NumPy, with PyArrow for read-only parquet inputs. All six processes completed within 10 seconds and below 500 MiB peak RSS.

| Mode | Dry-run wall time | Dry-run peak RSS | Zoo wall time | Zoo peak RSS |
|---|---:|---:|---:|---:|
| `-I -B` | 0.531740 s | 427,916 KiB | 0.565976 s | 424,652 KiB |
| `-I -O -B` | 1.085146 s | 439,792 KiB | 1.147082 s | 446,848 KiB |
| `-I -B -W error` | 0.529908 s | 434,132 KiB | 0.593395 s | 432,956 KiB |

- Dry-run receipts were byte-identical in all three modes with SHA-256 `0f609cad9874f4da3615397d2a7e3027462669d7ff2d317afb6e05c840693d4e`.
- Zoo fixture receipts were byte-identical PASS in all three modes with SHA-256 `30837bef411be4a80b07ad304294fbf7fcb6ebdd525f3d0ae3ee8f076c6c58a8`.
- AST inspection found zero `assert` statements across all three Blueprint C Python files. Before and after scans found the same 1,344 pre-existing Expedition paths matching `*.pt`, `*.pth`, `*.safetensors`, or `*.bin`. Both sorted NUL-delimited path lists had SHA-256 `474e01c58db9a1422d668f329876bee1e72bde8c15b49c222d54f248bd9af822`. Blueprint C contains zero matching paths and this work created zero weight files (`WEIGHTS=0`).

## File pins

[SHA256SUMS_C](SHA256SUMS_C) pins the frozen config, runner, runtime, Zoo replay, license notices, and check receipts. The concatenation hashes below cover raw file bytes in the stated order without separators.

- `stage1_c.json + pilot_c_stage1.py` — `df947feecc7cde321c568a0348530bf50a234a89704c557e80e7ca168007e2d4`
- `stage1_c.json + pilot_c_stage1.py + stage1_runtime.py` — `5629ae56154372f227dddb40101ee63ce659d00d9ee95c7b3133ebd1c46b6596`

## Future GPU launch

Run after Blueprint A releases the GPU. The runner requires a fresh output directory and writes Stage-1 artifacts under `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1/`.

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c &&
sha256sum -c SHA256SUMS_C &&
CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
  [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B pilot_c_stage1.py --stage1
```

## Pending audit-log append

Append the following line to `verification/AUDIT_LOG.md` when the shared log is available.

> - **LPI-420 · Blueprint C Stage 1 preregistered · READY_FOR_STAGE1_GPU.** `scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/`. Config SHA-256 `a4063807f7cb938eb8e2a23fc6bb967a18c1e950080a17aeedc3f9376b1ec396`, runner `b31507d54bfd029c0e631eb61e3f5b7d21918c41570f48e2f02dd46ef9fe7e3b`, runtime `eb9acad006d7b357cce924a76035707fd8a2ced3aa3e4854338d1ab107ed3631`, raw config + runner `df947feecc7cde321c568a0348530bf50a234a89704c557e80e7ca168007e2d4`, raw config + runner + runtime `5629ae56154372f227dddb40101ee63ce659d00d9ee95c7b3133ebd1c46b6596`. CPU-only R4 3/3 dry-run `0f609cad9874f4da3615397d2a7e3027462669d7ff2d317afb6e05c840693d4e` and Post156 fixtures 3/3 `30837bef411be4a80b07ad304294fbf7fcb6ebdd525f3d0ae3ee8f076c6c58a8`. Zero cross-partition 64-byte overlap, zero bare asserts, WEIGHTS=0 new Expedition weight files. GPU execution and empirical decision pending.
