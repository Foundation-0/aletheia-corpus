# Audit Flash Verdict: GPU Strike 2 (SM 86 fast LUT-4 and TRIAD-GAUGE)

VERDICT: PASS_WITH_PR_COPY_FIXES

Audit mode: strict CPU-only. Device visibility was masked for every interpreter run,
no GPU context was created, every subprocess ran under a `timeout` cap, and no sleep
loops were used. Blinded format: no model, vendor, CLI or agent names appear in this
document; vendor-category tokens found during Gate 1 are described by category only.
Target: `scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/`, shippable tree
`deliverable/` (58 manifest files).

| Gate | Result | One-line evidence |
|---|---|---|
| 1 Hygiene, privacy, prose | PASS_WITH_FIXES | Prose gate 0/0 on both .md files; no secrets or listed internal IDs; but home paths, internal codenames and 250 blinding tokens need scrubbing |
| 2 Manifest integrity, WEIGHTS=0 | PASS | `sha256sum -c`: 58/58 OK; zero weight files; zero ELF/shared/object/cubin/pycache |
| 3 CPU-safe code, parity | PASS | 0 bare asserts in 11 .py files; verifier passes in 3 interpreter modes; C++ CPU checks pass; ordered reference bitwise match |
| 4 Results cross-check | PASS | 166/166 independent recomputations from raw CSV/JSON match every headline number |
| 5 Honesty, scope (Law 4) | PASS | All six required falsifications reported candidly; no burying or inflation found |
| 6 int-overflow hygiene | PASS_WITH_FIXES | 4 high, 6 medium, 3 low severity sites listed below with file:line |
| 7 PR target | ONE clean PR after scrubs | Kernels repo; file list and pre-push actions below |

## Gate 1: Hygiene, privacy and prose

- Prose gate (fail-closed verifier, `--dupes --strict`) run on every .md in the
  deliverable: `README.md` PASS 0 failures 0 warnings; `BENCHMARK.md` PASS 0 failures
  0 warnings. Result 0/0 as required.
- Pattern scans over all 58 manifest files: no `/home/<user>` or `/Users/<user>`
  literals; no credentials, API keys, tokens or `Co-Authored-By` lines; none of the
  listed internal campaign ID patterns (LOCAL*, EXP-Q*, LPI-*, SOP-*, CS-<digit>,
  Track S*, sprint_dec, GPU_STRIKE) appear anywhere inside `deliverable/`.
- Findings requiring scrub before any PR:
  1. `reproduce.sh:5-6`: home-directory paths (via `$HOME`) pointing into a personal
     virtualenv and a personal config/plugin directory, including internal project
     codenames and a personal guard-script name.
  2. `runtime.py:86`: an environment-variable gate named with an internal project
     codename.
  3. `weights.py:12-16`: a home-cache path (via `Path.home()`) plus model-hub
     organization names, model family names and snapshot commit hashes.
  4. Blinding tokens: 250 occurrences of vendor-category names (GPU vendor,
     compute platform, deep-learning framework, hardware model, reference-model
     family) across 25 files, concentrated in `results/tiles.csv` (132, model family
     and layer keys), `src/cuda/bench.cu` (23), `fast.py` (11), `runtime.py` (10),
     `weights.py` (9), `reproduce.sh` (8), `README.md` (5), `BENCHMARK.md` (5) and
     the seven `*_device.json` descriptors (device name field). The three matches
     inside `SHA256SUMS` are false positives from the `src/cuda/` path segment.
     Policy decision needed: scrub to generic descriptors or explicitly accept them
     as technical dependency identifiers. Any rename or edit requires regenerating
     `SHA256SUMS` and re-running the prose gate.

## Gate 2: Manifest integrity and WEIGHTS=0

- `sha256sum -c SHA256SUMS`: 58/58 files OK, zero failures.
- Weight files (`.safetensors`, `.bin`, `.pt`, `.gguf`): zero. Compiled artifacts
  (ELF magic scan of every file, `.so`, `.o`, `.cubin`, `.pyc`, `__pycache__`): zero.
- Manifest SHA-256 recomputed independently: matches the receipt value
  `1b0b84dd3d0972734db91c5c674b3a0edbc71dec554e8ea56a6c2c6a5c4d76ae`.
- WEIGHTS=0 confirmed: no checkpoint, packed payload or trained executor is present;
  `weights.py` only records read-only local cache locations.

## Gate 3: CPU-safe code and parity

- AST scan for bare `assert` across all 11 `.py` files: 0 found.
- Packaged verifier (`verify.py`) run with device visibility masked, capped at 90 s
  (actual ~1.8 s per mode), in all three required modes: `-I -B`, `-I -O -B`,
  `-I -B -W error`. All three PASS, each verifying: original 18 rows, fast 450 rows,
  triad 1400 rows, fidelity 72 rows, parity 75 rows, boundary 360 rows,
  initial/original 18 rows; independent re-integration of every board-power telemetry
  window to 1e-7 relative tolerance; codec repack identities; gain-plane equality;
  and the stopping-bound certificate on random contraction paths.
- C++ CPU checks compiled with the host compiler only (no device toolkit):
  `tests/check.cpp` passes (fixture reference-vs-fused bitwise equality plus
  shared-memory bank-conflict freedom over all 29 phases); an independent driver
  compiled against `tests/parity.cpp` reproduces the ordered CPU reference bitwise on
  128/128 outputs. Driver and binaries lived in a temp directory and were removed.

## Gate 4: Results CSV/JSON cross-check

An independent script (temp file, since removed; no inline multiline interpreters)
parsed every CSV and JSON directly. 166/166 checks pass, including:

- Speed ranges at batch 1 vs the faster FP16 call (reported ratio equals
  min(vs_matmul, vs_linear), confirmed against the raw columns): Scalar-4 hot
  2.722-3.574x and flush 2.550-3.316x; W80 hot 1.585-2.250x and flush 1.824-2.258x;
  LUT-4 hot 1.561-2.179x and flush 1.780-2.336x. Quoted B1 microsecond and GB/s
  ranges reproduce exactly for all three codecs.
- All six gate-table rows reproduce exactly (hot/flush x Scalar-4/W80/LUT-4:
  15/15/15/14/13, 14/14/14/10/10, 11/11/11/11/9, 15/15/15/14/13, 15/15/15/10/10,
  13/13/13/11/9). B* sequences 7/6/7/6/7, 6/5/5/4/5, 5/4/4/4/4 reproduce when the
  boundary batches 3, 5, 6, 7 are merged with the main sweep.
- Pointwise gate: 70/150 passed, worst pointwise 0.00308241, worst relative infinity
  1.2093351e-06, worst per-vector L2 1.04227036e-06. Parity stage: 75 rows, 0 bit
  mismatches. Original fixtures: 16/16 projections bitwise vs FP32, max FP64
  deviation 9.293758e-06, attention maxima 1.192093e-07 / 1.17258e-07.
- Fidelity means over 12 matrices per codec: Mixed-4 0.079077/0.060714, LUT-4
  0.079489/0.061075, v3 0.090408/0.070623, NF4 0.094897/0.071524, W80
  0.119825/0.095013, RTN-INT4 0.117902/0.090745 (weight error / output error), plus
  cosine means and vocabulary hit totals (1514/1516/1517/1515/1506/1510 of 1536).
- Tile means: 40-tile means match the fidelity table tile-error column for all six
  codecs; the quoted 39-tile means (0.090441 / 0.079396 / 0.079198) reproduce exactly
  when the single high-kurtosis tile (layer-15 query projection of the 1.5B reference
  model) is excluded.
- TRIAD pools: clock 0/71680 flips at 60.496% saved, l2 0/71680 at 20.939%, halt
  11472/71680 at 50.121%, residual 65992/71680 at 77.577%; per-arm answer and joint
  counts (self 10240, raw 192, fit8 310, fit16 429 with joint 46, fit32 10240,
  shared 10240, shuffle 251) all reproduce; alignment rank == anchors on every row.
- Stage table: seconds, average watts, watt-hours, peak MiB and exit MiB = 2 for all
  seven stages match the device JSONs and teardown files exactly; final allocated
  bytes 0 everywhere. Boundary stage: 360 rows over batches {3,5,6,7}.
- Prose claims spot-checked: batch-1 energy superiority holds on all 30 batch-1 rows
  (minimum energy ratio 1.1788); every batch-8 speed ratio is below 1 for all three
  codecs.

## Gate 5: Honesty and scope accounting (Law 4)

All required falsifications are reported candidly, in the receipt, in BENCHMARK.md,
or in both, with no burying or inflation detected:

1. The 70/150 dense FP32 pointwise gate falsification: stated in the receipt
   ("FALSIFIED, 70/150 passed") and in BENCHMARK.md ("failed on 80 of 150 main
   comparisons"), with the passing relative-infinity and L2 gates reported alongside.
2. The universal 1.8x B1 / 1x B4 target failure for LUT-4 and W80: stated in both
   documents, with per-shape B* tables showing exactly where the targets fail.
3. fit8 and fit16: tagged FALSIFIED with their answer/joint rates; fit32 tagged
   "PASS on accuracy, FALSIFIED at 32 combined probes".
4. Board-power telemetry disclaimer (excludes host CPU and RAM): stated in the
   receipt header, the README energy-accounting section and the BENCHMARK laptop
   board readings section.
5. Logical step savings are not wall time: stated in the receipt ("Masked steps are
   logical savings. No wall time gain inferred."), the README and BENCHMARK.md.
6. Additional caveats found and verified as present: the 35.06 W power-ramp baseline
   window, the absence of profiler attribution for the FP16 library path, "small
   energy differences warrant a repeat", and "a preserved answer can be wrong".

Every headline claim traced to raw data in Gate 4; nothing inflated.

## Gate 6: Proactive int-overflow and C++/CUDA hygiene review

Every `.cu`, `.cuh`, `.cpp`, `.hpp`, `.h` file was read line by line (13 files,
~1300 lines). The codebase is largely widened already (64-bit `size_t` index
arithmetic throughout the fast kernel and the host parsers), but the following sites
could trip the cpp/int-overflow static-analysis query or are structurally fragile.
They must be fixed before pushing.

High severity (unchecked 32-bit products/sums or 64-to-32 truncations):

| Site | Problem |
|---|---|
| `src/cuda/bench.cu:83` | `dim3 grid((rows+31)/32,batch)`: `rows+31` computed in 32-bit unsigned; overflows for rows > 2^32-32. Widen before adding. |
| `src/cuda/bench.cu:87` | `4ull*batch*(rows+cols+1)`: `rows+cols+1` computed in 32-bit unsigned before widening; unchecked dimension sum. |
| `src/cuda/projection.cuh:46` | `first=32ull*blockIdx.x`: 64-bit product truncated to 32-bit `unsigned`. |
| `src/cuda/projection.cuh:72` | `row=std::size_t(blockIdx.x)*blockDim.x+threadIdx.x`: `size_t` expression truncated to `unsigned`. |

Medium severity (value-bounded today, structurally fragile):

| Site | Problem |
|---|---|
| `sm86_spheremap_v4_fast.cu:101` | `dim3((a.k+255)/256,b)`: implicit `size_t`-to-`unsigned` narrowing in the grid dimension; guarded only by the `launch` check at line 117 (n, k <= 65536). |
| `sm86_spheremap_v4_fast.cu:102` | `unsigned grid=(a.n+3)/4`: same narrowing, same guard. |
| `src/cuda/projection.cuh:47` | `pitch=std::size_t(groups)*2*B` assigned to `unsigned pitch`: `size_t`-to-`unsigned` narrowing; also `min(32u,a.rows-first)` relies on unsigned subtraction that underflows if launch geometry ever violates first < rows (safe today because grid = ceil(rows/32)). |
| `src/cuda/attention.cuh:31` | `float(int(i)-int(j))`: unsigned-to-`int` conversion plus signed subtraction; implementation-defined for indices above INT_MAX (n = 96 today). |
| `src/cuda/bench.cu:65` | `int(us.size()*reps)`: `size_t`-to-`int` narrowing of a launch count. |
| `src/cpp/lanes.hpp:90` | `block=2ull*pairs`: 64-to-32-bit narrowing; pairs <= 6 by construction. |

Low severity (guarded, listed for completeness):

| Site | Problem |
|---|---|
| `src/cpp/projection.hpp:281` | `pack_w80(unsigned(n), ...)`: `size_t`-to-`unsigned` narrowing; guarded by the `w80_pairs` check n <= UINT32_MAX at `projection.hpp:62`. |
| `src/cpp/clock.hpp:22` | `key*state[j]` and `(U(in[6+t]) << (2*step-2))`: uint64 multiply/shift that rely on the step == 22 exit cap (line 31) and host validation (row sums == 16384, keys in {1,2}); verified bounded (about 2^58 at step 22) but would wrap silently if the cap were removed. |
| `src/cpp/clock.hpp:31` | `3*rate` and `next[w] - max(a,b)`: uint64 arithmetic safe only because w is the argmax; no underflow possible today. |

Reviewed and clean (no action needed): all kernel-body index arithmetic in
`sm86_spheremap_v4_fast.cu` lines 20-96 (64-bit throughout); the widened
`std::size_t` casts in `src/cuda/projection.cuh` fetch/base/pitch paths (lines 16-38,
48-50, 63-64, 68, 74-76); `src/cpp/attention.hpp` (all loop indices are `size_t`);
`src/cpp/projection.hpp` parse/pack paths (products widened before multiplication);
`tests/*` (widened); `Buffer` allocation and copy sizes in `src/cuda/bench.cu`
lines 26, 29, 37 (`size_t` products); `detail::record` byte reads (provably in
bounds because record width >= 10).

## Gate 7: PR target recommendation and clean file list

Recommendation: ship as ONE clean PR to the kernels repository. The package is one
coherent unit (codecs, kernels, transfer and stopping cross-reference each other, and
the manifest plus verifier cover all stages); splitting would break `SHA256SUMS` and
the packaged verifier. Do not split into a second PR.

Pre-push actions required for first-run CI and static-analysis green:

1. Scrub or exclude `reproduce.sh` (home paths, internal codenames, personal guard
   script). If kept, parameterize all paths through generic environment variables.
2. Rename the internal-codename environment variable in `runtime.py:86`.
3. Scrub `weights.py:12-16` (home-cache path, hub organization/model names, snapshot
   hashes) or reduce it to generic offline-cache relative paths.
4. Decide the blinding policy for the 250 vendor-category tokens (Gate 1, item 4).
5. Fix the four high-severity Gate 6 sites, then the medium ones; re-run the Gate 3
   CPU checks afterward.
6. Regenerate `SHA256SUMS` after any edit and re-run the prose gate on both .md files.
7. Keep `results/initial/` (the receipt references it as the pre-widening archive) or
   drop it deliberately and update the receipt text.

Clean file list (58 manifest files, all verified):

- Docs: `README.md`, `BENCHMARK.md`.
- Runner: `reproduce.sh` (after scrub), `runtime.py`, `verify.py`, `summarize.py`.
- Python stages: `fast.py`, `fidelity.py`, `triad.py`, `parity.py`, `boundary.py`,
  `sphere.py`, `spherical.py`, `weights.py`.
- Device kernel: `sm86_spheremap_v4_fast.cu`.
- C++ headers: `src/cpp/attention.hpp`, `src/cpp/clock.hpp`, `src/cpp/lanes.hpp`,
  `src/cpp/layout.hpp`, `src/cpp/projection.hpp`.
- Device sources: `src/cuda/attention.cuh`, `src/cuda/projection.cuh`,
  `src/cuda/bench.cu`.
- Tests: `tests/check.cpp`, `tests/parity.cpp`, `tests/benchmark.hpp`,
  `tests/inputs.hpp`.
- Results: 27 files under `results/` (per-stage CSV, power CSV, device JSON,
  teardown MiB, plus `tiles.csv`, `training.csv`, `alignment.csv`) and 4 files under
  `results/initial/`.
- Manifest: `SHA256SUMS` (regenerate after any scrub).

This verdict file and the companion why-peel analysis live outside `deliverable/`
and are not part of the shippable manifest.
