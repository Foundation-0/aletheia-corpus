# RTX 3080 replay of Moissanite-Labs/kernels#64

**Passed on 27 December 2026.** Both kernels matched all 245,936 FP32 words bit for bit against both exact oracles and both complete M1 Max recordings. Three builds and three fresh processes per build gave 18 identical output streams. The remaining two M1 Max paths store 1,200 raw words each and only digests and counts for the panels. All available comparisons passed.

[Staged reply](COMMENT_KERNELS64_RTX3080.md) · [Measurements](metrics.json) · [Output words](output_words.json) · [Reproduction appendix](REPLAY_METHOD.md) · [Validation](validation.txt)

## Revision and coverage

| Item | Value |
|---|---|
| [PR 64](https://github.com/Moissanite-Labs/kernels/pull/64) | `pull/64/head:pr-64` |
| Head | `9069d29637770f472ac5eb86444209176ffd596b` |
| Parent and fetched main | `869165e3929d94d318874d14a32ada1147cf18b0` |
| Study root | `studies/rne-free-alphabet-classification/` |
| SHA-256 of `SHA256SUMS` | `babd00dff4f94258defaff520c314762c3a06e4d1ee8794d75d78eae581b3741` |
| SHA-256 of `hardware/serial.cu` | `fe819bd55482f1f082c4caca1deb852b25e2c388eeb87af280e87435986e54b8` |
| SHA-256 of `data/k2_m1max_fp32_witness.json` | `e5248b864745d560890dc554b9e3a1d76d968e8fec7b22046510d4839298e900` |

[All 59 added files](files.json) matched the local PR snapshot by path and line count. The [diff](checkout.txt) added 29,321 lines. All [58 manifest entries](manifest.txt) passed before and after the run. The checkout stayed clean. The inventory includes the manifest itself, both documents, eight data files, three hardware sources, 30 Lean files, `r4.sh`, both Python programs and 12 harness files.

The hardware sources are `hardware/serial.cu`, `hardware/serial.metal` and `hardware/k2_m1max_runner.mm`. The only CUDA file defines `serial32_add` and `serial32_fma`. It supplies no host launcher. A separate local launcher compiled alongside the original source. The [PR verifier](pr_verifier.json) passed in read-only mode. This replay inspected the Lean files and `r4.sh` without rebuilding Lean or running the full proof pipeline. The M1 Max evidence comes from the pinned JSON.

## Hardware and build

The [preflight log](preflight.txt) records an NVIDIA GeForce RTX 3080 Laptop GPU with 8,192 MiB, compute capability 8.6, driver `615.78.08` and CUDA UMD `13.4`. The runtime reported driver API and runtime `13040`, binary version `86` and warp size 32. The compiler was `nvcc` release 13.4, `V13.4.92`, build `cuda_13.4.r13.4/compiler.38855100_0`. The host reported GCC 16.2.1 20260810 and Python 3.14.8.

| Build | Exact flags |
|---|---|
| `pr`, as written in the source | `-O2 -ftz=false -fmad=false -prec-div=true --gpu-architecture sm_86` |
| `on`, contraction enabled | `-O2 -ftz=false --fmad=true -prec-div=true -arch=sm_86` |
| `default`, default math options | `-O2 -arch=sm_86` |

All three [builds](build.txt) succeeded. The [instruction counts](instructions.json) show 32 shuffles and 32 `FADD` instructions for addition, or 32 shuffles and 32 `FFMA` instructions with multiplier one for explicit `__fmaf_rn`. No `FMUL` occurred. The disassembly matched across builds after excluding assembler option metadata. Disabling implicit contraction retained the explicit FMA. The integer terms are exactly representable and multiplying by one is exact. There is no intermediate product rounding to distinguish the two paths here.

## Direct comparisons per CUDA stream

| Reference | Raw FP32 words compared | Differing bits | Other evidence |
|---|---:|---:|---|
| PR integer `oracle_reference()` | 245,936 | 0 | All 7 panel hashes and row counts matched |
| Independent `Fraction` and integer calculation | 245,936 | 0 | Rounded after every term |
| M1 Max ARM64 scalar | 245,936 | 0 | 7/7 panel hashes and counts |
| M1 Max Metal add | 245,936 | 0 | 7/7 panel hashes and counts |
| M1 Max Metal FMA by one | 1,200 | 0 | 244,736 more words covered by 7/7 panel hashes and counts |
| M1 Max Metal matrix | 1,200 | 0 | 244,736 more words covered by 7/7 panel hashes and counts |

Each kernel used 11,333 blocks of 32 lanes for 7,216 jobs. The 16 pairs used left, right and pre-summed inputs in runner order, for 1,200 outputs. Seven panels enumerated 1,024 ten-letter sequences each, most significant bit first, for 244,736 more outputs. Sequences shorter than 32 terms were padded on the right with zeros. Unused lanes repeated the final seed. All 116,720 repeated lanes per kernel matched and were excluded from word counts and logical digests.

The independent calculation used integer binade spacings of 1, 2 and 4 around `2^24` and `2^25`, rounded exact fractions to the nearest even integer at each step and encoded bits directly. A [third check](prior_cpu.txt) constructed padded bytes directly from the M1 Max raw rows and from the prior CPU model for the extra tests. Every padded buffer matched. The matrix evidence establishes output agreement on the listed inputs only. Its internal summation order remains unknown.

### Digest conventions

The file digest beginning `e5248b86` covers the entire published JSON. The following stream hashes were computed here. Each uses consecutive unpadded words in runner order, either four little-endian bytes per word or eight lowercase hex characters per word without separators. CRC-32 uses the little-endian bytes.

| Stream | SHA-256, little-endian | CRC-32 |
|---|---|---|
| Full replay, each CUDA arm, both oracles, scalar and Metal add | `06f4419e1f8f156c920e5d5fab24402be154e10f56d64791567970c7d5ba1547` | `37b40d88` |
| 1,200 pair words, every path | `debf74279970f048d03a2cf85ac5703daf48961fc850edffd39054887c4141a6` | `ed314dc9` |
| Separate local tests, each CUDA arm and both oracles | `770f00bef25d834cf71564c8fa05d5d03795896b7b7f66388a472ebada2729b2` | `5e649e5a` |

The full replay’s concatenated hex SHA-256 is `e998d920697d2432eff478af4163448489268bbad1b37e47a0cc972eaac08b31`. [Output words](output_words.json) retains one complete copy of each distinct unpadded stream in hex blocks of up to 32 words. [Metrics](metrics.json) gives all per-run, per-arm and per-panel comparisons. These checks share inputs and do not add new distinct cases on each repeat.

### Published panel digests

Each row matched the four published SHA-256 entries, both oracles and all 18 CUDA streams. The restricted count uses starts divisible by four for the five downward panels.

| Letters | Starts | Outputs | Distinct rows | Restricted | SHA-256 of concatenated hex |
|---|---:|---:|---:|---:|---|
| `-5,-7` | 43 | 44,032 | 1,024 | 1,024 | `80829af0df880651ef5d8a90134b1cf7aa44c1c9939c431488029e1c63071289` |
| `-3,-5` | 33 | 33,792 | 1,024 | 1,024 | `b8faca51b0d5946bd9fd1a997ee267b6ae71433c8c784003582995526245639d` |
| `-3,-7` | 43 | 44,032 | 1,024 | 1,024 | `aee7af2bd5347757d740058d78582d3882fc904dce328e9c15f8fed00c50ad1e` |
| `-1,-2` | 18 | 18,432 | 858 | 757 | `6abf1ed93b25d28b47312ec77a38c78360b129a5e521f8529113a39d1bb7b962` |
| `-2,-4` | 28 | 28,672 | 11 | 11 | `d8b9fed36383f18ac5ebbda8c2760fcd605ea5b80e5f4b31dae5cdcc0ca5b9bc` |
| `1,2` | 22 | 22,528 | 858 | n/a | `41f758157480c79eb158f058db5bd1953ba41b1eb71a43f7a645b2111bf745b3` |
| `3,5` | 52 | 53,248 | 1,024 | n/a | `b6876f591330ce3b62dd63b3a7543b0de35b9fc6622cd293147bf15996c373ec` |

## Expected order effects and separate obstruction tests

No implementation mismatch occurred. Maximum raw difference was 0 ULP. The following differences are between deliberately different inputs. Indices are zero-based after removing padding.

| Witness indices | Seed | Ordered inputs | Output bits | ULP gap |
|---|---|---|---|---:|
| 12, 13 | `2^24 + 2` | `(-2,-2,-1,-2,-1)` vs `(-1,-2,-1,-2,-2)` | `4b7ffffa` vs `4b7ffff9` | 1 |
| 48, 49 | `2^25 - 4` | `(6,1,1,10,1)` vs `(10,1,1,6,1)` | `4c000002` vs `4c000004` | 2 |
| 51, 52 | `2^25 - 16` | `(6,5,7,5)` vs `(18,5)` | `4c000002` vs `4c000001` | 1 |

The last two examples cross a second spacing boundary. Their equality in the one-boundary model does not extend to those seeds. All implementations reproduced the expected bits.

The PR has no separate Gaussian LUT4 or sign-splitting kernel. A second input suite used the same unmodified kernels for 133,825 outputs per arm, 4,883 tiles, three builds and three runs each. All 18 streams matched the PR integer accumulator, the independent calculation and the previous CPU model. This suite is outside the M1 Max recording.

| Case | Equal sequence pairs | Starts compared across pairs | Output words | Differences between sequences |
|---|---:|---:|---:|---:|
| `k2_classification.json` upward | 549 | 32,848 | 65,696 | 0 |
| `k2_classification.json` downward | 175 | 7,041 | 14,082 | 0 |
| Gaussian `(3860,5144)` and reverse, F1 | 1 | 13,511 | 27,022 | 0 |
| Gaussian `(-3860,-5144)` and reverse, N1 | 1 | 13,511 | 27,022 | 0 |

Each listed obstruction was compared over the legal offsets in `[-N,N+3]` using the larger of the two sums of `abs(term)+1`. The Gaussian integers are numerators in units of 1/4096. For both signs `N=9006`. The last legal offset is 9008. At offset 2 the positive orders gave `4b801197` at indices 88,785 and 102,296. The negative orders gave `4b7fdcd6` at indices 115,807 and 129,318. This checks the unit-multiplier table example. No model weights or inference kernels were used.

The last three local outputs, indices 133,822 through 133,824, start at `2^24 + 2` (`4b800001`). The order `(3,-3)` gave `4b800000`, `(-3,3)` gave `4b800001` and pre-summing to zero gave `4b800001`. The one-ULP order effect agrees with the earlier CPU offsets 0 and 2. Keeping only the two sign totals loses the ordering in this example.

## Determinism and wall time

Each [guarded process](runs.txt) created a fresh device context, launched addition then FMA, synchronized, copied both buffers and reset the device. All 18 processes exited 0. Wall time includes the guard, process startup, transfers and cleanup. Kernel columns measure host time from launch through synchronization. [Raw timestamps and commands](runs.json) retain nanosecond counts. These are elapsed times for verification.

| Suite | Build | Run | Guarded wall, ms | Add, µs | FMA, µs |
|---|---|---:|---:|---:|---:|
| witness | pr | 1 | 620.956382 | 33.115 | 25.986 |
| witness | pr | 2 | 460.628947 | 30.119 | 24.514 |
| witness | pr | 3 | 472.520601 | 30.356 | 22.653 |
| witness | on | 1 | 420.893927 | 28.929 | 22.843 |
| witness | on | 2 | 418.473697 | 27.351 | 25.785 |
| witness | on | 3 | 465.146321 | 26.088 | 20.825 |
| witness | default | 1 | 411.280026 | 26.173 | 20.605 |
| witness | default | 2 | 408.873110 | 27.203 | 20.915 |
| witness | default | 3 | 413.033088 | 26.560 | 19.744 |
| extra | pr | 1 | 413.664284 | 17.593 | 12.006 |
| extra | pr | 2 | 467.604102 | 19.654 | 14.553 |
| extra | pr | 3 | 407.441252 | 19.147 | 13.165 |
| extra | on | 1 | 404.894688 | 16.593 | 11.680 |
| extra | on | 2 | 409.225882 | 16.742 | 11.773 |
| extra | on | 3 | 408.868669 | 17.381 | 11.116 |
| extra | default | 1 | 412.396211 | 18.277 | 12.470 |
| extra | default | 2 | 418.716420 | 17.989 | 12.141 |
| extra | default | 3 | 411.570008 | 17.985 | 12.103 |

## Commands and cleanup

The [reproduction appendix](REPLAY_METHOD.md) preserves the launcher and all comparison code. All nine listings were extracted and matched byte for byte before deletion. The [build transcript](build.txt) and [run log](runs.txt) give the expanded commands. The commands below use the original output directory. The appendix gives a separate output directory for repeats.

```bash
export OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4 PYTHONDONTWRITEBYTECODE=1
export GIT_TERMINAL_PROMPT=0
export P="$HOME/Projects/expedition" T="$HOME/.cache/aletheia-snaps/gpu_kernels64"
export S="$P/scratch/sprint_dec24" B=studies/rne-free-alphabet-classification
export R="$S/gpu_strike1_kernels64" D="$S/orda_aska_wave_dec27" W="$T/repo/$B"
guard_kernels64() {
  python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$@"
}
mkdir -m700 "$T"
cd "$T"
timeout 150 git -c pack.threads=4 clone --no-checkout --single-branch --branch main --depth=1 https://github.com/Moissanite-Labs/kernels.git repo
cd repo
timeout 120 git -c pack.threads=4 fetch --depth=2 origin pull/64/head:pr-64
timeout 45 git switch pr-64
git log -1 --format=fuller
git rev-parse HEAD^ origin/main
git diff --stat HEAD^ HEAD
cd "$W"
sha256sum -c SHA256SUMS | tee "$R/manifest.txt"
timeout 180 python3 -I -B src/verify_k2_rne_alphabets.py > "$T/verify.json"
cp "$T/verify.json" "$R/pr_verifier.json"
cd "$T"
# The local files below are preserved as text in REPLAY_METHOD.md.
timeout 40 python3 -I -B inventory.py
timeout 900 bash build.sh 2>&1 | tee "$R/build.txt"
timeout 60 python3 -I -B inputs.py
python3 -I -B run.py 2>&1 | tee "$R/runs.txt"
guard_kernels64 nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader
timeout 180 python3 -I -B check.py | tee "$R/comparison.txt"
timeout 120 python3 -I -B crosscheck.py | tee "$R/prior_cpu.txt"
timeout 20 python3 -I -B sass.py > "$R/instructions.json"
timeout 45 python3 -I -B archive.py
```

The build script invoked `guard_kernels64 nvcc` with each flag set above followed by `"$W/hardware/serial.cu" launcher.cu -o "$build"`, then `guard_kernels64 cuobjdump --dump-sass "$build"`. The process wrapper set `CUDA_DISABLE_PTX_JIT=1` and `CUDA_CACHE_DISABLE=1`. It expanded the same guard prefix for `./pr`, `./on` and `./default` with arguments `11333 witness.in` or `4883 extra.in`, three times each.

The [post-run query](postrun.txt) returned **2 MiB, 0%** at 17:24:27 UTC. After validating the saved results and confirming the checkout was clean, removal used `timeout 60 rm -rf --one-file-system -- "$T"` with the path, real path and head checked. Both existence and symlink checks confirmed the temporary directory was gone. The [query after removal](cleanup.txt) returned **2 MiB, 0%** at 17:28:36 UTC. Only text and JSON receipts and Markdown were written in the project.

## Staged reply

```bash
python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" "$HOME/Projects/expedition/scratch/sprint_dec24/gpu_strike1_kernels64/COMMENT_KERNELS64_RTX3080.md" --dupes --strict
```

[Strict gate](apros_gate.txt) returned exit 0 with **0 failure(s), 0 warning(s)**. The comment SHA-256 is `50e23551d12ad832e949aa5d75f2b38a1c2cde0a445ab9ccec07d64264f6336d`. The reply omits the repeated footer and retains the requested hardware and compiler identifiers. Nothing was posted or pushed.
