# Nano Ship Receipt: GPU Strike 2 (SM 86 packed LUT-4/W80 + TRIAD-GAUGE)

## PR

- URL: https://github.com/Moissanite-Labs/kernels/pull/68
- Branch: `feat/sm86-packed-lut4-and-triad-gauge` -> `main`
- Subdirectory: `experiments/sm86_packed_lut4_and_triad_gauge/` (59 files committed)
- Commit: `604743c77bfb70367cdcd226d877d68543636e1f`
- Author: shahid arifuddin <shahid@askaconsult.com>, zero Co-Authored-By trailers

## Gate 1 remediations (PR copy only; source deliverable untouched)

1. `reproduce.sh`: removed the personal `$HOME/.venvs/...` python and
   `$HOME/.gemini/config/plugins/...` guard script. Now uses
   `PYTHON_BIN="${PYTHON_BIN:-python3}"`, optional `EXEC_WRAPPER="${EXEC_WRAPPER:-}"`,
   and exports `KERNEL_BENCH_GUARD` (default 1). Zero `$HOME/.gemini` or internal
   codenames.
2. `runtime.py:86`: env var renamed `ALETHEIA_RESOURCE_GUARD_ACTIVE` ->
   `KERNEL_BENCH_GUARD`.
3. `weights.py`: cache lookup parameterized via `HF_HUB_CACHE` / `MODEL_CACHE_DIR` /
   `HF_HOME` with `os.path.expanduser("~/.cache/huggingface")` fallback. Zero
   hardcoded `/home/<user>` paths. Model names kept as public benchmark disclosures
   (Gate 1 item 4 policy).
4. `README.md`: one sentence updated to describe the generic `PYTHON_BIN` /
   `KERNEL_BENCH_GUARD` / `EXEC_WRAPPER` mechanism (the old text cited the personal
   guard's 12 GiB admission rule).

Hygiene grep over all staged files (case-insensitive: `/home/`, `aletheia`,
`gpu_strike`, `local4`, `local5`, `lpi-`, `sop-`, `exp-q`, `sprint_dec`,
`co-authored-by`, `claude`, `codex`, `gemini`, `mistral`, `opus`, `astra`):
0 matches.

## Gate 6 int-overflow fixes (all 13 sites, PR copy only)

High (4): `src/cuda/bench.cu` grid `(rows+31)/32` widened before add; `bench.cu`
byte count `rows+cols+1` widened to `std::size_t`; `src/cuda/projection.cuh` `first`
made `std::size_t`; `projection.cuh` w80 `row` made `std::size_t`.
Medium (6): `sm86_spheremap_v4_fast.cu` grid dims computed with explicit bounded
casts (launch() caps n,k at 65536); `projection.cuh` `pitch` widened to
`std::size_t` (fetch signature updated) and the `min(32u, rows-first)` underflow
guarded; `src/cuda/attention.cuh` time delta computed in `std::int64_t`;
`bench.cu` launch count clamped to `INT32_MAX`; `src/cpp/lanes.hpp` `block=2*pairs`
(unsigned arithmetic, pairs <= 6).
Low (3): `src/cpp/projection.hpp` `pack_w80` takes `std::size_t n` (cast removed at
call site); `src/cpp/clock.hpp` step cap made structural (`step <= 22` loop bound,
argmax no-underflow noted) so uint64 shift/multiply stay in range.

## CPU-only re-verification (CUDA_VISIBLE_DEVICES="", no GPU workloads run)

- `g++ -O3 -Wall -Wextra -Werror -std=c++17`: `tests/check.cpp` compiles clean and
  passes (bitwise reference-vs-fused + bank-conflict freedom over 29 phases).
  `tests/parity.cpp` compiles clean as `-fPIC -shared`; an independent driver
  reproduces it bitwise on 8 configurations (k in {64,256,1024,65536} x batch
  {1,3}) plus error-path return codes. Binaries built in `/tmp/pr95_cpp_bin/` and
  deleted afterwards.
- `nvcc -arch=sm_86 -std=c++17 -c` (nvcc 13.4): zero syntax/type errors on
  `sm86_spheremap_v4_fast.cu` (plain, `--use_fast_math`, `--use_fast_math
  -DINTERMEDIATE`) and `src/cuda/bench.cu` (pulls in all `.cuh`/`.hpp` headers).
- `verify.py` PASS under `-I -B`, `-I -O -B`, `-I -B -W error` (row counts 18 /
  450 / 1400 / 72 / 75 / 360 / 18, matching the audit). AST scan: 0 bare asserts
  across all 11 `.py` files.
- `SHA256SUMS` regenerated after all edits: 58 entries, `sha256sum -c` 58/58 OK.

## Git archive verification

`git archive HEAD experiments/sm86_packed_lut4_and_triad_gauge` extracted to a temp
dir: `sha256sum -c SHA256SUMS` 58/58 OK; zero `.o` / `.cubin` / `.so` / `.pyc` /
`__pycache__` / weight files; no ELF magic in any file.

## apros prose gate

- `README.md`, `BENCHMARK.md`: PASS, 0 failures / 0 warnings (`--dupes --strict`).
- PR body (`/tmp/pr95_body.md`): PASS, 0/0; footer
  `> Automated posting by agentic team with human oversight.` included once.
- Live PR body fetched after creation (`gh pr view 68 --json body`): PASS, 0/0;
  footer present exactly once.
- PR body reports all wins and all 6 falsifications (70/150 pointwise gate,
  universal 1.8x B1 / 1x B4 failure for LUT-4/W80, fit8/fit16 falsified, fit32
  probe-budget falsified, NVML board-power disclaimer, logical steps != wall time).

## Final CI status (all green, first run)

| Check | Result |
| --- | --- |
| Analyze (actions) | pass (34s) |
| Analyze (python) | pass (51s) |
| CodeQL | pass (3s) |
| cpu-build-and-hygiene | pass (29s) |
| verify-exact16-freivalds-secded (3.11/3.12/3.13) | pass |
| verify-had16-avx512-rht (3.11/3.12/3.13) | pass |
| verify-holosphere-receipts-and-abi (3.11/3.12/3.13) | pass |
| verify-monarch2-fwht-head (3.11/3.12/3.13) | pass |
| verify-sm120-nvfp4-fwht-sass (3.11/3.12/3.13) | pass |
| verify-smem-canary-folded-fwht (3.11/3.12/3.13) | pass |
| verify-v720-packet-lut (3.11/3.12/3.13) | pass |

25/25 checks pass, including CodeQL on the first run.

## Cleanup

Removed `/tmp/kernels_pr95_sm86_lut4_triad`, `/tmp/pr95_archive_check`,
`/tmp/pr95_cpp_bin`, `/tmp/pr95_body.md`, `/tmp/pr95_live.md`. Source deliverable
and audit files untouched.
