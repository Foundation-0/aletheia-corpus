# NANO SHIP LOCAL47 RECEIPT — unified CUDA/Metal SphereMap v4 kernels

- PR: https://github.com/Moissanite-Labs/kernels/pull/67
- Branch: `feat/unified-cuda-metal-spheremap-v4-kernels` -> `main`
- Commit: `44d041673cb203fb752d91b164138442d4019609` (author shahid arifuddin, no Co-Authored-By)
- Dest: `experiments/unified-cuda-metal-spheremap-v4-kernels/` (45 files = 44 hashed + SHA256SUMS)

## Gate-7 cpp/int-overflow casts applied (PR copy only; source untouched)
- `tests/metal_cpu.cpp`: `std::size_t` before multiply at `p[4]*rows*cols/64`, `batch*cols`, `batch*rows`, `n*d` (q/k/v/expected), `14*n`, `vector<float> y(n*d)`, `8*r` in `tile.at()`
- `tests/benchmark.hpp`: `x(batch*cols)` -> `x(std::size_t(batch)*cols)`; `(t*experts+route[t])*rows` -> `std::size_t(t)` first
- `tests/lanes.cpp`: `4*((base+row)*pitch+t*width+c)`, `a.meta[(base+row)*ng+k]`, `x/a.signs+64*k`, `i*cols` -> `std::size_t` operands
- `tests/projection.cpp`: `book.at(2*id)`, `t.polar.at(2*index+..)`, `put(24+g*2)`, `Floats x(batch*cols)`, `x[b*cols+..]`, `x.data()+b*cols` -> `std::size_t`
- `tests/banks.cpp`: `vector memory(2*size)` -> `2*std::size_t(size)`
- `src/cuda/projection.cuh`: fetch() `t*width` -> `std::size_t(t)*width`; lut() `x/a.p.signs+64*k` -> `64*std::size_t(k)`
- `src/cpp/lanes.hpp`: `p.polar[2*pair]` (+1) -> `2*std::size_t(pair)`
- `src/cpp/attention.hpp`: `i*a.d+2*p`, `j*a.d+2*p` -> `2*std::size_t(p)`
- `src/cpp/projection.hpp`: `2*p` (w80_pairs), `8*b[4]`, `2*pairs` x3, `2*j` x3, `8*bits`, `2*pair` x2 (unpack) -> `std::size_t`
- `src/metal/sphere.metal`: unchanged (no qualifying sites; Metal not compilable here)

## Verification
- `reproduce.sh` exit 0: C++17 `-O3` + ASan/UBSan, 1,028 projection cases 0 bit mismatches, 300 attention cases, nvcc SM86+SM90 cubins/bench objects, `lake build --wfail`, `leanchecker --fresh -v Certified`; `theorems=43 axiom_dependencies=0`
- `sha256sum -c SHA256SUMS`: 44/44 OK (recomputed over remediated files, LC_ALL=C sort)
- `git archive HEAD:<dest>` extract to /tmp: 44/44 OK, 45 files
- Hygiene grep (`sprint_dec|local4x|local5x|lpi-|exp-q|sop-|cs-|track s|/home/|.html|co-authored-by`, case-insensitive): 0 matches
- apros gate `--dupes --strict`: 0/0 on 3 md files, staged PR body, and live PR body

## CI + CodeQL (PR #67, 25/25 checks pass)
| Check | Result |
| :-- | :-- |
| Actions CI (cpu-build-and-hygiene + 21 verify jobs) | 22/22 pass |
| CodeQL Analyze (actions) | pass |
| CodeQL Analyze (python) | pass |
| CodeQL code scanning | pass, 0 alerts (0 int-overflow) |

- Source deliverable re-verified untouched after push: 44/44 OK, 45 files
