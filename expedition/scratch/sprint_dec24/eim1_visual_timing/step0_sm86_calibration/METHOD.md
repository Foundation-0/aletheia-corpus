# Step 0 on the RTX 3080 Laptop GPU

Run from this directory with the original sibling dial_compiler_suite. Raw measurements and the score are already present. A new acquisition overwrites those files. Use a separate copy for a fresh run. The local driver refused both SM and memory clock locks for this user. No privileges were elevated.

```bash
export TMPDIR="$PWD"
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B make_programs.py
nvcc -std=c++20 -arch=sm_86 -O3 -Xptxas=-v sm86_calibrator.cu -o sm86_calibrator
nvcc -std=c++20 -arch=sm_86 -O3 wait_control.cu -o wait_control
./acquire.sh cp dual serial h2d
./run_control.sh
./r4.sh
nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits
```

Each CUDA executable requires the guard. Each arm runs in a separate guarded invocation except the bank walks, which follow CP. Acquisition shuffles all cases once per round after 100 discarded launches per measurement set. PCIe also validates the data of every uploaded graph before warm-up. Each event interval brackets one launch and is converted from milliseconds to integer nanoseconds. CP and the bank tests take one clock64 difference per single-block, single-warp launch. GPU IDs and clocks are sampled outside the timing code. SM selection is left to CUDA.

## Program representation

Each line of programs.txt gives ID, N, B, label and an ordered string. Each direction has its own increasing tile index i and uses slot i mod B. IDs 0 through 221 match the supplied CSV and generator exactly. IDs 222 through 501 are seven N values from 16 through 64, eight buffer counts, and five controls per cell. Serial and batched use group sizes 1 and B, rolling uses lag B, linear uses the compiler's separate split-queue linearization for a=4,b=1,P=1, and pool uses its periodic planner on one shared port at the same latencies. IDs 502–506 test shared saturation. PCIe includes the N=64 controls. Extra programs never enter the fit or holdout.

## Limits of the hardware mappings

CP uses one 512-byte warp tile, a warm reused global array, and the .cg cache hint. W is an on-chip shared load and arithmetic checksum, with one result per lane validated against the full program. The last checksum must complete before the clock read. There is no independent asynchronous W engine in this test. Linear and pool label issue patterns. Both run on the same datapath. The four packed words in the launch arguments hold the complete program. Dispatch, synchronization and consumer costs remain timed. No baseline is subtracted.

The counter waits for r-w-1 newer groups to remain when the current W still needs its data. The fence waits for zero and skips redundant drains. Both make room before a ninth outstanding group by waiting for seven. The resident control measures loop and consumer work on initialized SMEM with no asynchronous copies. The separate wait control compares constant zero, constant B-1 and a runtime switch on B-1 at N=64 with identical prologue, steady-state data movement and final drain. The depth control reruns the original kernels on lag B from 1 to 16. These diagnostics are excluded from model selection. See [PTX group semantics](https://docs.nvidia.com/cuda/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-cp-async-wait-group).

Bank measurements use 1,024 dependent 32-bit shared loads alternating between disjoint slabs. IDs denote word strides. Lanes use indices 1 through 32 for strides 31 and 62, otherwise 0 through 31, matching the twin-trap windows. Software XOR applies the linter map to the low five bits while preserving distinct physical words, preventing broadcast. The native odd baseline keeps odd pitches and adds one to even pitches. Literal +1 controls for 31 and 33 are 32 and 34, neither conflict-free. The linter's serial busy=32 stall counts do not predict a warp's dependent latency. See [NVIDIA shared-memory banks](https://docs.nvidia.com/cuda/cuda-c-best-practices-guide/index.html#shared-memory-and-memory-banks).

PCIe uses 1 MiB pinned tiles. Serial captures the exact H2D/D2H sequence in one stream. H2D is a traffic control with two distinct inputs overwriting one slot, without a return copy. Dual captures two FIFO streams. After r reads and w writes have been submitted, a new R depends on max(0,r-B+1,w-1) completed writes and a new W on max(w+1,r-1) completed reads. This enforces data, reuse and readiness of preceding issues under serial directional service. Ready nodes can run concurrently. CUDA graph capture cannot guarantee the hardware issue order of independent nodes. The driver chooses copy engines. Serial tests forced serialization, so its results cannot establish physical half-duplex operation. See [CUDA event timing](https://docs.nvidia.com/cuda/cuda-runtime-api/cuda_runtime_api/group__CUDART__EVENT.html).

## Scoring

The scorer checks the pinned hashes and the programs, takes all 31 samples' median, then calls the supplied exact-rational judge independently per arm. Every fitted schedule is checked by the C++ header. The reference fit has a,b,port count and topology, tick duration and nonnegative intercept. L_hold denotes a+b here. There is no independently fitted L. Times use cycles for CP and ns for PCIe. Errors use the measured denominator. Percentiles use nearest rank except for the ordinary median. A reversal requires a strictly faster prediction at equal N,B and over 3% slower hardware time. A tie supplies no evidence about ranking.

Counter determines the CP verdict. PCIe requires both dual and serial to pass. Fence and H2D are separately scored controls. The scorer exits 1 on any primary kill. The R4 harness recognizes a gate failure only with the explicit verdict, verifies all stdout bytes and rechecks the CSV and exact fraction hashes. The manifest excludes itself and the externally maintained step0_astra.log.
