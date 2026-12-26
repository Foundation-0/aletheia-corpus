# Step 0B measurement record

## What the verdict covers

The primary measurement is the shuffled, static per-group arm on the original 222 FIFO programs. The sibling Step 0 input hashes pin the judge, probe CSV, compiler and C++ verifier. The judge uses the original 36 fit rows, weighted exact-rational search and nonnegative intercept. The 186 holdouts enter only after fitting. No per-size correction, baseline subtraction, outlier removal or adjustment of the fit was made. The original pass rule needs median absolute relative error at most 5% and zero strict prediction reversals exceeding 3%. Step 0B additionally requires over 150 strict pairs. The extra test did not affect the outcome.

The baseline fence arm runs the same orders with full drains when a wait is needed. The speedup sweep, depth controls, repeated launches and later isolation experiments have no vote in the gate. Every reported speedup is a ratio of measured medians in cycles. Summaries take the median of the cell ratios. This is single-warp throughput on a reused input, with no application throughput claim.

## Lowering to the GPU

- Each lane owns four aligned 16-byte stripes, one vector every 512 bytes. Four warp-wide `cp.async.cg.shared.global` operations form one 2 KiB committed group. W issues four volatile vector loads into registers from the same lane and slot. Four independent integer accumulators retain the first word of each vector, so all vector loads are live. The CPU checks those words for all lanes on every launch. This samples data integrity and does not check the other three words per vector.
- R and W each advance their own FIFO index. The static generator maps tile i to slot i modulo B. Let r denote committed groups, w consumed groups and d the prefix guaranteed complete. At W, if d ≤ w, wait for r−w−1 recent groups to remain. At a full eight-group window, wait for seven before the next R. The fence version always waits for zero in both cases. Already completed reads need no further wait. The final write leaves every group retired.
- B counts logical slots. The official kit has B=8 and B=12 in the holdout and B=16 in the fit. At depth eight, K=7 is valid. Beyond eight, pre-issue waits preserve the FIFO order without clamping B or indexing a ninth pending group. Exactly 24 static programs need this backpressure. The speedup grid uses only B=2 through 7.
- Each distinct program has an unrolled kernel. Identical slot count, widths and lowered operations share one measurement. Fit IDs 16 and 19 are both 16 reads then 16 writes in 16 buffers, so both use kernel 24 with their original fit weights. All 186 static blind programs have distinct kernels. No fit kernel is used by a holdout. Shared control kernels are identified in [programs.csv](programs.csv).
- `audit.py` checks the compiled sm_86 disassembly against the ordered sequence of copy instructions, shared loads and literal wait depths for each kernel. It also checks commit counts, two clock reads, and the absence of local loads, stores and opcode dispatch in the interval. One fixed branch skips a trap on the final dependent value before the stop clock. The timed code includes address arithmetic and the sampled accumulator updates. Output stores and host dispatch are outside the clock window. Compiler logs show no spills.
- The sweep uses Step 0's fixed separate-port design point a=4, b=1, P=1, linearized by issue time with writes first on ties. This differs from the fitted predictor. Naive drains after each tile and batched drains after every group of B including the tail. At B=2 the linear order is also batched in pairs, with per-group waits. The compiler's steady read lead tops out at four for this choice, which explains the near-flat linear times for B=5–7.

## Acquisition and replay

The guarded binary checks the device identity and guard marker. It uses one block of 32 threads per launch, one reused input of at most 240 KiB and no cache flush. The main pass shuffles all 1,402 kernels in each of 100 discarded and 31 recorded rounds. Data are copied to the CPU after each round. The separate repeat pass runs each kernel consecutively for 100 discarded and 31 measured launches. [samples.csv](samples.csv) preserves both phases. Only `shuffle` is scored. Step 0 reported no clock-lock permission. Clocks were left unlocked and logged at 100 ms intervals. Those samples do not identify clocks for individual kernels.

Replay from this folder with the sibling suite available. The scorer intentionally returns 1 on a gate failure. The R4 harness accepts that status only with the explicit FAIL line. It compares all stdout bytes, verifies stable output hashes and invokes the unmodified judge CLI for each arm. The C++ verifier checks the complete fitted read and write issue vectors from both arms. The primary statistics use ordinary median and nearest-rank p90 and p95, with measured time as denominator.

```bash
sha256sum -c SHA256SUMS
sha256sum -c inputs.sha256
./r4.sh
```

For a fresh acquisition run in a separate copy so the raw samples and hashes remain available. The guard path and GPU are local to this host. Regeneration and compilation are CPU-only.

```bash
export TMPDIR="$PWD"
py="$HOME/.venvs/aletheia-gpu/bin/python3"
"$py" -I -B generate.py
make -B -j7 all > build.log 2>&1
"$py" -I -B audit.py > audit.log
./acquire.sh
./r4.sh > r4_check.log
"$py" -I -B isolation/diagnose.py generate
(cd isolation && make -B -f ../Makefile -j6 benchmark > build.log 2>&1)
"$py" -I -B isolation/check_code.py > isolation/check_code.log
./isolation/run.sh
```

## Interpreting the failure

The worst error is a useful controlled comparison. At N=96, lag 6, the model predicts 117 ticks with six buffers and 102 with twelve. Both take 6,630 measured cycles. Those orders have identical read leads and wait depths. More slots do not reduce the observed service time. At N=64 the lag sweep levels off near 4,500 cycles at six through eight outstanding groups. At depth eight retaining the 2 KiB read and shrinking the sink to 512 B saves only 87 cycles. Shrinking the read as well saves another 2,088 cycles. The main effect in this range is copy-side throughput saturation. These tests cannot separate memory request limits from issue bandwidth or other hardware counters.

The [post-gate experiment](isolation/contrast.csv) sweeps N=72 through 84, retaining B=6, 2 KiB address spacing, one commit per tile and the two orders involved in the reversal. At N=80, with a 512 B sink, the batch-minus-lag difference progresses from −2,201 to −1,417, −689 and +163 cycles as reads widen from 512 B to 2 KiB. At full read width, the same gap grows to +288 cycles with the 2 KiB sink. For full-width batch 6, moving from 78 to 79 tiles starts a new batch and costs 315 cycles. The next tile adds 68. Lag 3 pays 143 and 92 cycles respectively. The partial batch exposes startup and drain costs. The resulting 3.23% loss reproduces the original 3.14% reversal without changing the score.

The median within-probe absolute deviation relative to each median is 0.0341% on the holdout. Repeated launches shift holdout medians by 0.0157% in the median and at most 0.373%. The measured width, depth and tail effects are much larger. No performance counters were collected, so the data cannot identify a particular cache miss path, MSHR limit or scheduler stall.

The file manifest excludes itself and the externally maintained `step0b_astra.log`. The external kit hashes live in `inputs.sha256`. Both guarded GPU runs exited at 2 MiB.
