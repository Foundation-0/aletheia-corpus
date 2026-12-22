# W31C | Tidepool v2.6d clean staging

**Staging passed.** Three consecutive 298/298 self-tests and the matched 16-step smoke completed in 29.153 s on the final build. At rank 16, learned minus frozen retention was +0.02210705414976849. This is a wiring and numerical check on one seed. The wall protocol and long-run quality remain untested. No 220 s training run was launched.

## What changed from W29 and W30

W29 reported 0.383477 retention at 80 columns for full versus 0.260173 at 64 for the frozen reference. W30 identified simultaneous changes to TwinHead, n-gram updates, OBD and exposure. In the legacy code, `v26_c_index(a,j) = 64 + 64*a + j` reuses E0 rows 0 through 191 and columns 0 through 15. Merely turning TwinHead back on would overwrite parameters. The old TwinHead forward path also returned before adding B.

The new `--v26d-clean` driver in `src/v26d_clean.hpp` activates the same v2.5 flag chain in all three arms. It checks identical initialization of the entire base after context-prior initialization. It uses the same stream seed, suffix allocation, paired supervision, QAT, bent FWHT, learned pressure, TwinHead, Sigsoftmax, optimizer and 256-step schedule. Only the bypass treatment changes. This is source-level parity with the current tree's v2.5 path. Historical frozen-binary bit parity was not tested.

| Arm | B treatment | Columns | Trainable scalars at rank 16 |
|---|---|---:|---:|
| v25_clean | absent | 64 | 328400 |
| v26d_orth | train C | 80 | 331472 |
| v26d_rand_null | retain initial C and B | 80 | 328400 |

### Layout and updates

* The original w vector contains 98688 scalars. The separate v25 vector starts at local index 0. Half-open ranges are pressure [0,64), E0 [64,16448), E1 [16448,32832), router [32832,33088), Sigsoftmax [33088,33090), n-grams [33090,229698), padding [229698,229712).
* `V25_PARAMS` is 229712. Each bypass model appends its own row-major C at `229712 + a*r_B + j`, ending before 232784 at rank 16. Learned C gradients, moments, second moments and EMA start at 328400 in the combined buffers. The sparse touch markers cover the entire trainable range. The frozen tail lies outside all optimizer and gradient buffers. Each model owns its own FP64 B cache. The v2.5 quantizer touches only the original prefix.
* Both bypasses begin with the same independent Gaussian coordinates, standard deviation 0.006, using SpecRng stream 26101. The scale is a staging choice close to the old uniform initialization's RMS. Gaussian columns give an isotropic random subspace within the kernel, up to storage precision. C is FP32 during training, FP64 for FD. B = N C uses the existing orthonormal 256 by 192 null basis for the fixed bent W. Orthogonality is to W, without a claim of orthogonality to the evolving site-dependent TwinHead rows.
* The readout adds 0.25 B times the last r_B observed-left-byte features after the TwinHead combination. Unobserved or absent bytes contribute zero. Backpropagation computes the scaled outer product of N-transposed logit gradients and context features for learned C. The cache refreshes on every learned step. The frozen draw is checked bitwise after each step. The depth-six label path passes the state for TwinHead in every clean arm.
* The v2.6 switch stays off, bypassing its n-gram blending, extra clamp, E0 clamp for legacy C, and periodic pruning. Effective candidate step fraction is 1.0. The legacy alpha denotes the retained old fraction, so setting that helper to 1 would freeze updates. Learned C participates in the ordinary global gradient clip and additive Adam update. QAT and TwinHead clamps remain those of v2.5.
* `--r-b` accepts 1 through 32, default 16. Each additional column adds 192 entries, keeping the AVX-512 reduction 16-wide. The ceiling bounds stack storage for the 96-column Cholesky solve. The driver requires AVX-512. Storage and optimizer states are in memory. The driver emits CSV and JSON, with no new checkpoint format or resume support.

## Finite-difference audit

The original `src/self_test_v2.hpp` lines 717 and 718 added 33090 twice. The helper at `src/v25.hpp:33` already returns a v25-relative offset. A staging-only probe constructed the original fixture and computed the indices without dereferencing the bad addresses.

| Check | Bucket | Old offset | Correct offset | Consequence |
|---|---:|---:|---:|---|
| ngram2 | 1266 | 106695 | 73605 | wrong row and group |
| ngram4 | 1782 | 254285 | 221195 | past both parameter and gradient buffers |

For ngram4 the old combined gradient index was 352973 with length 328400. The old test also perturbed and restored invalid parameter memory. Undefined behavior can pass repeatedly. The W29 log does not identify the memory values at failure. The five W31B passes therefore cannot clear the test. No seed or tolerance change was needed.

The test uses seed 23901, fixture 83, fixture stream 10, table stream 79 with ordinal 7, eight suffix holes, serial double `example_loss` and no OpenMP training reduction. The double path reads latent rows directly. Both corrected checks now guard bounds, require nonzero analytic gradients and log numerical traces. All three traces matched exactly.

For ngram4, plus = 9.5123304648910612 and minus = 9.5123304618399658 at h = 1e-5. Analytic = 0.00015255473732499192. Centered differences were 0.00015255472440856011 at 1e-4, 0.00015255476881748109 at 1e-5 and 0.00015255618990295261 at 1e-6. The original h and tolerance `2e-7 + 0.05*max(abs(fd),abs(analytic))` remain. The error divided by tolerance was 4.02319129719e-6 for ngram4 and 2.14299671870e-6 for ngram2.

## Build and verification

Clean copy of Makefile and src only, under `/tmp/tidepool_v26d_stage`. g++ 16.2.1, CUDA_VISIBLE_DEVICES empty, OMP_NUM_THREADS=4, WEIGHTS=0, TMPDIR set to the stage. Self-tests also used OMP_WAIT_POLICY=PASSIVE. The Makefile was unchanged. The final `build.log` from `make -B tidepool` followed by `mv tidepool tidepool_v26d` recorded zero warnings.

```text
g++ -std=c++20 -O3 -march=native -mavx512f -pthread -fopenmp -fno-fast-math -ffp-contract=off -Wall -Wextra src/main.cpp -o tidepool
real 0m41.911s
user 0m41.363s
sys  0m0.375s
```

An earlier development build took 43.232 s. One 8.245 s development self-test exposed a rank-deficient synthetic projector fixture. Its zero residual gate removed W. Both projection fixtures now use the same 0.75 gate as the double test. The clean solver still rejects nonpositive pivots without diagonal jitter. No training initialization changed. These development timings are separate from final verification.

| Final self-test | Checks passed | Errors |
|---|---:|---:|
| checks/self1.json | 298/298 | 0 |
| checks/self2.json | 298/298 | 0 |
| checks/self3.json | 298/298 | 0 |

All 279 previous checks and 19 additions passed. Tests cover active n-gram coordinates, identical base and TwinHead cache, disjoint C bounds, C-only update isolation, a matching full n-gram step of -0.00018749998707789928, frozen C and B after backward and step, and rank 23 with 87 columns. With both heads active, maximum-gradient E0 and C coordinates had absolute FD errors 5.646490566779683e-11 and 1.1529596721793212e-12 against 2e-7. Double orthogonality was 4.41191525163934e-15. Float-model learned and frozen test residuals were 4.381472406398728e-15 and 4.3836545643781805e-15. Both 80-column projectors fully retained their last B column. The fixed-gradient basis swap also had zero relative error.

## Matched-step smoke

```bash
cd /tmp/tidepool_v26d_stage
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=4 WEIGHTS=0 TMPDIR="$PWD"
./tidepool_v26d --v26d-clean --data [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json \
  --out "$PWD/smoke_out" --threads 4 --seed 23901 --max-steps 16
```

All arms reached 16 updates and 10240 sites. Shared stream SHA-256 `e2cf5420023737b84f0bdcb79980eda4645c1dcfeb63f6b8afdb4302663a67f2`. The receipt reported DIAGNOSTIC, eight passing data checks, empty errors. Losses, gradients, parameters and reported metrics were finite. The validator independently recomputed rates, retention and both differences from the receipt and verified CSV hashes.

| Arm | Compute ns | Wall ns | Compute sites/s | Wall sites/s | Raw R_ret | Max and final Frobenius residual |
|---|---:|---:|---:|---:|---:|---:|
| v25_clean | 400631915 | 404735063 | 25559.621229876306 | 25300.501330669242 | 0.25531965229791681 | absent |
| v26d_orth | 450430909 | 457514927 | 22733.786237569235 | 22381.783403539095 | 0.33726072744051772 | 9.5915022329805588e-15 |
| v26d_rand_null | 373086161 | 376406503 | 27446.743059440363 | 27204.630946559391 | 0.31515367329074923 | 4.3836545643781805e-15 |

The baseline's recorded zero is a sentinel. Compute counts gradient plus optimizer. Wall includes batch construction and checks. Rates use 1e9 times sites divided by the respective nanoseconds. Order and short-run noise preclude a speed ranking.

Eq. 10 sums projected CE gradient energies over 128 validation windows with eight successive suffix sites each, then divides by total energy. The site map concatenates the gated fixed W plus routed TwinHead rows with 0.25 B when enabled. The 80/64 isotropic dimension factor is excluded from the learned versus frozen difference.

* `R_ret_excess = R_ret_orth - R_ret_rand_null = 0.02210705414976849`. The arms' trained base maps and CE gradients may differ.
* Swapping only B for the original frozen draw in the learned arm's projector gives 0.31514286636004257. Holding its site map prefix and gradients fixed gives excess 0.022117861080475143. One draw cannot establish an expected effect over seeds.
* Single-pass suffix BPB in table order was 4.1182785869966407, 4.1134142043405753 and 4.1181823030952094. This diagnostic does not cover the W29 mix, deterministic and G5 suite.

Raw evidence is in `smoke_out/{summary.csv,slices.csv,receipt.json}`, `checks/self{1,2,3}.json`, `verification.log` and `build.log` under the stage. Both excess values are in the learned receipt row and stdout.

## Future 220 s per arm command, prepared only

Use an otherwise idle host. The lock excludes cooperating runs. On this host cores 4 through 7 have siblings 12 through 15. The preflight requires at least 95% idle time on every selected logical CPU and sibling over five seconds. Affinity and the guard cannot guarantee uninterrupted exclusivity. Reserve those cores for the run and discard contaminated runs. The command below was syntax checked only.

```bash
set -euo pipefail
cd /tmp/tidepool_v26d_stage
export CUDA_VISIBLE_DEVICES="" WEIGHTS=0 TMPDIR="$PWD" OMP_NUM_THREADS=4 OMP_DYNAMIC=FALSE
export OMP_PROC_BIND=TRUE OMP_PLACES='{4},{5},{6},{7}'
exec 9>/tmp/tidepool_v26d_stage/benchmark.lock
flock -n 9
python3 - <<'PY'
from pathlib import Path
import time
def sample():
    rows = {}
    for line in Path('/proc/stat').read_text().splitlines():
        key, *fields = line.split()
        if key in {'cpu'+str(i) for i in (4,5,6,7,12,13,14,15)}:
            x = list(map(int, fields[:8]))
            rows[key] = (sum(x), x[3])
    return rows
a = sample()
time.sleep(5)
b = sample()
if len(a) != 8 or a.keys() != b.keys():
    raise SystemExit('Check CPU topology')
for key, (total, idle) in b.items():
    ticks = total - a[key][0]
    if ticks <= 0 or idle - a[key][1] < .95*ticks:
        raise SystemExit('Busy CPU ' + key)
PY
dest=$(mktemp -d "$PWD/wall220.XXXXXXXX")
taskset -c 4-7 ./tidepool_v26d --v26d-clean --arm all --threads 4 --seed 23901 \
  --data [REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json \
  --r-b 16 --slice-seconds 20 --slices 11 --out "$dest" --receipt "$dest/receipt.json" \
  | tee "$dest/run.log"
```

Each arm has its own persistent model, optimizer and stream. The leading arm rotates each round. Deadlines use cumulative elapsed training nanoseconds per arm so an overshoot reduces its next slice. The last whole step can cross the 220 s target. Setup and evaluation are excluded. Actual nanoseconds are recorded per slice. For matched exposures, use a fresh destination and replace both slice flags with `--max-steps 2000` or `--max-steps 6000` in separate runs. The modes are mutually exclusive. The smoke exercised the step path only.

## Integrity

| Object | SHA-256 |
|---|---|
| Original tidepool before and after | `01acba059cf8832b3746225d1b7cd24925854cd4ed1b26ff10ed80570c36e456` |
| Staged tidepool_v26d | `b98cc8ee58712c2a73f5c277c866e9fd6109de9e090fb8b8d22dac60604ceb60` |
| Clean patch | `3fc160714a8bed65ffaca7df01348942b5e3c89d2a06887213c27b89bcf8c284` |
| r3 manifest | `b1b7a5b0ca2d14a1758ba03d1573d1621f7b2f59054f65a5709c5bae10b4653c` |

Generated via `diff -ruN [REDACTED_SECRET:unix_home_path]/Projects/tidepool/src /tmp/tidepool_v26d_stage/src`. Applying with `patch -p4` inside a fresh staging copy's src directory reproduced the staged source byte for byte. The Makefile matches the original. No weights were written to either project. Pre-existing unrelated weight files under expedition were left untouched.
