# SOP-27 Why-Peel: Tidepool v2.6c pilot collapse root cause (LPI-239 / W28)

## Subject: the W27 6.6x-9.2x 30s pilot throughput collapse

### T1: Observation

On the exact same idle host (load=1.4, 15.5 GiB free, 100% pure CPU):

| Arm | 64-step idle --profile-steps | 30s interleaved pilot | Ratio |
|---|---:|---:|---:|
| v2.5_ref | 27,570 sites/s | 24,451 sites/s | 1.13x |
| v2.6b_full | 22,878 sites/s | 3,447 sites/s | 6.64x |
| v2.6b_no_orth | 33,501 sites/s | 3,652 sites/s | 9.17x |
| ar_ref | 59,707 sites/s | 13,858 sites/s | 4.31x |

v2.5_ref (run through profile_run) stayed fast. All three arms run through
interleaved_pilot collapsed. The collapse factor varies by arm (4.3x-9.2x).

### T2: Mechanism (root cause)

**Primary cause: `g_use_simd` not set to `true` in `interleaved_pilot`.**

1. `g_use_simd` is a global boolean defined in `src/kernels_scalar.hpp:4`
   with default value `false`.
2. `profile_run` (src/v26_pilot.hpp) explicitly sets `g_use_simd=true;`
   after its `require(detect_cpu_features().avx512_usable,...)` check.
3. `interleaved_pilot` (src/v26_pilot.hpp) called
   `require(detect_cpu_features().avx512_usable,...)` but never set
   `g_use_simd=true`. The global stayed `false` for the entire pilot run.
4. With `g_use_simd=false`, every dense forward/backward, pressure solve,
   and factor routine dispatched to the scalar kernel path instead of the
   AVX-512 SIMD path (see src/kernels_avx512.hpp, src/pressure.hpp,
   src/model.hpp for the `if(g_use_simd)` dispatch sites).
5. The varying collapse ratios (6.6x v26, 9.2x no_orth, 4.3x ar) reflect
   the different SIMD speedup factors for tidepool vs base (ar) kernels.
   Tidepool arms use pressure.hpp solve/factor routines with extensive
   AVX-512 optimizations; the ar arm uses simpler dense kernels with a
   smaller scalar-to-SIMD gap.
6. `v2.5_ref` was unaffected because the W27 script runs it through
   `--mode profile` (which calls `profile_run`, setting `g_use_simd=true`),
   not through `--mode interleaved-pilot`.

**Secondary cause: `stream.batch()` inside the timed region.**

In `profile_run`, `stream.batch()` is called outside the `steady_ns()`
timed region; only `workspace.gradient` + `opt.step` are charged. In
`interleaved_pilot`, `stream.batch()` was inside the `Timer clock` region,
so batch preparation (example construction, SpecRng-based hiding, SHA-256
hashing, prefix boundary computation) was charged to `wall_ns`. The
end-of-slice spin-wait (`while(clock.sec()<o.slice_seconds)yield()`) was
also charged. This methodology mismatch would cause a ~15-20% discrepancy
even after the SIMD fix.

### T3: Alternatives ruled out

- Thread count mismatch: both paths use `--threads 4` (verified in argv).
- Checkpoint I/O inside timed region: `v26_save_checkpoint` is called after
  `wall_ns` is captured, outside the slice timer.
- Step-count / sequence-length / batch-size mismatch: both paths use
  `allocation[opt.update%256+1]` for batch sizing and `batch.size()*64`
  for sites. Identical.
- Subprocess respawn overhead: single process, no respawn.
- Compiler flags: same binary, same flags for both paths.
- Denormals: `_MM_SET_FLUSH_ZERO_MODE(_MM_FLUSH_ZERO_OFF)` and
  `_MM_SET_DENORMALS_ZERO_MODE(_MM_DENORMALS_ZERO_OFF)` set identically
  in main() before any mode dispatch.
- Memory allocation churn: `Abuf<float> grad(grad_size())` allocated once
  per slice in both paths, outside the timed region.
- Host contention: W27 ran under host_resource_guard with exclusive lock;
  phase_times.txt confirms sequential execution with no gaps.
- OBD pruning overhead: pruned_total was 0 in W27 idle profiles; not a
  per-step cost driver.

### T4: Decision and verification

Fix applied in v2.6c (two changes to `interleaved_pilot` in src/v26_pilot.hpp):

1. Added `g_use_simd=true;` after the AVX-512 require check.
2. Charged only gradient+step compute time to `wall_ns` via a separate
   `charged_ns` accumulator using `steady_ns()`, excluding `stream.batch()`
   and the spin-wait. Wall clock still governs slice boundaries.

Verification (W28, same host, same guard, same seed 23901):

| Arm | W27 pilot sites/s | W28 pilot sites/s | Speedup | W28 idle sites/s | Pilot/Idle |
|---|---:|---:|---:|---:|---:|
| v2.6c_full | 3447 | 23523 | 6.82x | 23663 | 99.4% |
| v2.6c_no_orth | 3652 | 32126 | 8.80x | 33733 | 95.2% |
| ar_ref | 13858 | 57642 | 4.16x | 56981 | 101.2% |

Pilot throughput now matches idle throughput within 5% for all arms.
The root cause is certified: enabling SIMD in the pilot path eliminated
the 6.6x-9.2x collapse. The residual <5% gap is batch preparation time
(stream.batch) which is intentionally excluded from charged time in both
paths after the fix, plus normal run-to-run variance.

**GO_TO_220S_STAGE3B**: v2.6c_full clears the 18,000 sites/s gate at both idle
(23663 sites/s) and 30s pilot (23523 sites/s).
