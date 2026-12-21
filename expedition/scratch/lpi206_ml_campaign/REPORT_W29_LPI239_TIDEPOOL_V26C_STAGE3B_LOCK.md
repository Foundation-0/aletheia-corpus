# W29 locked Stage-3B

Verdict: **STAGE3B_LOCKED_MIXED_NEEDS_FOLLOWUP**. Full retains more projected gradient than either Tidepool control, but loses throughput, BPB and certified accuracy to both. AR has much better BPB and throughput, but more invalid outputs and worse visual MSE. One seed and one run do not establish statistical reliability.

| arm | steps | sites/s | compute s | mix BPB | det BPB | invalid/128 | G3 accuracy | W4 BPB | certified acc | flips | cert flips | random MSE | central MSE | R_ret |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| v2.6c_full | 5219 | 24312.33 | 219.563939 | 3.320335 | 3.371328 | 0 | 0.087891 | 3.320182 | 0.513650 | 0.000000 | 0.000000 | 0.008941 | 0.015975 | 0.383477 |
| v2.6c_no_orth | 7124 | 33184.61 | 219.644975 | 3.292646 | 3.268168 | 0 | 0.124023 | 3.291203 | 0.618907 | 0.000000 | 0.000000 | 0.008920 | 0.015968 | 0.248588 |
| v2.5_ref | 6417 | 29866.60 | 219.806184 | 3.207132 | 3.203696 | 0 | 0.119629 | 3.208720 | 0.630390 | 0.000000 | 0.000000 | 0.008909 | 0.015949 | 0.260173 |
| ar_ref | 12763 | 59525.67 | 219.454353 | 1.831454 | n/a | 2 | 0.392090 | 1.902975 | n/a | n/a | n/a | 0.021069 | 0.035157 | 0.532457 |

G1 sites/s uses charged compute time, not wall time. Invalid is the fraction multiplied by 128. G5 is unsupported for AR. Certified fractions are 1.0 and bound violations 0 for all three Tidepool replays; minimum reported bound slack is 0, so a positive margin is not established.

Orthogonality from checkpoint manifests, ||W^T B||_F: full 9.18596e-13; no_orth 0. The no_orth model has no active bypass matrix; the implementation returns zero when the matrix is absent, so its zero is not evidence of a nontrivial orthogonal matrix.

## Protocol and timing

CPU only, CUDA_VISIBLE_DEVICES empty, seed 23901, 4 threads, W28 manifest and immutable binaries. The three arms ran 11 interleaved 20-second wall slices each, followed by a separate frozen 220-second wall control. Interleaved phase elapsed 661.279 seconds including checkpoint overhead; its per-arm scheduled wall budget is 220 seconds. Actual individual slice wall times are not recorded: the CSV column named wall_ns and receipt wall_seconds contain charged compute time, not elapsed wall time. Charged compute seconds full/no_orth/AR are 219.563939/219.644975/219.454353, max difference 0.190622 seconds. The frozen phase elapsed 221.427 seconds including startup and save, charged 219.806184 seconds; its compute exceeds the interleaved arms by 0.161209 to 0.351831 seconds. Wall budgets are equal by configuration, not measured equal compute budgets.

Idle profiles 13.032 s; evaluations 40.054 s; replay 27.083 s; guarded retry 971.335 s. Commands and receipts are in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26c_lock`. The host guard was used as requested. No independent continuous host contention trace is present, so contention-free status cannot be established solely from guard completion.

## Integrity and limitations

Before and after SHA-256 identical: v2.5_ref: 4ac8a52eed00d37ed81ba3e37f4ce23147947ba11a5c02d212537ca8abacd0fb; v2.6c: 01acba059cf8832b3746225d1b7cd24925854cd4ed1b26ff10ed80570c36e456. Retry self-test passed 279/279. The first guarded attempt stopped at self-test with `v25.fd.ngram4` failing; cause unknown. It is retained in guard.log. This intermittent failure warrants investigation. Binary receipts say DIAGNOSTIC with empty errors, not a promotion gate PASS. WEIGHTS=0 for the checked weight-like extensions in [REDACTED_SECRET:unix_home_path]/Projects/tidepool. All benchmark artifacts are under the specified dataset directory. Binary self-test itself wrote temporary checkpoints under /tmp, outside that directory. No binaries or source were modified.
