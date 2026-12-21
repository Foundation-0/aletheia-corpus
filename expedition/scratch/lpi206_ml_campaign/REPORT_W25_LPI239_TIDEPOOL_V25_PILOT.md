# Tidepool v2.5 pilot report

Verdict: **NEXT_STRUCTURAL_PEEL**. The available exploratory runs do not justify a 220-second run. They are not the requested controlled interleaved pilot: the runs are separate 30-second ablation-mode jobs, and the binary hashes differ across receipts. One-factor removals are not a 2x2 factorial. Treat all cross-run differences as descriptive only.

Build: `make -C [REDACTED_SECRET:unix_home_path]/Projects/tidepool` reports up to date. `./tidepool --self-test-v2 --out /tmp/tidepool-v25-selftest --receipt /tmp/tidepool-v25-selftest.json` passed 234/234 checks. Dataset manifest SHA-256 starts `b1b7a5b0`, seed 23901, four threads. Receipts are in `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v25_pilot/`. The existing arms use different optimizer settings: AR lr multiplier 4 and beta2 .999; Tidepool beta2 .95.

| Gate | v2.4 recorded | v2.5 exploratory | AR exploratory | Assessment |
|---|---|---|---|---|
| G1 throughput | 33,683 sites/s | 25,450 sites/s | 22,337 sites/s | v2.5 1.139x AR in these separate runs; no controlled certification |
| G2 FP32 mixture BPB | 5.0641; matched ablation C3 deterministic 4.8403 | 3.5561, deterministic 3.5552 | 2.5600 | Gap +0.9961 BPB; different runs and binaries |
| G3 generation | distinct2 .9646, invalid UTF-8 0, accuracy .0518 | .9370, 0, .1064 | .9500, .0234, .2676 | descriptive |
| G4 W4 | KL .000137, parity 16/16 | KL .0001663, parity 16/16; W4 BPB 3.5561 | KL .01729 | parity reported, full v2.5 packing coverage needs independent audit |
| G5 certificate | ratio 1.0255, accuracy .1784, flips 0 | accuracy .5326, flips 0; ratio not established here | not comparable | partial evidence |
| G6 visual | random MSE .008930, central .015975 | random .008900, central .015965 | random .030709, central .073393 | descriptive, not a complete gate evaluation |

The prior Eq. 10 fixed GF(16) aggregate diagnostic was 0.381105; the v2.5 FP32 deployed-map per-site diagnostic is 0.241090 over 1,024 sites, a numerical difference of -0.140015. These are different estimators, models and samples, so this difference is not a causal or like-for-like retention change. The initializer v2.4 receipt reports zero using the newer metric; it is not a trained-model comparison. The v2.5 measurement is in `Final_95.json`.

| Existing separate arm | FP32 mixture BPB | Difference from full | sites/s |
|---|---:|---:|---:|
| Full v2.5 | 3.556120 | 0 | 25,450 |
| No TwinHead | 3.552809 | -0.003311 | 26,693 |
| No Engram | 4.665250 | +1.109130 | 26,395 |
| No Sigsoftmax | missing | unavailable | unavailable |

The no-Sigsoftmax run was interrupted. Two prior removals already consumed approximately 60 seconds, exceeding the strict additional ablation budget if resumed. Each used 30 seconds, exceeding the requested 20-second arm limit. No interaction effects can be inferred. The large Engram association merits a matched factorial test, not a causal claim.

Next: implement resumable timed alternating slices and configurable short ablation duration; freeze one binary and manifest, repeat paired AR and v2.5 at 30 seconds total per arm, then a budget-compliant factorial with explicitly specified factors. Measure both retention variants on matched trained checkpoints and matched sites. Recheck all six gate thresholds and W4 coverage before any 220-second promotion. No new model weights were written under the project trees by this continuation; unrelated pre-existing weights exist in expedition and were left intact.
