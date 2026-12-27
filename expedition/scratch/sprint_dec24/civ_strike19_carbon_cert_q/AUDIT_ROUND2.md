# CarbonCert-Q release audit

On 27 December 2026, the sealed release passed all checks in 41.570 s on Linux with Python 3.14.8 and 16 logical CPUs available. All runs used CPU arithmetic with integers and fractions. The engine, verifier and mutation suite retain the saved implementation.

## Verification results

| Check | Evidence | Result |
| --- | --- | --- |
| Regeneration | 5/5 files identical before and after regeneration and in a clean temporary directory, including `PINS.json` | PASS |
| Standalone verifier | 4/4 accepted in 16.282 s, 39,093 continuous time steps and 3,000 design boxes | PASS |
| Independence | Seven standard library imports, zero engine imports. A copy without the engine accepted 4/4 with pins and 4/4 without answer pins. | PASS |
| Claim coverage | 998 rational values and 203 integer indices across the four claim sets. Input and answer hashes independently matched 4/4 each. | PASS |
| Standalone mutation suite | 14.828 s, 501 distinct changed bodies, distributed 94 / 58 / 176 / 173 across certificates 1 to 4 | PASS |
| Pinned | 501/501 rejected (100%), zero survivors | PASS |
| Unpinned | 501/501 rejected (100%) after recomputing the body digest, zero survivors | PASS |
| Engine faults | 8/8 rejected in each mode, included in the 501 | PASS |
| Verifier faults | 16/16 expected outcomes across both policies, separate from the mutations | PASS |
| JSON reader | 5/5 rejected, covering duplicate keys, nonfinite values and inexact number tokens | PASS |
| Syntax trees | 4/4 sources clean. Zero bare assertions, float or complex literals, forbidden calls or banned imports. | PASS |
| Extra negative checks | 14/14 invalid Python probes rejected. Both an added file and a changed file failed the manifest check in temporary copies. | PASS |
| Python parity | 3/3 complete reports identical under `-I -B`, `-I -O -B` and `-I -B -W error` | PASS |
| Final runtime | `run_all.py` exited 0 in 41.570 s against a 45 s limit | PASS |
| Prose | `README.md` and `FINDINGS.md` each exited 0 with 0 failures and 0 warnings under `--dupes --strict`. Findings has 34 lines. | PASS |
| Extra prose scan | Zero internal labels, home paths or em dashes in either document | PASS |
| Release tree | 11/11 hashes matched before and after the runner. Zero bytecode files or cache directories. | PASS |

## Certificate results

| Certificate | Answer SHA-256 prefix | Work checked | Certified bounds |
| --- | --- | --- | --- |
| 1. Hotspot and quench | `144a342690a7b567` | 12,951 steps | At 10,084 s the hotspot is ≥ 28783/250 °C and the mean through that time ≤ 47463/500 °C. Air peak ≥ 143057/1000 °C, inert peak ≤ 98079/1000 °C. |
| 2. Leak bracket | `9defce71f2754c1d` | 4,834 steps | At 99801/10000000 s⁻¹ the peak is ≤ 5221/50 °C. At 10019/1000000 s⁻¹ the peak is ≥ 146883/1000 °C. Relative width 389/100190 < 1/256. |
| 3. Climate box | `02c08ee1c568d3a3` | 21,308 steps | 50/50 cells, volume 9/50000, 105 matched internal faces. Heat saving ≥ 347/1250 (27.76%) and equivalent saving ≥ 21/10000 (0.21%). Zero staged temperature or loss violations. |
| 4. Energy floor | `8466743804af3716` | 25 × 20 × 6 = 3,000 boxes | Minimum floor 4881/1000 and maximum upper bound minus local floor 2527/500 GJ equivalent per tonne of CO₂. Bound ratios range from 7382/4965 to 10039/4985. |

The verifier fixes the physical problem independently of the answer hashes. It recomputes the temperature, oxygen, loading and loss bounds from the inputs. Its own interval calculations check the hot trajectories and climate cells. The floor calculation checks membership of the staged cycle and recomputes the staged energies before comparing the two certificates.

The leak result covers two exposures of 12,672 s. The lifetime estimates assume repeatable conditions. The floor applies to the specified loading, temperature, pressure, recovery and work constraints. The tests establish properties of this model and provide no plant calibration.

## Fault coverage

The 501 changes comprise 305 numerical claims, 116 model inputs, 28 encodings, 28 schema changes, 16 partition changes and eight faulty engine outputs. The faulty engines removed oxidation heat, collapsed the zones, reversed an activation bound, omitted water duty, granted free recovery, removed sensible costs, dropped climate coverage or allowed unlimited recovery.

For each certificate the suite temporarily trusted a changed answer digest to isolate a false numerical bound. Disabling the bound check admitted the false answer. Restoring it rejected the answer again. Separate stale-digest controls showed that disabling the body hash still left the answer pin effective. These control cases are excluded from the 501.

## Release history and seal

The saved baseline log records one acceptance and three rejections in 20.810 s. The failures involved the mean temperature, a climate loss bound and the staged energy comparison. The original mutation run stopped on the rejected baseline in 25.119 s. The earlier regeneration matched in 16.431 s. The continuation used the saved fixes.

The sequential runner took 37.179 s before the documents were added and 52.323 s on the first complete seal under heavier load. The revised runner overlaps temporary regeneration with three isolated Python processes. Each performs its own full calculation and fault tests. Only the temporary copy writes certificates. Wall time depends on CPU contention.

`SHA256SUMS` lists four Python sources, five JSON files and two Markdown files. It excludes itself. This audit sits outside the release directory. The SHA-256 of the final manifest is `c92a7713332056a59c003b6e597f3632c41907d6bb0e993eb62bf167e16719a0`.

VERDICT: PASS
