# AeroCert-Q independent audit

Scope covers the four Python files, four certificate bodies, two reader documents and release manifest. Verdicts concern the specified mathematical model. Instantaneous tracking, the rotor inflow law, the VRS guard, the pre-contact acceleration limit and the electrical trip response remain assumptions. No aircraft was tested.

## Baseline

Removed one stale bytecode directory. Inspected the original specification, scripts, schedules, witness tracks, claims and digests. Python 3.14.8 ran on CPU with isolation and bytecode disabled. Wall times below come from the shell.

| Original command after `python3 -I -B` | Seconds | Outcome |
| --- | ---: | --- |
| `run_all.py` | 74.611 | Exit 1 after parity. Missing FINDINGS.md left an empty manifest. README.md was absent and omitted from the manifest code. |
| `aero_engine.py --out <temporary directory>` | 9.959 | Exit 0. All four files reproduced byte for byte. |
| `verify_aero_certs.py` | 3.548 | Exit 0, four accepted. |
| `verify_aero_certs.py --unpinned` | 3.628 | Exit 0, four accepted. |
| `mutation_tests.py` | 14.426 | Exit 0, 281/281 rejected per mode. Verifier guard removals were diagnostic only. |

## Proof checks and repairs

| Check | Evidence and changes |
| --- | --- |
| Trim | Added six-rotor incoming level flight, including bus and thrust checks. Rechecked pitch, roll, alternating yaw and both pair sums. Zero yaw forces rotor 3 off. Equal pair splitting is a choice. Removed the uniqueness claim and bound reported splits to actual power witnesses. Checked spin invariance under quadratic drag. |
| Time | Integrated constant accelerations exactly. Nonnegative sink and forward speed bound each step by its endpoints. Added rejection of early contact. At touchdown the escape has speed components (3/4, 31/16), downward acceleration 13/48 and positive reserve. The vertical baseline ends at (0, 31/16) if tracked. |
| Airflow | Rechecked signed drag, force norms, projection signs, tangential speed through zero, density extrema, the increasing inflow branch and the zero-power clamp. Verified both VRS alternatives and spin on failure tracks too. Corrected the vertical exclusion proof to use the minimum air-relative sink 5/2 with the nominal downdraft. |
| Rounding | Safe power uses maximum thrust and normal velocity, minimum density and minimum tangential speed. Loss bounds reverse them. Found no inward bracket in the shipped witnesses. Independently tested 1,330 square-root enclosures over seven precisions, including exact squares and adjacent integers. |
| Battery | Rechecked both voltage branches by squaring against the discriminant. Required a strictly positive discriminant on safe tracks and removed an unbounded voltage decrement near coalescing roots. Charge bounds use end-charge voltage below and starting-charge voltage above. The first-crossing argument bounds the full step with no Euler approximation. |
| Certificate 1 | Verified surplus 3671/3924, static final charge 5452151/16056320 and an intact 288-step prefix. At 2569753/32768 m even the convex minimum across four vertical yaw-locked rotors cannot fund a later crossing of sink 33/16. The flare cannot sustain 34 V at 2943/256 m. A separate 3/20 ohm hover stress gives discriminant at most -12460945896385/73014444032 V². |
| Certificate 2 | Replaced the last-step-only fall argument with the minimum height over all possible earlier trips. With thrust cut, drag below 3 m/s costs at most 1 m/s². Each failure has enough height for impact at least 3 m/s. Upper power witnesses exclude prior charge exhaustion and distinguish cutoff from loss of the quadratic root. |
| Sharpness | Refined only the binding phases. Relaxed mass width fell from 24/3655 to 17/7282 and gust width from 4/833 to 1/416. All ten widths are at most 3/1157, or 3/1154 using smaller endpoints. The nominal relaxed resistance pair is 2357/16384 safe and 2359/16384 failed. These are proved outcomes for fixed commands. |
| Attribution | Independently propagated a charge floor using upper power divided by 34 V until the first trip. Compared each load with capacity at 34 V and at the peak rotor's required voltage. Nine cases exclude prior saturation. The relaxed mass case excludes prior cutoff. The impact conclusion depends on cutting thrust on the first infeasible command. |
| Certificate 3 | The original baseline used a fixed gust profile while escape allowed arbitrary gust histories. Both now cover the same histories. Required the exact 8 × 8 × 2 × 2 Cartesian grid, integer indices excluding booleans, 256 unique cells, 729 vertices and complete interval proofs. Rechecked both schedules and all reductions. |
| Reserve | Every cell gains at least 21/512 in charge and at least 138/1043 relatively. The common escape charge is 905/2048. One worst baseline cell fails at 261/512, so the reserve gap for the whole box exceeds 139/2048. The minimum certified escape terminal charge over the cell-specific runs is 214117949799/1099511627776. |
| Independent corner calculation | Reconstructed 141,312 endpoint force states from raw schedules, including both wind extremes. Used the sign of a rational linear expression in the exact force norm to test 379,904 inflow and VRS cases. Checked 48,640 safe and 22,016 loss bus endpoints plus 97,280 thrust limits. All passed. Interior coverage comes from the interval proof. |
| Certificate 4 | Strengthened the power floor with an axial tangent and an oblique-flow inequality. Verified all three cubic factorizations, derivative signs through speed ratio 13/8 and the dual coefficient of opposite thrust. The proof uses only pair sums and nonnegative thrust, so it includes asymmetric trims. Rechecked hover bounds, maximum power transfer, cutoff and inverse voltage curve. |
| Ceiling | The last airborne state requires at least 18543/80 N and electrical power P of at least 52663567124632693974213701/21858196082811796979712 W. At this floor, half charge implies R ≤ 2025/(4P), tightened to 374/P by the cutoff. The same schedule reaches fraction 2357P/6127616 nominally and P/2992 across the box relative to that nominal ceiling. |

## Independence and release checks

The independent verifier imports only standard library modules. It reconstructs forces and checks witness inequalities. Isolated verification of certificate 4 previously trusted certificate 2. It now replays certificates 2 and 3, checks both digests and compares controller phases. Re-signing both ends of either link and replacing the pins still failed on physics or coverage in 4/4 trials.

Moved production fault switches into the tests. Fixed a reversed-root injection that also broke bus generation and a ceiling test that hit the width guard first. The obstruction control now biases the support function itself. No generation error, crash, duplicate or unchanged payload counts as a kill.

Each mode rejected 298/298 distinct mutations, including 290 re-signed and eight digest attacks. All 29 engine faults were rejected. Nine isolated verifier faults admitted their intended invalid witnesses in both test configurations. All eight direct guard controls passed and all 33 rejection codes were exercised. All four originals passed in both modes.

Checked syntax trees, numeric tokens and imports. No bare assertions, inexact numeric literals, prohibited calls or banned imports were found. Strict prose checks returned zero failures and zero warnings for both reader documents. FINDINGS.md has 31 lines. The runner checks the inventory and writes the manifest atomically. Altering or removing README.md in a test copy failed without changing the manifest.

On disk, a re-signed 44 V incoming bound failed the pin check and independently failed bus balance. Lowering the valid incoming bound by 1/262144 V and re-signing passed unpinned verification while failing the original pin. Duplicate keys, NaN, exponent notation and an extra certificate were rejected.

The verifier counted 1,102,672 guard evaluations pinned and 1,102,668 unpinned per interpreter mode. The combined 2,205,340 includes parsing and repeated witness checks. The independent endpoint calculations above are separate.

| Full release run | Wall seconds | Result |
| --- | ---: | --- |
| `python3 -I -B run_all.py` | 127.622 | PASS |
| `python3 -I -O -B run_all.py` | 125.587 | PASS |
| `python3 -I -B -W error run_all.py` | 95.730 | PASS |

All three runs produced identical stdout, certificate bytes and manifests. Each ran the generator, both verifier modes, mutation tests and hygiene checks across all three interpreter configurations. All 10 files passed `sha256sum -c SHA256SUMS`. No bytecode files or cache directories remain.

SHA256SUMS has SHA-256 `1052ebb03b0166a12deaeb49a2be0138848828c27e8ebfa029dcef845f4b0b5d`. No open defects remain within the stated model and release scope.

VERDICT: PASS
