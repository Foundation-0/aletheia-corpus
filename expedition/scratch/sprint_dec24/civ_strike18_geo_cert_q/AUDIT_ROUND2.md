# GeoCert-Q independent audit

The supplied release rejected all four certificates. Each expected digest was the string `0`. The sealed version accepts all four, including a new proof of nonpositive reservoir pressure and a ceiling valid throughout the parameter box.

## Baseline

Measurements used CPython 3.14.8 on Linux with CPU workers and no visible GPU. Times are wall seconds from the shell. Regeneration ran in a temporary copy. The comparison covered every byte of the four original files.

| Original check | Result | Seconds |
| --- | --- | --- |
| `python3 -I -B verify_geo_certs.py` | Exit 1, four pin mismatches | 0.165 |
| Same command with `--unpinned` | Exit 0, four accepted | 9.991 |
| `python3 -I -B geo_engine.py` and byte comparison | Exit 0, 4/4 identical | 23.325 |

The original directory contained the engine, verifier, integer hints and four JSON files. It lacked the mutation suite, release runner, checksum list and reader documents. The embedded hashes were valid. The generator reproduced the inputs accepted by the unpinned reader.

## Audit table

| Area | Original evidence or risk | Sealed result |
| --- | --- | --- |
| Independence | The reader already avoided the engine. Its optional partial path could use an unchecked schedule. | Removed partial acceptance. The fourth proof requires the third to pass. No generator or hint imports. |
| Inputs | The original decoder allowed noninteger number syntax. Some bounds tolerated nearly 2 MWh of slack. | Canonical bytes, integer JSON numbers, reduced rational strings, fixed plant and exact outward claims. |
| Hydraulic balance | The injector is algebraic. Reservoir, outlet and fault have storage. | Checked all three balances, both flow signs, leak directions and outward jumps. The injector uses a positive conductance and the reciprocal interval in reverse order. |
| Viscosity and heat | Cold water lowers fluidity. Capacity changes with stored water. | Recomputed the monotone quadratic, three conductance intervals and both capacity extremes. Verified advection, conduction, recharge and signed native water exchange. |
| Continuous safety | Endpoint sampling alone would miss excursions. | Exact affine barriers cover both ends of each face on 47,272 steps. Their width includes the enclosure error. Fault pressure and rock temperature have no jumps. |
| First law and work | Produced and injected masses can differ. | Integrated water balance and independent heat ledger overlap. The pump bound charges both injection and production. The instantaneous output checks use the least sale value and greatest injection cost. |
| Stress | The cold case combines fault pressure, shear and normal unloading. | At 45 kg/s the screen stays at or below −2601/2048 MPa. Coupled stress crosses after day 198621/128 and by day 1614547/1024. Final stress is at least 1369/1024 MPa. |
| Attribution | A pressure change alone could be mistaken for the main cause. | Thermal contribution [4125/2048,8281/4096] MPa exceeds the pressure contribution [607/1024,1225/2048] MPa. At frozen viscosity, thermal stress alone breaches by day 2207979/1024. |
| Cliffs | The reader allowed 1/100. Original permeability width was 5/703. | Raised node precision from 18 to 25 fractional bits. All three widths satisfy 1/256 with either denominator. The engine rebuilds trajectories at specified rational endpoints. |
| Coverage | Indexed cells already constrained positions. There was no explicit volume test. | Checked 8 × 4 × 4 closed cells and the full unloading interval. Exact volumes are 4/625 in three dimensions and 3/78125 in four. All shared faces meet. |
| Pressure balance | The original active tube admitted positive reservoir pressure, up to 31995/32768 MPa in the first cell. | Retained the active taper. Added one day of drawdown before injection and a staged temperature rise in the balanced plan. Every reservoir upper face in that plan is at or below zero. |
| Obstruction | Three parameter points alone do not prove a uniform bound. | Checked both permeability endpoints for reservoir flow, the largest injector conductance, nonnegative rock weights and the least restrictive admissible stress inequality. The common ceiling is 204,339 MWh. |
| Dual proof | Hints came from an offline numerical search. | Validated integer shapes, knot spans, signs, endpoint quadratics, all storage and boundary terms, 66 endpoint bounds and 6,102 temperature rectangles. No search accuracy is assumed. |
| Arithmetic | Truncating a general interval endpoint could narrow a bound. | Engine curvature inputs now round outwards. The verifier uses independent 42-bit interval series and exact integer face products. Parent curvature remains valid on subrectangles. |
| Release | Missing automation and pins made ordinary verification fail. | Three fresh generations, identical reports and bytes, 12 checked files and no cache directories. |

## Exact results

The transition tests use negative stress on the safe side and positive stress at a witness node on the other side. Every pair also meets the fracture and outlet limits.

| Input | Safe | Slip | Relative width | Safe stress upper bound in MPa | Slip by day |
| --- | --- | --- | --- | --- | --- |
| Friction | 1231/2048 | 615/1024 | 1/1231 | −29/4096 | 3727365/1024 |
| Rate in kg/s | 7861/256 | 126019/4096 | 243/126019 | −5/4096 | 3735553/1024 |
| Permeability factor | 2107/2048 | 2099/2048 | 8/2107 | −1/4096 | 3650 |

Net electricity bounds include all ten years. Each paired gain uses the unrounded lower energy of the new plan and upper energy of the baseline in the same cell. The negative startup bound for the baseline does not prove a deficit.

| Plan | MWh over box | MW floor | Minimum paired gain in MWh | Relative gain floor | CFS upper in MPa | Injector upper in MPa | Outlet lower in °C |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Fixed | [93523,98843] | −501/1024 | 0 | 0 | −65/1024 | 2557/512 | 346727/2048 |
| Active | [145219,169609] | 969/1024 | 49974 | 2623/5000 | −217/4096 | 33655/4096 | 307355/2048 |
| Balanced | [135796,153019] | 1823/2048 | 40552 | 4257/10000 | −539/1024 | 6011/1024 | 318757/2048 |

| Point | Simple ceiling in MWh | Dual ceiling in MWh | Active fraction | Balanced fraction | Tuned fraction |
| --- | --- | --- | --- | --- | --- |
| Adverse | 469325 | 173052 | 36922/43263 | 137479/173052 | 148439/173052 |
| Nominal | 555122 | 189039 | 159103/189039 | 145657/189039 | 166004/189039 |
| Favourable | 645969 | 204339 | 166831/204339 | 50390/68113 | 59014/68113 |

The adverse point alone caps the worst-case guarantee at 173,052 MWh. The active and balanced guarantees reach at least 145219/173052 and 33949/43263 of that limit. Against the all-box ceiling their fractions are 145219/204339 and 135796/204339. Neither ratio assumes that an optimiser can attain the upper bound.

## Release checks

| Check | Evidence | Result |
| --- | --- | --- |
| Pinned | 1,676,401 successful predicates, 117 tubes, 1,134,528 face tests | 4/4 in 2.103 s |
| Unpinned | 1,676,393 successful predicates with the same proof coverage | 4/4 in 2.003 s |
| Re-signed bodies | 75, 36, 71 and 60 for certificates 1 through 4 | 242/242 in each mode |
| Wire damage | Six corruptions per file, including invalid embedded hashes | 24/24 in each mode |
| Altered engine | Six generator edits with the correct plant echo | 6/6 in each mode |
| Faulty readers | Eight false rejection controls and one deliberate false acceptance with a temporary matching pin | 9/9 in each mode |
| Combined | The separate JSON replay reproduced both totals in 8.823 s | 281/281 pinned and 281/281 unpinned |
| Code and inventory | 15 prohibited code samples plus an extra, a changed and a missing file in scratch copies | 18/18 rejected |
| Full release runner | `-I -B`, `-I -O -B`, `-I -B -W error` on all scripts | 3/3 in 43.468 s |
| Prose | Strict duplicate checks on README, FINDINGS and METHODS | 0 failures, 0 warnings each |
| Seal | `sha256sum -c SHA256SUMS` | 12/12 |

The SHA-256 of the checksum list is `bcb859851ab656990b1b080a744ea6ad00bf39f7a1f320f9908ae70a8e715fc1`. The list excludes itself. This report sits outside the release directory.

## Scope

The example assumes one-way circulation, one fault, a fixed plant and the initial conditions in METHODS. The lower bounds use fixed schedules. The ceiling covers every admissible control, including feedback. Only the friction cliff has a global monotonicity proof. Timings depend on machine load. The results do not establish field safety or lifecycle emissions.

VERDICT: PASS
