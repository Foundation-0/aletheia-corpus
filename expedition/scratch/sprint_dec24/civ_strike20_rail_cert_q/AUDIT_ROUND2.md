# RailCert-Q independent release audit

The sealed release passes the supplied mathematical tests. The claims apply to the stated passive braking model. They do not establish operating limits for a railway.

## Execution record

Tests ran on 27 December 2026 with Python 3.14.8 on Linux, 16 logical CPUs and CUDA disabled. Wall times include output capture and use shell timestamps in nanoseconds. The runner itself imports no timing module.

| Command in `deliverable/` | Wall time (s) | Exit | Result |
|---|---:|---:|---|
| Original `python3 -I -B run_all.py` | 22.190084770 | 0 | Passed original tests |
| Final `python3 -I -B run_all.py --seal` | 26.624026811 | 0 | Rebuilt and sealed |
| Final `python3 -I -B run_all.py` | 21.668577663 | 0 | Passed within 45 s |

The original runner reproduced all five JSON files in three modes and reported four verified certificates, 58,996 sampled divisions and 11 correct checksums. Its mutation totals were 104, 103, 130 and 124. Six pairs produced identical payloads, leaving 455 distinct cases. Two of 26 sabotages stopped inside the engine. The runner tested mutations in one mode.

## Corrections and evidence

| Check | Correction | Result |
|---|---|---|
| Time steps | Integrated each ramp twice | PASS |
| Space steps | Bounded speed across the whole strip | PASS |
| Arrival time | Used earliest arrival for full build | PASS |
| Switch | Rejected unresolved trip intervals | PASS |
| Independence | Replayed all four certificates at double spatial resolution | PASS |
| Bounds | Required exact containment | PASS |

The time solver bounds speed throughout each step for power, work, cutoff and the final partial step. The space solver directs the loss estimate upwards and applies a single ceiling to each force product. Its latest arrival bound plus remaining braking time puts every coordinated stop below 56 s, inside the 90 s load window.

The verifier imports no engine code and has its own constants. An unpinned replay at double spatial resolution accepted all 26 work partitions. Every upper claim must cover the independent upper bound. Every lower claim must lie below or at the independent lower bound. Width limits only reject loose claims.

The time solver uses 40 fractional bits. The space solver uses 48. On each strip the upper speed path bounds arrival time below and the lower path bounds it above. After ramp onset the clipped ramp is concave, so its endpoint chord bounds its mean below. Before saturation the positive part is convex, so the chord bounds its mean above. Strips crossing a corner use conservative limits.

The two solvers need not produce identical enclosures. A trial with narrower energy intervals triggered rejections in certificates 1, 3 and 4. The release widens those published sums outwards and keeps strict containment. Four tests move a stop bound inward by one unit of the verifier's grid from its independently computed endpoint.

## Corridor physics

The bus current is net injection divided by voltage. Substituting it into V = 3450 + RI yields V(V-3450) = R(P_regen-P_load). On the upper branch, equality at 3600 V is allowed. The worst coordinated R is 17/25 ohm. The no-injection load product 2720000 is below the 2000 V limit product 2900000. Capped injection cannot exceed 3590 V.

The follower's effective mass is 27m/25. The verifier integrates Davis drag 2500 + 60v + 6v² and grade work. Overlap rises, stays full and falls at the four positions 300, 500, 550 and 750 m. The trip occurs before the patch. It causes 3/2 s of zero brake effort, then a 1 s ramp. The patch limits the restored effort.

The lead starts with its brakes engaged. Its deceleration bounds the follower's from above, so the minimum separation is final. I added a feasibility check using dry adhesion 13/50 for the lead, the same patch friction and no lead injection. The original prescribed lead motion is unchanged. A lead with the follower’s dry coefficient would lack the required adhesion.

| Certificate 1 | Verified quantity | Result |
|---|---|---|
| Nominal screen | 447 m gap, lead travel 86400000/135053 m, nominal stop 8540/9 m | 167565599/1215477 m clear |
| Full demand | Trip in [73/64,149/128] s, stop in [17843/16,17855/16] m | Clearance ≤ -61451623/2160848 m |
| Capped | 25130000/29 W, stop in [16773/16,8389/8] m | Separation ≥ 305/8 m |
| Penalty | Same demand and track | ≥ 1065/16 m |

For the capped stop, kinetic energy is 172800 kJ. Grade work is in [822715650/40001,822960900/40001] kJ. Mechanical regeneration is in [41631,41708], drag in [9646,9655] and friction in [141934,142144] kJ. The verifier obtains friction by energy balance independently of the engine's force integral.

| Certificate 2 | Failing input | Safe input | Width | Failing clearance upper bound (m) | Safe clearance lower bound (m) |
|---|---:|---:|---:|---:|---:|
| Patch friction | 9749/204800 | 9779/204800 | 30/9779 | 21470919/2160848 | 21741025/2160848 |
| Gap (m) | 971/2 | 486 | 1/972 | 5401493/540212 | 21741025/2160848 |
| Resistance (ohm) | 351/2048 | 175/1024 | 1/351 | -45784221/1080424 | 82514875/2160848 |

Each width is the difference divided by the larger endpoint and is below 1/256. Safe means at least 10 m clearance here. Neither friction endpoint trips. Both gap endpoints trip. These are continuous crossings. On the resistance axis, a 4 MW load permits full regeneration at the lower resistance. The higher resistance causes a trip and collision.

The pre-trip path is common to all resistances in this bracket. Raising resistance can only advance first crossing. After full build the maximum power product declines because the speed loss dominates resistance growth. The verifier bounds both ramp impulses and integrates the wet adhesion deficit. Even the limiting trip misses the clearance target, so the switch produces a jump.

## Cell guarantees

Both tables contain all 128 closed products on an 8 × 4 × 4 × 1 grid. Each row now includes the full [2/5,3/5] ohm interval. Every expected product appears once. This proves disjoint interiors and coverage including shared faces. The total volume in friction, half-angle tangent, kg and ohms is 64/25.

| Certificate 3 | Minimum throughput gain | Minimum net energy cut |
|---|---:|---:|
| Uniform baseline | 511/1991 | 67930725/201792904 |
| Tripping baseline | 247/9228 | 83797233/162746000 |

The controller stops within 17639/16 m. With a stationary rear, train length 200 m and reserve 10 m, capacity is at least 2304000/20999 trains per hour. The controller takes at most 9/10 of available adhesion across every overlap. No cell permits contact, slide or a trip under this policy. Throughput compares one safe headway per cell.

Uniform braking has the same specific effort at equal times, so grade and mass order speed and recovery even at cutoff. This justifies the original single-corner upper bound. For full demand the lightest train trips by full build even on the most receptive unloaded feeder. Its source return is at most 1350 kJ. The release adds this second energy comparison.

The cycle uses common level acceleration and incremental source credit with the neighbour's own demand removed. The verifier bounds that credit from the difference of the two bus equations. It checks positive baseline net costs before dividing. The calculation excludes loss of the scheduled load, axle dynamics and station dwell.

## Necessary bounds

| Certificate 4 | Exact result | Scope |
|---|---|---|
| Headway floors | 16451/640 to 1903/64 s | Necessary for whole cells |
| Fraction of throughput ceiling | 17851/19754 to 17519/19028 | Certified rate divided by the cell ceiling |
| Shortest stop at the hardest corner | [15673/16,15681/16] m | 220000 kg, q = 1/125, friction 1/20 |

All controllers satisfy zero initial effort for 1 s, a linear 1 s ceiling on the fraction of adhesion, passive braking until first stop and the stated bus and efficiency laws. Maximum braking minimises speed at each distance and maximises arrival time. This simultaneously bounds the available force and the recoverable force limited by power divided by speed.

| Brake heat at the hardest corner | Distance budget (m) | Bound (kJ) |
|---|---:|---:|
| No neighbour, any feeder in the box | 17639/16 | ≥ 6891496933403/62504000 |
| Coordinated controller | 17639/16 | ≤ 7525863321/125008 |
| Any coordinated policy at 3/5 ohm | 329301/320 | ≥ 4595260680533/250016000 |

The heat floors credit full recovery down to rest within the power limit and full dry force over the remaining distance. The speed cap follows from coasting and residual work. Multiplying the upper endpoint of the shortest stop by 21/20 fixes the earlier use of a lower endpoint that omitted part of the 5% class. Neither floor applies to unrestricted coasting distances.

## Fault tests and seal

| Distinct payloads | Original pins | No pins | Updated pins |
|---|---:|---:|---:|
| Certificate 1 | 120/120 | 120/120 | 120/120 |
| Certificate 2 | 110/110 | 110/110 | 110/110 |
| Certificate 3 | 146/146 | 146/146 | 146/146 |
| Certificate 4 | 146/146 | 146/146 | 146/146 |
| Total | 522/522 | 522/522 | 522/522 |
| Sabotaged engines | 26/26 | 26/26 | 26/26 |

All 522 mutations changed distinct payloads. Of these, 178 repaired related fields. Original pins had to reject the changed digest. Removing or replacing the pins had to produce the same substantive rejection. All 26 sabotaged engines supplied changed outputs to the verifier. No engine refusal counted as a kill.

All 12 verifier faults were exposed with and without pins. Eight altered physics on genuine data. Four disabled checks and accepted a targeted mutant on the affected slice. Separate controls covered four digest corruptions, four invalid pin tables and nine invalid JSON inputs. The standalone suite replayed all genuine cells in both modes.

| Release check | Evidence | Result |
|---|---|---|
| Regeneration | Five files byte-identical in each of three modes | PASS |
| Output parity | Engine, independent verifier and mutation logs identical across modes | PASS |
| Static checks | Four files clean. A scratch copy flagged all 14 injected lines. | PASS |
| Arithmetic | 4205 canonical rational values, zero inexact literals or banned imports | PASS |

The modes were `-I -B`, `-I -O -B` and `-I -B -W error`. Each ran the full independent verifier. The paired mutation run repeated genuine controls for the targeted cells. The runner sampled 15990 divisions. Separate instrumentation exercised all 151 true division sites in the engine, verifier and tests. Each used at least one Fraction and only integer or Fraction operands.

| Documentation and files | Evidence | Result |
|---|---|---|
| README.md | Strict duplicate gate exit 0, zero failures and warnings | PASS |
| FINDINGS.md | 34 lines, same gate exit 0, zero failures and warnings | PASS |
| Reader text | No prohibited identifiers, home paths or em dashes | PASS |
| SHA256SUMS | All 11 payload files present once and verified, zero bytecode caches | PASS |

Recheck from `deliverable/` with `python3 -I -B run_all.py` and `sha256sum -c SHA256SUMS`. The manifest excludes itself. This report is outside the release directory.

| Manifest | SHA-256 |
|---|---|
| Original | `30d57e315182b98d92814aa68211258c9274f83e0ba49923149873d68bb383b3` |
| Sealed | `b8797ade6ed0ef95c8da895f9831be224bf3ddcbe6b282d4a14f45463faaa58e` |

VERDICT: PASS
