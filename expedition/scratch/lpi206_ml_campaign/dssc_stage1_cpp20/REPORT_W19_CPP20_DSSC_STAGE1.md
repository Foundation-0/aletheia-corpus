# W19 CPP20 DSSC Stage-1 measured report

**Result: PASS.** 100/100 audited gate checks passed, 33/33 distinct mutant checks detected in both engines (66/66 engine-specific detections). All 96 valid Full discrete runs succeeded. All 64 Full B2 cases met every specified metric gate. Three scientific traces per implementation and all three isolated audit modes reproduced exactly.

## Build and protocol

- Host: Intel Core i9-11900H, 8 physical cores, 16 logical CPUs, AVX-512F, 48 KiB L1d and 1.25 MiB L2 per core, 64-byte cache lines.
- Compiler: GCC 16.2.1 20260810. Interpreter: CPython 3.14.8. Build exited 0 with empty compiler diagnostics under the required warning flags.
- Build command: `TMPDIR="$PWD" g++ -std=c++20 -O3 -march=native -fopenmp -ffp-contract=off -Wall -Wextra -Werror dssc_stage1.cpp -o dssc_stage1`.
- Timing uses a monotonic clock, three warmup batches, doubling repetitions from one until calibration reaches 100 ms, then 11 paired samples alternating Python/C++ order. C++ one-thread samples are collected separately. Nearest-rank p95 is the maximum of 11 samples. Quartiles use inclusive interpolation.
- Original affinity [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], selected one logical CPU per physical core [0, 1, 2, 3, 4, 5, 6, 7]. OMP_PLACES=cores, OMP_PROC_BIND=close, OMP_DYNAMIC=false, OMP_WAIT_POLICY=PASSIVE. The parallel worker reported eight threads. The serial worker reported one thread.
- Persistent subprocesses run one active timing batch at a time. Fixture construction, process startup, trace formatting, disk I/O, scientific controls and checksum consumption are outside measured time. State reset, scans, runtime checks and in-memory trajectory writes are inside measured time. Existing host background processes were visible in the process snapshot in benchmark.json. An exclusive machine reservation was unavailable, so the timing is an observed shared-host measurement.
- A uses two flat fixed-capacity banks, checks the full packed tag tuple before reads, and publishes after the private verifier. B2 fuses independent mode updates into a fixed flat arena. Each mode reads only its own old coefficient and immutable forcing, so this fusion preserves the synchronous map. The affine DC projection runs before each mode is committed. Each C++ scan uses fixed-size arrays and stack storage, with no heap allocation in the scan loops. B2 uses six active AVX-512 binary64 lanes for the target/blend operation with separate multiply and add instructions.
- Science covers 864 A case/arm tuples (including all 96 skip/dense pairs and all 96 instances of each A control), five B1 arms, and 960 B2 case/arm tuples. There are 302 high-band modes, two unit modes and DC. B2 dense shadow evaluates all three primary arms for every seed/task, retains each fixed-order checksum, and matches the selected arm trace; work is 43,920 counted stream-mode proposals per shadow case.
- Python uses stdlib scalar arithmetic, lists and array serialization. All exact isolated fixtures use Fraction in Python and bounded rational integer arithmetic in C++.

## Suite A: anchored cycles, 24 scans

Each row below summarizes 32 seeds. V counts failed rows including missing operands. Counts are per instance, including proposals and verifier/prefix row probes. The two fault-injection arms may terminate early. A best-latched V equal to the total row count indicates no smaller fully latched V was observed.

| N | Arm | Ticks | Final V | Best all-latched V | Masks | Wrong | Complete tick | Transitions | Max/site | Tail | Proposals | Row probes |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 64 | naive | 24 | 32 | 32 | 0 | 16 | 0 | 64 | 1 | 0 | 1536 | 2496 |
| 64 | remask | 24 | 80 | 32 | 64 | 0 | 0 | 1536 | 24 | 512 | 1536 | 2304 |
| 64 | local | 24 | 80 | 32 | 64 | 0 | 0 | 1024 | 16 | 384 | 1536 | 2240 |
| 64 | full | 24 | 0 | 0 | 0 | 0 | 8 | 96 | 3 | 0 | 160 | 4488 |
| 64 | dense | 24 | 0 | 0 | 0 | 0 | 8 | 96 | 3 | 0 | 1536 | 4488 |
| 64 | rotated | 24 | 32 | 32 | 8 | 8 | 0 | 72 | 2 | 0 | 160 | 3024 |
| 64 | blind | 24 | 32 | 32 | 0 | 16 | 0 | 64 | 1 | 0 | 1536 | 4824 |
| 64 | stale | 2 | 32 | 32 | 0 | 16 | 0 | 64 | 1 | 0 | 128 | 208 |
| 64 | infeasible | 8 | 1 | 1 | 0 | 0 | 0 | 96 | 3 | 0 | 512 | 1160 |
| 128 | naive | 24 | 64 | 64 | 0 | 32 | 0 | 128 | 1 | 0 | 3072 | 4992 |
| 128 | remask | 24 | 160 | 64 | 128 | 0 | 0 | 3072 | 24 | 1024 | 3072 | 4608 |
| 128 | local | 24 | 160 | 64 | 128 | 0 | 0 | 2048 | 16 | 768 | 3072 | 4480 |
| 128 | full | 24 | 0 | 0 | 0 | 0 | 8 | 192 | 3 | 0 | 320 | 8976 |
| 128 | dense | 24 | 0 | 0 | 0 | 0 | 8 | 192 | 3 | 0 | 3072 | 8976 |
| 128 | rotated | 24 | 64 | 64 | 16 | 16 | 0 | 144 | 2 | 0 | 320 | 6048 |
| 128 | blind | 24 | 64 | 64 | 0 | 32 | 0 | 128 | 1 | 0 | 3072 | 9648 |
| 128 | stale | 2 | 64 | 64 | 0 | 32 | 0 | 128 | 1 | 0 | 256 | 416 |
| 128 | infeasible | 8 | 1 | 1 | 0 | 0 | 0 | 192 | 3 | 0 | 1024 | 2320 |
| 256 | naive | 24 | 128 | 128 | 0 | 64 | 0 | 256 | 1 | 0 | 6144 | 9984 |
| 256 | remask | 24 | 320 | 128 | 256 | 0 | 0 | 6144 | 24 | 2048 | 6144 | 9216 |
| 256 | local | 24 | 320 | 128 | 256 | 0 | 0 | 4096 | 16 | 1536 | 6144 | 8960 |
| 256 | full | 24 | 0 | 0 | 0 | 0 | 8 | 384 | 3 | 0 | 640 | 17952 |
| 256 | dense | 24 | 0 | 0 | 0 | 0 | 8 | 384 | 3 | 0 | 6144 | 17952 |
| 256 | rotated | 24 | 128 | 128 | 32 | 32 | 0 | 288 | 2 | 0 | 640 | 12096 |
| 256 | blind | 24 | 128 | 128 | 0 | 64 | 0 | 256 | 1 | 0 | 6144 | 19296 |
| 256 | stale | 2 | 128 | 128 | 0 | 64 | 0 | 256 | 1 | 0 | 512 | 832 |
| 256 | infeasible | 8 | 1 | 1 | 0 | 0 | 0 | 384 | 3 | 0 | 2048 | 4640 |

Full completes at tick 8 for all seeds at every N. It makes 12 transitions per eight-site block, at most 3 per site, with zero changes in the last eight ticks. Aggregate V reduction versus naive is 100% at each N. Remask makes 24N transitions and local makes 16N; both end masked, with best fully latched V=N/2. Dense Full has exactly the same decisions and row probes as skip Full. Rotating the same compute schedule one site right leaves V=N/2 and fails to complete. Blind verifier falsely releases wrong labels; stale and infeasible controls withhold publication.

| N | Aggregate naive V | Aggregate Full V | Dense proposals, 32 seeds | Full proposals, 32 seeds | Saved |
|---:|---:|---:|---:|---:|---:|
| 64 | 1024 | 0 | 49152 | 5120 | 89.5833333333% |
| 128 | 2048 | 0 | 98304 | 10240 | 89.5833333333% |
| 256 | 4096 | 0 | 196608 | 20480 | 89.5833333333% |

P1 control, changes at K=12 and K=24: 24 and 48. The ranked variant makes six changes and ends (1,0,1).

## Suite B1: non-normal generator

| Arm | Peak norm | Peak energy | Final energy | Positive energy increments |
|---|---:|---:|---:|---:|
| vanilla | 2.0023640762723649 | 4.0094618939460815 | 1.8346532460411946 | 7 |
| lap | 1.9954528819059676 | 3.9818322039068317 | 1.9649253850600352 | 7 |
| full | 1 | 1 | 0.061520232156013259 | 0 |
| raw_m3 | 2.0550452069031011 | 4.2232108024154096 | 1.8251699387171609 | 6 |
| shift_linear | 1 | 1 | 0.063394393188500209 | 0 |

Full peak norm reduction is 50.059032128582% (gate >=30%), with zero energy increases and final energy 0.061520232156013259 in [0.060, 0.063]. The isolated raw and symmetrized half-step energies are 13/2 and 29/16. The symmetrized step still expands the common direction by energy factor 49/16. Shifted quarter-step eigenvalues are 7/8 and -3/8. This experiment measures stabilization of the shifted generator.

## Suite B2: manufactured 64x64 cosine fields

For each arm the table gives the maximum across all 64 seed/task cases for error, high-band energy, spread, forbidden fraction and DC. Keep is the minimum across cases. Both the potential and vortical task use the prescribed physical subspace. All non-DC energy is weighted by 1/2.

| Arm | Error | High E | Mean keep | Spread | Forbidden fraction | Max DC | Max unprojected DC |
|---|---:|---:|---:|---:|---:|---:|---:|
| vanilla | 3.2616931330546568 | 8.9100793991639637 | 1.25 | 2.3525198497909834 | 0.49423233342537165 | 0 | 0.0003662109375 |
| lap | 0.42175729268808526 | 0.43974387071806958 | 1.1753902662993572 | 0.22747499430945328 | 0.24001106707280487 | 0 | 0.0003662109375 |
| full | 0.0027686762959255253 | 4.1566077859274198e-05 | 0.94031221303948587 | 0.0055096418732782405 | 4.6499417602625182e-38 | 0 | 0.0012609023573304512 |
| no_comb | 0.0033808587262897567 | 4.1566077859274185e-05 | 0.94031221303948587 | 0.0073461891643709556 | 5.9094222320693106e-38 | 0 | 0.0012609023573304512 |
| no_honey | 0.030316885662316679 | 4.1566077859274178e-05 | 0.94031221303948564 | 0.088154269972451904 | 5.2254880735314068e-38 | 0 | 0.0012609023573304512 |
| no_hodge | 0.23786101789505845 | 8.4431095651650329e-05 | 1.1753902662993574 | 0.0055109408132113236 | 0.19969535073397243 | 0 | 0.0012609023573304512 |
| no_affine | 0.034018676295925455 | 4.1566077859274198e-05 | 0.94031221303948587 | 0.0055096418732782405 | 4.5006621252279755e-38 | 0.09375 | 0.09375 |
| no_gain | 1.115713049895491 | 3.3412797746864733 | 1 | 0.005859375 | 4.2730042257559944e-33 | 0 | 0.0012609023573304512 |
| p1 | 0.057722804776397942 | 0.16490395151927642 | 0.94031221303948587 | 0.0055096418732782405 | 2.7857602100107309e-34 | 0 | 0.0012609023573304512 |
| linear | 0.0027686762959255162 | 4.1566077859274205e-05 | 0.94031221303948609 | 0.0055096418732782535 | 1.6804777405542752e-37 | 0 | 0.0003662109375 |
| vanilla_m3 | 3.2616931330546559 | 8.910079399163962 | 1.25 | 2.3525198497909834 | 0.49423233342537182 | 0 | 0.0012609023573304512 |
| lap_m3 | 0.42175729268808548 | 0.43974387071806958 | 1.1753902662993574 | 0.22747499430945317 | 0.24001106707280503 | 0 | 0.0012609023573304512 |
| nu1 | 0.25048829492859226 | 4.1035782330956837e-08 | 0.25 | 0.00146484375 | 3.0176012926831643e-40 | 0 | 0.0012609023573304512 |
| nu2 | 0.44466146175358329 | 1.0260752188129256e-08 | 0.1111111111111111 | 0.00065104166666666674 | 2.0122412722408116e-40 | 0 | 0.0012609023573304512 |
| wrong_hodge | 1.2350923415991395 | 4.286501779237628e-05 | 0.23507805325987161 | 1.2989399331023073e-06 | 1 | 0 | 0.0012609023573304512 |

Full high/lap ratio ranges from 9.4523381966415612e-05 to 9.4523381966415667e-05, below 0.01. Worst error/best baseline ratio is 0.0065646198510979324, below 0.8. The keep range is 0.94031221303948587, and the reference error range is 0.0027686762959255097 to 0.0027686762959255253. Maximum forbidden fraction is 4.6499417602625182e-38. DC is exactly zero after every Full projection, with positive unprojected drift. The full proposal count per case is 14,640.

The unit-mode gain is 32/33, and the matched operating amplitude selectivity at k=8 is 1376/11 (129*32/33). At nu=1/2 the separate k=4 test gives gains 6 and 86 in selectivity with only 4/9 low-band energy retention. Removing the comb increases spread while this particular fixture can still satisfy the principal error gate. Removing Honeycomb, Hodge, gain or the DC interlock produces the corresponding measured guard failure. Using p=1 leaves excess high-band energy. Wrong-Hodge on the vortical task deletes the desired common component. Linear and M3 clocks tie within numerical tolerance on midpoint-integrated linear forcing, including the two baseline clock nulls.

## Matched parity and repeatability

| Suite | Scalars checked (trace + metadata) | Discrete mismatches | Max absolute continuous error | Trace SHA-256 |
|---|---:|---:|---:|---|
| A | 26,592,224 | 0 | 0 | `3b4360f3b1bfefe871e0db3d059621abcb27f7e1f0e1c379af1a9e9f2b1c3814` |
| B1 | 605 | 0 | 0 | `29162a2e1952987d2c90adda4b30f109dfe307e5641f48a37871bedcd178497d` |
| B2 | 84,460,800 | 0 | 0 | `b6c237e03a3688563d27de8fa192fc06ef309e336e17abd34bbd6d09c6b083e1` |

All C++ and Python trace sidecars are byte-identical, including signed binary64 payloads. The independent auditor checks finite scalars, complete case keys, lengths, per-site decisions, row witnesses, rank monotonicity, rotated mask schedule and skip/dense equality. B1 and B2 use absolute tolerance 1e-12 against the gates; observed cross-implementation difference is exactly zero. The full batch checksums also match the science traces, including 4096 independently recorded B1 repetitions.

The three runs of each engine reproduced the science JSON and all three binary traces, as recorded in science_repeatability.json. The R4 audit modes `-I -B`, `-I -O -B` and `-I -B -W error` each exited 0 and generated identical stdout.

R4 SHA-256: `3892a9ec160fd2b670e0f452bd8965393677b3aadf310eaa6f8790d71ae6a81f`.

## Wall-clock benchmark

| Suite | Engine | Repeats/sample | Median ms | Q1 ms | Q3 ms | p95 ms |
|---|---|---:|---:|---:|---:|---:|
| A | python | 1 | 369.14287999999999 | 363.34101850000002 | 369.64068800000001 | 377.24867 |
| A | cpp_parallel | 256 | 0.54596956249999995 | 0.53035969921875004 | 0.61643474609375004 | 0.70886274218750001 |
| A | cpp_serial | 64 | 2.0420839687500001 | 2.02063834375 | 2.0778565000000002 | 2.2454220937499998 |
| B1 | python | 4 | 47.882129499999998 | 47.573849375000002 | 49.369593999999999 | 52.211233249999999 |
| B1 | cpp_parallel | 2048 | 0.063226829101562507 | 0.062259236083984371 | 0.07041425048828126 | 0.076203981445312499 |
| B1 | cpp_serial | 256 | 0.40359166406250002 | 0.39975706249999998 | 0.41301370703125001 | 0.44649149609375 |
| B2 | python | 1 | 1543.9754929999999 | 1529.8355740000002 | 1558.915328 | 1576.2470519999999 |
| B2 | cpp_parallel | 32 | 3.4505998437500001 | 3.4196909062500001 | 3.7340334999999998 | 4.0278732812499998 |
| B2 | cpp_serial | 8 | 16.386704000000002 | 16.340739812499997 | 16.447760250000002 | 16.661812625 |

| Suite | Python / C++ 8 threads | Python / C++ 1 thread | Gate |
|---|---:|---:|---|
| A | 676.12355221725386x | 180.76772828590376x | PASS |
| B1 | 757.30714603900162x | 118.64003586700689x | PASS |
| B2 | 447.45133104801204x | 94.221235277088041x | PASS |

A batch contains 96 Full skip runs (344,064 scanned sites), B1 contains 4096 16-tick Full paths, B2 contains 64 Full paths (312,320 mode-ticks). These are equal-work comparisons of the specified eager scalar reference and the optimized native engine. All eleven raw samples, repetition counts and checksums are in benchmark.json. The speedups include native arithmetic, fixed arrays, vectorization, and core parallelism. The serial column provides a direct single-thread comparison.

### Ablation wall times

Separate single-pass scan-only totals from the final science execution, in milliseconds. These characterize arm workload and are outside the paired C gate. Each A arm runs 96 fixtures, each B1 arm runs one fixture, each B2 arm runs 64 fixtures.

| Suite | Arm | C++ total ms | Python total ms |
|---|---|---:|---:|
| A | naive | 1.9597880000000001 | 354.09150599999998 |
| A | remask | 2.0046220000000003 | 360.885222 |
| A | local | 2.0153510000000003 | 356.42487200000005 |
| A | full | 2.0467599999999999 | 389.51013499999999 |
| A | dense | 2.1158639999999997 | 399.44437200000004 |
| A | rotated | 2.4688549999999996 | 385.10016100000001 |
| A | blind | 2.0407549999999994 | 389.73784399999994 |
| A | stale | 0.20552100000000001 | 34.135043999999994 |
| A | infeasible | 0.72734999999999972 | 129.89986300000004 |
| B1 | vanilla | 0.00028499999999999999 | 0.025004999999999999 |
| B1 | lap | 0.000164 | 0.0090819999999999998 |
| B1 | full | 0.00018000000000000001 | 0.017159000000000001 |
| B1 | raw_m3 | 0.000173 | 0.011697000000000001 |
| B1 | shift_linear | 0.00017200000000000001 | 0.0068760000000000002 |
| B2 | vanilla | 14.149099999999997 | 975.22791500000017 |
| B2 | lap | 14.839116000000001 | 1076.0476370000001 |
| B2 | full | 18.896548000000003 | 1499.7313989999998 |
| B2 | no_comb | 21.736772000000002 | 1421.0918100000001 |
| B2 | no_honey | 16.739202000000006 | 1289.0390300000004 |
| B2 | no_hodge | 17.01418 | 1356.0153699999994 |
| B2 | no_affine | 18.979599999999998 | 1503.6839919999993 |
| B2 | no_gain | 17.220407000000002 | 1390.0530140000003 |
| B2 | p1 | 19.100622000000001 | 1502.072598 |
| B2 | linear | 18.960688000000001 | 1501.917803 |
| B2 | vanilla_m3 | 14.159330000000002 | 976.94726700000012 |
| B2 | lap_m3 | 14.921132999999999 | 1081.9269489999999 |
| B2 | nu1 | 18.912801999999999 | 1501.4349769999997 |
| B2 | nu2 | 18.876272999999998 | 1503.9777489999997 |
| B2 | wrong_hodge | 18.885079999999995 | 1499.6567239999995 |
| B2 | dense three-arm shadow | 47.394447999999983 | 3566.0757660000013 |

## LPI-235 working set and active-tile telemetry

Per-case native capacity model using sizeof on aligned arenas and fixture/trace arrays. B1 has two live state doubles and two initial-state doubles; the transient clock and scalar stack/register overhead are separate from the persistent arena figures. For A, the maximum N=256 arena is reserved at all sizes. The full scientific trace is a streaming output: including it gives the conservative per-case footprint below. Capacity fits are model estimates; cache-line hit/miss counters were not collected.

| Suite | Arena bytes | Fixture bytes | Hot bytes | Hot lines (64 B) | Rounded hot bytes | Trace bytes | Inclusive bytes | Inclusive lines | Hot L1 fit | Inclusive L2 fit |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|
| A | 10624 | 3336 | 13960 | 219 | 14016 | 255360 | 269320 | 4209 | yes | yes |
| B1 | 16 | 16 | 32 | 1 | 64 | 920 | 952 | 15 | yes | yes |
| B2 | 14784 | 7320 | 22104 | 346 | 22144 | 703744 | 725848 | 11342 | yes | yes |

L1d capacity 49,152 B = 768 cache lines. L2 capacity 1,310,720 B = 20,480 cache lines. A and B2 complete per-case trace arrays exceed L1 and fit L2 by capacity; their hot arenas fit L1. For B2 the per-tick trace alone is 43,984 B. Across all eight cores streaming multiple cases can use LLC and DRAM. The persistent arrays and per-case capacities are distinct from the overall batch footprint.
Active tile = one site proposal. Dense Full evaluates 344,064 proposals and skip Full 35,840; active fraction 0.10416666666666667 and compute-skip ratio 0.89583333333333337 (89.583333333333%). Safety rows and normalized signals stay live. The LPI-235 stylized SRAM marginal tier ratio 640/5 = 128 is a theoretical energy ratio from the existing silicon-mirror receipt; this CPU measurement supplies bytes and counts without claiming that energy ratio or an observed cache cliff.

## Empirical roofline

W measures streaming copy over two arrays of 2^24 binary64 elements, charging 16 bytes per element. F measures 8 independent register-resident accumulators per worker for 2^22 rounds using runtime 0.999999 and 0.000001. Both use the same warmup/calibration/11-sample method. Disassembly.txt contains the roof worker loop at 0x3710 through 0x371e: vmulpd followed by vaddpd on ZMM registers, a counter decrement and loop branch. The loop count is 0x400000. B2 also contains separate ZMM multiply/add/subtract instructions. The reference F is a dependent-round vector register rate with independent lanes.

| Threads | W GB/s | F GFLOP/s | W median ms | F median ms |
|---:|---:|---:|---:|---:|
| 1 | 28.379842242557185 | 9.3490033603556064 | 9.4586662500000003 | 7.1781837499999996 |
| 8 | 14.60030444739062 | 61.135211606378412 | 18.385606750000001 | 8.7816971250000009 |

Logical operation and byte budgets below count scalar formula operations (multiply and add separately), logical operand transfers and trace writes. A uses conservative nominal lookup and verifier probe slots, including potential short-circuited operands. Index arithmetic, control-loop bookkeeping and schedule setup are excluded. These modeled budgets are distinct from retired instruction counts and physical memory traffic. A is branch-heavy integer work, so sites/s and logical bytes/s are the relevant throughput figures.

| Suite | Arm | Arithmetic ops/tick | Comparison slots/tick | Logical read B/tick | Logical write B/tick | Ops/B |
|---|---|---:|---:|---:|---:|---:|
| A | naive | 4723.666667 | 1624 | 7690.666667 | 9200 | 0.2796613514 |
| A | remask | 4705 | 1568 | 7466.666667 | 9200 | 0.2823 |
| A | local | 4698.777778 | 1549.333333 | 7392 | 9200 | 0.283195382 |
| A | full | 4783.555556 | 2205 | 8944.444444 | 9200 | 0.263637477 |
| A | dense | 4917.333333 | 2205 | 10014.66667 | 9200 | 0.25591562 |
| A | rotated | 4641.222222 | 1778 | 7236.444444 | 9200 | 0.2823738576 |
| A | blind | 4950 | 2303 | 10406.66667 | 9200 | 0.2524651479 |
| A | stale | 4723.666667 | 1624 | 7690.666667 | 9200 | 0.2796613514 |
| A | infeasible | 4819.333333 | 1911 | 8838.666667 | 9200 | 0.2671668268 |
| B1 | vanilla | 22 | 1 | 24 | 72 | 0.2291666667 |
| B1 | lap | 22 | 1 | 24 | 72 | 0.2291666667 |
| B1 | full | 25 | 1 | 24 | 72 | 0.2604166667 |
| B1 | raw_m3 | 22 | 1 | 24 | 72 | 0.2291666667 |
| B1 | shift_linear | 25 | 1 | 24 | 72 | 0.2604166667 |
| B2 | vanilla | 46965 | 7925 | 124496 | 87952 | 0.2210658608 |
| B2 | lap | 49701 | 7925 | 139088 | 102544 | 0.2056888161 |
| B2 | full | 64017 | 7925 | 197600 | 146416 | 0.186087275 |
| B2 | no_comb | 62797 | 7925 | 182960 | 131776 | 0.1995227746 |
| B2 | no_honey | 56697 | 7925 | 168320 | 131776 | 0.1889295425 |
| B2 | no_hodge | 58545 | 7925 | 183008 | 131824 | 0.1859563196 |
| B2 | no_affine | 64017 | 7925 | 197600 | 146368 | 0.1861132431 |
| B2 | no_gain | 60977 | 7925 | 183008 | 131824 | 0.1936810744 |
| B2 | p1 | 63713 | 7925 | 197600 | 146416 | 0.1852035952 |
| B2 | linear | 64017 | 7925 | 197600 | 146416 | 0.186087275 |
| B2 | vanilla_m3 | 46965 | 7925 | 124496 | 87952 | 0.2210658608 |
| B2 | lap_m3 | 49701 | 7925 | 139088 | 102544 | 0.2056888161 |
| B2 | nu1 | 64017 | 7925 | 197600 | 146416 | 0.186087275 |
| B2 | nu2 | 64017 | 7925 | 197600 | 146416 | 0.186087275 |
| B2 | wrong_hodge | 64017 | 7925 | 197600 | 146416 | 0.186087275 |

| Suite | Threads | Sites/s (A) | Modeled GOP/s | Logical GB/s | min(F, I W) GOP/s |
|---|---:|---:|---:|---:|---:|
| A | 1 | 168486705.4 | 5.397090506 | 20.47163615 | 7.481990008 |
| A | 8 | 630188976.9 | 20.18667845 | 76.56983625 | 3.849187428 |
| B1 | 1 | n/a | 4.059548662 | 15.58866686 | 7.390583917 |
| B1 | 8 | n/a | 25.91305026 | 99.50611298 | 3.802162617 |
| B2 | 1 | n/a | 4.000402277 | 21.49745208 | 5.281127508 |
| B2 | 8 | n/a | 18.99768474 | 102.0901872 | 2.716930869 |

The eight-thread measured streaming copy bandwidth is lower than the one-thread measurement on this host. In parallel, several logical rates exceed the streaming-copy reference. Reuse in registers and caches, logical overcounting of branch operands, and shared-host variation make the DRAM-copy line an empirical comparison instead of a hard per-kernel ceiling. No fraction of hardware peak or GPU speedup is inferred.

## Negative-control and witness audit

Each row is a distinct detector exercised independently in C++ and eager Python. The exact witness values are available in both JSON files under controls.witnesses. All individual case failures would be printed with the full case key.

| Detector | C++ | Python |
|---|---|---|
| A.P1_unranked | DETECTED | DETECTED |
| A.blind_verifier | DETECTED | DETECTED |
| A.infeasible | DETECTED | DETECTED |
| A.local_livelock | DETECTED | DETECTED |
| A.naive_wrong | DETECTED | DETECTED |
| A.remask_livelock | DETECTED | DETECTED |
| A.rotated_mask | DETECTED | DETECTED |
| A.stale_alias | DETECTED | DETECTED |
| B.Euclidean_norm_false | DETECTED | DETECTED |
| B.Farkas_empty | DETECTED | DETECTED |
| B.Honey_before_constraint | DETECTED | DETECTED |
| B.Lakatos_diagonal_stall | DETECTED | DETECTED |
| B.P_norm_false | DETECTED | DETECTED |
| B.alias_expansion | DETECTED | DETECTED |
| B.anisotropic_order | DETECTED | DETECTED |
| B.diagonal_blind | DETECTED | DETECTED |
| B.floor_cycle | DETECTED | DETECTED |
| B.floor_stall | DETECTED | DETECTED |
| B.metric_and_exit | DETECTED | DETECTED |
| B.oblique_and_residual_comb | DETECTED | DETECTED |
| B.sequential_KKT | DETECTED | DETECTED |
| B.shared_verifier | DETECTED | DETECTED |
| B.stable_factors | DETECTED | DETECTED |
| B.symmetrization | DETECTED | DETECTED |
| B1.raw_transient | DETECTED | DETECTED |
| B2.no_affine | DETECTED | DETECTED |
| B2.no_gain | DETECTED | DETECTED |
| B2.no_hodge | DETECTED | DETECTED |
| B2.no_honey | DETECTED | DETECTED |
| B2.nu1 | DETECTED | DETECTED |
| B2.nu2 | DETECTED | DETECTED |
| B2.p1 | DETECTED | DETECTED |
| B2.wrong_physical_curl | DETECTED | DETECTED |

Selected exact witnesses: KKT joint solution (0,1) with multipliers (1/2,1), zero stationarity residual and zero active slacks. Sequential clipping returns (-1/4,3/4) and violates x>=0. Farkas y=(1,1) annihilates the constraint normals and gives positive RHS dot product 1. The floor mutants cycle 0,1 or stick at 1 with true residual 1/2. Slot alias shifts the odd-mode eigenvalue from 1/2 to 3/2. The shared verifier discrepancy has rank zero and misses e1; the independent discrepancy is identity and detects e1. The Lakatos cut is 3/2 with zero determinant and positive leading minor; the diagonal-only t=1 test stalls with negative witness -1. The P energy residual is exactly zero; its 4/5 norm determinant is -27467/1500625, whereas diag(1,4) gives leading minor 31/400 and determinant 561/40000. The Euclidean 4/5 norm determinant is -639/160000.

## Reproduction and evidence

All engine files, logs and binary traces reside in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage1_cpp20`. The separate requested campaign-level report and receipt are copies of the two files here. The source specification and source silicon-mirror receipt supplied the equations and the cache-tier context.

1. Build with the command above.
2. Run `python3 -I -B run_dssc_stage1.py` to collect timing and three science runs. For a fresh seal, remove only the previously generated cpp20_science.json and pyref_science.json if reproducing from a new build, or use a new output directory.
3. Run `python3 -I -B verify_dssc_stage1.py --seal` to enrich the raw result JSON with gates, timing and telemetry, then run the three R4 audit commands. The auditor exits nonzero on failed gates or incomplete evidence.
4. Trace schemas: A int32, nine fields/site (label, timer, previous proposal, computed proposal, reset cause, normalized margin *4, tag tick, cumulative flips, compute flag), followed by row violation bits, per-block rank, release, infeasibility, proposal count and cumulative row reads. The full tag tuple is recovered from size, seed, arm, tick and site. B1 float64 initial state/energy, then seven values/tick (velocity, target, committed state, energy). B2 float64 18 values/mode/tick (six raw, six filtered, six committed), followed by eight energy/diagnostic scalars per tick. Binary sidecars are little endian with offsets and lengths in the JSON. The matching science JSON preserves case keys, metrics and all trace locations.

Key files: dssc_stage1.cpp, dssc_stage1, dssc_stage1_pyref.py, verify_dssc_stage1.py, run_dssc_stage1.py, cpp20_results.json, pyref_results.json, audit_results.json, benchmark.json, science_repeatability.json, cpp20_A.bin, cpp20_B1.bin, cpp20_B2.bin, pyref_A.bin, pyref_B1.bin, pyref_B2.bin, build.log, disassembly.txt, r4_out_A.txt, r4_out_B.txt, r4_out_C.txt, r4_sha256.txt.

The screen reproduces the prescribed manufactured-fixture behavior and native-versus-eager throughput under the stated host conditions. It licenses the next experiment only within this design freeze.
