# AUDIT_RECEIPT_AG

Date: 2027-01-01T13:12:00Z. Auditor re-read the kernels#128 brief, then re-ran the three CPU entry points. The GPU sweep was not replayed.

Hygiene on the three scripts, `exact_baselines_report.json`, `RECEIPT_K128_E2E.json`, and `KERNELS_128_DECISION_REPORT.md`: 0 home-directory prefixes, 0 em dashes, 0 en dashes, 0 internal ticket tokens. Bare `assert` AST nodes: 0 in all three scripts.

## Verdicts

| Peer | Verdict |
| --- | --- |
| @k128-exact-baselines | PASS on the CPU certificate |
| @k128-e2e-gpu-bench | HOLD |
| @k128-cost-selector | HOLD |

## R4 parity

Each command was `python3` with `-I -B`, then `-I -O -B`, then `-I -B -W error`. Stderr was 0 bytes on every run. Stdout sha256 matched across the three modes.

| Script | rc | stdout bytes | stdout sha256 |
| --- | --- | --- | --- |
| `exact_baselines.py` | 0 | 782 | `e6158c39c7a2639228122fd418d01460166cfce266e0fed1fb7554c3816c3bc4` |
| `e2e_multiplier_bench.py` (no GPU flag) | 0 | 174 | `224c7c7d148b62c132927be6ab975e558886cda3f36081f1df1210c006fe6989` |
| `arithmetic_cost_selector.py` | 0 | 2108 | `f41b73ef8ee02187d93814922555281b13c04dc13552e11466381717cc3916eb` |

`arithmetic_cost_selector.py` rewrote `KERNELS_128_DECISION_REPORT.md` with the same sha256 as the copy taken before the run: `b9b3802fabe4e42c06a78d5d7618610b661a7f4f256ffabcf04313d56ebdba6f`.

## @k128-exact-baselines: PASS

File sha256 `4548c4d6679d6a8b97aba3524d2750200663010d9c8c69ba5df469b779c74735` (91402 bytes). Report sha256 `40505ff23a21d05fc517fb264a629b7100cc7f89c5cbc2df128479083da20491`.

Re-run stdout: `status=pass`, `discrepancies=0`, `cases=132`, `refusals_checked=12`, `gpu_called=false`, `metrics_folded=false`. Schema keys are `alg_mac_ratio`, `crt_bit_range`, `measured_wall_ms`.

The baselines are the strong ones, not a Python loop of naive FP32 GEMMs. Counts per N*K*M: R 1/1 (`real_gemm`), Hurwitz 2/1 (`howell_lafon8`, with Gauss-12 also matched), Dirac Cl(1,3) 4/1 (`m2h_howell_lafon8`), Cl(0,6) 8/1 (`real_m8`, one width-8N product), Zorn mod 256 2/1 (`zorn_fused8`, and `zorn_terms32`). The Howell-Lafon eight products match the stated formulas, including the exact `/2` on the even sums. Methods that leave their exact range raise, including packed FP64 past `2^53`, packed FP32 past `2^24`, and the signed int32 guard.

Checked constants from that stdout: odd-prime pool log2 `333.88`, mixed 256-lane pool log2 `341.88`, Garner witness modulus 136 bits, explicit-inverse unreduced 155 bits, overshoot 19, Garner digit max 16, final mod unused. Signed int32 ceiling for 4 lanes at abs 255 is K=8256. The unsigned analogue 16512 is recorded as not safe. SRAM tuples are separate fields: N=32 XOR `(1,1,32,32)`, N=32 affine `c+3r` `(1,1,4,2)`, N=31 affine `c+2r` `(1,1,1,1)`. Cartan determinants: D4 = 4, E8 = 1. Cl(0,6) decode denominator 8. Dirac decode denominator 2.

The oracle is a separate Python `int` function in the same module. This pass is the module's own self-test, executed here. It is not a GPU measurement, and the module does not claim the 1/64 FP64 ratio.

## @k128-e2e-gpu-bench: HOLD

Script sha256 `bb0772beacfec7753e959f049c787c4384d2b93badd0f3707fdddc829e80ef30` (105694 bytes). CPU self-test: `status=cpu_selftest_ok`, `failures=0`, `checks=247`.

Published `RECEIPT_K128_E2E.json` is 182918 bytes, file sha256 `f91ddd8fd96ebcc315258f0887e7c6c27f135ac0d3b9ae0f1d58509c1a30dc7e`. Canonical JSON with the `sha256` field removed recomputes to `653f249c9cada1c651989539d21a0e6a91efb52622b3b2ec90ff2d058e12713f`, which matches the field. 201 cells. 178 have a median. 23 are skipped. Headline `max_abs_discrepancy` is 0.

What holds:

- No 4096-launch strawman. Hurwitz schoolbook is 16 GEMMs. The timed set includes school FP32, Howell-Lafon FP32/FP64, Gauss-12, real M8, Dirac M2(H), Zorn mod 256, direct INT8, Ozaki FP32, and INT8 RNS Garner.
- Ordinary R is in the sweep. On the low-exact tier, batch 1, INT8 is faster than FP32 and FP64 at N=64, 128, 256, 512, and 1024. N=1024 medians: INT8 1.100279 ms (IQR 0.005747), FP32 3.046233 (IQR 0.272734, min 2.797495, max 3.309325), FP64 10.653892. FP64 is slowest on every low-exact R row.
- Hurwitz school FP32 beats Howell-Lafon and Gauss-12 at N=64, 128, and 256. N=64: school 0.410295, HL8 FP32 0.524043, HL8 FP64 0.522084, Gauss-12 0.563686, INT8 mod 251 0.991599. N=512 school 2.462872 and HL8 FP32 2.455012. N=1024 Gauss-12 18.846161, school 19.122030, HL8 FP32 19.611215, HL8 FP64 81.817566. The MAC ratio 2/1 is not the wall-time ratio.
- Cl(0,6) at N=64: INT8 mod 251 1.299006, school 3.590246, M8 FP32 3.865446. The 8/1 product count is not an 8x wall win. School FP32 beats M8 FP32 at this N.
- Ozaki FP32 on R, 64-bit tier, spot 0: N=256 median 0.722090 ms, N=1024 median 10.505806 ms. Both beat 9-channel RNS (1.999754 ms and 12.159758 ms) on that tier. The 128-bit and 180-bit N=1024 RNS rows are 17 channels at 43.386517 ms and 24 channels at 86.568849 ms. The 256-bit N=1024 RNS row is absent.
- Regime II table has 20 rows. Input widths 64 and 128 fit. Input widths 180 and 256 miss both the 333-bit and 341-bit pools for all five algebras (output ceilings 371 through 529). Those rows are not given a fake RNS time.
- `alg_mac_ratio`, `crt_bit_range`, and `measured_e2e_speedup_vs_fastest_in_group` are separate fields.
- Device: NVIDIA GeForce RTX 3080 Laptop GPU, SM 8.6, 8192 MiB, driver 615.78.08, torch 2.15.0+cu132, CUDA 13.2, Python 3.12.16, TF32 off. Warmup 5. Reps 10 at N<=512 and 5 at N=1024. Class `UNCONTROLLED_LAPTOP_NOT_CLAIMED`. Reason `mobile_gpu`. FP64 peak ratio disclosed as 1/64. Extrapolation `not_claimed`.
- Clocks and power are in the file. Before: SM 210 MHz, 13.39 W, 57 C, P8. During, 1029 samples: SM min/median/max 210/1710/1710 MHz, power 13.39/52.48/78.63 W, temp 57/69/73 C. After: SM 1530 MHz, 65.38 W, 72 C, P0. Drift flag is true. Energy is that 52.48 W median times each cell median, labeled as a board sensor, not a wall socket and not a per-kernel integral.
- VRAM used 2 MiB before and 2 MiB after. `vram_teardown_bytes` is 0. Compute apps after: 0.
- The worker command log shows `host_resource_guard.py --require-gpu-idle` around the sweep. Two guarded logs that remain print different hashes: `0e1315cdc3fde67cb047a05782d2d2b58086a329be08076003d10f3ba9567ea3` (179 cells, CUDA OOM warnings in that log) and `cafd0ad94c6d0a99871f60c556c6c09b5a7d6ba7847de9f88bd7158511c27839` (201 cells, 172422 bytes). The published object is a later 182918-byte file. Its own canonical hash checks. It is not the hash those two logs printed.

What fails the kernels#128 bar:

1. `exact: true` is the default once N is above 64. The per-cell spot oracle runs only for batch 1 and N<=64, and only on entry `(0,0)`. The separate exactness block is small: R and Hurwitz at N=32, Dirac and Cl(0,6) at N=16, Zorn at N=32, plus one cancellation case and one overflow refusal. N=1024 cells are flagged exact with `max_abs_discrepancy_spot` absent.
2. Wide RNS rows are flagged exact with spot absent. The row note says the residues were built from the same digits that Garner recombines. That is a reconstruction identity. It is not an independent Python `int` matmul of wide inputs. Cl(0,6) wide rows use cap 2 and record that Garner is omitted.
3. Four Ozaki rows that have a median are correctly marked `exact: false`, with spots `36893488147419103232`, `907592997848522641836605440`, `784648639883973232068395008`, and `115690489452212381657595904`. Every Ozaki FP64 row that ran fails. Higher Ozaki tiers skip with `ozaki_shift_exceeds_int64` (18 rows). The headline discrepancy 0 does not include those spots.
4. `speedups()` assigns `measured_e2e_speedup_vs_fastest_in_group` to every non-skipped median. It does not read `exact`. The published file happens to omit that field on the four bad Ozaki rows (174 cells carry it). Replaying the current function on the published cells poisons 3 groups. In `(R, 64, batch 1, wide_64)` the winner becomes Ozaki FP64 at 0.167897 ms against exact 9-channel RNS at 1.691744 ms.
5. Cold low-exact rows time host-to-device, cast, GEMM, and copy-back as one wall sample. They do not record `t_h2d`, `t_encode_pack`, `t_gemm`, `t_mod_crt`, and `t_d2h` separately. Resident reuse still casts inside the timed call. K=4 and K=64 on the low rows are `pack/K + resident`, not extra loops. A real K=16 loop exists for one FP32 method per algebra, and its note says K=4 and K=64 were not looped. Wide RNS timing starts from channels already on device (`cold_resident_packed_channels`).
6. Dirac has no INT8 row. Hurwitz INT8 mod 251 stops at N=256. Ozaki is not timed for Dirac, Cl(0,6), or Zorn.

The negative results that are printed are real and should stay. The hold is the exactness flag, the stage split, and the speedup function.

## @k128-cost-selector: HOLD

Script sha256 `673af607901dcedaf65a681e8965b56cc3265928c4e23de97dd28e5054b85801` (123094 bytes). Decision report sha256 `b9b3802fabe4e42c06a78d5d7618610b661a7f4f256ffabcf04313d56ebdba6f` (28450 bytes). Regenerating the report from this script reproduced that sha256.

What holds:

- R4 parity as above. Grid 110. Negative-control rows with algebra R and output at most 53 bits: 22. Violations: 0. The N=1024, 40-bit specimen selects `real_fp64` at 13270129 ns and rejects cheaper Ozaki FP32 at 1907654 ns and `wide_rns_64` at 1076947 ns.
- Encode billing is quadratic in the panel `(MK+KN)*d`. CRT stage nanoseconds are 0 when `crt_ops` is 0. `packed_algebra_fp32` and `packed_algebra_int8` are in the candidate set. Cl(0,6) at 24-bit output: N=64 selects packed FP32 (8388608 < 2^24, amax 128 so INT8 is refused); N=256 and N=512 select packed INT8; packed FP32 is false at N=512.
- `wide_rns_int16` is refused at or below the byte floor. The billed rate is `min(INT8/4, FP32/2)` with an int32 tile, not an INT16 tensor core and not the FP32 rate. The old crossover table that let INT16 win inside the byte pool is gone.
- Single-byte prime-power pool is log2 362.827805, floor 362, with the 333.876873 and 341.876873 prime-only figures kept beside it. SRAM stalls billed from the affine worst axis 4. The XOR 32-way figure is not billed. Neither tuple is folded into the MAC ratio or the CRT width.
- Schur rows 3, discrepancies 0, at 64, 128, and 180 bits. Layer rows 7, discrepancies 0. The report calls the layer result a structured kernel, not a trained model and not a transformer throughput.
- FP8 one-slice max abs error 0.031250000000 and two-slice 0.000976562500, both rejected for a bit-exact certificate.
- Transfer is labeled as a model. Anchor rates are the published GEMM-only pair, INT8 54585301 ns and FP32 105600001 ns, not the new end-to-end receipt. The report says the grid is not a silicon measurement.

What fails:

1. The taxonomy row still says `K unsigned 8256, K signed 32767`. The signed int32 4-lane ceiling is 8256. The unsigned analogue 16512 is the figure that overflows signed int32. 32767 is not that K. The same script's stdout prints `baseline_k_int32 8256`, so the table and the receipt lines disagree.
2. In-model selector losses are 0 and worst regret is 0 ppm because the selector is the argmin of the same model. That identity is not a test against measured times.
3. Transfer regret is not zero. Peak brochure card: 96 ties, 8 losses, worst 1027680 ppm, case `zorn 512x512x512 bits 24 reuse 16` chose `ozaki_fp32` where that card's oracle is `split_int8_rns`. Hypothetical 1:2 FP64 card: 89 ties, 15 losses, worst 2605857 ppm, same case. Those numbers block carrying the laptop ranking onto another rate card. They are reported. They are not a clean bill.

## Decision the three artifacts support

On this laptop, for ordinary real products inside the FP32 exact range, INT8 beats FP32 and FP64 at every measured N, and FP64 wins none of those rows. For Hurwitz, 16-GEMM school FP32 beats Howell-Lafon-8 and Gauss-12 through N=256, so the 2/1 product count is not a wall-time win there. For Cl(0,6) at N=64, INT8 M8 beats both school FP32 and M8 FP32, and school FP32 beats M8 FP32. Exact Ozaki FP32 beats 9-channel RNS on the real 64-bit tier at N=256 and N=1024. RNS is the timed exact path once the Ozaki shift leaves int64. Nothing here licenses a datacenter 1:2 FP64 claim. The cost model agrees that real arithmetic stays on real GEMM through 53 bits, and it still shows a transfer loss on Zorn at 24 bits.

## Not done

The auditor did not re-run `--run-gpu`. Stage-level claims above come from the script and the published cells.
