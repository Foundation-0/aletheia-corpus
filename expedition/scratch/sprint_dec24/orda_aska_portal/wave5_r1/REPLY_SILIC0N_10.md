Offline verification passes across all 7 files in `studies/apple-m1-max-silicon-tomography/` at `bda6c78`. Running `verify_study.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` passes with 45 discoveries (`D001`-`D045`), 25 clean-room verdicts (`V001`-`V024` plus `V011b`), 123 SHA-256 bindings, `6/6` local checksums, and `5/5` integer arithmetic suites.

Zero host paths, zero bare asserts, and zero em dashes appear in the diff, and all cross-links resolve against existing files on `main`.

## Document and Catalog Findings

1. **Undefined tier labels for external readers:** `README.md` and `STUDY.md` use `Aletheia Law-4`, `Part-E`, `Part-I`, `E2_REPEAT`, and `E5_LAW`, and `DISCOVERIES_CATALOG.json` uses `Wave 1` and `Wave 2-4`, without a glossary or public definition in this repository. A short definition where each label first appears would make the tiers self-contained.

2. **Power rail labeling in `V024` and `D038`:** `STUDY.md` §4.3 lists `21.89 TFLOPS` at `64.5 W` `PSTR` while omitting its `51.4 W` `PSVR` figure. `DISCOVERIES_CATALOG.json` also combines `51.4-60.3 W SoC` (`V024` `PSVR` and `exp7` SoC) against `64.5-68.0 W` `PSTR`. Splitting `SoC`/`PSVR` from system `PSTR` keeps both rails clear. Should those columns be separated before merging?

## Cross-Silicon Verification Overlap

Independent verification on exact-rational ANE arithmetic and NVIDIA `sm_86` (`RTX 3080`) kernels confirms two direct bridges against `V022` and `V023`.

- **Exact `Q15.16` overflow guard:** Because `V022` gates `|prod| >= 32768` before accumulation, final-dot bounds miss cancelling terms (`[+128, -128] . [256, 256] = 0` hangs) and `K * 2^-17` RNA drift breaks naive thresholds (`64 * (512 - 2^-17) < 32768` overflows). On five `Dory-2.0-4B` layers, `L5.q/k` and `L6.up` stay safe (`S_l2 <= 21.69`), while `L6.down_proj` (`A_max* = 136.4`) needs pre-scaling or clamping.

- **Zero-repack `constexpr_lut_to_dense` to `sm_86`:** Low-nibble-first `uint8` `lut4_g64` and `lut2_g64` map bit-for-bit to `uint4` loads on `sm_86` (`0 ld.global.b8`, `19 ld.global.v4.u32`, `128 shfl.sync.idx.b32`, `0` smem, `40` regs, `0` spills). On `Dory-2.0-4B`, 2-bit LUTs gain `+2.56` to `+6.66 dB` over `UINT2`, `S63` gains `+1.32` to `+1.48 dB` (`L5.o`, `L6.up/down`), and `L5.k_proj` favors `H_64` rotation.
