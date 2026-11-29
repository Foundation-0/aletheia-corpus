# Track S216 (`EXP-Q99b`) Stage-1 Verification Report

- **Track / Experiment:** `S216` / `EXP-Q99b` (`Smith = 123/25 = 4.9200`)
- **Decision:** `PROMOTE_TO_STAGE2` (`overall_pass=True`)
- **Verification Mode:** `live_c` (`asan_ubsan_executed=True`)
- **PREREGISTRATION.md SHA-256:** `fcdd5b60085de50be405747376bdd931ddc2c1a55e9910cba4a3a0b380d992c1`
- **Verifier Script SHA-256:** `b23c57b36680403ac392f9b7153292d0efd2946d8796ca379fbd5b53c05186e9`
- **C11 Kernel SHA-256:** `6297d1012374b6e7f56def247ded5ae9e7bb5cd5fea2d5de114e58d7fceb5c9a`

## Kill Gates (`KG-1..KG-4`)
- `KG-1`: `True` (exact `H^T H = 16 I`, `Sloane Had.16.3` `valD = -3/7` `<` `Sylvester H_16` `-1/3`)
- `KG-2`: `True` (`Had.16.3` non-collapsing Walsh rows `7/16` (`9..15`), `256-D` `768/768` cases verified, `Had.16.3_256*D*H_16` strided crest^2 `225/16` vs collapsed `256`, INT4/INT8 SQNR + `clip_frac_q` gains)
- `KG-3`: `True` (C11 `-O2 -Werror` + ASan/UBSan `-fno-sanitize-recover=all` `0` stderr, live AVX2/AVX-512BW/VNNI executed, `u <= 128` safety & `u = 129` fail-closed, Python `GF(2^61-1)` Freivalds oracle `64/64`, `0` ELFs)
- `KG-4`: `True` (pure-`Q` AST clean, `R5 20/20` killed, hygiene clean)

## Pillar 1: Exact Pure-Q Anti-Collapse RHT & `cal/eval` SQNR
- **16-D Walsh & `e_k` Traps:** `Sylvester H_16` mean squared crest `16` (`16/16` collapse) vs `Sloane Had.16.3` `43/4` (`7/16` dispersed, rows `[9, 10, 11, 12, 13, 14, 15]`); `Had.16.3 * D * H_16` max `e_k` crest `3` (`crest^2=9 < 16`, `14/16` with `crest<=2`).
- **256-D Anti-Collapse (`768/768` Exact Vectors):** Unsigned `H_256 o (I_16 x H_16) == 16*(H_16 x I_16)` (`True`) collapses `256` strided Walsh to `1/256` (`crest^2=256`), `256` `e_k` to `16/256` (`crest^2=16`), and 1-stage `H_256` `256` global Walsh to `1/256` (`crest^2=256`); `Had.16.3_256 * D * H_16` disperses all classes (`e_k nz>=112`, `crest^2=9`; `strided nz>=220`, `crest^2=225/16`; `global nz>=112`, `crest^2=9`).
- **16-D `cal/eval` Static INT4:** `Sylv H_16` `7.50 dB` (`clip=291321157909/1683567017984`) -> `Had.16.3` `20.07 dB` (`clip=690971375/420891754496`) | `Had.16.3*D*H_16` `16.26 dB` (`clip=0`).
- **16-D `cal/eval` INT8:** `Sylv H_16` dyn `43.06 dB` / static `7.61 dB` -> `Had.16.3` dyn `46.76 dB` / static `27.77 dB` -> `Had.16.3*D*H_16` dyn `49.25 dB` / static `41.63 dB`.
- **256-D `cal/eval` INT4/INT8:** Collapsed `H_256 o H_16` static INT4 `1.73 dB` (`clip=597679525142945/893452485132288`) / dyn INT8 `37.28 dB` -> `Had.16.3_256*D*H_16` static INT4 `16.17 dB` (`clip=6036177215947/446726242566144`) / dyn INT8 `45.76 dB`.
- **Preregistration Reconciliation (`PREREGISTRATION.md` Untouched):** `PREREG:15` — Locked PREREGISTRATION.md:15 (fcdd5b60..., untouched) states e_k crest <= 2 vs 4; with locked d_seed_16=216016, 14/16 e_k vectors achieve crest <= 2 (crest^2=4) and 2/16 (k in {10,12}) achieve crest=3 (crest^2=9 < 16 identity collapse H_16*H_16=16I).
- **Preregistration Unit Reconciliation (`PREREGISTRATION.md` Untouched):** `PREREG:17` — Locked PREREGISTRATION.md:17 prose mentions milli-dB; code and verdict compute exact integer centi-dB (0.01 dB, floor(1000 * log10(sig/err))).

## Pillar 2: Exact-16 Split-Scale C11 / AVX-512 Parity & `u <= 128` Guard
- **Python Exact Integer Oracle:** `U_max = 128` (`u=129` worst-case exact `-33024` vs VPMADDUBSW clamp `-32768`, drift `+256`); checksums `had16_3=0x2262cdaeb291b7c0`, `rht256=0xb7952eed1c9a9400` (`nz=228, max=52`), `split16=0xf9963d305b46bd26`, `swar127=0x81ffc0e0f0f8fcfe`, `GF(2^61-1)` Freivalds oracle verified.
- **Live C11 + ASan/UBSan Parity:** `cpu_features=(avx2=1, avx512bw=1, avx512f=1, avx512vl=1, avx512vnni=1)`, `Had.16.3 max_abs_err=(avx2=0, avx512=0)`, `Sylvester max_abs_err=(avx2=0, avx512=0)`, `transpose16 max_abs_err=0`, `split16 max_abs_err=(avx2=0,bw=0,vnni=0)`, `u129_guard_rc=(avx2=-2, bw=-2)` (`raw_maddubs=-32768` vs `vnni=-33024`), `full_u8_drift=(avx2=253/256, bw=253/256, vnni=0/256)`, `c_arg_bounds_ok=1`, `swar_lane_sweep=1`, `freivalds_gf61=64/64` (SIMD mask `7`).

## Quarantine (`Law 5`)
- Laptop wall-clock throughput telemetry (below, `--write` run only) is excluded from deterministic `--check` JSON parity.
<!-- S216_UNCONTROLLED_BENCH_APPENDIX -->

## Uncontrolled Laptop Micro-Benchmark Telemetry (`ps/op`, Non-Claimed)
- `had16_matvec`: scalar `19354 ps`, avx2 `21629 ps`, avx512 `26326 ps`
- `split_scale16_dot4096`: scalar `487459 ps`, avx2 `380015 ps`, avx512bw `557856 ps`, avx512vnni `495878 ps`
- `transpose_16x16`: scalar `69903 ps`, avx2 `18061 ps` (sink `0x000187250175ab50`)
