# Track S216 (`EXP-Q99b`) Stage-1 Verification Report

- **Track / Experiment:** `S216` / `EXP-Q99b` (`Smith = 123/25 = 4.9200`)
- **Decision:** `PROMOTE_TO_STAGE2` (`overall_pass=True`)
- **Verification Mode:** `live_c` (`asan_ubsan_executed=True`)
- **PREREGISTRATION.md SHA-256:** `fcdd5b60085de50be405747376bdd931ddc2c1a55e9910cba4a3a0b380d992c1`
- **Verifier Script SHA-256:** `acfdeeb958647fbb19da96f5ea215a478cd86d9b41b80d09b34aedee44423de5`
- **C11 Kernel SHA-256:** `b291b0862da45663f36d502964ae66284e1404b9749083c318014c80c660b83d`

## Kill Gates (`KG-1..KG-4`)
- `KG-1`: `True` (exact `H^T H = 16 I`, `Sloane Had.16.3` `valD = -3/7` `<` `Sylvester H_16` `-1/3`)
- `KG-2`: `True` (`Had.16.3` non-collapsing Walsh rows `7/16`, `256-D` `Had.16.3_256*D*H_16` strided crest^2 `225/16` vs collapsed `256`)
- `KG-3`: `True` (C11 `-O2 -Werror` + ASan/UBSan 0-error, `u <= 128` safety & `u = 129` fail-closed, `GF(2^61-1)` Freivalds `64/64`, `0` ELFs)
- `KG-4`: `True` (pure-`Q` AST clean, `R5 20/20` killed, hygiene clean)

## Pillar 1: Exact Pure-Q Anti-Collapse RHT & `cal/eval` SQNR
- **16-D Walsh Traps:** `Sylvester H_16` mean squared crest `16` (`16/16` collapse) vs `Sloane Had.16.3` `43/4` (`7/16` dispersed); `Had.16.3 * D * H_16` max `e_k` crest^2 `9` (vs `16` identity collapse).
- **256-D Anti-Collapse (`trymirai/uzu` `P242d`):** Unsigned `H_256 o (I_16 x H_16) == 16*(H_16 x I_16)` (`True`) collapses strided Walsh to `1/256` (`crest^2=256`); `Had.16.3_256 * D * H_16` maintains `>=220/256` nonzeros (`max crest^2=225/16`).
- **16-D `cal/eval` Static INT4:** `Sylv H_16` `7.50 dB` (`clip=291321157909/1683567017984`) -> `Had.16.3` `20.07 dB` (`clip=690971375/420891754496`) | `Had.16.3*D*H_16` `16.26 dB`.
- **16-D `cal/eval` INT8:** `Sylv H_16` dyn `43.06 dB` / static `7.61 dB` -> `Had.16.3` dyn `46.76 dB` / static `27.77 dB` -> `Had.16.3*D*H_16` dyn `49.25 dB` / static `41.63 dB`.
- **256-D `cal/eval` INT4/INT8:** Collapsed `H_256 o H_16` static INT4 `1.73 dB` / dyn INT8 `37.28 dB` -> `Had.16.3_256*D*H_16` static INT4 `16.17 dB` / dyn INT8 `45.76 dB`.

## Pillar 2: Exact-16 Split-Scale C11 / AVX-512 Parity & `u <= 128` Guard
- **Python Exact Integer Oracle:** `U_max = 128` (`u=129` worst-case exact `-33024` vs VPMADDUBSW clamp `-32768`, drift `+256`); checksums `had16_3=0x2262cdaeb291b7c0`, `split16=0xf9963d305b46bd26`, `swar127=0x81ffc0e0f0f8fcfe`.
- **Live C11 + ASan/UBSan Parity:** `cpu_features=(avx2=1, avx512bw=1, avx512f=1, avx512vl=1, avx512vnni=1)`, `Had.16.3 max_abs_err=(avx2=0, avx512=0)`, `transpose16 max_abs_err=0`, `split16 max_abs_err=(avx2=0,bw=0,vnni=0)`, `u129_guard_rc=-2` (`raw_maddubs=-32768` vs `vnni=-33024`), `full_u8_bw_drift=253/256` vs `vnni=0/256`, `freivalds_gf61=64/64`.

## Quarantine (`Law 5`)
- Laptop wall-clock throughput telemetry (below, `--write` run only) is excluded from deterministic `--check` JSON parity.
<!-- S216_UNCONTROLLED_BENCH_APPENDIX -->

## Uncontrolled Laptop Micro-Benchmark Telemetry (`ps/op`, Non-Claimed)
- `had16_matvec`: scalar `16689 ps`, avx2 `18426 ps`, avx512 `21934 ps`
- `split_scale16_dot4096`: scalar `397501 ps`, avx2 `310400 ps`, avx512bw `487708 ps`, avx512vnni `426239 ps`
- `transpose_16x16`: scalar `60346 ps`, avx2 `15251 ps` (sink `0x000187250175ab50`)
