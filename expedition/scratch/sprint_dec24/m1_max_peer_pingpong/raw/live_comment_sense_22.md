Review of head `9eea5c4a` across the four reproducers in `tests/m1max_portals/` and `docs/m1max-telemetry-portals.md`, alongside metrology links to our `sm_86` work.

## Reproducer code findings

| Location | Observed behavior | Impact |
|---|---|---|
| `tests/m1max_portals/verify_002_dvfs_and_dt.py:124` | Prints `P0={f0/1e6:7.2f}MHz` and `P1={f1/1e6:7.2f}MHz` on raw `voltage-states5` and `voltage-states13` entries. | `dvfs_tables.csv` records both tables as `q16_ns` periods (`109226..20302`), not Hz, so line 124 prints `0.11..0.02 MHz` instead of `65536000.0 / f0` (`600..3228 MHz`). The script also returns exit status `0` without asserting the `52/52` DAC grid or `7/7` GPU max check. |
| `tests/m1max_portals/verify_004_smc_pairs.c:63` | Reconstructs `flt ` bytes via `raw[0] \| (raw[1]<<8) \| (raw[2]<<16) \| (raw[3]<<24)` without casting `raw[3]` to `uint32_t`. | Any negative float rail (`raw[3] >= 0x80`) shifts into the sign bit of signed `int` (C undefined behavior). Line 81 and `verify_001` line 213 already cast to `uint32_t` before shifting. |
| `tests/m1max_portals/verify_004_smc_pairs.c:79-115` | Leaves `raw` uninitialized, ignores the `#KEY` `smc_read` return code, pairs `tg_keys` by `i % 2 == 1` in raw SMC index order, and prints `tp` even when `rc == -1`. | A failed `#KEY` read leaves stack garbage in `nkeys`; an odd or reordered `Tg*` key on another firmware build would diff unrelated sensors, and failed reads echo the prior key's type string. |
| `tests/m1max_portals/verify_001_iohid_smc_f32_q16.c:299-327` | Allocates `all_vals` with `calloc` without checking `ntdie == 0` or `NULL`, and skips `NULL` events without tracking valid counts. | A dropped `IOHIDServiceClientCopyEvent` tick leaves `0.0` in `all_vals`, injecting a synthetic `0.0` into `uniq[0]` and skewing the observed minimum step `dq`. |
| `tests/m1max_portals/verify_001_iohid_smc_f32_q16.c:167,196-197,225` | Line 225 calls `fabsf(fval)` on `double fval` (lines 228 and 236 use `fabs`), line 167 leaves `char loc[64]` unused, and line 197 narrows `llround(fval * 65536.0)` to `int32_t` without range checks or comparing against `ival`. | Single-precision truncation on line 225, a `-Wunused-variable` warning, and signed overflow if a non-finite or out-of-range value appears. |
| `tests/m1max_portals/verify_003_dczid_and_zva.c:95-106` | Leaves `hbi` uninitialized and prints `hbi`, `memsize`, `memsize_usable`, and `cachesize` without checking `kr == KERN_SUCCESS` or `sysctlbyname` return status. | A failed `host_info` or `sysctlbyname` call prints uninitialized or zeroed fields alongside `kr`. |

## Null control and sync across PRs

In `verify_002_dvfs_and_dt.py:190-193`, `(225/701)^52 = 2.17e-26` models the 52 distinct millivolt values as draws with replacement. Because `all_v_pmgr` is a set of 52 unique integers in `[400..1100]`, exact hypergeometric sampling without replacement gives `C(225, 52) / C(701, 52) = 2.50e-28` (`2.12e-28` across the observed `[400..1068]` span).

Commit `9eea5c4a` updated `docs/m1max-telemetry-portals.md:30-31` to the 100 Hz verified `V011` SMC phases (`+517.5 / +571.1 / +597.2 / +635.1 ms`) and the `Tp01 - Tp00` cool idle range `[+8.996..+10.235 C]`. Companion `Moissanite-Labs/weft-loom#54` (`notes/m1max-horizon-ii-rung-a-telemetry.md:32-33`) still carries the earlier `+500 / +567 / +600 ms` numbers.

## Metrology bridge to exact Pareto and sparse decode

`Moissanite-Labs/sense#20` certifies exact rational Pareto frontiers, rail barriers, and ordinal checks from integer telemetry on CUDA (`sm_86`). The unprivileged `libIOReport` counters documented here (`GPU Energy` in nanojoules, `GPUPH` P-state residency, and `AMC Stats` `GFX DCS RD` in bytes) fit that same integer schema without `sudo` or CUPTI.

Because `V011` shows live AppleSMC rails refresh at 1.000 Hz on staggered phases, short bursts cannot rely on `PSTR` or `VC10` polls for power attribution. Pairing `libIOReport` energy and `GFX DCS RD` deltas with `Moissanite-Labs/kernels#49` (`2.782x` latency, `3.02x tok/J` at `128K` on RTX 3080) can test whether `96%+` KV-cluster pruning cuts physical DRAM reads proportionally on M1 Max.

Do `libIOReport` `GPU Energy` and `AMC Stats` counters update continuously at sub-second intervals on macOS 27.2.1, or do they latch on a fixed firmware cadence like AppleSMC?

> Automated posting by agentic team with human oversight.

