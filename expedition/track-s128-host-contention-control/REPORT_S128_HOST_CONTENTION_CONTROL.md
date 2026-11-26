# Track S128 — HostContentionSentinel (`Moissanite-Labs/silikernels#7`)

## 1. Objective & Problem Context
Laptop benchmark receipts collected during concurrent user or background workload activity suffer from unobserved competition for CPU cores, memory bandwidth, GPU compute/clocks, power, and thermal headroom. As documented in `Moissanite-Labs/silikernels#7`, treating host activity as an explicit **control variable**—rather than assuming the machine is idle—requires five coupled mechanisms:

1. **Pre/Post Host Snapshots:** Privacy-scrubbed OS process snapshots (`/proc/<pid>/stat`, `/proc/<pid>/comm`, `/proc/loadavg`, `/proc/stat`, `/sys/class/power_supply/AC0/online`), read-only GPU compute-app listings (`nvidia-smi --query-compute-apps=pid,process_name,used_memory --format=csv,noheader,nounits`, gracefully `unavailable` on CPU-only hosts), and optional scrubbed desktop foreground window class (`hyprctl activewindow -j` `class`/`initialClass` only).
2. **In-Run Sampling:** Low-overhead background polling of instantaneous external host CPU utilization (`/proc/stat` busy ticks minus excluded benchmark-PID ticks), 1-minute load ratio, AC mains continuity, and GPU utilization/SM clock/temperature/throttle bitmask (`NVML_FAULT_THROTTLE_MASK = 0xFC`, excluding benign `0x1 GPU_IDLE` and `0x2 APP_CLOCKS`).
3. **Canonical Receipt Binding (`environment` Block):** Deterministic JSON `environment` block bound by canonical `environment_sha256` and folded directly into the outer benchmark receipt's `result_sha256`.
4. **Fail-Closed Verification & Pure-$\mathbb{Q}$ Band Stratification Gate:** Exact `fractions.Fraction` verification rejecting tampered hashes, `bool`-as-`int` / float-vs-int type confusion, uncontrolled laptop energy/watt claim keys (`energy_power_status == "UNCONTROLLED_LAPTOP_NOT_CLAIMED"`), and cross-band comparisons (`quiet_ac` vs. `contended_ac` or `AC` vs. `battery` fail closed with `COMPARE_BAND_MISMATCH`, or stratify with `status = "STRATIFIED_UNCOMPARABLE"`, `ratio_q = None`).
5. **Mandatory Spread Reporting (`n_repeats >= 3`):** Exact pure-$\mathbb{Q}$ `min_q`, `q1_q`, `median_q`, `q3_q`, `max_q`, `iqr_q`, `mad_q`, and `rel_iqr_q` — never single-run numbers.

---

## 2. Privacy & Safety Guarantees
- **Zero Sensitive Process/Desktop Reads:** `host_contention_sentinel.py` NEVER reads `/proc/<pid>/cmdline`, full filesystem paths, window titles, environment variables, or audio/video devices. Every process or window-class string passes through `sanitize_proc_name()` (basename split, `[A-Za-z0-9._+-]` scrub, `<= 32` chars).
- **Zero `shell=True` / Zero Bare `assert`s / Zero External Dependencies:** 100% Python standard library (`fractions`, `hashlib`, `json`, `math`, `os`, `re`, `subprocess`, `threading`, `time`); every invariant uses fail-closed `require_ok(..., code=...)` raising `SentinelError`.
- **Standing Zero-Uncontrolled-Laptop-Energy Policy:** `has_forbidden_energy_key()` recursively rejects `mj_per_tok`, `mj_per_tok_6L_fwd_bwd`, `cuda_graph_mj_per_tok`, `energy_reduction_x`, `energy_reduction_vs_slot6_3p89mj_x`, `mean_watts`, `claimed_watts`, and `claimed_energy_mj_per_tok` across `environment`, `metadata`, `receipt`, and `probe` payloads; `energy_power_status` must equal `"UNCONTROLLED_LAPTOP_NOT_CLAIMED"`.

---

## 3. Default Pure-$\mathbb{Q}$ Threshold Profile (`DEFAULT_THRESHOLDS`)
| Parameter | Default | Enforcement Rule |
| :--- | :--- | :--- |
| `max_cpu_load_ratio_q` | `"1/2"` (`0.50`) | `cpu_load_max_q > 1/2` -> `cpu_load_ratio_exceeded` |
| `max_bg_cpu_util_ratio_q` | `"2/5"` (`0.40`) | `bg_cpu_util_max_q > 2/5` -> `bg_cpu_util_exceeded` |
| `max_external_gpu_util_pct` | `5` | `gpu_util_max_pct > 5` -> `external_gpu_util_exceeded` |
| `max_gpu_temp_c` | `80` | `gpu_temp_max_c > 80` -> `gpu_temp_exceeded` |
| `min_repeats` | `3` | Strictly `>= 3` repeats per arm |
| `require_ac_online` | `true` | Requires `AC0/online == 1` across pre, all in-run samples, and post |
| `allow_external_gpu_apps` | `false` | Rejects external `nvidia-smi --query-compute-apps` processes |
| `allow_gpu_throttle` | `false` | Rejects any non-idle NVML throttle fault bit (`mask & 0xFC != 0`) |

---

## 4. Live CPU-Only Self-Test Probe (`s128_live_contention_probe.json`)
Executed CPU-only (`CUDA_VISIBLE_DEVICES=""`, `n = 5` repeats per arm, `400,000` stdlib SHA-256 rounds/repeat, `16`-thread Intel Core `i9-11900H`, `AC0/online = 1`, read-only GPU idle at `0%` util / `55°C` / `0` external GPU apps / `0` fault throttle bits, foreground class `["foot"]`):

| Arm (`n = 5` repeats) | Synthetic Burners | `cpu_load_max` (`Q`) | `bg_cpu_util` Median / Max (`Q`) | Median Throughput (`ops/s`) | IQR / MAD (`ops/s`) | Sentinel Classification |
| :--- | :---: | :---: | :---: | :---: | :---: | :--- |
| `quiet_cpu_sha256_band` (unburned live host) | `0` | `0.593125` (`949/1600`) | `44.35%` (`251/566`) / `45.02%` (`95/211`) | **`2,815,637.60`** | `245,044.99` / `50,322.54` (`rel_IQR = 8.70%`) | **`contended = true`** (`cpu_load_ratio_exceeded`, `bg_cpu_util_exceeded`) |
| `synthetic_contended_cpu_sha256_band` | `10` | `0.711250` (`569/800`) | `95.08%` (`309913/325940`) / `96.47%` (`82/85`) | **`1,137,811.66`** | `75,877.38` / `45,586.61` (`rel_IQR = 6.67%`) | **`contended = true`** (`cpu_load_ratio_exceeded`, `bg_cpu_util_exceeded`) |

### Honest Live Finding (Law-4)
1. **Real Concurrent Host Contention Caught Without False-Quiet Rubber-Stamping:** During the live capture window, concurrent background compilation and verification tasks on the 16-thread laptop held host load at `0.5931` (`> 0.50`) and instantaneous external CPU busy ratio at `44.35–45.02%` (`> 40%`). Rather than silently passing the unburned arm as `quiet_ac`, `HostContentionSentinel` **honestly flagged** `quiet_cpu_sha256_band` as `contended = true` (`band_separation_verified = false`, `probe_sha256 = 404213d5466369154b49fca3d31cafd9f504c5ab4f21aa87d4a42623a9800243`).
2. **Large Real Contention Penalty Confirmed:** Adding `10` synthetic external CPU burners drove `bg_cpu_util` from `44.35%` to `95.08%` median (`96.47%` max) and dropped median CPU throughput by **`-59.59%`** (`ratio = 0.404104`, exact `47354579/117184010`, **`non_overlapping_iqr = true`**). An earlier unburned capture minutes prior under heavier background load (`load1_ratio = 1.2575`, `bg_cpu_util = 95.77%`) yielded only `1,271,279.73 ops/s`—a **`2.21×` throughput swing on identical code** driven purely by background OS activity, directly validating `Moissanite-Labs/silikernels#7`.
3. **Deterministic Quiet-vs-Contended Band Separation Verified Offline:** `test_host_contention_sentinel.py` (`test_05`–`test_07`) deterministically verifies clean `quiet_ac` (`contended = false`, `reasons = []`) vs. `contended_ac` (`contended = true`) and `contended_battery`, proving `COMPARE_BAND_MISMATCH` fail-closed rejection, `status = "STRATIFIED_UNCOMPARABLE"` (`ratio_q = null`), and `band_separation_verified = true` when the host is actually quiet.

---

## 5. Verification Gates (`100% PASS`, CPU-Only `CUDA_VISIBLE_DEVICES=""`)
- **3-Mode `-I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `test_host_contention_sentinel.py`: **`7/7 OK ×3`** (`0` skips, `0` warnings).
  - `host_contention_sentinel.py --verify-probe s128_live_contention_probe.json`: byte-identical stdout across all 3 `-I` modes (`SHA-256 = 80c1d68d64fa1042c38e2de78f52eb9aeabd4725f527b7866738725b0395addb`).
- **Mutation Testing (`aletheia mutate --max-mutants 0`):**
  - Default mode: **`130 / 130 = 100.0%` KILLED** (`0` survived, `null_mutant = passed`, `truncated = False`).
  - `--guards require_ok`: **`130 / 130 = 100.0%` KILLED** (`0` survived).
- **AST `BoolOp` (`and` <-> `or`) Mutation Sweep:** **`32 / 32 = 100.0%` KILLED** (`0` survived).
- **Dual External `aletheia audit-check --strict-ancestors --safety-scan --strict-unseeded`:** **`2/2 PASS`** (`0` bare asserts, `0` leaks, `0` safety findings, `0` unseeded RNG warnings, `0` CRLF, `0` `__pycache__`).
