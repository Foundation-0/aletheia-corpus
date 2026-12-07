# Track S205 (`EXP-Q102b` + `P242c` Jitter Meter) Stage-1 Report

- **Schema:** `aletheia.s205.stage1_verdict.v1`
- **Overall Verdict:** `PASS` | **R5 Control Ratio (Q):** `1`
- **PREREG SHA-256:** `b3cc799ce2a6658672a8abe9827cf4ba6c96a352a630d4a2ab368e659c48cfb1`
- **STAGE1_VERDICT SHA-256:** `9be2f803576aa1d059b7bd6f7af8efec271494c329f9ac2fe5de4f23ce86b09c`
- **Deterministic Payload SHA-256:** `f0c3332ee0741b8fc17d370d383df9851591f3b0934604047b9b7179c7066a30`
- **Execution Mode:** CPU-only pure Python stdlib + strictly read-only `ctypes` NVML snapshot (`0` CUDA allocations, `0` VRAM touched, `0` clock mutations, `0` PyTorch, `0` Claude)

## 1. Kill Gates & R5 Adversarial Controls

- **R5 Must-Fail Controls Caught:** `18/18` | **Positive Controls:** `4/4` (`0` false positives)
- **Unit Test Suite (`test_clock_regime_telemetry.py`):** `tests_run=9`, `failures=0`, `errors=0`, `skipped=0`

| Control ID | Expected | Actual | Code / Regime | Detail |
|---|---|---|---|---|
| `a_p0_hidden_lgc_clamp_must_fail_regime` | `FAIL` | `FAIL` | `EXTERNAL_CLOCK_CLAMP` | P0 + 135/1380 MHz clamp flagged EXTERNAL_CLOCK_CLAMP |
| `b_hw_thermal_slowdown_must_fail_regime` | `FAIL` | `FAIL` | `THERMAL_THROTTLED` | 0x40 HW_THERMAL_SLOWDOWN flagged THERMAL_THROTTLED |
| `c_preempted_jitter_gt_50us_must_reject` | `FAIL` | `FAIL` | `ERR_JITTER_GT_50US` | 65000 ns > 50000 ns rejected |
| `d_xid79_fallen_sibling_fallback_must_resolve` | `PASS` | `PASS` | `XID79_PCI_BUS_ID_FALLBACK` | fallen sibling ignored; unique match resolved to 00000000:01:00.0 |
| `d2_xid79_target_lost_must_fail_closed` | `FAIL` | `FAIL` | `ERR_XID79_TARGET_LOST` | lost target refused fail-closed |
| `e_clean_unthrottled_run_must_pass_nominal` | `PASS` | `PASS` | `NOMINAL_UNCLAMPED` | P0 1800-1815/2100 MHz classified NOMINAL_UNCLAMPED |
| `f_no_read_register_firewall_must_fail` | `FAIL` | `FAIL` | `ERR_REGISTER_NO_READ` | NO_READ multicast 0x0098BC98 blocked |
| `g_mutating_nvidia_smi_lgc_must_fail` | `FAIL` | `FAIL` | `ERR_MUTATION_FORBIDDEN` | -lgc clock mutation blocked by read-only allowlist |
| `h_mid_settle_uuid_swap_must_fail` | `FAIL` | `FAIL` | `ERR_UUID_MISMATCH` | mid-settle UUID swap caught fail-closed |
| `i_h1_failed_nvml_getters_must_emit_telemetry_incomplete` | `FAIL` | `FAIL` | `TELEMETRY_INCOMPLETE` | failed NVML getters emitted TELEMETRY_INCOMPLETE/INDETERMINATE |
| `j_h2_all_64bit_throttle_bits_must_fail_closed` | `FAIL` | `FAIL` | `THROTTLED_OR_UNKNOWN_REASON` | 0x10/0x100/0x200/0x400/1<<63 rejected fail-closed |
| `k_h3_heterogeneous_p0_clamp_135_1900_must_fail_regime` | `FAIL` | `FAIL` | `EXTERNAL_CLOCK_CLAMP` | [135, 1900] mask=0 flagged EXTERNAL_CLOCK_CLAMP |
| `l_m2_spoofed_nvidia_smi_path_and_id_flag_must_fail` | `FAIL` | `FAIL` | `ERR_MUTATION_FORBIDDEN` | spoofed path and `-i -lgc` blocked fail-closed |
| `m_m3_double_open_nvml_must_not_leak_shutdown` | `PASS` | `PASS` | `NVML_REFCOUNT_CLEAN` | double open_device balanced 2/2 shutdown calls |
| `n_m4_xid79_case_uuid_and_no_blind_index_rebind` | `FAIL` | `FAIL` | `ERR_XID79_IDENTITY_REQUIRED` | case-insensitive UUID accepted; blind index fallback refused |
| `o_m5_probe_preserves_caller_backend_and_rebinds_fallback` | `PASS` | `PASS` | `XID79_PCI_BUS_ID_FALLBACK` | caller backend kept open and rebound to fallback index 2 |
| `p_m6_snapshot_nonzero_smi_must_fail_closed` | `FAIL` | `FAIL` | `ERR_NVIDIA_SMI_FAILED` | snapshot non-zero nvidia-smi query refused fail-closed |
| `q_m7_strict_json_eq_must_reject_bool_int_drift` | `FAIL` | `FAIL` | `ERR_STRICT_JSON_TYPE` | strict JSON comparator rejects True/1 and False/0 drift |
| `r_m9_l5_l7_domain_wrapping_and_strict_gates_must_fail_closed` | `FAIL` | `FAIL` | `ERR_GPU_IDENTITY` | bad enum item, NaN JSON, and 1-sample validity rejected fail-closed |
| `s_r2_h1_mixed_idle_active_must_fail_regime` | `FAIL` | `FAIL` | `MIXED_IDLE_ACTIVE` | mixed THROTTLE_GPU_IDLE + active P0/P8 rejected as MIXED_IDLE_ACTIVE/UNSTABLE_IDLE_TRANSITION |
| `t_r2_h2_max_graphics_zero_must_emit_telemetry_incomplete` | `FAIL` | `FAIL` | `TELEMETRY_INCOMPLETE` | graphics=135/max_graphics=0 rejected as TELEMETRY_INCOMPLETE |
| `u_r2_m1_preinit_backend_wrong_index_must_fail` | `FAIL` | `FAIL` | `ERR_GPU_INDEX_MISMATCH` | pre-init backend GPU 1 rejected for gpu_index=0 on DIRECT path |

## 2. Live Read-Only NVML Snapshot (`live_nvml_snapshot.json`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

- **GPU:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`uuid=GPU-8ae33ddf-2b1b-bcb2-72bf-6be79e78a7d7`, `pci_bus_id=00000000:01:00.0`, `pci_device_id=0x249c10de`)
- **Isolation Proof:** `cuda_contexts_created=0`, `vram_allocated_mib=0`, `compute_apps_observed_count=0`, `settle_s=0.3` (`stability_status=STABLE_IDLE`)
- **Live Clock / P-State / Throttle Readout:** `P8`, `graphics=210 MHz`, `sm=210 MHz`, `mem=405 MHz`, `max_sm=2100 MHz`, `max_graphics=2100 MHz`, `power=13.58 W`, `temp=58 C`, `throttle_mask=0x0000000000000001` (`GPU_IDLE`), `regime=IDLE_STATE`
- **CPU `HiLoHiJitterMeter` (`<= 50 us`):** `accepted_ratio_q=1`, `max_accepted_span_ns=5913 ns`
- **`Law 5` Timing Boundary:** Host NVML ioctl read bundles span `4.74-9.84 ms` (`~100 ms` NVML power ZOH), strictly coarser than the `<= 50 us` `HiLoHiJitterMeter` hardware-counter threshold; thus NVML governs macroscopic `SETTLE_S=0.3s` pre/post clock regimes while `HiLoHiJitterMeter` filters microsecond-scale OS preemption spikes on high-rate counter loops.

## 3. Read-Only Upstream Inspection (`silisense` & `host_resource_guard.py`)

- **`$HOME/Projects/silisense`:** `HEAD=144c1b93ddd6816dbc2bed584aa24eb3c4be7bcf`, `dirty_count=0`, `read_only_verified=True`
- **`$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py`:** `sha256=9227552e1fabcd271146571ebe53b14655b6679c81c778b29aca0e847a313920`

## 4. Pinned Deliverable SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `PATCH_READINESS_REPORT.md` | `70f4aaa8d9082f4b97a3f6509c4564bb88218d5acdd5161d3dba34c208df1492` |
| `PREREG_W23_S205_SILISENSE_CLOCK.json` | `b3cc799ce2a6658672a8abe9827cf4ba6c96a352a630d4a2ab368e659c48cfb1` |
| `clock_regime_telemetry.py` | `6c1d0b29e63504c37ef209029e01c52a1dc3da2d390656acd61ee261414ee301` |
| `live_nvml_snapshot.json` | `314ee26ea510aca2b5af04ed3eb89a4cdc603f0133e802d03850bf34c62b27b6` |
| `run_s205_check.py` | `a5a1dc118611e7a21b9a9ac993d0c2ce6dd6502e762b5c7cf624ce7ac1650da3` |
| `test_clock_regime_telemetry.py` | `abbf5584e026296a8543e74c83809477de4388821a3c580a1cd78882071bf4a6` |
