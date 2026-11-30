# Track S240 (`Silqing-2.1` / `EXP-Q117b`): LAMQ Asymmetric Sensitivity Transfer into SiliQuant

- **In-Script Status:** `HONEST_PARTIAL_KILL_GATE_DISCLOSURE` (`KG-SL21-1=True`, `KG-SL21-2=False`, `KG-SL21-3=False`, `KG-SL21-4_in_script=False`)
- **PREREG SHA-256:** `1f9fdf432d194783807fe2d98d9c694fc728c663bff96ee84845e7d609ad6460`
- **Exact `Had.16.3` Orthogonality:** `True` (`err_Q = 0`)

## 1. Four-Arm Controlled Comparison on Real `Inkling-2-Mini` (`K=3`)

| Arm | Total Bytes | `bpw` | Ratio vs `Silqing-2.0` | `WT2` (`T=2048`) NLL / PPL | `GSM8K` NLL | `Passkey` (`N=40`) | `ARC-Easy` (`N=64`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| Arm 0: Native Ref | `18,880,435,200` | `5.7947` | `1.5734x` | `2.0155` / `7.504` | `1.3614` | `N/A (core-only)` | `85.94%` (`55/64`) |
| Arm 1: Uniform `Silqing-2.0` | `11,999,476,128` | `3.6828` | `1.0000x` | `2.0479` / `7.752` | `1.3895` | `40/40 (imported S232 ref; not re-run in S240)` | `82.81%` (`53/64`) |
| Arm 2: `LAMQ-SiliQuant` (`Silqing-2.1`) | `8,304,163,644` | `2.5487` | `0.6920x` | `2.2584` / `9.567` | `1.5339` | `40/40` | `79.69%` (`51/64`) |
| Arm 3: Inverted Matched-Byte Null | `8,301,067,068` | `2.5477` | `0.6918x` | `2.2529` / `9.515` | `1.5987` | `N/A (core-only)` | `79.69%` (`51/64`) |

## 2. Public Reference Anchor (`Silqing-2.0` vs `Silqing-2.1` vs `LAMQ`)

- `shinmegamiboson/Inkling-2-Mini-LookAtMyQuant-3.9-5.6GB`: `9.45 GB` total (`3.88 GB` RAM + `5.60 GB` cold flash), `78.78%` Macro-4 (`-2.88 pp` vs BF16), `0` ECC.
- `ahrazzle/Silqing-2.0`: `11,999,476,128` B (`3.6828` bpw), `SECDED(72,64)` + `IRIS` + `Had.16.3`.
- `Silqing-2.1` (Arm 2): `8,304,163,644` B (`2.5487` bpw, `30.80%` smaller than `Silqing-2.0`).
- **Footprint & ECC Scope:** Quantized weight payloads + FP16 group scales only; excludes SECDED(72,64) parity (+12.5%), .slqi container metadata, and vocab padding (201,024 vs 200,058).

## 3. Arm 2 Core-Phase `100 Hz` NVML Telemetry (`scope=arm2_core_only`) & Hygiene (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

- **Arm 2 Core-Only NVML (`scope=arm2_core_only`, NOT full 4-arm run):** `avg_power=62.04 W`, `energy_j_per_tok=1.6590`, `energy_tok_per_j=0.6028`, `energy_wh_run=8.088917 Wh`, `max_temp=76.0 C`, `nvml_api_ok_samples=46025`, `nvml_api_fail_cnt=0`, `unk_throttle=0`.
- **Mandatory Energy Disclaimer:** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Hygiene & R5:** `R5 probes blocked=41`, `weights=0`, `elf=0`, `pycache=0`, `home_leaks=0`, `post_teardown_alloc_bytes=None`, `post_exit_nvidia_smi_mib=2`.

## 4. Protocol Deviations (Executed S240 vs `PREREGISTRATION.json`)

- **`arm3_q_k_proj_swap`:** Executed S240 Arm 3 used q_proj=6.5 bpw (6b, g=32) and k_proj=8.5 bpw (8b, g=32), swapped vs PREREGISTRATION.json (8.5/6.5 bpw; delta=-28311552 B). Code now enforces preregistered 8.5/6.5 bpw for future runs.
- **`arm3_lm_head_tier_width_reversal`:** Executed S240 Arm 3 reversed lm_head tier widths (0..68986 @ 2b, ..., 191866..200058 @ 8b) rather than bits on the exact Arm 2 row counts (which would exceed +-0.5% budget at +2.14%), preserving exact lm_head byte parity (208,487,700 B) while putting top-8K in 2b and tail-8K in 8b.
