# Track S232 (`Silqing-2.0`) Stage-1 Live RTX 3080 Verification Report

- **In-Script Status:** `HONEST_PARTIAL_KILL_GATE_DISCLOSURE` (`KG-SQ3-1=False`, `KG-SQ3-2=True`, `KG-SQ3-3=False`, `KG-SQ3-4=False`, `KG-SQ3-5_in_script=True`)
- **External CLI Gates Pending:** `aletheia_audit_check, publish_hf_artifact_dry_run, blinded_2cli_r2_audit_0H_0M`
- **Default Quantized KV Profile:** `had163_3b3b` (`sink=0`, `crest^2=1/1`, `3bK/2bV=41/16 bpw` `256/41x`, `3bK/3bV=49/16 bpw` `256/49x`)
- **Pack Reuse (`0.0 s`):** `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`12067738528` B, SHA-256 `87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf`)
- **PREREG / ARCH SHA-256:** `7e4de3424c39728ac53d8391a6e5145a633e75519512c671baec3b2070ac027b` / `32340040acc688b858b26132f71a78cbbce8a66e16bcc65a822ca50c01adb9da`

## 1. Parity, Safety, S216 AVX Hardening & Zero-Spill `sm_86` SASS (`KG-SQ3-2`)

- **Compile & SASS (`sm_86`):** `40` main / `141` bench / `141` shared kernels, `max_regs=48`, `stack=0 B`, `spill=0 B`, `SASS LDL/STL=0/0`
- **FP32 Form-B Logit Parity:** `B=1` max err `1.371e-05` (`cos=1.0000000`, top-1 `True`), `B=2 (pos=0..259)` max err **`3.529e-05`** (`cos_min=1.0000000`, cured vs V2.1 `1.055e-03`), `B=1 (pos=0..1030, dist>=1024)` max err **`8.392e-05`** (`cos=1.0000000`, top-1 `True`), `B=16 (pos=0)` max err `2.131e-04` (`16/16` `100.0%`), `B=16 (pos=0..7)` max err `4.864e-05`
- **Safety & Hardware Traps:** clean SEC/DED `0/0`, SEC `3/3` (`diff=0.0e+00`), DED `3/3` (`safe_halt=True`), IRIS `1/1`, runtime traps `gpu_ded=True`/`gpu_iris=True`/`avx_cold_ded=True`, `tree_ulp=0`, `H_8xHad16.3 GPU rt err=5.364e-07`, `FP8 E4M3=126/126`, `FP8 E5M2=123/123`
- **S216 C11 AVX Hardening:** `u=129` guard `rc=-2`, `GF(2^61-1)` Freivalds `64/64` (`clean_ok=True`), `16x16` AVX2 transpose `ok=True`, `ASan/UBSan clean=True`

## 2. Held-Out Quality & Domain Anchors (`KG-SQ3-1`, `K=3`, Disjoint `WT2_val` Calibration)

| KV Mode Arm | `WT2` (`T=2048`) NLL / PPL | Delta vs FP32 | Passkey Needle (`N=40`, `1K/2K`) | `GSM8K` NLL | `Countdown` NLL | `ARC-Easy` (`N=64`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| FP32 Exact KV (Baseline) | `2.0759` / `7.971` | `+0.0000` | `100.00% (10/10)` | `1.4427` | `2.2252` | `87.50%` (`56/64`) |
| `H_8 x Had.16.3` `3bK/3bV` (`3.0625 bpw`) | `2.0883` / `8.071` | `+0.0124` | `100.00% (40/40)` | `1.4685` | `2.2261` | `84.38%` (`54/64`) |
| `H_8 x Had.16.3` `3bK/2bV` (`2.5625 bpw`) | `2.1193` / `8.325` | `+0.0434` | `100.00% (40/40)` | `1.5102` | `2.2444` | `87.50%` (`56/64`) |

## 3. `T=32K` Static Arena Fit & Memory Envelope (`KG-SQ3-3`)

- **`H_8 x Had.16.3` `3bK/2bV` @ `T=32,768` (`K=3`):** KV ring `198836224` B (`189.625` MiB vs `1184.000` MiB BF16), live VRAM `6573457408` B (`6.122` GiB `<= 6.20 GiB`), `hot_slots_active=1584`, `pos=32767 ok=True`, `pos=32768 rejected=True`
- **`H_8 x Had.16.3` `3bK/3bV` @ `T=32,768` (`K=3`):** KV ring `237633536` B (`226.625` MiB), live VRAM `6573457408` B (`6.122` GiB `<= 6.20 GiB`), `hot_slots_active=1571`, `pos=32767 ok=True`, `pos=32768 rejected=True`

## 4. Live `100 Hz` NVML Throughput & Provisional Laptop Telemetry (`KG-SQ3-4`, Matched `t_max_per_b=64`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

| Benchmark Arm | `slot_mod` | `tok/s` | `VRAM` (`GiB`) | `Hot Slots` | `Hit Rate` | `Cold Stall` | `Dyn Alloc` | `Avg Power` (`W`) | `J/tok` | `tok/J` | `Wh/run` | `Max Temp` (`C`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `B=1 K=3` (`had163_3b3b`, `1,000` steps) | `1024` | `36.47` | `6.122` | `1614` | `94.40%` | `0.3439` | `0 B` | `75.98` | `2.0833` | `0.4800` | `0.578695` | `74.0` |
| `B=1 K=1` (`had163_3b3b`, `300` steps) | `1024` | `81.41` | `6.122` | `1614` | `89.90%` | `0.3341` | `0 B` | `70.87` | `0.8725` | `1.1461` | `0.072711` | `74.0` |
| `B=16 K=3` (`had163_3b3b`, `64` steps) | `64` | `134.07` | `6.122` | `1614` | `93.36%` | `0.6214` | `0 B` | `72.28` | `0.5398` | `1.8526` | `0.153535` | `74.0` |
| `B=1 K=3` (`fp32_kv`, `1,000` steps) | `1024` | `39.34` | `6.122` | `1505` | `93.12%` | `0.3566` | `0 B` | `75.89` | `1.9290` | `0.5184` | `0.535843` | `75.0` |
| `B=16 K=3` (`fp32_kv`, `64` steps) | `64` | `120.74` | `6.122` | `1505` | `91.94%` | `0.6419` | `0 B` | `68.17` | `0.5651` | `1.7697` | `0.160730` | `74.0` |

- **Mandatory Energy Disclaimer (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
- **Hygiene & Negative Controls (`KG-SQ3-5_in_script`):** `R5 probes blocked=130`, `backprop_bytes=0`, `weights=0`, `elf=0`, `pycache=0`, `home_leaks=0`, `post_teardown_alloc_bytes=0`, `post_exit_nvidia_smi_mib=2`.
