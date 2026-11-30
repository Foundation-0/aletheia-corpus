# Track S235 Report: Flagship #4 SiliSphere-2.0 (`HoloSphere-V6 15M`)

- **Decision:** `KILL_FALSIFIED` (`overall_pass=False`)
- **Preregistration SHA-256:** `b9471f6517f81d58d6006d31e6159b23b5c86504ae25ba639031b996f5f689ac`
- **Energy Provenance:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` — *Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).*

## 1. Kill Gates

| Gate | Result |
|---|---|
| `KG-HS6-1_quality_ortho_and_v3_v6_cosine` | `True` |
| `KG-HS6-2_parity_secded_iris_and_sass` | `True` |
| `KG-HS6-3_woodbury_and_b16_imma_speedup` | `True` |
| `KG-HS6-4_throughput_vram_and_100hz_nvml` | `False` |
| `KG-HS6-5_hygiene_r5_staging_and_dryrun` | `True` |

## 2. Quality & From-Scratch Training (`1,200` steps, `39.32M` tokens)

- **Held-out `eval.bin` (`T=8192`, `tail=1024`):** `NLL=1.756756`, **`BPB=2.534463`** (V5 `2.735044`, V4 `2.741195`), **`PPL=5.7936`**, paired bootstrap `p=0.000000`.
- **Quantization (`Had.16.3 * D * H_16`):** `SQNR=17.58 dB`, `syndrome_errors=0` across `54` `A_16` layers (`936,960` blocks).
- **Peak Training VRAM:** `4.080 GiB` (`B=4, T=8192` GC); **Train Speed:** `19945.6 tok/s` (`1971.4 s`).

## 3. Bare-Metal `sm_86` Kernel Fixes, Parity & Matched `100 Hz` NVML

- **SASS Audit (`bench` / `.o` / `.so` + `train_ext`):** inference `max_reg=40` (`<= 40`), `train_ext` `max_reg=128` (`<= 128`), `stack=0 B`, `local=0 B`, `spill=0 B`, `LDL/STL=0`.
- **Closing V5 Kernel Failures:** `woodbury_overhead_pct=2.4569%` (`<= 2.50%`, vs V5 `3.245%`), **`b16_speedup_vs_b1=7.6824x`** (`>= 4.50x`, vs V5 `3.92x`), `dynamic_alloc_1k_bytes=0 B`.
- **Throughput (`B=1 wb=1` / `B=16 wb=1`):** `2634.02 tok/s` / `20235.54 tok/s` (`infer_allocated=28.98 MiB`).
- **Parity & Safety:** `B=1 K=1 max_err=2.98e-04` (`32/32`), `B=1 K=2 (loopcd_w=0.0/0.15) max_err=4.21e-04/4.54e-04`, `B=16 K=1 max_err=3.80e-04` (`256/256`), SECDED `3/3` B1 SEC, `4/4` B16 SEC, `1/1` ECC, `3/3` DED + `1/1` odd-MBE (`syn7>71`) rollback, IRIS `1/1`, BOS/OOB `1/1`.

## 4. `holosphere#23` Passive Value/Key Cosine & Spectral-Rank Telemetry

- **V3 (`holosphere-v3-unified-sm86-15m`):** mean `v_cos=0.0044`, `v_cm=0.0063`, `k_cos=0.0072`, `k_cm=0.0072`, `readout_frac=0.1025`, `r_eff=21.52`.
- **V6 (`SiliSphere-2.0`):** mean `v_cos=0.0134`, `v_cm=0.0154`, `k_cos=0.0191`, `k_cm=0.0191`, `readout_frac=0.1595`, `r_eff=20.88`.
