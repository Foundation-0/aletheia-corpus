# HoloSphere Repository Sync Notes (`Moissanite-Labs/holosphere`)

Release and engineering follow-up notes for syncing `Moissanite-Labs/holosphere` with `ahrazzle/SiliSphere-2.0` (`HoloSphere-V6 15M`) and addressing open repository issues `#5`, `#14`, `#20`, `#22`, and `#23`.

## 0. Verification Status Disclosure (`overall_pass=false`)

- **Gate Split (`4/5` passed, `1/5` failed):** Quality/ortho (`2.5345 BPB`), parity/SECDED/IRIS/SASS (`<= 40` regs, `0` spill), Woodbury/IMMA speedup (`2.4569% <= 2.50%`, `7.68x >= 4.50x`), and hygiene/staging parity all **PASS**.
- **Missed Targets:** Single-batch (`B=1, wb=1`) throughput (`2634.02 tok/s` vs `3500.0 tok/s` target) and `B=4, T=8192` training peak VRAM (`4.080 GiB` vs `3.50 GiB` target) did **not** pass the initial preregistered thresholds (`B=16` `20235.54 tok/s >= 16500` and inference VRAM `28.98 MiB <= 512 MiB` passed).

## 1. Issue Housekeeping & CI Alignment

- **Close superseded `#5`:** Replaced by merged `#8` and V6 inference/training engine (`cuda/v6_silisphere/`, `holosphere/v6_silisphere/`).
- **Close `#14`:** Align README table headlines strictly to committed CI receipts (`17/17` zero-spill `sm_86` inference kernels across `bench`, `.o`, `.so`, `max_reg=40`, plus `4/4` zero-spill `train_ext` kernels).
- **Close `#20`:** Wire `holosphere_v4_monarch2.mk`, `LoopCDStrang` live Lean CI verification, and `studies/` into top-level `Makefile` and `.github/workflows/ci.yml`; remove uncontrolled GA104M latency targets from confirmed verdict claims.
- **Close `#22`:** Replace path-dependent stdout digests in `gen_lean_viewer.py` with path-independent normalized payload SHA-256 digests.

## 2. Committed `#23` Value/Key Cosine & Spectral-Rank Telemetry (Eval Text, SeqLen=512, Seed=235026)

Per-layer mean across 6 layers x 16 heads on held-out `eval.bin` (`4` chunks of `512` bytes, `0` gradient / `0` loss term):

| Model | Mean Value Pairwise Cos | Value Common-Mode Ratio | Mean Key Pairwise Cos | Key Common-Mode Ratio | Readout Norm Fraction | Passive `S_epi_cov` | Passive `r_eff` |
|---|---:|---:|---:|---:|---:|---:|---:|
| V3 (`holosphere-v3-unified-sm86-15m`) | `0.0044` | `0.0063` | `0.0072` | `0.0072` | `0.1025` | `3.0290` | `21.52` |
| V6 (`SiliSphere-2.0`) | `0.0134` | `0.0154` | `0.0191` | `0.0191` | `0.1595` | `3.0180` | `20.88` |

## 3. HoloSphere-V6 15M (`SiliSphere-2.0`) Summary

- **From-Scratch QAT (`1,200` steps / `39.32M` tokens, `Had.16.3 * D * H_16`):** Held-out `T=8192` `tail=1024` **`BPB = 2.534463`** (`PPL = 5.7936` vs V5 `2.735044`), paired chunk bootstrap `p = 0.000000`, peak training VRAM `4.080 GiB` (missed `<= 3.50 GiB` target).
- **`sm_86` Kernel Fixes:** `woodbury_overhead_pct = 2.4569%` (`<= 2.50%`), **`b16_speedup_vs_b1 = 7.6824x`** (`20235.54 tok/s` vs `B=1` `2634.02 tok/s`, where `B=1` missed `>= 3500 tok/s` target), `B=1 K=1 max_err = 2.98e-04`, `B=16 K=1 max_err = 3.80e-04`, `0 B` dynamic alloc (`1k` steps), `0` spill / `0` `LDL`/`STL`.
- **Policy Note:** Laptop power/energy telemetry is stored strictly in local/HF machine-readable receipts (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`) and excluded from repository efficiency claims. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
