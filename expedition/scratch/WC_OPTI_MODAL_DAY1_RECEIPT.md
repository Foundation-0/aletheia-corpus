# Receipt: `WC-OPTI-MODAL-DAY1` — First Live Modal `1× H200` Cloud GPU Waterfall (`Foundation-0/wc-opti`)

- **Date (UTC):** `2026-12-03`
- **Agent:** `opti-modal-day1` (`K-06` / `SOP-20` / `H4`: ZERO local GPU usage, `CUDA_VISIBLE_DEVICES=""` locally, `<= $5.00` / max `2` GPU runs cap)
- **Target Repo:** `Foundation-0/wc-opti` (`isPrivate == true`), branch `main`
- **Commit SHA:** `9d77c37b3e393c56445463b4da999c6676bef584`
- **Issue #2 Comment:** `https://github.com/Foundation-0/wc-opti/issues/2#issuecomment-7370075674`
- **Pinned Upstream HALO:** `whitecircle/halo@competition` (`v1.3.0`, commit `2e91de0e3aab1387d608845ecc3ec119c7924775`)

## 1. Cloud GPU Hardware, Volume & Budget Ledger

| Item | Value |
|---|---|
| Provider & Profile | Modal (`mlabs`), persistent volume `wc-opti-cache` mounted at `/vol` |
| Container Image | `public.ecr.aws/whitecircle/halo:hopper-1.3.0` (`PyTorch 2.11.0+cu130`, `CUDA 13.0`, `Triton 3.6.0`, `Transformers 5.24.1`, `NGC 26.03`) |
| GPU Hardware | `1× NVIDIA H200` (`sm_90`, `143,771 MiB` VRAM, `700 W`, Driver `620.70.06`, `$4.54/hr`) |
| CPU-Only Cache Prep | `234.48 s` (`0` GPU cost): pulled image, cached `20.19 GB` `thinkingmachines/Inkling-2-Mini` (`fcd43a4241eb`) + canonical `1024`/`4096`/`8192` datasets on `/vol`; caught `Inkling2LoopSoftcap` nn.Module cap attr on CPU before GPU burn |
| GPU Run 1 (`day1-h200-r1`) | `~595 s` (`~$0.75` est.) — completed `1024x1` (`baseline`, `+glu_combine`, `+all_r1`) & `8192x1` (`baseline`) |
| GPU Run 2 (`day1-h200-r2`) | `533.913 s` (`$0.6733` est.) — completed 4-module CUDA kernel suite + `8192x1` (`baseline_warm`, `+glu_combine`, `+all`) + `1024x1` (`+all` unguarded) with `20 Hz` `pynvml` |
| **Total Live GPU Spend** | **`~$1.42` across 2/2 GPU runs** (`1,128.9 s` total GPU time, `<= $5.00` cap, `0` local GPU) |

## 2. Verified Live `H200` End-to-End & Kernel Results (`inkling2-mini-sft-lora-1gpu`)

### E2E `compare.py measure` (25 steps, steady window steps 6–25)
- **`8192x1` (`163,840` steady tokens):**
  - `baseline` (Run 1) vs `baseline_warm` (Run 2): `2,733.34` vs `2,746.30 tok/s`, **`2,981.28 ms` -> `2,981.28 ms`** (`0.00 ms` Δ, `max|Δloss|=0.000000` cross-container determinism!).
  - **`+glu_combine` (`softcapped_silu`):** **`3,053.02 tok/s` (`1.1117x`, `+11.17%`)**, `2,681.20 ms/step` (`-300.08 ms`), peak `84.212 GiB`, `step1_loss` `0.081%` Δ (`1.079123 -> 1.079992`), `mean_loss` `0.027%` Δ (`0.850937 -> 0.850706`), `max|Δloss|=0.001847`, `20 Hz` NVML `2,188.16 -> 2,049.75 J/step` (`-6.33%`), `3.744 -> 3.997 tok/J` (`+6.76%`), `data_verification = exact match`.
  - **`+all` (`+glu_combine +fused_head`):** **`3,062.87 tok/s` (`1.1153x`, `+11.53%`)**, `2,665.78 ms/step` (`-315.50 ms`), peak **`70.508 GiB` alloc / `70.695 GiB` res** (**`-13.704 GiB` alloc / `-17.012 GiB` res**!), `step1_loss` `0.081%` Δ, `mean_loss` `0.018%` Δ, `max|Δloss|=0.002397`, `20 Hz` NVML `2,010.34 J/step` (**`-8.13%`**), `4.075 tok/J` (**`+8.84%`**), `data_verification = exact match`.
- **`1024x1` (`20,480` steady tokens):**
  - `baseline`: `1,019.76 tok/s`, `1,005.46 ms/step`, peak `53.628 GiB`.
  - **`+glu_combine`:** **`1,076.05 tok/s` (`1.0552x`, `+5.52%`)**, `948.82 ms/step` (`-56.64 ms`), `step1_loss` `0.358%` Δ, `mean_loss` `0.147%` Δ, `max|Δloss|=0.013462`, `batch_digests` 100% identical.
  - **Honest regression caught & fixed:** Unguarded `+fused_head` at `1024x1` scored `960.39 tok/s` (`0.9418x`, `-5.82%` regression, `-1.71 GiB` VRAM). Added `HALO_OPT_FUSED_HEAD_MIN_TOKENS=4096` shape guard in `src/wc_opti/fused_head.py`.
- **2-Point E2E Geomean (`1024x1`, `8192x1`):** Measured `+glu_combine` = **`1.0831x` (`+8.31%`)**; shape-guarded `+glu_combine +fused_head` projected = `1.0848x` (to be confirmed in Day-2 `compare.py run`).

### Isolated Live `H200` HALO `v1.3.0` Kernel Ablations
- `glu_combine` (`Inkling2SoftcappedSwiGLU`, BF16 fwd+bwd): **`10.452x`** (`9.6903 -> 0.9271 ms`, `-4.50 GiB`, `cos=1.000000`) at `[65536, 4608]`; **`7.258x`** (`1.3214 -> 0.1820 ms`, `-576 MiB`) at `[8192, 4608]`.
- `gptoss_1gemm` (`#267`, `E=32, H=2880, M=2880, T=32768`): **`1.052x`** (`6.4575 -> 6.1391 ms`, `max|Δfwd|=0.0`, `cos=1.000000`).
- `fused_head_softcap` (`S=8192, H=2304, V=200058, softcap=30.0`): **`1.364x`** (`102.4749 -> 75.1214 ms`, **`-30.44 GiB`** peak VRAM, `abs_Δloss=0.0`, `max|Δgrad|=4.47e-8`).
- `frozen_bank_cache` (`dequantize_bank_triton`, `NVFP4 [64, 4608, 2304]`, 6-pass loop): **`1.401x`** (`5.7955 -> 4.1375 ms`, `0.0/0.0` bit-exact; `single_dequant_ms=1.662 ms`; caveat documented that `HALO_OPT_FROZEN_CACHE` defaulted `True` inside `kernel_suite`, fixed post-Run-2).
- `silitok_pack` (in-container HALO `trl._pack_bfd`, 20k docs, `max_len=4096`, Gemma-4 `BOS=2`): **`6.025x`** (`392.5 -> 65.1 ms`, `307k rows/s`, `284.1 M tok/s`, bit-exact HALO `digest_rows()` SHA-256 `1ea7c67c...`).

## 3. Verification Gates
- `3x -I -B tests/test_opti_v1.py`: **`8/8 PASS × 3`**; every `src/wc_opti/*.py` strictly `<150 LoC` (`81..149 LoC`).
- `lean/OptiEquiv.lean`: untouched (`0` diff).
- `aletheia audit-check wc-opti --safety-scan --include-host-hygiene`: **`status=PASS`** (`33` files, `0` leaks, `0` pycache, `0` findings).
- *Energy disclaimer:* Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).
